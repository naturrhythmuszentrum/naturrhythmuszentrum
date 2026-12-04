// SPDX-License-Identifier: AGPL-3.0-only
//! Older native equality routes retain their full typed judgment and replay expansion.

use crate::budget::{Budget, BudgetKind};
use crate::cost::CostPolicy;
use crate::distribution_model::DistributionStatement;
use crate::distribution_syntax::{AT, invalid};
use crate::error::Fault;
use crate::graph::{Cas, LogicalId, Vertex, size};
use crate::proof_model::{Judgment, Statement};
use crate::rule::Primitive;

/// An immutable older typed equality and its exact logical transition cost.
#[derive(Clone, Debug)]
pub(crate) struct Known {
    /// Full replayable primitive expansion.
    pub(crate) proof: LogicalId,
    /// Exact input distribution.
    pub(crate) left: LogicalId,
    /// Exact output distribution.
    pub(crate) right: LogicalId,
    /// Root schema for stable producer ordering.
    pub(crate) rule: Primitive,
    /// Positive policy-specific transition cost.
    pub(crate) cost: u64,
    /// Complete theorem class, including layer, space and residuals.
    pub(crate) judgment: Judgment,
    /// Portable expansion bytes supply the allocation-independent final tie breaker.
    pub(crate) encoding: Vec<u8>,
}

/// Enumerate before generation; no in-round proof can retrospectively enter this list.
pub(crate) fn snapshot(
    cas: &Cas,
    context: LogicalId,
    policy: &CostPolicy,
    budget: &mut Budget,
) -> Result<Vec<Known>, Fault> {
    snapshot_with_class(cas, context, policy, None, budget)
}

/// Keep only the requested complete class before frozen discovery retains candidate bytes.
pub(crate) fn snapshot_for_frozen(
    cas: &Cas,
    judgment: &Judgment,
    policy: &CostPolicy,
    budget: &mut Budget,
) -> Result<Vec<Known>, Fault> {
    snapshot_with_class(
        cas,
        judgment.context.logical_id(),
        policy,
        Some(judgment),
        budget,
    )
}

/// Share one enumeration and its entry tariff while keeping ordinary typed discovery complete.
fn snapshot_with_class(
    cas: &Cas,
    context: LogicalId,
    policy: &CostPolicy,
    frozen_class: Option<&Judgment>,
    budget: &mut Budget,
) -> Result<Vec<Known>, Fault> {
    budget.work(1, AT)?;
    let mut result = Vec::new();
    let mut retained = 0_u64;
    for id in cas.state.indices.keys() {
        let Some((proof, shortcut)) = candidate(cas, *id, policy, budget)? else {
            continue;
        };
        if !candidate_matches_before_view(cas, proof, context, policy, frozen_class, budget)? {
            continue;
        }
        let application = crate::proof_view::application_with_charge(cas, proof, budget, false)?;
        if application.judgment.context.logical_id() != context {
            continue;
        }
        let Statement::Distribution(value) = &application.judgment.statement else {
            continue;
        };
        let DistributionStatement::Equality { left, right, .. } = value.as_ref() else {
            continue;
        };
        if policy.eligible_weight(application.rule).is_none() {
            continue;
        }
        if frozen_class.is_some_and(|class| !same_non_endpoint_class(&application.judgment, class))
        {
            continue;
        }
        budget.check(
            BudgetKind::Transitions,
            size(result.len().saturating_add(1), AT)?,
            AT,
        )?;
        let encoding = crate::wire_build::encode_discovery(cas, proof, budget)?;
        retained = retained
            .checked_add(size(encoding.len(), AT)?)
            .and_then(|bytes| bytes.checked_add(256))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
        result.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        result.push(Known {
            proof,
            left: left.logical_id(),
            right: right.logical_id(),
            rule: application.rule,
            cost: match shortcut {
                Some(value) => value,
                None => policy.weight(application.rule)?,
            },
            judgment: application.judgment,
            encoding,
        });
    }
    result.sort_by(|left, right| {
        (left.rule.specification().key, left.cost, &left.encoding).cmp(&(
            right.rule.specification().key,
            right.cost,
            &right.encoding,
        ))
    });
    Ok(result)
}

/// Inspect graph-owned theorem fields before a candidate-sized view or copy preflight.
fn candidate_matches_before_view(
    cas: &Cas,
    proof: LogicalId,
    context: LogicalId,
    policy: &CostPolicy,
    frozen_class: Option<&Judgment>,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let Vertex::Proof(application) = cas.state.node(proof, budget)? else {
        return Err(invalid());
    };
    let (judgment, rule) = match cas.state.node(*application, budget)? {
        Vertex::Application(_) => return Ok(false),
        Vertex::ScopedApplication(value) => (&value.judgment, value.rule),
        Vertex::AnonymousLemma(_) => {
            let value = cas.series_application(*application, budget)?;
            (&value.judgment, value.rule)
        }
        _ => return Err(invalid()),
    };
    if judgment.context.logical_id() != context || policy.eligible_weight(rule).is_none() {
        return Ok(false);
    }
    let Statement::Distribution(value) = &judgment.statement else {
        return Ok(false);
    };
    if !matches!(value.as_ref(), DistributionStatement::Equality { .. }) {
        return Ok(false);
    }
    Ok(frozen_class.is_none_or(|class| same_non_endpoint_class(judgment, class)))
}

/// Resolve a policy-matching proof without using the scalar application projection.
fn candidate(
    cas: &Cas,
    id: LogicalId,
    policy: &CostPolicy,
    budget: &mut Budget,
) -> Result<Option<(LogicalId, Option<u64>)>, Fault> {
    Ok(match cas.state.node(id, budget)? {
        Vertex::Proof(_) => Some((id, None)),
        Vertex::Shortcut { proof, cost } if *policy == CostPolicy::default() => {
            Some((*proof, Some(*cost)))
        }
        Vertex::PolicyShortcut {
            proof,
            cost,
            policy: identity,
            ..
        } => {
            let Vertex::Policy(actual) = cas.state.node(*identity, budget)? else {
                return Err(invalid());
            };
            if actual == policy {
                Some((*proof, Some(*cost)))
            } else {
                None
            }
        }
        _ => None,
    })
}

/// Count every distinct primitive in a retained expansion, separately from logical transitions.
pub(crate) fn expanded_steps(
    cas: &Cas,
    root: LogicalId,
    budget: &mut Budget,
) -> Result<u64, Fault> {
    let mut pending = vec![root];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(id) = pending.pop() {
        budget.work(1, AT)?;
        if !seen.insert(id) {
            continue;
        }
        budget.check(BudgetKind::ProofNodes, size(seen.len(), AT)?, AT)?;
        let application = crate::proof_view::application(cas, id, budget)?;
        pending
            .try_reserve(application.premises.len())
            .map_err(|_| Fault::allocation(AT))?;
        pending.extend(application.premises);
    }
    size(seen.len(), AT)
}

/// Compare exact theorem classes by replacing only the equality endpoints.
pub(crate) fn same_class(
    cas: &Cas,
    first: &Judgment,
    second: &Judgment,
    desired_key: &mut Option<Vec<u8>>,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    if !same_non_endpoint_class(first, second) {
        return Ok(false);
    }
    let mut actual = first.clone();
    let Statement::Distribution(desired) = &second.statement else {
        return Ok(false);
    };
    let Statement::Distribution(value) = &mut actual.statement else {
        return Ok(false);
    };
    let (
        DistributionStatement::Equality { left, right, .. },
        DistributionStatement::Equality {
            left: target_left,
            right: target_right,
            ..
        },
    ) = (value.as_mut(), desired.as_ref())
    else {
        return Ok(false);
    };
    left.clone_from(target_left);
    right.clone_from(target_right);
    let actual_key = crate::wire_build::judgment_key_discovery(cas, &actual, budget)?;
    if desired_key.is_none() {
        *desired_key = Some(crate::wire_build::judgment_key(cas, second, budget)?);
    }
    Ok(desired_key
        .as_ref()
        .is_some_and(|key| actual_key.as_slice() == key.as_slice()))
}

/// Compare every typed equality field left unchanged by endpoint replacement.
fn same_non_endpoint_class(first: &Judgment, second: &Judgment) -> bool {
    if first.context != second.context
        || first.layer != second.layer
        || first.space != second.space
        || first.residuals.len() != second.residuals.len()
    {
        return false;
    }
    let (Statement::Distribution(first_value), Statement::Distribution(second_value)) =
        (&first.statement, &second.statement)
    else {
        return false;
    };
    let (
        DistributionStatement::Equality {
            space: first_space, ..
        },
        DistributionStatement::Equality {
            space: second_space,
            ..
        },
    ) = (first_value.as_ref(), second_value.as_ref())
    else {
        return false;
    };
    first_space == second_space
        && first.residuals.iter().all(|residual| {
            let first_count = first
                .residuals
                .iter()
                .filter(|value| *value == residual)
                .count();
            let second_count = second
                .residuals
                .iter()
                .filter(|value| *value == residual)
                .count();
            first_count == second_count
        })
}
