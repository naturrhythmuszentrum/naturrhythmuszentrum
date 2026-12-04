// SPDX-License-Identifier: AGPL-3.0-only
//! Complete bounded shortest paths on an immutable projection of checked equalities.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use crate::budget::{Budget, BudgetKind};
use crate::cost::CostPolicy;
use crate::encoding::Encoder;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, Vertex, encode_id, size};
use crate::scalar_model::{Claim, Relation};

/// A sealed finite-snapshot cost claim, independent of mathematical witness validity.
#[derive(Clone)]
pub struct FrozenCertificate {
    /// Exact ordered application manifest and authenticated cost-policy identity.
    manifest: Vec<u8>,
    /// Complete positive policy pinned for this finite graph.
    policy: CostPolicy,
    /// None means the target was unreachable in the fully settled snapshot.
    shortest_cost: Option<u64>,
    /// All reachable endpoints were settled, including those beyond the target.
    settled: u64,
}

impl fmt::Debug for FrozenCertificate {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FrozenCertificate")
            .field("manifest_bytes", &self.manifest.len())
            .field("shortest_cost", &self.shortest_cost)
            .field("settled", &self.settled)
            .finish_non_exhaustive()
    }
}

impl FrozenCertificate {
    /// Borrow the exact immutable application manifest.
    #[must_use]
    pub fn manifest(&self) -> &[u8] {
        &self.manifest
    }

    /// Read the finite snapshot's target distance, without an ungenerated-identity claim.
    #[must_use]
    pub const fn shortest_cost(&self) -> Option<u64> {
        self.shortest_cost
    }

    /// Number of reachable endpoints settled before this certificate was minted.
    #[must_use]
    pub const fn settled(&self) -> u64 {
        self.settled
    }

    /// Borrow the authenticated catalog citation; only eligible rules have weights.
    #[must_use]
    pub const fn policy(&self) -> &CostPolicy {
        &self.policy
    }
}

/// One actual checked logical transition; arbitrary graph roles never enter this projection.
#[derive(Clone, Copy)]
pub(crate) struct Arc {
    /// Mathematical source endpoint.
    pub(crate) left: LogicalId,
    /// Mathematical destination endpoint.
    pub(crate) right: LogicalId,
    /// Positive cost in this snapshot's policy.
    pub(crate) cost: u64,
}

/// Snapshot certification location.
const AT: Location = Location::new("frozen cost certification");

impl Cas {
    /// Certify the shortest equality route through all currently admitted matching applications.
    ///
    /// This is a finite positive-weight claim, not a claim about ungenerated identities or
    /// path-dependent expansion allowances. Every reachable endpoint must settle successfully.
    ///
    /// # Errors
    /// Refuses non-equality relations, conflicting policy versions, invalid handles or any
    /// resource exhaustion. Failure produces no certificate and publishes no policy record.
    pub(crate) fn certify_scalar_frozen_cost(
        &mut self,
        claim: &Claim,
        policy: &CostPolicy,
        budget: &mut Budget,
    ) -> Result<FrozenCertificate, Fault> {
        self.proof_limits(budget, |cas, budget| {
            cas.transaction(budget, |candidate, budget| {
                candidate.pin_policy(policy, budget)?;
                let (arcs, manifest) = snapshot(candidate, claim, policy, budget)?;
                let start = candidate.checked(&claim.left, budget)?;
                let target = candidate.checked(&claim.right, budget)?;
                let (shortest_cost, settled) = dijkstra(&arcs, start, target, budget)?;
                Ok(FrozenCertificate {
                    manifest,
                    policy: policy.clone(),
                    shortest_cost,
                    settled,
                })
            })
        })
    }
}

/// Enumerate exact context/relation/residual classes, never syntactic operand edges.
pub(crate) fn snapshot(
    cas: &Cas,
    claim: &Claim,
    policy: &CostPolicy,
    budget: &mut Budget,
) -> Result<(Vec<Arc>, Vec<u8>), Fault> {
    if claim.relation != Relation::EqualOnDomain {
        return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
    }
    let desired = crate::wire::claim_key(cas, claim, budget)?;
    validate_domain(cas, claim, budget)?;
    let context = cas.checked(&claim.context, budget)?;
    let mut records = Vec::new();
    let mut arcs = Vec::new();
    let mut retained = 0_u64;
    let default = *policy == CostPolicy::default();
    let discovery = size(desired.len(), AT)?
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(discovery, AT)?;
    for id in cas.state.indices.keys() {
        let node = cas.state.node(*id, budget)?;
        let (application, shortcut_cost) = match node {
            Vertex::Application(value) => (value, None),
            Vertex::ScopedApplication(value) => {
                let Some(value) = &value.scalar else {
                    continue;
                };
                (value, None)
            }
            Vertex::Shortcut { proof, cost } if default => {
                if crate::known::native_proof(cas, *proof, budget)? {
                    continue;
                }
                (
                    crate::proof_storage::application(cas, *proof, budget)?,
                    Some(*cost),
                )
            }
            Vertex::PolicyShortcut {
                proof,
                cost,
                policy: identity,
                ..
            } => {
                let Vertex::Policy(pinned) = cas.state.node(*identity, budget)? else {
                    return Err(invalid());
                };
                if *pinned != *policy {
                    continue;
                }
                if crate::known::native_proof(cas, *proof, budget)? {
                    continue;
                }
                (
                    crate::proof_storage::application(cas, *proof, budget)?,
                    Some(*cost),
                )
            }
            _ => continue,
        };
        if !scalar_candidate_matches(application, claim, context, policy) {
            continue;
        }
        let cost = shortcut_cost.unwrap_or(policy.weight(application.primitive)?);
        let mut actual = crate::proof_check::claim_with_charge(cas, application, budget, false)?;
        actual.left = claim.left.clone();
        actual.right = claim.right.clone();
        if crate::wire::claim_key_discovery(cas, &actual, budget)? != desired {
            continue;
        }
        let count = size(arcs.len(), AT)?
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::Transitions, AT))?;
        budget.check(BudgetKind::Transitions, count, AT)?;
        let (_, key) = crate::graph::vertex_key_discovery(node, &cas.state, budget)?;
        retained = retained
            .checked_add(size(key.len(), AT)?)
            .and_then(|n| n.checked_add(128))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
        records.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        records.push((*id, key));
        arcs.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        arcs.push(Arc {
            left: application.left,
            right: application.right,
            cost,
        });
    }
    let mut out = Encoder::output(budget, AT);
    out.raw(b"NRZCOST1")?;
    policy.encode(&mut out)?;
    out.count(desired.len())?;
    out.raw(&desired)?;
    out.count(records.len())?;
    for (id, key) in records {
        encode_id(id, &mut out)?;
        out.count(key.len())?;
        out.raw(&key)?;
    }
    Ok((arcs, out.finish()))
}

/// Apply the existing cheap fields and complete residual class before candidate key scratch.
fn scalar_candidate_matches(
    application: &crate::scalar_model::CheckedStep,
    claim: &Claim,
    context: LogicalId,
    policy: &CostPolicy,
) -> bool {
    application.context == context
        && application.relation == claim.relation
        && policy.eligible_weight(application.primitive).is_some()
        && same_residual_class(application, claim)
}

/// Compare the complete scalar residual set before candidate-sized key construction.
pub(crate) fn same_residual_class(
    application: &crate::scalar_model::CheckedStep,
    requested: &Claim,
) -> bool {
    let candidate = &application.conditions.residuals;
    let expected = &requested.residuals;
    if candidate.len() > expected.len() {
        return false;
    }
    let matches = |condition: &crate::conditions::Obligation,
                   guard: &crate::scalar_model::Guard| {
        condition.kind == guard.kind && condition.term == guard.term.logical_id()
    };
    candidate
        .iter()
        .all(|condition| expected.iter().any(|guard| matches(condition, guard)))
        && expected
            .iter()
            .all(|guard| candidate.iter().any(|condition| matches(condition, guard)))
}

/// Even an empty path must preserve the source's complete defined domain.
pub(crate) fn validate_domain(cas: &Cas, claim: &Claim, budget: &mut Budget) -> Result<(), Fault> {
    let context = cas.checked(&claim.context, budget)?;
    let mut conditions = crate::conditions::Conditions::default();
    conditions.endpoint(
        &cas.state,
        context,
        cas.checked(&claim.left, budget)?,
        budget,
    )?;
    let mut supplied = BTreeSet::new();
    for guard in &claim.residuals {
        budget.work(
            size(supplied.len(), AT)?
                .checked_add(1)
                .ok_or_else(invalid)?,
            AT,
        )?;
        supplied.insert(crate::conditions::Obligation {
            kind: guard.kind,
            term: cas.checked(&guard.term, budget)?,
        });
    }
    if !conditions.residuals.is_subset(&supplied) {
        return Err(Fault::invalid(InvalidCode::ConditionMismatch, AT));
    }
    for guard in supplied {
        conditions.require(&cas.state, context, guard, budget)?;
    }
    Ok(())
}

/// Complete Dijkstra; stopping at the target would not certify the required settled snapshot.
pub(crate) fn dijkstra(
    arcs: &[Arc],
    start: LogicalId,
    target: LogicalId,
    budget: &mut Budget,
) -> Result<(Option<u64>, u64), Fault> {
    budget.check(BudgetKind::FrontierLabels, 1, AT)?;
    budget.check(BudgetKind::QueueEntries, 1, AT)?;
    let mut distances = BTreeMap::new();
    let mut pending = BTreeSet::new();
    let mut settled = BTreeSet::new();
    distances.insert(start, 0_u64);
    pending.insert((0_u64, start));
    while let Some((cost, endpoint)) = pending.pop_first() {
        let count = size(distances.len(), AT)?;
        budget.check(BudgetKind::FrontierLabels, count, AT)?;
        budget.check(BudgetKind::QueueEntries, size(pending.len(), AT)?, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            count
                .checked_mul(256)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            AT,
        )?;
        budget.work_lazy(
            || {
                count
                    .checked_mul(32)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
            },
            AT,
        )?;
        if settled.contains(&endpoint) || distances.get(&endpoint) != Some(&cost) {
            continue;
        }
        settled.insert(endpoint);
        for arc in arcs {
            budget.work(count, AT)?;
            if arc.cost == 0 {
                return Err(Fault::invalid(InvalidCode::Policy, AT));
            }
            if arc.left != endpoint {
                continue;
            }
            let proposed = cost
                .checked_add(arc.cost)
                .ok_or_else(|| Fault::capacity(BudgetKind::Transitions, AT))?;
            if distances
                .get(&arc.right)
                .is_none_or(|previous| proposed < *previous)
            {
                let queued = size(pending.len(), AT)?
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::QueueEntries, AT))?;
                budget.check(BudgetKind::QueueEntries, queued, AT)?;
                let vertices = count
                    .checked_add(u64::from(!distances.contains_key(&arc.right)))
                    .ok_or_else(|| Fault::capacity(BudgetKind::FrontierLabels, AT))?;
                budget.check(BudgetKind::FrontierLabels, vertices, AT)?;
                distances.insert(arc.right, proposed);
                pending.insert((proposed, arc.right));
            }
        }
    }
    Ok((distances.get(&target).copied(), size(settled.len(), AT)?))
}

/// A malformed stored relation cannot become a cost certificate.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Reference, AT)
}

/// Pin native equalities with the same complete finite-graph cost contract.
pub(crate) fn typed_snapshot(
    cas: &Cas,
    judgment: &crate::proof_model::Judgment,
    policy: &CostPolicy,
    budget: &mut Budget,
) -> Result<(Vec<Arc>, Vec<u8>), Fault> {
    crate::proof_view::validate_judgment(cas, judgment, budget)?;
    let known = crate::known::typed_snapshot(cas, judgment.context.logical_id(), policy, budget)?;
    let mut arcs = Vec::new();
    let mut records = Vec::new();
    let mut desired_key = None;
    for value in known {
        if !crate::distribution_known::same_class(
            cas,
            &value.judgment,
            judgment,
            &mut desired_key,
            budget,
        )? {
            continue;
        }
        let bytes = value.encoding;
        arcs.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        records.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        arcs.push(Arc {
            left: value.left,
            right: value.right,
            cost: value.cost,
        });
        records.push((bytes, value.cost));
    }
    records.sort();
    let key = match desired_key {
        Some(key) => key,
        None => crate::wire_build::judgment_key(cas, judgment, budget)?,
    };
    let mut out = Encoder::output(budget, AT);
    out.raw(b"NRZDCOST")?;
    policy.encode(&mut out)?;
    out.count(key.len())?;
    out.raw(&key)?;
    out.count(records.len())?;
    for (bytes, cost) in records {
        out.count(bytes.len())?;
        out.raw(&bytes)?;
        out.unsigned(cost)?;
    }
    Ok((arcs, out.finish()))
}

impl Cas {
    /// Certify an exact native distribution equality without constructing a scalar claim.
    pub(crate) fn certify_typed_frozen_cost(
        &mut self,
        judgment: &crate::proof_model::Judgment,
        policy: &CostPolicy,
        budget: &mut Budget,
    ) -> Result<FrozenCertificate, Fault> {
        let crate::proof_model::Statement::Distribution(value) = &judgment.statement else {
            return Err(invalid());
        };
        let crate::distribution_model::DistributionStatement::Equality { left, right, .. } =
            value.as_ref()
        else {
            return Err(invalid());
        };
        self.transaction(budget, |candidate, budget| {
            candidate.pin_policy(policy, budget)?;
            let (arcs, manifest) = typed_snapshot(candidate, judgment, policy, budget)?;
            let (shortest_cost, settled) =
                dijkstra(&arcs, left.logical_id(), right.logical_id(), budget)?;
            Ok(FrozenCertificate {
                manifest,
                policy: policy.clone(),
                shortest_cost,
                settled,
            })
        })
    }
}
