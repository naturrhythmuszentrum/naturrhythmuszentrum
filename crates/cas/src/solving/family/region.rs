// SPDX-License-Identifier: AGPL-3.0-only
//! Projection is a checked copy of predicates, never authority from an explicit projection link.

use super::{AT, invalid};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::error::Fault;
use crate::graph::{Cas, Handle, LogicalId};
use crate::ordered_scratch::{Map, Visited};
use crate::proof_model::{CheckedApplication, Statement};

/// Recognize only structural containment under the same coordinate interpretation.
pub(crate) fn subset(
    cas: &Cas,
    left: LogicalId,
    right: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let full_work_limit = cas.limits.work;
    budget.with_prepaid_work_at_limit(1, full_work_limit, AT, |budget| {
        let mut completed = Map::<(LogicalId, LogicalId), bool>::new();
        subset_with_memo(cas, left, right, &mut completed, budget)
    })
}

/// Share completed pair judgments across right-hand intersection continuations.
fn subset_with_memo(
    cas: &Cas,
    left: LogicalId,
    right: LogicalId,
    completed: &mut Map<(LogicalId, LogicalId), bool>,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    crate::work_observation::observe!(budget, AT, {
        if let Some(result) = completed.get(&(left, right), budget, AT)? {
            return Ok(*result);
        }
        let first = budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |budget| {
            cas.state.region(left, budget)
        })?;
        let second = budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |budget| {
            cas.state.region(right, budget)
        })?;
        if first.ambient != second.ambient
            || first.scope != second.scope
            || first.header != second.header
        {
            completed.insert((left, right), false, budget, AT)?;
            return Ok(false);
        }
        if let RegionExpr::Meet(members) = &second.expression {
            for member in members {
                if !subset_with_memo(cas, left, *member, completed, budget)? {
                    completed.insert((left, right), false, budget, AT)?;
                    return Ok(false);
                }
            }
            completed.insert((left, right), true, budget, AT)?;
            return Ok(true);
        }
        let mut pending =
            budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |ledger| {
                crate::ordered_scratch::seed_pending((left, 1_u64), ledger, AT)
            })?;
        // A deeper route to the same pair must still reach its Depth refusal.
        let mut seen = Visited::<(LogicalId, LogicalId, u64)>::new(1);
        while let Some((id, depth)) = pending.pop() {
            budget.work(1, AT)?;
            budget.check(BudgetKind::Depth, depth, AT)?;
            let remaining = budget.limits().depth - depth;
            if !budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |budget| {
                seen.mark((id, right, remaining), &pending, budget, AT)
            })? {
                continue;
            }
            let retained = crate::solving::coefficients::storage::add(
                completed.reserved_bytes(AT)?,
                seen.retained_bytes::<(LogicalId, u64)>(AT)?,
            )?;
            let value = budget
                .with_retained_payload(retained, AT, |budget| cas.state.region(id, budget))?;
            if id == right
                || matches!(value.expression, RegionExpr::Empty)
                || matches!(second.expression, RegionExpr::Ambient)
                || budget
                    .with_retained_payload(retained, AT, |budget| lifted(cas, id, right, budget))?
            {
                budget.with_retained_payload(
                    seen.retained_bytes::<(LogicalId, u64)>(AT)?,
                    AT,
                    |budget| completed.insert((left, right), true, budget, AT),
                )?;
                return Ok(true);
            }
            match &value.expression {
                RegionExpr::GuardTrue { base, .. }
                | RegionExpr::GuardFalse { base, .. }
                | RegionExpr::Difference { base, .. } => {
                    budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |budget| {
                        seen.reserve_pending(&mut pending, 1, budget, AT)
                    })?;
                    pending.push((*base, depth.saturating_add(1)));
                }
                RegionExpr::Meet(parts) => {
                    budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |budget| {
                        seen.reserve_pending(&mut pending, parts.len(), budget, AT)
                    })?;
                    pending.extend(parts.iter().map(|id| (*id, depth.saturating_add(1))));
                }
                _ => {}
            }
        }
        budget.with_retained_payload(
            seen.retained_bytes::<(LogicalId, u64)>(AT)?,
            AT,
            |budget| completed.insert((left, right), false, budget, AT),
        )?;
        Ok(false)
    })
}

/// The total region must actually contain a predicate-for-predicate lift of its stratum.
pub(crate) fn projection(
    cas: &Cas,
    total: &Handle,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        let value = cas.state.region(cas.checked(total, budget)?, budget)?;
        let over = value.lies_over.as_ref().ok_or_else(invalid)?;
        for premise in premises {
            budget.work(1, AT)?;
            if let Statement::Subset {
                subset: source,
                superset: target,
            } = &premise.judgment.statement
                && source == total
                && lifted(cas, over.stratum, target.logical_id(), budget)?
            {
                return Ok(());
            }
        }
        Err(invalid())
    })
}

/// Compare the complete Boolean constructor tree; predicates retain their original declarations.
pub(crate) fn lifted(
    cas: &Cas,
    base: LogicalId,
    total: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut pending = crate::ordered_scratch::seed_pending((base, total, 1_u64), budget, AT)?;
        let mut seen = Visited::<(LogicalId, LogicalId, u64)>::new(1);
        while let Some((source, target, depth)) = pending.pop() {
            budget.work(1, AT)?;
            budget.check(BudgetKind::Depth, depth, AT)?;
            if !seen.mark((source, target, depth), &pending, budget, AT)? {
                continue;
            }
            let retained = seen.retained_bytes::<(LogicalId, LogicalId, u64)>(AT)?;
            let left = budget
                .with_retained_payload(retained, AT, |budget| cas.state.region(source, budget))?;
            let right = budget
                .with_retained_payload(retained, AT, |budget| cas.state.region(target, budget))?;
            if left.header != right.header || left.scope != right.scope {
                return Ok(false);
            }
            match (&left.expression, &right.expression) {
                (RegionExpr::Ambient, RegionExpr::Ambient)
                | (RegionExpr::Empty, RegionExpr::Empty) => {}
                (
                    RegionExpr::GuardTrue {
                        base: a,
                        predicate: p,
                    },
                    RegionExpr::GuardTrue {
                        base: b,
                        predicate: q,
                    },
                )
                | (
                    RegionExpr::GuardFalse {
                        base: a,
                        predicate: p,
                    },
                    RegionExpr::GuardFalse {
                        base: b,
                        predicate: q,
                    },
                ) if p == q => {
                    seen.reserve_pending(&mut pending, 1, budget, AT)?;
                    pending.push((*a, *b, depth.saturating_add(1)));
                }
                (RegionExpr::Meet(a), RegionExpr::Meet(b))
                | (RegionExpr::Union(a), RegionExpr::Union(b))
                    if a.len() == b.len() =>
                {
                    seen.reserve_pending(&mut pending, a.len(), budget, AT)?;
                    pending.extend(
                        a.iter()
                            .zip(b)
                            .map(|(a, b)| (*a, *b, depth.saturating_add(1))),
                    );
                }
                (
                    RegionExpr::Difference {
                        base: a,
                        excluded: p,
                    },
                    RegionExpr::Difference {
                        base: b,
                        excluded: q,
                    },
                ) => {
                    seen.reserve_pending(&mut pending, 2, budget, AT)?;
                    pending.extend([
                        (*a, *b, depth.saturating_add(1)),
                        (*p, *q, depth.saturating_add(1)),
                    ]);
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    })
}

/// Recover one exact family from region ancestry, rejecting mixed-family intersections.
pub(crate) fn family(cas: &Cas, root: LogicalId, budget: &mut Budget) -> Result<LogicalId, Fault> {
    family_state(&cas.state, root, budget)
}

/// Shared admission follows exactly the same family ancestry.
pub(crate) fn family_state(
    state: &crate::graph::State,
    root: LogicalId,
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    family_state_with_expansion(state, root, budget, |_| {})
}

/// Observe first regional expansions in one family ancestry walk.
pub(crate) fn family_state_with_expansion(
    state: &crate::graph::State,
    root: LogicalId,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<LogicalId, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut pending = crate::ordered_scratch::seed_pending(root, budget, AT)?;
        let mut seen = Visited::<LogicalId>::new(1);
        let mut found = None;
        while let Some(id) = pending.pop() {
            if !seen.mark(id, &pending, budget, AT)? {
                continue;
            }
            expanded(id);
            budget.work(1, AT)?;
            let value = state.region(id, budget)?;
            if let Some(over) = &value.lies_over {
                if found.is_some_and(|family| family != over.family) {
                    return Err(invalid());
                }
                found = Some(over.family);
            }
            match &value.expression {
                RegionExpr::GuardTrue { base, .. }
                | RegionExpr::GuardFalse { base, .. }
                | RegionExpr::Difference { base, .. } => {
                    seen.reserve_pending(&mut pending, 1, budget, AT)?;
                    pending.push(*base);
                }
                RegionExpr::Meet(parts) => {
                    seen.reserve_pending(&mut pending, parts.len(), budget, AT)?;
                    pending.extend(parts);
                }
                _ => {}
            }
        }
        found.ok_or_else(invalid)
    })
}

/// A complete family piece supplies a singleton cover only by exact structural containment.
pub(crate) fn identity_cover(
    cas: &Cas,
    domain: &Handle,
    members: &[Handle],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let [member] = members else {
        return Ok(false);
    };
    if family(cas, domain.logical_id(), budget)? != family(cas, member.logical_id(), budget)? {
        return Ok(false);
    }
    subset(cas, domain.logical_id(), member.logical_id(), budget)
}
