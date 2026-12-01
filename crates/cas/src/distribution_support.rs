// SPDX-License-Identifier: AGPL-3.0-only
//! Finite structural support and cutoff-independent smooth-germ action.

use crate::budget::{Budget, BudgetKind};
use crate::distribution_model::{DistributionCertificate, DistributionStatement};
use crate::distribution_syntax::{AT, invalid};
use crate::error::{Fault, InvalidCode};
use crate::graph::{Cas, Handle, LogicalId, size};
use crate::model::Operator;
use crate::number::Rational;
use crate::ordered_scratch::Visited;
use crate::proof_model::{ApplicationDraft, Certificate, CheckedApplication, Statement};

/// Logical point slots retained alongside the pending and visited identities.
fn point_bytes(count: usize) -> Result<u64, Fault> {
    size(count, AT)?
        .checked_mul(size(std::mem::size_of::<Rational>(), AT)?)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
}

/// Scratch held while a support point is read or compared.
fn retained_points(count: usize, seen: &Visited<LogicalId>) -> Result<u64, Fault> {
    point_bytes(count)?
        .checked_add(seen.retained_bytes::<LogicalId>(AT)?)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
}

/// Reconstruct a finite containing support; a regular distribution has no implicit compact support.
pub(crate) fn support(
    cas: &Cas,
    root: LogicalId,
    budget: &mut Budget,
) -> Result<Vec<Rational>, Fault> {
    support_with_expansion(cas, root, budget, |_| {})
}

/// Observe first visits in a shared support walk.
fn support_with_expansion(
    cas: &Cas,
    root: LogicalId,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<Vec<Rational>, Fault> {
    let mut pending = crate::ordered_scratch::seed_pending(root, budget, AT)?;
    let mut result: Vec<Rational> = Vec::new();
    let mut seen = Visited::<LogicalId>::new(1);
    while let Some(id) = pending.pop() {
        if !budget.with_retained_payload(point_bytes(result.len())?, AT, |budget| {
            seen.mark(id, &pending, budget, AT)
        })? {
            continue;
        }
        expanded(id);
        budget.work(1, AT)?;
        let value =
            budget.with_retained_payload(retained_points(result.len(), &seen)?, AT, |budget| {
                cas.state.expression(id, budget)
            })?;
        match value.operator {
            Operator::DistributionZero => {}
            Operator::Delta { .. } => {
                let point = budget.with_retained_payload(
                    retained_points(result.len(), &seen)?,
                    AT,
                    |budget| {
                        crate::distribution_check::rational(
                            cas,
                            *value.operands.first().ok_or_else(invalid)?,
                            budget,
                        )
                    },
                )?;
                let mut index = 0;
                while let Some(previous) = result.get(index) {
                    if budget.with_retained_payload(
                        retained_points(result.len(), &seen)?,
                        AT,
                        |budget| previous.compare(point, budget),
                    )? != std::cmp::Ordering::Less
                    {
                        break;
                    }
                    index += 1;
                }
                if result.get(index) != Some(point) {
                    budget.specialized(
                        BudgetKind::BoundaryNodes,
                        size(result.len().saturating_add(1), AT)?,
                        false,
                        AT,
                    )?;
                    let next_count = result
                        .len()
                        .checked_add(1)
                        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
                    budget.check(
                        BudgetKind::StagedPayloadBytes,
                        retained_points(next_count, &seen)?,
                        AT,
                    )?;
                    result.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
                    result.insert(index, point.clone());
                }
            }
            Operator::DistributionAdd | Operator::DistributionDerivative { .. } => {
                budget.with_retained_payload(point_bytes(result.len())?, AT, |budget| {
                    seen.reserve_pending(&mut pending, value.operands.len(), budget, AT)
                })?;
                pending.extend(&value.operands);
            }
            Operator::DistributionScale | Operator::SmoothMultiply => {
                budget.with_retained_payload(point_bytes(result.len())?, AT, |budget| {
                    seen.reserve_pending(&mut pending, 1, budget, AT)
                })?;
                pending.push(*value.operands.get(1).ok_or_else(invalid)?);
            }
            _ => return Err(Fault::invalid(InvalidCode::PendingPremise, AT)),
        }
    }
    Ok(result)
}

/// Interior containment and smoothness are checked near every reconstructed support point.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let Statement::Distribution(value) = &draft.conclusion else {
        return Err(invalid());
    };
    let DistributionStatement::SupportAction {
        distribution,
        function,
        neighborhood,
        space,
    } = value.as_ref()
    else {
        return Err(invalid());
    };
    budget.specialized(BudgetKind::PairingSteps, 1, true, AT)?;
    crate::distribution_check::membership(cas, distribution.logical_id(), space, premises, budget)?;
    crate::distribution_check::measure_test(cas, function.logical_id(), budget)?;
    let points = support(cas, distribution.logical_id(), budget)?;
    if draft.certificate
        != Certificate::Distribution(Box::new(DistributionCertificate::Support(points.clone())))
    {
        return Err(invalid());
    }
    crate::case_check::subset(
        cas,
        neighborhood.logical_id(),
        cas.state.space(space.logical_id(), budget)?.domain,
        budget,
    )?;
    for point in &points {
        crate::distribution_check::interior(cas, neighborhood.logical_id(), point, budget)?;
    }
    // The executable germ fragment is polynomial, hence smooth on the entire neighborhood.
    crate::distribution_regular::polynomial(cas, function, space, budget)?;
    Ok(())
}

/// A near-support pairing consumes its exact checked germ and neighborhood theorem.
pub(crate) fn action_premise(
    distribution: LogicalId,
    function: LogicalId,
    space: &Handle,
    premises: &[CheckedApplication],
) -> Result<(), Fault> {
    if premises.iter().any(|premise| {
        matches!(&premise.judgment.statement, Statement::Distribution(value)
            if matches!(value.as_ref(), DistributionStatement::SupportAction {
                distribution: input, function: germ, space: actual, ..
            } if input.logical_id() == distribution && germ.logical_id() == function && actual == space))
    }) { Ok(()) } else { Err(Fault::invalid(InvalidCode::PendingPremise, AT)) }
}

#[cfg(test)]
mod tests {
    use super::support_with_expansion;
    use crate::budget::Budget;
    use crate::limits::Limits;
    use crate::model::Operator;
    use crate::testing::common::TestResult;
    use crate::testing::distribution_native::Fixture;

    /// A shared distribution diamond retains one point with linear first visits.
    /// ´test:unit:distribution-support-shared-diamond´
    #[test]
    fn distribution_support_shared_diamond() -> TestResult {
        let mut fixture = Fixture::new()?;
        let delta = fixture.node(Operator::Delta { order: 0 }, &[fixture.base.zero.clone()])?;
        let mut top = delta;
        for _ in 0..6 {
            let left = fixture.node(
                Operator::DistributionDerivative { order: 1 },
                &[top.clone()],
            )?;
            let right = fixture.node(
                Operator::DistributionScale,
                &[fixture.base.one.clone(), top],
            )?;
            top = fixture.node(Operator::DistributionAdd, &[left, right])?;
        }
        let mut expanded = Vec::new();
        let points = support_with_expansion(
            &fixture.base.cas,
            top.logical_id(),
            &mut Budget::new(Limits::default())?,
            |id| expanded.push(id),
        )?;
        assert_eq!(points, vec![crate::number::Rational::zero()]);
        assert_eq!(expanded.len(), 19);
        Ok(())
    }
}
