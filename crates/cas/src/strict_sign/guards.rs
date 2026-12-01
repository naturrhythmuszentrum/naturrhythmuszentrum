// SPDX-License-Identifier: AGPL-3.0-only
//! Only exact ancestor strict guards can supply a leaf sign.

use super::{AT, unavailable};
use crate::budget::Budget;
use crate::domain_model::RegionExpr;
use crate::error::Fault;
use crate::graph::{Cas, Handle, LogicalId};
use crate::model::{Operator, PredicateKind};
use crate::ordered_scratch::Visited;
use crate::solving::RealSignConclusion as Sign;
use crate::solving::coefficients::storage::vector;

/// Follow only ancestor guards and meets, retaining their exact subjects.
pub(super) fn sign(
    cas: &Cas,
    subject: &Handle,
    region: &Handle,
    budget: &mut Budget,
) -> Result<Sign, Fault> {
    sign_with_expansion(cas, subject, region, budget, |_| {})
}

/// Observe first regional expansions while preserving the ordered sign search.
fn sign_with_expansion(
    cas: &Cas,
    subject: &Handle,
    region: &Handle,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<Sign, Fault> {
    let mut pending = vector(1, budget)?;
    pending.push(cas.checked(region, budget)?);
    let mut seen = Visited::<LogicalId>::new(1);
    while let Some(id) = pending.pop() {
        if !seen.mark(id, &pending, budget, AT)? {
            continue;
        }
        expanded(id);
        budget.work(1, AT)?;
        match &cas.state.region(id, budget)?.expression {
            RegionExpr::GuardTrue { base, predicate } => {
                let (kind, arguments) =
                    crate::solving::elementary::evidence::predicate(cas, *predicate, budget)?;
                if let (PredicateKind::Positive, [argument]) = (kind, arguments) {
                    if *argument == subject.logical_id() {
                        return Ok(Sign::Positive);
                    }
                    let expression = cas.state.expression(*argument, budget)?;
                    if expression.operator == Operator::Neg
                        && expression.operands == [subject.logical_id()]
                    {
                        return Ok(Sign::Negative);
                    }
                }
                seen.reserve_pending(&mut pending, 1, budget, AT)?;
                pending.push(*base);
            }
            RegionExpr::GuardFalse { base, .. } => {
                seen.reserve_pending(&mut pending, 1, budget, AT)?;
                pending.push(*base);
            }
            RegionExpr::Meet(members) => {
                seen.reserve_pending(&mut pending, members.len(), budget, AT)?;
                pending.extend(members);
            }
            _ => {}
        }
    }
    Err(unavailable())
}

#[cfg(test)]
mod tests {
    use super::sign_with_expansion;
    use crate::budget::Budget;
    use crate::limits::Limits;
    use crate::testing::common::TestResult;
    use crate::testing::sorts::{Fixture, shared_guard_diamond};

    /// A shared guard diamond is inspected once per distinct region.
    /// ´test:unit:strict-sign-shared-guard-diamond´
    #[test]
    fn strict_sign_shared_guard_diamond() -> TestResult {
        let mut fixture = Fixture::new()?;
        let (_, top) = shared_guard_diamond(&mut fixture, 6)?;
        let mut expanded = Vec::new();
        assert!(
            sign_with_expansion(
                &fixture.cas,
                &fixture.real,
                &top,
                &mut Budget::new(Limits::blind_cubic())?,
                |id| expanded.push(id),
            )
            .is_err()
        );
        assert_eq!(expanded.len(), 19);
        Ok(())
    }
}
