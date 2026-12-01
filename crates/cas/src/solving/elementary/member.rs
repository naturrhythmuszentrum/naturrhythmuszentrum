// SPDX-License-Identifier: AGPL-3.0-only
//! Membership in the original predicate and its strict original domain.

use super::evaluate::Evaluation;
use super::proof::{AT, coordinates, invalid, problem, tuple};
use crate::budget::Budget;
use crate::error::Fault;
use crate::graph::{Cas, Handle, LogicalId};
use crate::ordered_scratch::Visited;
use crate::proof_model::{ApplicationDraft, CheckedApplication, Statement};
use crate::solving::coefficients::arithmetic::Engine;
use crate::solving::coefficients::storage::vector;
use crate::solving::{CertificateMembership, SolveProblemData, SolveStatement};

/// Structural restriction preserves the exact product and every original guard.
pub(crate) fn contained(
    cas: &Cas,
    child: &Handle,
    parent: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    contained_with_expansion(cas, child, parent, budget, |_| {})
}

/// Observe first regional expansions in a shared-path control.
fn contained_with_expansion(
    cas: &Cas,
    child: &Handle,
    parent: &Handle,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        let target = cas.state.region(cas.checked(parent, budget)?, budget)?;
        let mut pending = vector(1, budget)?;
        pending.push(cas.checked(child, budget)?);
        let mut seen = Visited::<LogicalId>::new(1);
        while let Some(id) = pending.pop() {
            if !seen.mark(id, &pending, budget, AT)? {
                continue;
            }
            expanded(id);
            budget.work(1, AT)?;
            let current = cas.state.region(id, budget)?;
            if (&current.ambient, &current.scope, current.header)
                != (&target.ambient, &target.scope, target.header)
            {
                return Err(invalid());
            }
            if id == parent.logical_id()
                || matches!(target.expression, crate::domain_model::RegionExpr::Ambient)
            {
                return Ok(());
            }
            match &current.expression {
                crate::domain_model::RegionExpr::GuardTrue { base, .. }
                | crate::domain_model::RegionExpr::GuardFalse { base, .. } => pending.push(*base),
                crate::domain_model::RegionExpr::Meet(members) => {
                    seen.reserve_pending(&mut pending, members.len(), budget, AT)?;
                    pending.extend(members);
                }
                _ => {}
            }
        }
        Err(invalid())
    })
}

/// Retain the original predicate, unknown domain and every original denominator independently.
pub(crate) fn original(
    evaluation: &Evaluation<'_>,
    original: &SolveProblemData<Handle>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    evaluation.predicate(original.predicate.logical_id(), budget)?;
    evaluation.domain(original.domain.logical_id(), budget)?;
    for denominator in &original.denominators {
        let value = evaluation.expression(denominator.logical_id(), true, budget)?;
        evaluation.nonzero(&value, budget)?;
    }
    Ok(())
}

/// Substitution rows must repeat the original unknown order and precisely the tuple's entries.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    certificate: &CertificateMembership,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::series::residual_adapter::gate(cas, draft, premises, budget)?;
    let Statement::Solve(statement) = &draft.conclusion else {
        return Err(invalid());
    };
    let SolveStatement::Member(member) = statement.as_ref() else {
        return Err(invalid());
    };
    if (&member.problem, &member.tuple, &member.region)
        != (
            &certificate.problem,
            &certificate.tuple,
            &certificate.region,
        )
    {
        return Err(invalid());
    }
    let original = problem(cas, &certificate.problem, budget)?;
    super::proof::region(cas, &draft.context, original, &certificate.region, budget)?;
    contained(cas, &certificate.region, &original.region, budget)?;
    let supplied = tuple(cas, &certificate.tuple, budget)?;
    let unknowns = coordinates(cas, &original.unknowns, budget)?;
    if (
        &supplied.coordinates,
        &supplied.scope,
        certificate.substitutions.len(),
    ) != (
        &original.unknowns,
        &original.scope,
        unknowns.coordinates.len(),
    ) {
        return Err(invalid());
    }
    let evaluation = Evaluation {
        exclusions: &[],
        cas,
        engine: Engine {
            state: &cas.state,
            domain: &original.coefficient_domain,
        },
        region: &certificate.region,
        premises,
        free: &[],
        bound: &[],
    };
    let mut replacements = vector(supplied.entries.len(), budget)?;
    for ((coordinate, entry), substitution) in unknowns
        .coordinates
        .iter()
        .zip(&supplied.entries)
        .zip(&certificate.substitutions)
    {
        budget.work(1, AT)?;
        if (&coordinate.key, entry) != (&substitution.key, &substitution.expression) {
            return Err(invalid());
        }
        replacements.push((
            coordinate.key.as_str(),
            evaluation.expression(entry.logical_id(), true, budget)?,
        ));
    }
    for slot in &certificate.definedness {
        super::proof::premise(premises, *slot)?;
    }
    let substituted = Evaluation {
        free: &replacements,
        ..evaluation
    };
    self::original(&substituted, original, budget)
}

#[cfg(test)]
mod tests {
    use super::contained_with_expansion;
    use crate::budget::Budget;
    use crate::limits::Limits;
    use crate::model::PredicateKind;
    use crate::test_api::domain::{AmbientDomain, RegionDraft, RegionExpr};
    use crate::test_api::syntax::Draft;
    use crate::testing::common::TestResult;
    use crate::testing::sorts::{Fixture, admit, reference, shared_guard_diamond};

    /// ´test:unit:member-shared-region-expansions´
    #[test]
    fn member_shared_region_expansions() -> TestResult {
        let mut fixture = Fixture::new()?;
        let (ambient, top) = shared_guard_diamond(&mut fixture, 6)?;
        let target_predicate = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Named("target".into()),
                arguments: Vec::new(),
            },
        )?;
        let target = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: reference(&ambient),
                    predicate: reference(&target_predicate),
                },
            }),
        )?;
        let mut expanded = Vec::new();
        assert!(
            contained_with_expansion(
                &fixture.cas,
                &top,
                &target,
                &mut Budget::new(Limits::blind_cubic())?,
                |id| expanded.push(id),
            )
            .is_err()
        );
        assert_eq!(expanded.len(), 19);
        Ok(())
    }
}
