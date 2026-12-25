// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded semantic dependency checks for existential formal-root elimination.

use super::storage::{AT, invalid, reserve, vector};
use crate::budget::Budget;
use crate::error::Fault;
use crate::graph::{Cas, Edge, Handle, Vertex};
use crate::model::{Operator, Scope};
use crate::proof_model::ScopedConditions;
use petgraph::visit::EdgeRef;

/// Inspect semantic dependencies, including attached maps, guards and nested binder references.
pub(crate) fn object(
    cas: &Cas,
    handle: &Handle,
    scope: &Scope,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let index = cas.state.index(cas.checked(handle, budget)?, budget)?;
    let mut pending = vector(1, budget)?;
    pending.push(index);
    let mut seen = vector(0, budget)?;
    while let Some(current) = pending.pop() {
        budget.work(crate::graph::size(seen.len(), AT)?.max(1), AT)?;
        if seen.contains(&current) {
            continue;
        }
        reserve(&mut seen, 1, budget)?;
        seen.push(current);
        let vertex = cas.state.graph.node_weight(current).ok_or_else(invalid)?;
        if let Vertex::Expression(expression) = vertex
            && let Operator::Bound { depth, .. } = expression.operator
            && expression.scope.starts_with(scope)
            && expression
                .scope
                .len()
                .checked_sub(usize::try_from(depth).map_err(|_| invalid())?)
                .and_then(|value| value.checked_sub(1))
                == scope.len().checked_sub(1)
        {
            return Err(invalid());
        }
        for edge in cas.state.graph.edges(current) {
            if matches!(edge.weight(), Edge::CheckedEvidence) {
                continue;
            }
            budget.work(1, AT)?;
            reserve(&mut pending, 1, budget)?;
            pending.push(edge.target());
        }
    }
    Ok(())
}

/// Only the local Vieta frame may depend on these roots; enclosing assumptions remain independent.
pub(crate) fn surroundings(
    cas: &Cas,
    context: &Handle,
    scope: &Scope,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let local = cas.state.context(cas.checked(context, budget)?, budget)?;
    let mut parent = local.parent;
    while let Some(id) = parent {
        budget.work(1, AT)?;
        let frame = cas.state.context(id, budget)?;
        for (_, predicate) in frame.frame.iter().chain(&frame.assumptions) {
            object(cas, &cas.handle(*predicate), scope, budget)?;
        }
        object(cas, &cas.handle(frame.admissible), scope, budget)?;
        parent = frame.parent;
    }
    Ok(())
}

/// Conditions retain their meaning and provenance; none may constrain the existential witness.
pub(crate) fn conditions(
    cas: &Cas,
    inherited: &ScopedConditions,
    context: &Handle,
    scope: &Scope,
    budget: &mut Budget,
) -> Result<(), Fault> {
    for hypothesis in &inherited.hypotheses {
        if hypothesis.context != *context && hypothesis.slot != 0 {
            object(
                cas,
                &crate::context_check::predicate(cas, hypothesis, budget)?,
                scope,
                budget,
            )?;
        }
    }
    for condition in inherited.requirements.iter().chain(&inherited.residuals) {
        object(cas, &condition.predicate, scope, budget)?;
        object(cas, &condition.region, scope, budget)?;
    }
    Ok(())
}
#[cfg(test)]
mod evidence_tests {
    use super::*;
    use crate::budget::{BudgetKind, Limits};
    use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
    use crate::graph::{Draft, ExpressionDraft, Reference};
    use crate::model::{AtomicSort, Constant, Environment, Field, Sort};
    use crate::testing::common::TestResult;

    /// Admit an original expression with a context that can publish its judgment.
    fn fixture() -> TestResult<(Cas, Handle, Handle, Handle)> {
        let drafts = [
            Draft::Header(HeaderDraft::Core(Environment::default())),
            Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Constant(Constant::Pi),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                header: Reference::Local(0),
                scope: Vec::new(),
                binding: None,
                operands: Vec::new(),
            }),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(2),
                assumptions: Vec::new(),
            }),
        ];
        let mut cas = Cas::new(Limits::default())?;
        let handles = cas.admit(&drafts, &mut Budget::new(Limits::default())?)?;
        let [header, original, _region, context]: [Handle; 4] =
            handles.try_into().map_err(|_| "independence fixture")?;
        Ok((cas, header, original, context))
    }

    /// Find a concrete storage boundary without turning allocation layout into Work.
    fn staged_boundary(cas: &Cas, root: &Handle) -> TestResult<u64> {
        for limit in 1..=512_u64 {
            let mut budget = Budget::new(Limits {
                staged_payload_bytes: limit,
                ..Limits::default()
            })?;
            if object(cas, root, &Vec::new(), &mut budget).is_ok() {
                return Ok(limit);
            }
        }
        Err("independence storage boundary".into())
    }

    /// A retained judgment changes neither structural independence nor its ledger.
    /// ´test:unit:coefficient-independence-excludes-retained-evidence´
    #[test]
    fn coefficient_independence_excludes_retained_evidence() -> TestResult {
        let (mut cas, header, original, context) = fixture()?;
        let run = |cas: &Cas, root: &Handle| -> TestResult<u64> {
            let mut budget = Budget::new(Limits::default())?;
            object(cas, root, &Vec::new(), &mut budget)?;
            Ok(budget.usage().work)
        };
        let before = run(&cas, &original)?;
        let staged_before = staged_boundary(&cas, &original)?;
        cas.prepare_constant(&context, &original, &mut Budget::new(Limits::default())?)?;
        let index = cas
            .state
            .index(original.logical_id(), &mut Budget::new(Limits::default())?)?;
        assert!(
            cas.state
                .graph
                .edges(index)
                .any(|edge| matches!(edge.weight(), Edge::CheckedEvidence))
        );
        let after = run(&cas, &original)?;
        let staged_after = staged_boundary(&cas, &original)?;
        assert_eq!(before, 24);
        assert_eq!(after, 24);
        assert_eq!(staged_before, 16);
        assert_eq!(staged_after, 16);
        let mut short_storage = Budget::new(Limits {
            staged_payload_bytes: staged_after - 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            object(&cas, &original, &Vec::new(), &mut short_storage),
            Err(fault) if matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                }
            )
        ));
        let mut exact = Budget::new(Limits {
            work: before + 7,
            ..Limits::default()
        })?;
        exact.work(7, AT)?;
        object(&cas, &original, &Vec::new(), &mut exact)?;
        assert_eq!(exact.usage().work, before + 7);
        let mut short = Budget::new(Limits {
            work: before + 6,
            ..Limits::default()
        })?;
        short.work(7, AT)?;
        assert!(matches!(
            object(&cas, &original, &Vec::new(), &mut short),
            Err(fault) if matches!(
                fault.kind,
                crate::FaultKind::Exhausted { budget: BudgetKind::Work, .. }
            )
        ));
        assert!(short.usage().work >= 7);
        let mut current = original.clone();
        for _ in 0..8 {
            current = cas
                .admit(
                    &[Draft::Expression(ExpressionDraft {
                        space: None,
                        operator: Operator::Add,
                        sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                        header: Reference::Existing(header.clone()),
                        scope: Vec::new(),
                        binding: None,
                        operands: vec![
                            Reference::Existing(current),
                            Reference::Existing(original.clone()),
                        ],
                    })],
                    &mut Budget::new(Limits::default())?,
                )?
                .into_iter()
                .next()
                .ok_or("chain expression")?;
        }
        assert!(run(&cas, &current)? > after);
        let disabled = crate::testing::work_trace::without_observation(|| run(&cas, &original))?;
        let (enabled, report) = crate::testing::work_trace::observed(1024, || run(&cas, &original));
        assert_eq!(enabled?, disabled);
        assert!(report.complete && !report.ledgers.is_empty());
        Ok(())
    }

    /// A guard containing a nested bound reference remains root-dependent.
    /// ´test:unit:coefficient-independence-bound-guard´
    #[test]
    fn coefficient_independence_bound_guard() -> TestResult {
        use crate::model::PredicateKind;
        let (mut cas, header, _original, _context) = fixture()?;
        let scope = vec![vec![AtomicSort::Scalar(Field::Real)]];
        let bound = cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    operator: Operator::Bound { depth: 0, slot: 0 },
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    header: Reference::Existing(header.clone()),
                    scope: scope.clone(),
                    binding: None,
                    operands: Vec::new(),
                })],
                &mut Budget::new(Limits::default())?,
            )?
            .into_iter()
            .next()
            .ok_or("bound expression")?;
        let guard = cas
            .admit(
                &[Draft::Condition {
                    kind: PredicateKind::Equal,
                    header: Reference::Existing(header),
                    scope: scope.clone(),
                    arguments: vec![
                        Reference::Existing(bound.clone()),
                        Reference::Existing(bound),
                    ],
                }],
                &mut Budget::new(Limits::default())?,
            )?
            .into_iter()
            .next()
            .ok_or("bound guard")?;
        assert!(matches!(
            object(&cas, &guard, &scope, &mut Budget::new(Limits::default())?),
            Err(fault) if matches!(
                fault.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedFragment)
            )
        ));
        Ok(())
    }
}
