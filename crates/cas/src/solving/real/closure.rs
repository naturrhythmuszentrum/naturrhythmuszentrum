// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded semantic dependency inspection for genuinely Real claims and independent endpoints.

use super::{AT, invalid};
use crate::budget::{Budget, BudgetKind};
use crate::error::Fault;
use crate::graph::{Cas, Edge, Handle, Vertex};
use crate::model::{AtomicSort, Field, Sort};
use crate::ordered_scratch::Map;
use crate::solving::{MapTarget, SolveDraft};
use petgraph::visit::EdgeRef;

/// Reject actual Complex values and relation frames, including those hidden in exact scalar maps.
fn node(value: &Vertex) -> Result<(), Fault> {
    let complex = match value {
        Vertex::Expression(value) => value.sort == Sort::Value(AtomicSort::Scalar(Field::Complex)),
        Vertex::Solve(value) => match value.as_ref() {
            SolveDraft::RootRelation(value) => value.ambient != Field::Real,
            SolveDraft::Polynomial(value) => value.variables.contains(&Field::Complex),
            SolveDraft::CoefficientDomain(crate::solving::CoefficientDomainData::Gaussian) => true,
            SolveDraft::CoordinateSpace(value) => value
                .coordinates
                .iter()
                .any(|slot| slot.field == Field::Complex),
            SolveDraft::CoefficientMap(value) => matches!(
                &value.target,
                MapTarget::ScalarAmbient {
                    field: Field::Complex,
                    ..
                }
            ),
            _ => false,
        },
        _ => false,
    };
    if complex {
        return Err(invalid());
    }
    Ok(())
}

/// Header declaration catalogues are not expression dependencies; their parent scope remains visible.
#[expect(
    clippy::redundant_pub_crate,
    reason = "RealExact presentation shares the semantic closure check"
)]
pub(crate) fn check<'a>(
    cas: &Cas,
    roots: impl IntoIterator<Item = &'a Handle>,
    forbidden: Option<&Handle>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut pending = crate::solving::coefficients::storage::vector(0, budget)?;
        let mut seen = Map::new();
        for root in roots {
            cas.checked(root, budget)?;
            crate::solving::coefficients::storage::reserve(&mut pending, 1, budget)?;
            pending.push((cas.state.index(root.logical_id(), budget)?, 1_u64));
        }
        let forbidden = if let Some(handle) = forbidden {
            cas.state
                .indices
                .get(&handle.logical_id(), 0, budget, AT)?
                .copied()
        } else {
            None
        };
        while let Some((index, depth)) = pending.pop() {
            budget.work(1, AT)?;
            budget.check(BudgetKind::Depth, depth, AT)?;
            if Some(index) == forbidden {
                return Err(invalid());
            }
            if seen.get(&index, budget, AT)?.is_some() {
                continue;
            }
            budget.check(
                BudgetKind::Vertices,
                crate::graph::size(seen.len().saturating_add(1), AT)?,
                AT,
            )?;
            seen.insert(index, (), budget, AT)?;
            let value = cas.state.graph.node_weight(index).ok_or_else(invalid)?;
            node(value)?;
            if let Vertex::ScopedApplication(application) = value {
                for handle in super::closure_evidence::roots(cas, application, budget)? {
                    crate::solving::coefficients::storage::reserve(&mut pending, 1, budget)?;
                    pending.push((
                        cas.state.index(handle.logical_id(), budget)?,
                        depth.saturating_add(1),
                    ));
                }
            }
            for edge in cas.state.graph.edges(index) {
                if matches!(edge.weight(), Edge::CheckedEvidence) {
                    continue;
                }
                if matches!(value, Vertex::Header(_))
                    && !matches!(edge.weight(), Edge::ParentHeader)
                {
                    continue;
                }
                crate::solving::coefficients::storage::reserve(&mut pending, 1, budget)?;
                pending.push((edge.target(), depth.saturating_add(1)));
            }
        }
        Ok(())
    })
}

/// Presentation checks every supplied proof dependency, including intermediates absent from the final tuple.
#[expect(
    clippy::redundant_pub_crate,
    reason = "RealExact presentation checks its complete proof closure"
)]
pub(crate) fn evidence(
    cas: &Cas,
    set: &Handle,
    premises: &[crate::proof_model::CheckedApplication],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let mut roots = crate::solving::coefficients::storage::vector(1, budget)?;
    roots.push(set.clone());
    for premise in premises {
        let additional = super::closure_evidence::roots(cas, premise, budget)?;
        crate::solving::coefficients::storage::reserve(&mut roots, additional.len(), budget)?;
        roots.extend(additional);
    }
    check(cas, &roots, None, budget)
}
#[cfg(test)]
mod evidence_tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
    use crate::graph::{Draft, ExpressionDraft, Reference};
    use crate::model::{Constant, Environment, Operator};
    use crate::testing::common::TestResult;

    /// A real original whose checked judgment is added after its first walk.
    fn fixture() -> TestResult<(Cas, Handle, Handle)> {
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
        let [_header, original, _region, context]: [Handle; 4] =
            handles.try_into().map_err(|_| "closure fixture")?;
        Ok((cas, original, context))
    }

    /// The minimum accepted structural ceilings ignore later checked evidence.
    fn boundaries(cas: &Cas, original: &Handle) -> TestResult<Vec<u64>> {
        let mut result = Vec::new();
        for kind in 0..2 {
            let mut accepted = None;
            for limit in 1..=256_u64 {
                let mut limits = Limits::default();
                match kind {
                    0 => limits.depth = limit,
                    _ => limits.vertices = limit,
                }
                let mut budget = Budget::new(limits)?;
                if check(cas, [original], None, &mut budget).is_ok() {
                    accepted = Some(limit);
                    break;
                }
            }
            result.push(accepted.ok_or("closure boundary")?);
        }
        Ok(result)
    }

    /// Retained checked publication does not enter the real closure.
    /// ´test:unit:real-closure-excludes-retained-evidence´
    #[test]
    fn real_closure_excludes_retained_evidence() -> TestResult {
        let (mut cas, original, context) = fixture()?;
        let run = |cas: &Cas| -> TestResult<u64> {
            let mut budget = Budget::new(Limits::default())?;
            check(cas, [&original], None, &mut budget)?;
            Ok(budget.usage().work)
        };
        let before = run(&cas)?;
        let before_limits = boundaries(&cas, &original)?;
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
        let after = run(&cas)?;
        let after_limits = boundaries(&cas, &original)?;
        assert_eq!(before, 18);
        assert_eq!(after, 18);
        assert_eq!(before_limits, [2, 3]);
        assert_eq!(after_limits, before_limits);
        let mut exact = Budget::new(Limits {
            work: before + 7,
            ..Limits::default()
        })?;
        exact.work(7, AT)?;
        check(&cas, [&original], None, &mut exact)?;
        assert_eq!(exact.usage().work, before + 7);
        let mut short = Budget::new(Limits {
            work: before + 6,
            ..Limits::default()
        })?;
        short.work(7, AT)?;
        assert!(matches!(
            check(&cas, [&original], None, &mut short),
            Err(fault) if matches!(
                fault.kind,
                crate::FaultKind::Exhausted { budget: BudgetKind::Work, .. }
            )
        ));
        assert!(short.usage().work >= 7);
        let disabled = crate::testing::work_trace::without_observation(|| run(&cas))?;
        let (enabled, report) = crate::testing::work_trace::observed(1024, || run(&cas));
        assert_eq!(enabled?, disabled);
        assert!(report.complete && !report.ledgers.is_empty());
        Ok(())
    }
}
