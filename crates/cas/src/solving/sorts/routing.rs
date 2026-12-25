// SPDX-License-Identifier: AGPL-3.0-only
//! Complete semantic routing before any coefficient or search operation.

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Edge, Expression, Handle, LogicalId, Vertex, size, vertex_key};
use crate::model::{Field, Operator, Sort};
use crate::ordered_scratch::Map;
use crate::solving::SolveReason;
use petgraph::graph::NodeIndex;
use petgraph::visit::EdgeRef;

/// Stable location of structural routing refusals.
const AT: Location = Location::new("declared scalar sort preflight");

/// The exact structural producer partition, without theorem authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ScalarRoute {
    /// Real unknowns and no original Complex dependency.
    Real,
    /// Complex unknowns with an empty original Real base.
    Complex,
    /// Complex unknowns with original Real base dependencies.
    Family,
    /// Another admitted sort continues to its own capability handling.
    Other,
}

/// Immutable descriptive metadata, independently reconstructed on every request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SortRouting {
    /// Selected structural route.
    pub route: ScalarRoute,
    /// Original used Real declarations, qualified by their introducing header.
    pub real: Vec<(Handle, String)>,
    /// Original used Complex declarations, qualified by their introducing header.
    pub complex: Vec<(Handle, String)>,
    /// A named producer boundary; never a mathematical negative theorem.
    pub refusal: Option<SolveReason>,
}

/// One reached header's distinct original declaration uses.
type Uses<'a> = Map<NodeIndex<u32>, Map<&'a str, &'a Sort>>;

/// Prepaid per-request scratch, discarded when routing finishes.
struct Scan<'a> {
    /// Distinct physical records already scheduled.
    seen: Map<NodeIndex<u32>, ()>,
    /// Pending records and their explicit path depth.
    pending: Vec<(NodeIndex<u32>, u64)>,
    /// Distinct declaration uses in each original semantic header.
    uses: Uses<'a>,
    /// Logical identities for exactly the used headers and their ancestors.
    headers: Map<NodeIndex<u32>, LogicalId>,
    /// Cumulative reached semantic edges.
    edges: u64,
}

impl Cas {
    /// Inspect all original semantic dependencies without coefficient arithmetic.
    ///
    /// # Errors
    /// Refuses foreign references, inconsistent stored sorts and exhausted limits.
    pub fn sort_routing(
        &self,
        problem: &Handle,
        roots: &[Handle],
        budget: &mut Budget,
    ) -> Result<SortRouting, Fault> {
        let original =
            crate::solving::graph::problem(&self.state, self.checked(problem, budget)?, budget)?;
        let mut scan = Scan {
            seen: Map::new(),
            pending: Vec::new(),
            uses: Map::new(),
            headers: Map::new(),
            edges: 0,
        };
        scan.enqueue(self, problem.logical_id(), 1, budget)?;
        for root in roots {
            scan.enqueue(self, self.checked(root, budget)?, 1, budget)?;
        }
        scan.walk(self, budget)?;
        let (real, complex) = super::routing_index::resolve(
            self,
            &scan.headers,
            &scan.uses,
            scan.seen.len(),
            budget,
        )?;
        let refusal = (original.ambient == Field::Real && !complex.is_empty())
            .then_some(SolveReason::RealProblemHasComplexSymbol);
        let route = match original.ambient {
            Field::Real => ScalarRoute::Real,
            Field::Complex if real.is_empty() => ScalarRoute::Complex,
            Field::Complex => ScalarRoute::Family,
            _ => ScalarRoute::Other,
        };
        Ok(SortRouting {
            route,
            real,
            complex,
            refusal,
        })
    }
}

impl<'a> Scan<'a> {
    /// Reserve a distinct pending record before inserting either scratch entry.
    fn enqueue(
        &mut self,
        cas: &Cas,
        id: LogicalId,
        depth: u64,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(256, AT)?;
        let index = cas.state.index(id, budget)?;
        self.push(index, depth, budget)
    }

    /// Charge ordered lookup and finite storage before scheduling an unseen node.
    fn push(
        &mut self,
        index: NodeIndex<u32>,
        depth: u64,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(256, AT)?;
        budget.check(BudgetKind::Depth, depth, AT)?;
        if self.seen.get(&index, budget, AT)?.is_some() {
            return Ok(());
        }
        let count = size(self.seen.len().saturating_add(1), AT)?;
        budget.check(BudgetKind::Vertices, count, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            count.saturating_mul(1024),
            AT,
        )?;
        self.seen.reserve(1, budget, AT)?;
        self.pending
            .try_reserve(1)
            .map_err(|_| Fault::allocation(AT))?;
        self.seen.insert(index, (), budget, AT)?;
        self.pending.push((index, depth));
        Ok(())
    }

    /// Every reached payload and semantic edge is inspected once, including inactive clauses.
    fn walk(&mut self, cas: &'a Cas, budget: &mut Budget) -> Result<(), Fault> {
        while let Some((index, depth)) = self.pending.pop() {
            budget.work(1024, AT)?;
            let node = cas.state.graph.node_weight(index).ok_or_else(invalid)?;
            let (_, bytes) = vertex_key(node, &cas.state, budget)?;
            budget.work(size(bytes.len(), AT)?, AT)?;
            if let Vertex::Expression(expression) = node {
                super::routing_shapes::expression(cas, expression, budget)?;
                self.expression(cas, expression, budget)?;
            }
            if let Vertex::Solve(value) = node {
                super::routing_shapes::solve(cas, value, budget)?;
            }
            for edge in cas.state.graph.edges(index) {
                if matches!(edge.weight(), Edge::CheckedEvidence)
                    || (matches!(node, Vertex::Header(_))
                        && !matches!(edge.weight(), Edge::ParentHeader))
                {
                    continue;
                }
                self.edges = self
                    .edges
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Edges, AT))?;
                budget.check(BudgetKind::Edges, self.edges, AT)?;
                self.push(edge.target(), depth.saturating_add(1), budget)?;
            }
        }
        Ok(())
    }

    /// Compare explicit ambient identities and accumulate only actual expression dependencies.
    fn expression(
        &mut self,
        cas: &'a Cas,
        expression: &'a Expression,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        if expression.ambient
            != super::ambient(&cas.state, expression.header, &expression.sort, budget)?
        {
            return Err(Fault::invalid(InvalidCode::AmbientSpaceMismatch, AT));
        }
        match &expression.operator {
            Operator::Free(key) => {
                let index = cas.state.index(expression.header, budget)?;
                self.header(cas, expression.header, budget)?;
                budget.work(size(key.len(), AT)?, AT)?;
                if self.uses.get(&index, budget, AT)?.is_none() {
                    self.uses.insert(index, Map::new(), budget, AT)?;
                }
                let uses = self.uses.get_mut(&index, budget, AT)?.ok_or_else(invalid)?;
                if uses
                    .insert(key.as_str(), &expression.sort, budget, AT)?
                    .is_some_and(|previous| previous != &expression.sort)
                {
                    return Err(invalid());
                }
            }
            Operator::Bound { depth, slot } => bound(expression, *depth, *slot)?,
            _ => {}
        }
        Ok(())
    }

    /// Retain each original introducing-header path only once.
    fn header(&mut self, cas: &Cas, mut id: LogicalId, budget: &mut Budget) -> Result<(), Fault> {
        loop {
            budget.work(256, AT)?;
            let index = cas.state.index(id, budget)?;
            if self.headers.get(&index, budget, AT)?.is_some() {
                return Ok(());
            }
            self.headers.insert(index, id, budget, AT)?;
            let Some(parent) = cas.state.header(id, budget)?.parent else {
                return Ok(());
            };
            id = parent;
        }
    }
}

/// Reconstruct a de Bruijn claim from its actual retained binder frame.
fn bound(expression: &Expression, depth: u32, slot: u32) -> Result<(), Fault> {
    let offset = usize::try_from(depth).map_err(|_| invalid())?;
    let index = expression
        .scope
        .len()
        .checked_sub(offset.saturating_add(1))
        .ok_or_else(invalid)?;
    let atomic = expression
        .scope
        .get(index)
        .and_then(|frame| frame.get(usize::try_from(slot).ok()?))
        .ok_or_else(invalid)?;
    if expression.sort != Sort::Value(atomic.clone()) {
        return Err(invalid());
    }
    Ok(())
}

/// Preserve a named sort contradiction without invoking coefficient capabilities.
pub(super) const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::SymbolSortMismatch, AT)
}

/// The service freezes descriptive routing before offering any expensive executor.
pub(crate) fn preflight(
    cas: &Cas,
    request: &crate::request_model::Request,
    budget: &mut Budget,
) -> Result<SortRouting, Fault> {
    let crate::task::Task::Solve(specification) = &request.task else {
        return Err(invalid());
    };
    let mut roots = Vec::new();
    budget.check(
        BudgetKind::StagedPayloadBytes,
        size(request.inputs.len().saturating_add(1), AT)?.saturating_mul(64),
        AT,
    )?;
    roots
        .try_reserve_exact(request.inputs.len().saturating_add(1))
        .map_err(|_| Fault::allocation(AT))?;
    roots.push(request.context.clone());
    roots.extend(request.inputs.iter().map(|input| input.root.clone()));
    cas.sort_routing(&specification.problem, &roots, budget)
}

#[cfg(test)]
mod evidence_tests {
    use super::*;
    use crate::budget::Limits;
    use crate::model::Field;
    use crate::testing::common::TestResult;

    /// Build a live original with unrelated complex checked evidence.
    fn published_fixture() -> TestResult<(crate::testing::sort_routing::Fixture, Handle, Handle)> {
        use crate::domain_model::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
        use crate::graph::{AssumptionDraft, Draft, ExpressionDraft, Reference};
        use crate::model::{AtomicSort, Constant, Operator, PredicateKind, Sort};
        use crate::testing::sorts::admit;
        let mut fixture = crate::testing::sort_routing::Fixture::new(Field::Real, 0)?;
        let mut setup = Budget::new(Limits::default())?;
        let original = fixture.cas.checked(&fixture.real, &mut setup)?;
        let header_id = fixture.cas.state.expression(original, &mut setup)?.header;
        let header = fixture.cas.handle(header_id);
        let reference = |handle: &Handle| Reference::Existing(handle.clone());
        let pi = admit(
            &mut fixture.cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Constant(Constant::Pi),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                header: reference(&header),
                scope: Vec::new(),
                binding: None,
                operands: Vec::new(),
            }),
        )?;
        let region = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&header),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
        )?;
        let condition = admit(
            &mut fixture.cas,
            Draft::Condition {
                kind: PredicateKind::Equal,
                header: reference(&header),
                scope: Vec::new(),
                arguments: vec![reference(&fixture.complex), reference(&fixture.complex)],
            },
        )?;
        let context = admit(
            &mut fixture.cas,
            Draft::Context(ContextDraft::Root {
                header: reference(&header),
                admissible: reference(&region),
                assumptions: vec![AssumptionDraft {
                    key: "unrelated complex".into(),
                    condition: reference(&condition),
                }],
            }),
        )?;
        Ok((fixture, pi, context))
    }

    /// Cover an original occurrence of the published expression.
    fn original_input(
        cas: &mut Cas,
        expression: &Handle,
    ) -> TestResult<crate::request_model::CoveredInput> {
        use crate::graph::{Draft, OccurrenceDraft, Reference};
        use crate::testing::sorts::admit;
        let source = admit(
            cas,
            Draft::Source {
                key: "published input".into(),
                text: "pi".into(),
            },
        )?;
        let root = admit(
            cas,
            Draft::Occurrence(OccurrenceDraft {
                expression: Reference::Existing(expression.clone()),
                source: Some(Reference::Existing(source)),
                span: None,
                children: Vec::new(),
                provenance: None,
                binder_names: Vec::new(),
            }),
        )?;
        let receipt = cas
            .walk_original(&root, &mut Budget::new(Limits::default())?)?
            .receipt;
        Ok(crate::request_model::CoveredInput { root, receipt })
    }

    /// Check that publication attached evidence to its original.
    fn checked_evidence_at(cas: &Cas, original: &Handle) -> TestResult<bool> {
        let index = cas
            .state
            .index(original.logical_id(), &mut Budget::new(Limits::default())?)?;
        Ok(cas
            .state
            .graph
            .edges(index)
            .any(|edge| matches!(edge.weight(), Edge::CheckedEvidence)))
    }

    /// Real checked publication leaves a named original route unchanged.
    /// ´test:unit:sort-routing-real-published-judgment´
    #[test]
    fn sort_routing_real_published_judgment() -> TestResult {
        let (mut fixture, pi, context) = published_fixture()?;
        let roots = [pi.clone()];
        let mut before_budget = Budget::new(Limits::default())?;
        let before = fixture
            .cas
            .sort_routing(&fixture.problem, &roots, &mut before_budget)?;
        assert_ne!(
            before.refusal,
            Some(crate::solving::SolveReason::RealProblemHasComplexSymbol)
        );
        // The smallest accepted limit moves if evidence enters the walk.
        let limited = |cas: &Cas, problem: &Handle| -> TestResult<Vec<u64>> {
            let mut boundaries = Vec::new();
            for kind in 0..3 {
                let mut needed = None;
                for limit in 1..=256_u64 {
                    let mut limits = Limits::default();
                    match kind {
                        0 => limits.depth = limit,
                        1 => limits.edges = limit,
                        _ => limits.vertices = limit,
                    }
                    let mut budget = Budget::new(limits)?;
                    if cas.sort_routing(problem, &roots, &mut budget).is_ok() {
                        needed = Some(limit);
                        break;
                    }
                }
                boundaries.push(needed.ok_or("routing limit boundary")?);
            }
            Ok(boundaries)
        };
        let limited_before = limited(&fixture.cas, &fixture.problem)?;
        let input = original_input(&mut fixture.cas, &pi)?;
        let request = crate::request_model::Request {
            task: crate::task::Task::Solve(Box::new(crate::solving::SolveSpec {
                problem: fixture.problem.clone(),
                goal: crate::solving::SolveGoal::Complete,
                form: crate::solving::SolveForm::RealExact,
                exclusions: crate::solving::ExclusionPolicy::PreserveOriginal,
            })),
            context: context.clone(),
            inputs: vec![input],
            premises: Vec::new(),
            limits: crate::budget::LimitsOverride::default(),
        };
        let record = fixture.problem.clone();
        let solve = |cas: &mut Cas| -> TestResult<(Option<crate::solving::SolveReason>, u64)> {
            let mut generation = Budget::new(Limits::default())?;
            let mut checker = Budget::new(Limits::default())?;
            let outcome = crate::solving::execute(
                cas,
                &request,
                &record,
                &crate::search::SearchPolicy::default(),
                &mut generation,
                &mut checker,
            );
            let crate::request_model::Outcome::Unresolved { solve_reason, .. } = outcome else {
                return Err("solve preflight did not refuse".into());
            };
            Ok((solve_reason, generation.usage().work))
        };
        let solve_before = solve(&mut fixture.cas)?;
        assert_eq!(
            solve_before.0,
            Some(crate::solving::SolveReason::RealProblemHasComplexSymbol)
        );
        fixture
            .cas
            .prepare_constant(&context, &pi, &mut Budget::new(Limits::default())?)?;
        assert!(checked_evidence_at(&fixture.cas, &pi)?);
        let mut after_budget = Budget::new(Limits::default())?;
        let after = fixture
            .cas
            .sort_routing(&fixture.problem, &roots, &mut after_budget)?;
        assert_eq!(before, after);
        assert_eq!(limited(&fixture.cas, &fixture.problem)?, limited_before);
        assert_eq!(solve(&mut fixture.cas)?, solve_before);
        assert_eq!(before_budget.usage().work, after_budget.usage().work);
        assert_eq!(after_budget.usage().work, 21_858);
        let run = || -> TestResult<(SortRouting, u64)> {
            let mut budget = Budget::new(Limits::default())?;
            let route = fixture
                .cas
                .sort_routing(&fixture.problem, &roots, &mut budget)?;
            Ok((route, budget.usage().work))
        };
        let disabled = crate::testing::work_trace::without_observation(run)?;
        let (enabled, report) = crate::testing::work_trace::observed(1024, run);
        assert_eq!(enabled?, disabled);
        assert!(report.complete);
        assert!(!report.ledgers.is_empty());

        Ok(())
    }

    /// Retained evidence does not join the request's routed dependencies.
    /// ´test:unit:sort-routing-excludes-retained-evidence´
    #[test]
    fn sort_routing_excludes_retained_evidence() -> TestResult {
        let mut fixture = crate::testing::sort_routing::Fixture::new(Field::Real, 0)?;
        let mut before_budget = Budget::new(Limits::default())?;
        let before = fixture
            .cas
            .sort_routing(&fixture.problem, &[], &mut before_budget)?;
        let prior = 7;
        let mut exact = Budget::new(Limits {
            work: before_budget.usage().work + prior,
            ..Limits::default()
        })?;
        exact.work(prior, AT)?;
        fixture
            .cas
            .sort_routing(&fixture.problem, &[], &mut exact)?;
        assert_eq!(exact.usage().work, before_budget.usage().work + prior);
        let mut short = Budget::new(Limits {
            work: before_budget.usage().work + prior - 1,
            ..Limits::default()
        })?;
        short.work(prior, AT)?;
        assert!(
            fixture
                .cas
                .sort_routing(&fixture.problem, &[], &mut short)
                .is_err()
        );
        // The smallest accepted limit moves if evidence enters the walk.
        let limited = |cas: &Cas, problem: &Handle| -> TestResult<Vec<u64>> {
            let mut boundaries = Vec::new();
            for kind in 0..3 {
                let mut needed = None;
                for limit in 1..=256_u64 {
                    let mut limits = Limits::default();
                    match kind {
                        0 => limits.depth = limit,
                        1 => limits.edges = limit,
                        _ => limits.vertices = limit,
                    }
                    let mut budget = Budget::new(limits)?;
                    if cas.sort_routing(problem, &[], &mut budget).is_ok() {
                        needed = Some(limit);
                        break;
                    }
                }
                boundaries.push(needed.ok_or("routing limit boundary")?);
            }
            Ok(boundaries)
        };
        let limited_before = limited(&fixture.cas, &fixture.problem)?;
        let mut setup = Budget::new(Limits::default())?;
        let source = fixture
            .cas
            .state
            .index(fixture.problem.logical_id(), &mut setup)?;
        let target = fixture
            .cas
            .state
            .index(fixture.complex.logical_id(), &mut setup)?;
        fixture
            .cas
            .state
            .graph
            .add_edge(source, target, Edge::CheckedEvidence);
        let mut after_budget = Budget::new(Limits::default())?;
        let after = fixture
            .cas
            .sort_routing(&fixture.problem, &[], &mut after_budget)?;
        assert_eq!(after, before);
        assert_eq!(after_budget.usage().work, before_budget.usage().work);
        assert_eq!(limited(&fixture.cas, &fixture.problem)?, limited_before);
        let explicit = fixture.cas.sort_routing(
            &fixture.problem,
            &[fixture.real.clone(), fixture.complex.clone()],
            &mut Budget::new(Limits::default())?,
        )?;
        assert_eq!(
            explicit.refusal,
            Some(crate::solving::SolveReason::RealProblemHasComplexSymbol)
        );
        Ok(())
    }
}
