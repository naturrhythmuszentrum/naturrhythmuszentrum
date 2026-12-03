// SPDX-License-Identifier: AGPL-3.0-only
//! Finite polynomial consequences on the original strict solution region.

use super::evaluate::Evaluation;
use super::proof::{AT, invalid};
use super::value::Value;
use crate::budget::Budget;
use crate::domain_model::RegionExpr;
use crate::error::Fault;
use crate::graph::{Handle, LogicalId, size};
use crate::model::PredicateKind;
use crate::ordered_scratch::Visited;
use crate::solving::SolveProblemData;
use crate::solving::coefficients::forms::Form;
use crate::solving::coefficients::proof::fault;
use crate::solving::coefficients::storage::{add, product, reserve, vector};

/// A conjunction of equations and strict nonvanishing conditions; it carries no theorem authority.
pub(crate) struct Constraints {
    /// Polynomial equations on the source solution region.
    pub(crate) zeros: Vec<Form>,
    /// All original and arithmetic denominator exclusions.
    pub(crate) nonzeros: Vec<Value>,
}

impl Constraints {
    /// Logical output slots retained while an input walk descends.
    fn retained_bytes(&self) -> Result<u64, Fault> {
        add(self.zero_bytes()?, self.nonzero_bytes()?)
    }
    /// Logical equation slots retained by this conjunction.
    fn zero_bytes(&self) -> Result<u64, Fault> {
        product(
            size(self.zeros.len(), AT)?,
            size(std::mem::size_of::<Form>(), AT)?,
        )
    }

    /// Logical strict-exclusion slots retained by this conjunction.
    fn nonzero_bytes(&self) -> Result<u64, Fault> {
        product(
            size(self.nonzeros.len(), AT)?,
            size(std::mem::size_of::<Value>(), AT)?,
        )
    }

    /// Empty conjunction describes the whole product.
    pub(crate) const fn new() -> Self {
        Self {
            zeros: Vec::new(),
            nonzeros: Vec::new(),
        }
    }

    /// Retain the uncancelled domain of an evaluated expression.
    pub(crate) fn defined(
        &mut self,
        value: &Value,
        evaluation: &Evaluation<'_>,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let denominator = budget.with_retained_payload(self.retained_bytes()?, AT, |budget| {
            value
                .denominator
                .copy(&evaluation.engine, budget)
                .map_err(|e| fault(&e))
        })?;
        budget.with_retained_payload(self.zero_bytes()?, AT, |budget| {
            reserve(&mut self.nonzeros, 1, budget)
        })?;
        let output = add(
            self.retained_bytes()?,
            size(std::mem::size_of::<Value>(), AT)?,
        )?;
        let polynomial = budget.with_retained_payload(output, AT, |budget| {
            Value::polynomial(denominator, &evaluation.engine, budget)
        })?;
        self.nonzeros.push(polynomial);
        Ok(())
    }

    /// Extract every conjunct, including each expression's strict denominator domain.
    pub(crate) fn predicate(
        &mut self,
        evaluation: &Evaluation<'_>,
        root: LogicalId,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let mut pending = vector(1, budget)?;
        pending.push(root);
        let mut seen = Visited::<LogicalId>::new(1);
        while let Some(id) = pending.pop() {
            if !budget.with_retained_payload(self.retained_bytes()?, AT, |budget| {
                seen.mark(id, &pending, budget, AT)
            })? {
                continue;
            }
            budget.work(1, AT)?;
            let (kind, arguments) = super::evidence::predicate(evaluation.cas, id, budget)?;
            match (kind, arguments) {
                (PredicateKind::And, _) => {
                    budget.with_retained_payload(self.retained_bytes()?, AT, |budget| {
                        seen.reserve_pending(&mut pending, arguments.len(), budget, AT)
                    })?;
                    pending.extend(arguments);
                }
                (PredicateKind::Equal, [left, right]) => {
                    let retained = add(
                        self.retained_bytes()?,
                        seen.retained_bytes::<LogicalId>(AT)?,
                    )?;
                    let value = budget.with_retained_payload(retained, AT, |budget| {
                        evaluation.expression(*left, false, budget)?.sub(
                            &evaluation.expression(*right, false, budget)?,
                            &evaluation.engine,
                            budget,
                        )
                    })?;
                    let seen_bytes = seen.retained_bytes::<LogicalId>(AT)?;
                    budget.with_retained_payload(seen_bytes, AT, |budget| {
                        self.defined(&value, evaluation, budget)
                    })?;
                    budget.with_retained_payload(
                        add(self.nonzero_bytes()?, seen_bytes)?,
                        AT,
                        |budget| reserve(&mut self.zeros, 1, budget),
                    )?;
                    self.zeros.push(value.numerator);
                }
                (PredicateKind::NonZero, [argument]) => {
                    let retained = add(
                        self.retained_bytes()?,
                        seen.retained_bytes::<LogicalId>(AT)?,
                    )?;
                    let value = budget.with_retained_payload(retained, AT, |budget| {
                        evaluation.expression(*argument, false, budget)
                    })?;
                    let seen_bytes = seen.retained_bytes::<LogicalId>(AT)?;
                    budget.with_retained_payload(seen_bytes, AT, |budget| {
                        self.defined(&value, evaluation, budget)
                    })?;
                    budget.with_retained_payload(
                        add(self.zero_bytes()?, seen_bytes)?,
                        AT,
                        |budget| reserve(&mut self.nonzeros, 1, budget),
                    )?;
                    self.nonzeros.push(value);
                }
                (PredicateKind::Defined, _) => {
                    for argument in arguments {
                        let retained = add(
                            self.retained_bytes()?,
                            seen.retained_bytes::<LogicalId>(AT)?,
                        )?;
                        let value = budget.with_retained_payload(retained, AT, |budget| {
                            evaluation.expression(*argument, false, budget)
                        })?;
                        budget.with_retained_payload(
                            seen.retained_bytes::<LogicalId>(AT)?,
                            AT,
                            |budget| self.defined(&value, evaluation, budget),
                        )?;
                    }
                }
                _ => return Err(invalid()),
            }
        }
        Ok(())
    }

    /// Read the exact guarded product, without widening an excluded region.
    pub(crate) fn domain(
        &mut self,
        evaluation: &Evaluation<'_>,
        root: LogicalId,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let mut pending = vector(1, budget)?;
        pending.push(root);
        let mut seen = Visited::<LogicalId>::new(1);
        while let Some(id) = pending.pop() {
            if !budget.with_retained_payload(self.retained_bytes()?, AT, |budget| {
                seen.mark(id, &pending, budget, AT)
            })? {
                continue;
            }
            budget.work(1, AT)?;
            match &evaluation.cas.state.region(id, budget)?.expression {
                RegionExpr::Ambient => {}
                RegionExpr::GuardTrue { base, predicate } => {
                    budget.with_retained_payload(
                        seen.retained_bytes::<LogicalId>(AT)?,
                        AT,
                        |budget| self.predicate(evaluation, *predicate, budget),
                    )?;
                    budget.with_retained_payload(self.retained_bytes()?, AT, |budget| {
                        seen.reserve_pending(&mut pending, 1, budget, AT)
                    })?;
                    pending.push(*base);
                }
                RegionExpr::Meet(members) => {
                    budget.with_retained_payload(self.retained_bytes()?, AT, |budget| {
                        seen.reserve_pending(&mut pending, members.len(), budget, AT)
                    })?;
                    pending.extend(members);
                }
                _ => return Err(invalid()),
            }
        }
        Ok(())
    }

    /// Collect the whole original relation, including denominators even if its formula was cancelled.
    pub(crate) fn problem(
        evaluation: &Evaluation<'_>,
        problem: &SolveProblemData<Handle>,
        budget: &mut Budget,
    ) -> Result<Self, Fault> {
        let mut result = Self::new();
        result.predicate(evaluation, problem.predicate.logical_id(), budget)?;
        result.domain(evaluation, problem.domain.logical_id(), budget)?;
        for denominator in &problem.denominators {
            let value = evaluation.expression(denominator.logical_id(), false, budget)?;
            result.defined(&value, evaluation, budget)?;
            reserve(&mut result.nonzeros, 1, budget)?;
            result.nonzeros.push(value);
        }
        Ok(result)
    }

    /// Prove a polynomial consequence using only descending exact pseudo-reduction.
    pub(crate) fn zero(
        &self,
        evaluation: &Evaluation<'_>,
        value: &Value,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let mut remainder = value
            .numerator
            .copy(&evaluation.engine, budget)
            .map_err(|e| fault(&e))?;
        while !remainder.terms.is_empty() {
            let mut changed = false;
            for relation in &self.zeros {
                if super::reduction::reduce(&mut remainder, relation, &evaluation.engine, budget)?
                    .is_some()
                {
                    changed = true;
                    break;
                }
            }
            if !changed {
                return evaluation.zero(
                    &Value::polynomial(remainder, &evaluation.engine, budget)?,
                    budget,
                );
            }
        }
        Ok(())
    }

    /// Compare an exclusion with an original exclusion or an independent coefficient-region fact.
    fn nonzero(
        &self,
        evaluation: &Evaluation<'_>,
        value: &Value,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        for original in &self.nonzeros {
            if value.equals(original, &evaluation.engine, budget)?
                || value.equals(
                    &original.neg(&evaluation.engine, budget)?,
                    &evaluation.engine,
                    budget,
                )?
            {
                return Ok(());
            }
        }
        evaluation.nonzero(value, budget)
    }

    /// Both equations and domain exclusions must follow, so a numerator-only rewrite cannot pass.
    pub(crate) fn implies(
        &self,
        evaluation: &Evaluation<'_>,
        target: &Self,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        for equation in &target.zeros {
            let value = Value::polynomial(
                equation
                    .copy(&evaluation.engine, budget)
                    .map_err(|e| fault(&e))?,
                &evaluation.engine,
                budget,
            )?;
            self.zero(evaluation, &value, budget)?;
        }
        for exclusion in &target.nonzeros {
            self.nonzero(evaluation, exclusion, budget)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{Constraints, Evaluation};
    use crate::budget::{Budget, BudgetKind};
    use crate::error::FaultKind;
    use crate::limits::Limits;
    use crate::model::{Field, PredicateKind};
    use crate::solving::coefficients::arithmetic::Engine;
    use crate::test_api::Reference;
    use crate::test_api::syntax::Draft;
    use crate::testing::common::TestResult;
    use crate::testing::solve_blind::Fixture;

    /// Admit one fixed test draft under the existing finite graph profile.
    fn admit(cas: &mut crate::test_api::Cas, draft: &Draft) -> TestResult<crate::test_api::Handle> {
        cas.admit(
            std::slice::from_ref(draft),
            &mut Budget::new(Limits::blind_cubic())?,
        )?
        .pop()
        .ok_or_else(|| "missing admission".into())
    }

    /// Find a staged boundary using the same fixed graph for every attempt.
    fn staged_boundary(mut attempt: impl FnMut(u64) -> TestResult<bool>) -> TestResult<u64> {
        let (mut lower, mut upper) = (0, 1_048_576);
        assert!(attempt(upper)?);
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            if attempt(middle)? {
                upper = middle;
            } else {
                lower = middle + 1;
            }
        }
        assert!(attempt(upper)?);
        assert!(!attempt(upper - 1)?);
        Ok(upper)
    }

    /// Empty shared conjunctions and guarded regions each have a finite first-visit tariff.
    /// ´test:unit:constraint-predicate-domain-shared-diamonds´
    #[test]
    #[allow(clippy::too_many_lines)]
    fn constraint_predicate_domain_shared_diamonds() -> TestResult {
        use crate::test_api::domain::{AmbientDomain, RegionDraft, RegionExpr};
        use crate::test_api::syntax::{AtomicSort, ExpressionDraft, Operator, Sort};
        let mut fixture = Fixture::with_parameters(&Field::Real, &["a"], Limits::blind_cubic())?;
        let mut predicate = admit(
            &mut fixture.cas,
            &Draft::Expression(ExpressionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                space: None,
                binding: None,
                operator: Operator::Predicate(PredicateKind::And),
                sort: Sort::Value(AtomicSort::Boolean),
                operands: Vec::new(),
            }),
        )?;
        for _ in 0..14 {
            predicate = admit(
                &mut fixture.cas,
                &Draft::Expression(ExpressionDraft {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    space: None,
                    binding: None,
                    operator: Operator::Predicate(PredicateKind::And),
                    sort: Sort::Value(AtomicSort::Boolean),
                    operands: vec![
                        Reference::Existing(predicate.clone()),
                        Reference::Existing(predicate),
                    ],
                }),
            )?;
        }
        let guard = admit(
            &mut fixture.cas,
            &Draft::Expression(ExpressionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                space: None,
                binding: None,
                operator: Operator::Predicate(PredicateKind::And),
                sort: Sort::Value(AtomicSort::Boolean),
                operands: Vec::new(),
            }),
        )?;
        let mut region = fixture.region.clone();
        for _ in 0..10 {
            let left = admit(
                &mut fixture.cas,
                &Draft::Region(RegionDraft {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Product {
                        coordinates: fixture.coefficients.clone(),
                    },
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(region.clone()),
                        predicate: Reference::Existing(guard.clone()),
                    },
                }),
            )?;
            region = admit(
                &mut fixture.cas,
                &Draft::Region(RegionDraft {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Product {
                        coordinates: fixture.coefficients.clone(),
                    },
                    expression: RegionExpr::Meet(vec![
                        Reference::Existing(left),
                        Reference::Existing(region),
                    ]),
                }),
            )?;
        }
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.algebra,
            },
            region: &fixture.region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let predicate_id = predicate.logical_id();
        let region_id = region.logical_id();
        let mut boundaries = Vec::new();
        for (root, is_domain) in [(predicate_id, false), (region_id, true)] {
            let run = |limits| -> TestResult<(Result<(), crate::error::Fault>, Budget)> {
                let mut budget = Budget::new(limits)?;
                let mut result = Constraints::new();
                let outcome = if is_domain {
                    result.domain(&evaluation, root, &mut budget)
                } else {
                    result.predicate(&evaluation, root, &mut budget)
                };
                Ok((outcome, budget))
            };
            let mut limits = Limits::blind_cubic();
            limits.work = 1_000;
            let (success, budget) = run(limits)?;
            success?;
            let exact = budget.usage().work;
            assert!(exact < 1_000);
            let mut limits = Limits::blind_cubic();
            limits.work = exact;
            assert!(run(limits.clone())?.0.is_ok());
            limits.work -= 1;
            let fault = run(limits)?.0.expect_err("one below Work");
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            let staged = staged_boundary(|limit| {
                let mut limits = Limits::blind_cubic();
                limits.staged_payload_bytes = limit;
                Ok(run(limits)?.0.is_ok())
            })?;
            let mut limits = Limits::blind_cubic();
            limits.staged_payload_bytes = staged - 1;
            let fault = run(limits)?.0.expect_err("one below staged ceiling");
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                }
            ));
            boundaries.push((exact, staged));
        }
        // One seed, 29 probes, 15 bodies and 28 slots give predicate Work 131.
        // The domain adds 31 probes, 21 bodies, 30 slots and ten five-unit guards.
        // Their reserved staged peaks are 496 and 768 bytes respectively.
        assert_eq!(boundaries, [(131, 496), (195, 768)]);
        Ok(())
    }

    /// Repeated defined arguments retain prior output once while growing the next slot.
    /// ´test:unit:constraint-defined-retained-capacity-boundary´
    #[test]
    fn constraint_defined_retained_capacity_boundary() -> TestResult {
        let mut fixture = Fixture::with_parameters(&Field::Real, &["a"], Limits::blind_cubic())?;
        let one = fixture.integer(1, false)?;
        let predicate = fixture
            .cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Defined,
                    arguments: vec![Reference::Existing(one); 20],
                }],
                &mut Budget::new(Limits::blind_cubic())?,
            )?
            .pop()
            .ok_or("missing predicate")?;
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.algebra,
            },
            region: &fixture.region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let attempt = |limit| -> TestResult<bool> {
            let mut limits = Limits::blind_cubic();
            limits.staged_payload_bytes = limit;
            let mut budget = Budget::new(limits)?;
            let mut constraints = Constraints::new();
            Ok(constraints
                .predicate(&evaluation, predicate.logical_id(), &mut budget)
                .is_ok())
        };
        // The 72-byte Value slot is reserved across its nested polynomial build.
        assert_eq!(staged_boundary(attempt)?, 1_736);
        Ok(())
    }

    /// Equation and explicit nonzero arms each retain their growing output once.
    /// ´test:unit:constraint-predicate-output-staged-boundaries´
    #[test]
    fn constraint_predicate_output_staged_boundaries() -> TestResult {
        use crate::test_api::syntax::{AtomicSort, ExpressionDraft, Operator, Sort};
        for kind in [PredicateKind::Equal, PredicateKind::NonZero] {
            let mut fixture =
                Fixture::with_parameters(&Field::Real, &["a"], Limits::blind_cubic())?;
            let one = fixture.integer(1, false)?;
            let mut leaves = Vec::new();
            for value in 2..14 {
                let argument = fixture.integer(value, false)?;
                let arguments = if kind == PredicateKind::Equal {
                    vec![
                        Reference::Existing(argument),
                        Reference::Existing(one.clone()),
                    ]
                } else {
                    vec![Reference::Existing(argument)]
                };
                leaves.push(admit(
                    &mut fixture.cas,
                    &Draft::Expression(ExpressionDraft {
                        header: Reference::Existing(fixture.header.clone()),
                        scope: Vec::new(),
                        space: None,
                        binding: None,
                        operator: Operator::Predicate(kind.clone()),
                        sort: Sort::Value(AtomicSort::Boolean),
                        operands: arguments,
                    }),
                )?);
            }
            let conjunction = admit(
                &mut fixture.cas,
                &Draft::Condition {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::And,
                    arguments: leaves.into_iter().map(Reference::Existing).collect(),
                },
            )?;
            let evaluation = Evaluation {
                exclusions: &[],
                cas: &fixture.cas,
                engine: Engine {
                    state: &fixture.cas.state,
                    domain: &fixture.algebra,
                },
                region: &fixture.region,
                premises: &[],
                free: &[],
                bound: &[],
            };
            let exact = staged_boundary(|limit| {
                let mut limits = Limits::blind_cubic();
                limits.staged_payload_bytes = limit;
                let mut budget = Budget::new(limits)?;
                let mut constraints = Constraints::new();
                Ok(constraints
                    .predicate(&evaluation, conjunction.logical_id(), &mut budget)
                    .is_ok())
            })?;
            assert_eq!(
                exact,
                if kind == PredicateKind::Equal {
                    1_936
                } else {
                    2_320
                }
            );
        }
        Ok(())
    }

    /// Domain `GuardTrue` recurses into predicate collection with retained outputs.
    /// ´test:unit:constraint-domain-guard-staged-boundary´
    #[test]
    fn constraint_domain_guard_staged_boundary() -> TestResult {
        use crate::test_api::domain::{AmbientDomain, RegionDraft, RegionExpr};
        let mut fixture = Fixture::with_parameters(&Field::Real, &["a"], Limits::blind_cubic())?;
        let mut top = fixture.region.clone();
        for value in 1..13 {
            let argument = fixture.integer(value, false)?;
            let predicate = admit(
                &mut fixture.cas,
                &Draft::Condition {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::NonZero,
                    arguments: vec![Reference::Existing(argument)],
                },
            )?;
            top = admit(
                &mut fixture.cas,
                &Draft::Region(RegionDraft {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Product {
                        coordinates: fixture.coefficients.clone(),
                    },
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(top),
                        predicate: Reference::Existing(predicate),
                    },
                }),
            )?;
        }
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.algebra,
            },
            region: &fixture.region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let exact = staged_boundary(|limit| {
            let mut limits = Limits::blind_cubic();
            limits.staged_payload_bytes = limit;
            let mut budget = Budget::new(limits)?;
            let mut constraints = Constraints::new();
            Ok(constraints
                .domain(&evaluation, top.logical_id(), &mut budget)
                .is_ok())
        })?;
        assert_eq!(exact, 2_224);
        Ok(())
    }
}
