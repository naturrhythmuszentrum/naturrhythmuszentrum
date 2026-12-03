// SPDX-License-Identifier: AGPL-3.0-only
//! Regional facts are compared after exact arithmetic, without substituting their hypotheses.

use super::evaluate::Evaluation;
use super::proof::{AT, invalid};
use super::value::Value;
use crate::budget::Budget;
use crate::domain_model::RegionExpr;
use crate::error::Fault;
use crate::graph::{LogicalId, Vertex, size};
use crate::model::{Operator, PredicateKind};
use crate::ordered_scratch::Visited;
use crate::proof_model::{DomainContract, Statement};
use crate::solving::coefficients::forms::Form;
use crate::solving::coefficients::model::Value as Coefficient;
use crate::solving::coefficients::proof::fault;
use crate::solving::coefficients::storage::{add, product, reserve, vector};

/// Logical result backing retained alongside the regional pending/visited walk.
fn fact_bytes(count: usize) -> Result<u64, Fault> {
    product(
        size(count, AT)?,
        size(std::mem::size_of::<(LogicalId, bool)>(), AT)?,
    )
}

/// Borrow condition syntax from either supported graph representation.
pub(crate) fn predicate<'a>(
    cas: &'a crate::graph::Cas,
    id: LogicalId,
    budget: &mut Budget,
) -> Result<(&'a PredicateKind, &'a [LogicalId]), Fault> {
    match cas.state.node(id, budget)? {
        Vertex::Condition(value) => Ok((&value.kind, &value.arguments)),
        Vertex::Expression(value) => match &value.operator {
            Operator::Predicate(kind) => Ok((kind, &value.operands)),
            _ => Err(invalid()),
        },
        _ => Err(invalid()),
    }
}

/// Canonical constant embeddings preserve nonzero ground scalars without asserting quotient fields.
pub(crate) fn ground_unit(value: &Coefficient, budget: &mut Budget) -> Result<bool, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut current = value;
        loop {
            budget.work(1, AT)?;
            match current {
                Coefficient::Scalar(value) => return Ok(!value.zero(budget)?),
                Coefficient::Fraction(value) => {
                    let (Some(numerator), Some(denominator)) = (
                        value.numerator.scalar(budget)?,
                        value.denominator.scalar(budget)?,
                    ) else {
                        return Ok(false);
                    };
                    return Ok(!numerator.zero(budget)? && !denominator.zero(budget)?);
                }
                Coefficient::Tower(coefficients) => {
                    let [constant] = coefficients.as_slice() else {
                        return Ok(false);
                    };
                    current = &constant.value;
                }
            }
        }
    })
}

/// Formal parameter numerators and nonconstant quotient representatives remain undecided.
pub(crate) fn ground_nonzero(form: &Form, budget: &mut Budget) -> Result<bool, Fault> {
    let [term] = form.terms.as_slice() else {
        return Ok(false);
    };
    if !term.powers.is_empty() {
        return Ok(false);
    }
    ground_unit(&term.coefficient.value, budget)
}

impl Evaluation<'_> {
    /// Evidence lives in its own scope; tuple substitution must never rewrite a hypothesis.
    pub(crate) const fn unbound(&self) -> Evaluation<'_> {
        Evaluation {
            exclusions: self.exclusions,
            cas: self.cas,
            engine: crate::solving::coefficients::arithmetic::Engine {
                state: &self.cas.state,
                domain: self.engine.domain,
            },
            region: self.region,
            premises: self.premises,
            free: &[],
            bound: &[],
        }
    }

    /// Collect only explicit true guards and already checked predicate facts on the identical region.
    fn predicates(&self, budget: &mut Budget) -> Result<Vec<(LogicalId, bool)>, Fault> {
        self.predicates_with_expansion(budget, |_| {})
    }

    /// Observe first visits in the shared-region control without changing production traversal.
    fn predicates_with_expansion(
        &self,
        budget: &mut Budget,
        mut expanded: impl FnMut(LogicalId),
    ) -> Result<Vec<(LogicalId, bool)>, Fault> {
        crate::work_observation::observe!(budget, AT, {
            let mut result = vector(self.premises.len(), budget)?;
            let mut facts = Visited::<(LogicalId, bool)>::new(0);
            for premise in self.premises {
                budget.work(1, AT)?;
                if let Statement::PredicateFact { region, predicate } = &premise.judgment.statement
                    && region == self.region
                {
                    let id = predicate.logical_id();
                    if budget.with_retained_payload(
                        fact_bytes(result.len().max(self.premises.len()))?,
                        AT,
                        |budget| facts.mark((id, true), &[] as &[LogicalId], budget, AT),
                    )? {
                        result.push((id, true));
                    }
                }
            }
            let mut pending = vector(1, budget)?;
            pending.push(self.region.logical_id());
            let mut seen = Visited::<LogicalId>::new(1);
            while let Some(id) = pending.pop() {
                let result_bytes = add(
                    fact_bytes(result.len().max(self.premises.len()))?,
                    facts.retained_bytes::<LogicalId>(AT)?,
                )?;
                if !budget.with_retained_payload(result_bytes, AT, |budget| {
                    seen.mark(id, &pending, budget, AT)
                })? {
                    continue;
                }
                expanded(id);
                budget.work(1, AT)?;
                match &self.cas.state.region(id, budget)?.expression {
                    RegionExpr::GuardTrue { base, predicate }
                    | RegionExpr::GuardFalse { base, predicate } => {
                        let truth = matches!(
                            self.cas.state.region(id, budget)?.expression,
                            RegionExpr::GuardTrue { .. }
                        );
                        let retained = add(
                            fact_bytes(result.len().max(self.premises.len()))?,
                            seen.retained_bytes::<LogicalId>(AT)?,
                        )?;
                        if budget.with_retained_payload(retained, AT, |budget| {
                            facts.mark((*predicate, truth), &[] as &[LogicalId], budget, AT)
                        })? {
                            let retained = add(
                                seen.retained_bytes::<LogicalId>(AT)?,
                                facts.retained_bytes::<LogicalId>(AT)?,
                            )?;
                            budget.with_retained_payload(retained, AT, |budget| {
                                reserve(&mut result, 1, budget)
                            })?;
                            result.push((*predicate, truth));
                        }
                        budget.with_retained_payload(
                            add(
                                fact_bytes(result.len().max(self.premises.len()))?,
                                facts.retained_bytes::<LogicalId>(AT)?,
                            )?,
                            AT,
                            |budget| seen.reserve_pending(&mut pending, 1, budget, AT),
                        )?;
                        pending.push(*base);
                    }
                    RegionExpr::Meet(members) => {
                        budget.with_retained_payload(result_bytes, AT, |budget| {
                            seen.reserve_pending(&mut pending, members.len(), budget, AT)
                        })?;
                        pending.extend(members);
                    }
                    _ => {}
                }
            }
            Ok(result)
        })
    }

    /// Exact nonvanishing requires ground arithmetic or a matching regional nonzero/sign fact.
    pub(crate) fn nonzero(&self, value: &Value, budget: &mut Budget) -> Result<(), Fault> {
        let _attribution = crate::work_observation::Scope::phase("exclusion.scalar-nonzero");
        crate::work_observation::observe!(budget, crate::error::Location::new(""), {
            if ground_nonzero(&value.numerator, budget)? {
                return Ok(());
            }
            if super::exclusion::enabled()
                && super::exclusion::matches(value, self.exclusions, budget)?
            {
                return Ok(());
            }
            let original = self.unbound();
            for (id, truth) in self.predicates(budget)? {
                let (kind, arguments) = predicate(self.cas, id, budget)?;
                let candidate = match (kind, arguments, truth) {
                    (PredicateKind::NonZero | PredicateKind::Positive, [argument], true) => {
                        original.expression(*argument, false, budget)?
                    }
                    (PredicateKind::Equal, [left, right], false) => {
                        original.expression(*left, false, budget)?.sub(
                            &original.expression(*right, false, budget)?,
                            &self.engine,
                            budget,
                        )?
                    }
                    _ => continue,
                };
                if value.equals(&candidate, &self.engine, budget)?
                    || value.equals(&candidate.neg(&self.engine, budget)?, &self.engine, budget)?
                {
                    return Ok(());
                }
            }
            if let [term] = value.numerator.terms.as_slice()
                && term.powers.is_empty()
                && crate::solving::coefficients::transport::nonzero(
                    &self.engine,
                    &term.coefficient,
                    self.region,
                    self.premises,
                    budget,
                )?
            {
                return Ok(());
            }
            Err(invalid())
        })
    }

    /// Collect normalized zero relations from exact scoped equality evidence and coefficient guards.
    fn relations(&self, budget: &mut Budget) -> Result<Vec<Form>, Fault> {
        crate::work_observation::observe!(budget, AT, {
            let mut result = vector(self.premises.len(), budget)?;
            let original = self.unbound();
            for premise in self.premises {
                budget.work(1, AT)?;
                let endpoints = match &premise.judgment.statement {
                    Statement::Equality {
                        left,
                        right,
                        domain,
                        domain_contract: DomainContract::DefinedAndEqual,
                    } if domain == self.region => Some((left, right)),
                    _ => None,
                };
                if let Some((left, right)) = endpoints {
                    let difference = original.expression(left.logical_id(), false, budget)?.sub(
                        &original.expression(right.logical_id(), false, budget)?,
                        &self.engine,
                        budget,
                    )?;
                    reserve(&mut result, 1, budget)?;
                    result.push(difference.numerator);
                }
            }
            for (id, truth) in self.predicates(budget)? {
                if let (PredicateKind::Equal, [left, right], true) = {
                    let (kind, args) = predicate(self.cas, id, budget)?;
                    (kind, args, truth)
                } {
                    let difference = original.expression(*left, false, budget)?.sub(
                        &original.expression(*right, false, budget)?,
                        &self.engine,
                        budget,
                    )?;
                    reserve(&mut result, 1, budget)?;
                    result.push(difference.numerator);
                }
            }
            Ok(result)
        })
    }

    /// Finite ideal reduction proves only consequences of exact already defined equality relations.
    pub(crate) fn zero(&self, value: &Value, budget: &mut Budget) -> Result<(), Fault> {
        if value.numerator.terms.is_empty() {
            return Ok(());
        }
        let mut relations = self.relations(budget)?;
        let roots = self.root_relations(&value.numerator, budget)?;
        reserve(&mut relations, roots.len(), budget)?;
        relations.extend(roots);
        let mut remainder = value
            .numerator
            .copy(&self.engine, budget)
            .map_err(|e| fault(&e))?;
        while !remainder.terms.is_empty() {
            if self.parameter_zero(&remainder.terms[0].coefficient, budget)? {
                budget.work(crate::graph::size(remainder.terms.len(), AT)?, AT)?;
                remainder.terms.remove(0);
                continue;
            }
            let mut changed = false;
            for relation in &relations {
                if super::reduction::reduce(&mut remainder, relation, &self.engine, budget)?
                    .is_some()
                {
                    changed = true;
                    break;
                }
            }
            if !changed {
                return Err(invalid());
            }
        }
        Ok(())
    }

    /// Every original conjunct is evaluated; conjunction operands never become numerical samples.
    pub(crate) fn predicate(&self, root: LogicalId, budget: &mut Budget) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            let mut pending = vector(1, budget)?;
            pending.push(root);
            let mut seen = Visited::<LogicalId>::new(1);
            while let Some(id) = pending.pop() {
                if !seen.mark(id, &pending, budget, AT)? {
                    continue;
                }
                budget.work(1, AT)?;
                let (kind, arguments) = predicate(self.cas, id, budget)?;
                match (kind, arguments) {
                    (PredicateKind::And, _) => {
                        seen.reserve_pending(&mut pending, arguments.len(), budget, AT)?;
                        pending.extend(arguments);
                    }
                    (PredicateKind::Equal, [left, right]) => {
                        budget.with_retained_payload(
                            seen.retained_bytes::<LogicalId>(AT)?,
                            AT,
                            |budget| {
                                let difference = self.expression(*left, true, budget)?.sub(
                                    &self.expression(*right, true, budget)?,
                                    &self.engine,
                                    budget,
                                )?;
                                self.zero(&difference, budget)
                            },
                        )?;
                    }
                    (PredicateKind::NonZero, [argument]) => {
                        budget.with_retained_payload(
                            seen.retained_bytes::<LogicalId>(AT)?,
                            AT,
                            |budget| {
                                self.nonzero(&self.expression(*argument, true, budget)?, budget)
                            },
                        )?;
                    }
                    (PredicateKind::Defined, _) => {
                        for argument in arguments {
                            budget.with_retained_payload(
                                seen.retained_bytes::<LogicalId>(AT)?,
                                AT,
                                |budget| self.expression(*argument, true, budget),
                            )?;
                        }
                    }
                    _ => return Err(invalid()),
                }
            }
            Ok(())
        })
    }

    /// Region membership follows its exact constructor, after the same simultaneous substitution.
    pub(crate) fn domain(&self, root: LogicalId, budget: &mut Budget) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            let mut pending = vector(1, budget)?;
            pending.push(root);
            let mut seen = Visited::<LogicalId>::new(1);
            while let Some(id) = pending.pop() {
                if !seen.mark(id, &pending, budget, AT)? {
                    continue;
                }
                budget.work(1, AT)?;
                match &self.cas.state.region(id, budget)?.expression {
                    RegionExpr::Ambient => {}
                    RegionExpr::GuardTrue { base, predicate } => {
                        budget.with_retained_payload(
                            seen.retained_bytes::<LogicalId>(AT)?,
                            AT,
                            |budget| self.predicate(*predicate, budget),
                        )?;
                        seen.reserve_pending(&mut pending, 1, budget, AT)?;
                        pending.push(*base);
                    }
                    RegionExpr::Meet(members) => {
                        seen.reserve_pending(&mut pending, members.len(), budget, AT)?;
                        pending.extend(members);
                    }
                    _ => return Err(invalid()),
                }
            }
            Ok(())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Evaluation;
    use crate::budget::{Budget, BudgetKind};
    use crate::error::FaultKind;
    use crate::limits::Limits;
    use crate::model::PredicateKind;
    use crate::solving::coefficients::arithmetic::Engine;
    use crate::test_api::domain::{AmbientDomain, RegionDraft, RegionExpr};
    use crate::test_api::syntax::{AtomicSort, Draft, ExpressionDraft, Operator, Sort};
    use crate::testing::common::TestResult;
    use crate::testing::sorts::{Fixture, admit, reference};

    /// Reused empty conjunctions and guarded regions retain one expansion per identity.
    /// ´test:unit:evidence-predicate-domain-shared-diamonds´
    #[test]
    #[allow(clippy::too_many_lines)]
    fn evidence_predicate_domain_shared_diamonds() -> TestResult {
        let mut fixture = Fixture::new()?;
        let mut predicate = admit(
            &mut fixture.cas,
            Draft::Expression(ExpressionDraft {
                header: reference(&fixture.header),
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
                Draft::Expression(ExpressionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    space: None,
                    binding: None,
                    operator: Operator::Predicate(PredicateKind::And),
                    sort: Sort::Value(AtomicSort::Boolean),
                    operands: vec![reference(&predicate), reference(&predicate)],
                }),
            )?;
        }
        let mut region = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
        )?;
        let guard = admit(
            &mut fixture.cas,
            Draft::Expression(ExpressionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                space: None,
                binding: None,
                operator: Operator::Predicate(PredicateKind::And),
                sort: Sort::Value(AtomicSort::Boolean),
                operands: Vec::new(),
            }),
        )?;
        for _ in 0..10 {
            let left = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: reference(&region),
                        predicate: reference(&guard),
                    },
                }),
            )?;
            region = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Meet(vec![reference(&left), reference(&region)]),
                }),
            )?;
        }
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.real_space,
            },
            region: &region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let mut limits = Limits::blind_cubic();
        limits.work = 1_000;
        let mut budget = Budget::new(limits)?;
        evaluation.predicate(predicate.logical_id(), &mut budget)?;
        let predicate_work = budget.usage().work;
        assert!(predicate_work < 1_000);
        let mut limits = Limits::blind_cubic();
        limits.work = predicate_work;
        evaluation.predicate(predicate.logical_id(), &mut Budget::new(limits.clone())?)?;
        limits.work -= 1;
        let fault = evaluation
            .predicate(predicate.logical_id(), &mut Budget::new(limits)?)
            .expect_err("one below predicate Work");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));

        let mut limits = Limits::blind_cubic();
        limits.work = 1_000;
        let mut budget = Budget::new(limits)?;
        evaluation.domain(region.logical_id(), &mut budget)?;
        let domain_work = budget.usage().work;
        assert!(domain_work < 1_000);
        let mut limits = Limits::blind_cubic();
        limits.work = domain_work;
        evaluation.domain(region.logical_id(), &mut Budget::new(limits.clone())?)?;
        limits.work -= 1;
        let fault = evaluation
            .domain(region.logical_id(), &mut Budget::new(limits)?)
            .expect_err("one below domain Work");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        let mut staged_limits = Vec::new();
        for (root, is_domain) in [(predicate.logical_id(), false), (region.logical_id(), true)] {
            let run = |limit| -> TestResult<Result<(), crate::error::Fault>> {
                let mut limits = Limits::blind_cubic();
                limits.staged_payload_bytes = limit;
                let mut budget = Budget::new(limits)?;
                Ok(if is_domain {
                    evaluation.domain(root, &mut budget)
                } else {
                    evaluation.predicate(root, &mut budget)
                })
            };
            let (mut lower, mut upper) = (0, 1_048_576);
            assert!(run(upper)?.is_ok());
            while lower < upper {
                let middle = lower + (upper - lower) / 2;
                if run(middle)?.is_ok() {
                    upper = middle;
                } else {
                    lower = middle + 1;
                }
            }
            assert!(run(upper)?.is_ok());
            let fault = run(upper - 1)?.expect_err("one below staged ceiling");
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                }
            ));
            staged_limits.push(upper);
        }
        // Predicate: one seed, 29 probes, 15 bodies and 28 child slots.
        // Domain: one seed, 31 probes, 21 bodies, 30 slots and ten five-unit guards.
        // Reserved backing is 16 map rows plus 15 pending predicates (496 bytes),
        // or 32 map rows, 11 pending regions and one 80-byte nested predicate (768).
        assert_eq!(
            (predicate_work, domain_work, staged_limits),
            (131, 195, vec![496, 768])
        );
        Ok(())
    }

    /// ´test:unit:evidence-opposed-guard-shared-diamond´
    #[test]
    fn evidence_opposed_guard_shared_diamond() -> TestResult {
        let mut fixture = Fixture::new()?;
        let (_, mut top) = crate::testing::sorts::shared_guard_diamond(&mut fixture, 1)?;
        let mut newest_predicate = None;
        for level in 0..5 {
            let predicate = admit(
                &mut fixture.cas,
                Draft::Condition {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    kind: PredicateKind::Named(format!("distinct-{level}")),
                    arguments: Vec::new(),
                },
            )?;
            newest_predicate = Some(predicate.clone());
            let left = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: reference(&top),
                        predicate: reference(&predicate),
                    },
                }),
            )?;
            let right = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: reference(&top),
                        predicate: reference(&predicate),
                    },
                }),
            )?;
            top = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Meet(vec![reference(&left), reference(&right)]),
                }),
            )?;
        }
        let newest_predicate = newest_predicate.ok_or("missing distinct guard")?;
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.real_space,
            },
            region: &top,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let mut expanded = Vec::new();
        let facts = evaluation.predicates_with_expansion(
            &mut Budget::new(Limits::blind_cubic())?,
            |id| {
                expanded.push(id);
            },
        )?;
        assert_eq!(expanded.len(), 19);
        assert_eq!(facts.len(), 12);
        assert_eq!(facts[0], (newest_predicate.logical_id(), false));
        assert_eq!(facts.last(), Some(&(newest_predicate.logical_id(), true)));
        assert!(facts.contains(&(newest_predicate.logical_id(), true)));
        assert!(facts.contains(&(newest_predicate.logical_id(), false)));
        let attempt = |limit| -> TestResult<bool> {
            let mut limits = Limits::blind_cubic();
            limits.staged_payload_bytes = limit;
            let mut budget = Budget::new(limits)?;
            Ok(evaluation.predicates(&mut budget).is_ok())
        };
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
        // 12 fact slots (288), fact-map capacity 16 (384), region-map capacity
        // 32 (512), and seven pending regions (112) total 1,296 bytes.
        assert_eq!(upper, 1_296);
        Ok(())
    }

    /// A new fact at the visited peak distinguishes pending-once from pending-twice.
    /// ´test:unit:evidence-fact-insertion-at-retained-peak´
    #[test]
    #[allow(clippy::too_many_lines)]
    fn evidence_fact_insertion_at_retained_peak() -> TestResult {
        let mut fixture = Fixture::new()?;
        let ambient = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
        )?;
        let peak = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Named("peak".into()),
                arguments: Vec::new(),
            },
        )?;
        let mut top = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: reference(&ambient),
                    predicate: reference(&peak),
                },
            }),
        )?;
        let shared = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Named("shared-inner".into()),
                arguments: Vec::new(),
            },
        )?;
        for _ in 0..6 {
            let left = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: reference(&top),
                        predicate: reference(&shared),
                    },
                }),
            )?;
            let right = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: reference(&top),
                        predicate: reference(&shared),
                    },
                }),
            )?;
            top = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Meet(vec![reference(&left), reference(&right)]),
                }),
            )?;
        }
        for index in 0..12 {
            let preload = admit(
                &mut fixture.cas,
                Draft::Condition {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    kind: PredicateKind::Named(format!("preload-{index}")),
                    arguments: Vec::new(),
                },
            )?;
            top = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: reference(&top),
                        predicate: reference(&preload),
                    },
                }),
            )?;
        }
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.real_space,
            },
            region: &top,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let attempt = |limit| -> TestResult<bool> {
            let mut limits = Limits::blind_cubic();
            limits.staged_payload_bytes = limit;
            let mut budget = Budget::new(limits)?;
            Ok(evaluation.predicates(&mut budget).is_ok())
        };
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
        // The repaired peak is 15 result slots (360), 16 fact-map slots (384),
        // 32 region-map slots (512), and seven pending regions (112). Repeating
        // the pending backing at fact insertion raises this fixture to 1,424.
        assert_eq!(upper, 1_368);
        Ok(())
    }
}
