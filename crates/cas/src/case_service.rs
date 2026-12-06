// SPDX-License-Identifier: AGPL-3.0-only
//! Native request routing and atomic publication of independently replayed recipes.

use crate::budget::Budget;
use crate::case_producer::Plan;
use crate::case_syntax::{self, invalid};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId};
use crate::proof_model::{Certificate, DomainContract, Statement};
use crate::request_model::Request;
use crate::rule::Primitive;
use crate::search::{SearchPolicy, SearchResult};
use crate::task::{BoundaryFact, Task};

/// Native syntax cannot enter the legacy scalar projection by an unrecognized rule.
pub(crate) fn handles(
    cas: &Cas,
    task: &Task,
    inputs: &[LogicalId],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    match task {
        Task::ElaborateCases
        | Task::Select { .. }
        | Task::Merge { .. }
        | Task::Eliminate { .. }
        | Task::Coverage { .. }
        | Task::Boundary { .. }
        | Task::Equal {
            domain_contract: DomainContract::SameDefinedDomain,
            ..
        } => Ok(true),
        Task::Simplify | Task::Equal { .. } => {
            for id in inputs {
                if crate::solving::family::local(cas, *id, budget)? {
                    return Ok(true);
                }
            }
            for id in case_syntax::order(cas, inputs, budget)? {
                if cas.state.expression(id, budget)?.domain.is_some() {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(false),
    }
}

/// The entire recipe, including fresh-store replay, is one unpublished candidate.
pub(crate) fn execute(
    cas: &mut Cas,
    request: &Request,
    inputs: &[LogicalId],
    policy: &SearchPolicy,
    generation: &mut Budget,
    checker: &mut Budget,
) -> Result<SearchResult, Fault> {
    cas.transaction(generation, |candidate, generation| {
        let mut runner = Runner {
            cas: candidate,
            request,
            plan: Plan::new(policy),
            generation,
            checker,
        };
        let proof = match runner.run(inputs) {
            Ok(proof) => proof,
            Err(fault) => {
                return Err(classify_context(
                    runner.cas,
                    request,
                    fault,
                    runner.generation,
                )?);
            }
        };
        let mut trace: Vec<_> = inputs.iter().map(|id| runner.cas.handle(*id)).collect();
        if let Statement::Equality { right, .. } | Statement::Elaboration { result: right, .. } =
            &crate::proof_view::application(runner.cas, proof.logical_id(), runner.checker)?
                .judgment
                .statement
        {
            trace.push(right.clone());
        }
        let result = runner
            .plan
            .finish(runner.cas, &proof, trace, runner.checker)?;
        Ok(result)
    })
}

/// One recipe shares the request's generation ledger, checker ledger and positive cost ledger.
struct Runner<'a> {
    /// Unpublished graph candidate.
    cas: &'a mut Cas,
    /// Exact request, including original receipts and supplied checked premises.
    request: &'a Request,
    /// Checked primitive expansion and policy.
    plan: Plan<'a>,
    /// Monotone producer budget, including nested refinement.
    generation: &'a mut Budget,
    /// Independent replay budget.
    checker: &'a mut Budget,
}

impl Runner<'_> {
    /// Resolve only producers whose semantics exactly match the requested task.
    fn run(&mut self, inputs: &[LogicalId]) -> Result<Handle, Fault> {
        self.nonempty(inputs)?;
        if let Task::Eliminate {
            regions,
            conclusion,
        } = &self.request.task
        {
            return self.eliminate(regions, conclusion);
        }
        let input = self.cas.handle(*inputs.first().ok_or_else(invalid)?);
        match &self.request.task {
            Task::ElaborateCases => self.elaborate(&input),
            Task::Select { region } => self.select(&input, region),
            Task::Merge {
                regions,
                proposed_value,
            } => self.merge(&input, proposed_value, regions),
            Task::Coverage { domain } => self.coverage(&input, domain),
            Task::Boundary {
                point,
                requested_facts,
                ..
            } if requested_facts == &[BoundaryFact::Ownership] => self.ownership(&input, point),
            Task::Equal {
                domain,
                domain_contract,
            } => {
                let right = self.cas.handle(*inputs.get(1).ok_or_else(invalid)?);
                self.equal(&input, &right, domain, *domain_contract)
            }
            Task::Simplify => self.simplify(&input),
            _ => Err(pending()),
        }
    }

    /// Elimination uses exactly the declared cover and supplied closed member proofs.
    fn eliminate(&mut self, regions: &[Handle], conclusion: &Statement) -> Result<Handle, Fault> {
        let premises: Vec<_> = self
            .request
            .premises
            .iter()
            .map(|proof| proof.proof().clone())
            .collect();
        let first = self.request.premises.first().ok_or_else(pending)?;
        if !matches!(&first.judgment().statement, Statement::Cover { members, .. } if members == regions)
        {
            return Err(invalid());
        }
        self.push(Primitive::CaseEliminate, conclusion.clone(), &premises)
    }

    /// An explicit equality retains its complete domain contract and supplied evidence.
    fn equal(
        &mut self,
        left: &Handle,
        right: &Handle,
        domain: &Handle,
        contract: DomainContract,
    ) -> Result<Handle, Fault> {
        let premises: Vec<_> = self
            .request
            .premises
            .iter()
            .map(|proof| proof.proof().clone())
            .collect();
        self.push(
            Primitive::CaseCongruence,
            Statement::Equality {
                left: left.clone(),
                right: right.clone(),
                domain: domain.clone(),
                domain_contract: contract,
            },
            &premises,
        )
    }

    /// Expand merge under the same context and independent request ledgers.
    fn merge(
        &mut self,
        function: &Handle,
        proposed: &Handle,
        regions: &[Handle],
    ) -> Result<Handle, Fault> {
        crate::case_recipes::merge(
            &mut self.plan,
            self.cas,
            &self.request.context,
            function,
            proposed,
            regions,
            self.generation,
            self.checker,
        )
    }

    /// Expand function-indexed ownership with explicit exact domain evidence.
    fn ownership(&mut self, function: &Handle, point: &Handle) -> Result<Handle, Fault> {
        crate::case_recipes::ownership(
            &mut self.plan,
            self.cas,
            &self.request.context,
            function,
            point,
            self.generation,
            self.checker,
        )
    }

    /// Requested function theorems on a proved empty region are refusals, not vacuous successes.
    fn nonempty(&mut self, inputs: &[LogicalId]) -> Result<(), Fault> {
        let domain = match &self.request.task {
            Task::Equal { domain, .. }
            | Task::Coverage { domain }
            | Task::Select { region: domain } => Some(domain.logical_id()),
            Task::Eliminate { conclusion, .. } => {
                crate::context_check::domain(conclusion).map(Handle::logical_id)
            }
            Task::ElaborateCases => Some(
                self.cas
                    .state
                    .source_form(*inputs.first().ok_or_else(invalid)?, self.generation)?
                    .domain,
            ),
            _ => None,
        };
        if let Some(domain) = domain {
            match crate::case_obligations::empty(self.cas, domain, self.generation) {
                Ok(true) => {
                    return Err(Fault::invalid(
                        InvalidCode::EmptyDomain,
                        Location::new("native request domain"),
                    ));
                }
                Err(fault) if !crate::case_obligations::unknown(&fault) => return Err(fault),
                _ => {}
            }
        }
        Ok(())
    }

    /// Execute a single registered case schema with no implicit premise borrowing.
    fn push(
        &mut self,
        rule: Primitive,
        conclusion: Statement,
        premises: &[Handle],
    ) -> Result<Handle, Fault> {
        if crate::solving::family::native::handles(self.cas, &conclusion, self.checker)? {
            return crate::solving::family::recipes::push(
                &mut self.plan,
                self.cas,
                &self.request.context,
                rule,
                &conclusion,
                premises,
                self.generation,
                self.checker,
            );
        }
        self.plan.push(
            self.cas,
            &self.request.context,
            rule,
            conclusion,
            premises,
            Certificate::None,
            self.generation,
            self.checker,
        )
    }

    /// Ordered signatures retain the exact source descriptor and every guarded requirement.
    fn elaborate(&mut self, source: &Handle) -> Result<Handle, Fault> {
        let context = self.cas.checked(&self.request.context, self.generation)?;
        let mut earlier = Vec::new();
        let mut premises = Vec::new();
        for witness in &self.request.premises {
            earlier.push(crate::proof_view::application(
                self.cas,
                witness.proof().logical_id(),
                self.generation,
            )?);
            premises.push(witness.proof().clone());
        }
        let built = crate::case_ordered::construct(
            self.cas,
            context,
            source.logical_id(),
            &earlier,
            self.generation,
        )?;
        let domain = self.cas.handle(
            self.cas
                .state
                .source_form(source.logical_id(), self.generation)?
                .domain,
        );
        self.push(
            Primitive::CaseOrdered,
            Statement::Elaboration {
                source: source.clone(),
                result: built.result,
                domain,
            },
            &premises,
        )
    }

    /// Choose an actual covering association; unrelated global overlaps do not enter this theorem.
    fn select(&mut self, function: &Handle, region: &Handle) -> Result<Handle, Fault> {
        if let Some((original, association)) = crate::decision_selection::retained_option(
            self.cas,
            &self.request.context,
            self.generation,
        )? {
            if function.logical_id() != original {
                return Err(invalid());
            }
            let right = self
                .cas
                .handle(self.cas.state.arm(association, self.generation)?.value);
            let premises = self.certified_selection_premise(region)?;
            return self.push(
                Primitive::CaseSelect,
                Statement::Equality {
                    left: function.clone(),
                    right,
                    domain: region.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                &premises,
            );
        }
        let arms = self
            .cas
            .state
            .expression(function.logical_id(), self.generation)?
            .arms
            .clone();
        for id in case_syntax::canonical(self.cas, &arms, self.generation)? {
            let arm = self.cas.state.arm(id, self.generation)?.clone();
            let contained =
                if crate::solving::family::local(self.cas, function.logical_id(), self.generation)?
                {
                    if crate::solving::family::region::subset(
                        self.cas,
                        region.logical_id(),
                        arm.region,
                        self.generation,
                    )? {
                        Ok(())
                    } else {
                        Err(invalid())
                    }
                } else {
                    crate::case_check::subset(
                        self.cas,
                        region.logical_id(),
                        arm.region,
                        self.generation,
                    )
                };
            match contained {
                Ok(()) => {
                    let right = self.cas.handle(arm.value);
                    let premises = self.certified_selection_premise(region)?;
                    return self.push(
                        Primitive::CaseSelect,
                        Statement::Equality {
                            left: function.clone(),
                            right,
                            domain: region.clone(),
                            domain_contract: DomainContract::DefinedAndEqual,
                        },
                        &premises,
                    );
                }
                Err(fault)
                    if matches!(
                        fault.kind,
                        crate::error::FaultKind::Invalid(InvalidCode::Rule)
                    ) => {}
                Err(fault) => return Err(fault),
            }
        }
        Err(pending())
    }

    /// Preserve the supplied certified membership as a checked premise of local selection.
    fn certified_selection_premise(&mut self, region: &Handle) -> Result<Vec<Handle>, Fault> {
        let frame = self
            .cas
            .state
            .context(self.request.context.logical_id(), self.generation)?;
        if frame.introduction.is_none() {
            return Ok(Vec::new());
        }
        if region.logical_id() != frame.admissible {
            return Err(pending());
        }
        let expected = Statement::Subset {
            subset: region.clone(),
            superset: self.cas.handle(frame.restriction.ok_or_else(invalid)?),
        };
        let used = crate::domain_model::HypothesisRef {
            context: self.request.context.clone(),
            slot: 0,
        };
        let at = Location::new("certified selection premise");
        for proof in &self.request.premises {
            self.generation.work(
                crate::graph::size(proof.hypotheses().len(), at)?.saturating_add(1),
                at,
            )?;
            if proof.judgment().context == self.request.context
                && proof.judgment().statement == expected
                && proof.is_discharged()
                && proof.hypotheses().contains(&used)
            {
                return Ok(vec![proof.proof().clone()]);
            }
        }
        Err(pending())
    }

    /// Totality is a definedness fact on the requested region, with the complete cover recorded.
    fn coverage(&mut self, function: &Handle, region: &Handle) -> Result<Handle, Fault> {
        if matches!(
            self.cas
                .state
                .expression(function.logical_id(), self.generation)?
                .operator,
            crate::model::Operator::Sine
                | crate::model::Operator::Cosine
                | crate::model::Operator::Arctangent
        ) {
            return self.trig_coverage(function, region);
        }
        if crate::solving::family::local(self.cas, function.logical_id(), self.generation)? {
            let arms = &self
                .cas
                .state
                .expression(function.logical_id(), self.generation)?
                .arms;
            let entry = crate::graph::size(arms.len(), Location::new("family case coverage"))?;
            let covered = self.generation.with_prepaid_work_at_limit(
                entry,
                self.cas.limits.work,
                Location::new("family case coverage"),
                |generation| {
                    let mut covered = true;
                    for id in arms {
                        let arm = self.cas.state.arm(*id, generation)?;
                        if !crate::solving::family::region::subset(
                            self.cas,
                            region.logical_id(),
                            arm.region,
                            generation,
                        )? {
                            covered = false;
                        }
                    }
                    Ok::<bool, Fault>(covered)
                },
            )?;
            if !covered {
                return Err(Fault::invalid(
                    InvalidCode::UnknownTotality,
                    Location::new("family case coverage"),
                ));
            }
            let predicate = case_syntax::predicate(
                self.cas,
                function.logical_id(),
                crate::model::PredicateKind::Defined,
                self.generation,
            )?;
            return self.push(
                Primitive::CaseDomain,
                Statement::PredicateFact {
                    region: region.clone(),
                    predicate: self.cas.handle(predicate),
                },
                &[],
            );
        }
        let (domain_proof, defined) = crate::case_producer::domain(
            &mut self.plan,
            self.cas,
            &self.request.context,
            function,
            self.generation,
            self.checker,
        )?;
        let cover = crate::case_recipes::cover(
            &mut self.plan,
            self.cas,
            &self.request.context,
            region,
            &[defined],
            self.generation,
            self.checker,
        )?;
        let predicate = case_syntax::predicate(
            self.cas,
            function.logical_id(),
            crate::model::PredicateKind::Defined,
            self.generation,
        )?;
        self.push(
            Primitive::CaseDomain,
            Statement::PredicateFact {
                region: region.clone(),
                predicate: self.cas.handle(predicate),
            },
            &[domain_proof, cover],
        )
    }

    /// Peel closed unary nodes without recursive stack growth, then cite each totality law.
    fn trig_coverage(&mut self, function: &Handle, region: &Handle) -> Result<Handle, Fault> {
        let at = Location::new("trigonometric coverage");
        let mut count = 0_usize;
        let mut current = function.clone();
        loop {
            self.generation
                .work(1, Location::new("trigonometric coverage"))?;
            let expression = self
                .cas
                .state
                .expression(current.logical_id(), self.generation)?;
            if !matches!(
                expression.operator,
                crate::model::Operator::Sine
                    | crate::model::Operator::Cosine
                    | crate::model::Operator::Arctangent
            ) {
                break;
            }
            let [child] = expression.operands.as_slice() else {
                return Err(invalid());
            };
            count = count.checked_add(1).ok_or_else(invalid)?;
            current = self.cas.handle(*child);
        }
        let bytes = crate::solving::coefficients::storage::product(
            crate::graph::size(count, at)?,
            crate::graph::size(std::mem::size_of::<LogicalId>(), at)?,
        )?;
        self.generation.work(crate::graph::size(count, at)?, at)?;
        let previous = self.generation.reserve_temporary(bytes, at)?;
        let result = (|| {
            let mut nodes = Vec::new();
            nodes
                .try_reserve_exact(count)
                .map_err(|_| Fault::allocation(at))?;
            let mut node = function.logical_id();
            for _ in 0..count {
                nodes.push(node);
                node = *self
                    .cas
                    .state
                    .expression(node, self.generation)?
                    .operands
                    .first()
                    .ok_or_else(invalid)?;
            }
            let mut proof = self.coverage(&current, region)?;
            for node in nodes.into_iter().rev() {
                let node = self.cas.handle(node);
                let predicate = crate::trig::defined::predicate(self.cas, &node, self.generation)?;
                proof = self.push(
                    Primitive::TrigDefined,
                    Statement::PredicateFact {
                        region: region.clone(),
                        predicate,
                    },
                    &[proof],
                )?;
            }
            Ok(proof)
        })();
        self.generation.restore_limits(previous);
        result
    }

    /// Refinement is scheduled lazily; its complete cover remains an explicit premise.
    fn simplify(&mut self, function: &Handle) -> Result<Handle, Fault> {
        if crate::solving::family::local(self.cas, function.logical_id(), self.generation)? {
            let domain = self.cas.handle(
                self.cas
                    .state
                    .context(self.request.context.logical_id(), self.generation)?
                    .admissible,
            );
            return self.push(
                Primitive::CaseCongruence,
                Statement::Equality {
                    left: function.clone(),
                    right: function.clone(),
                    domain,
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                &[],
            );
        }
        let (output, premises) = crate::case_refine::produce(
            &mut self.plan,
            self.cas,
            self.request,
            function.logical_id(),
            self.generation,
            self.checker,
        )?;
        let domain = self.cas.handle(
            self.cas
                .state
                .context(self.request.context.logical_id(), self.generation)?
                .admissible,
        );
        self.push(
            Primitive::CaseCongruence,
            Statement::Equality {
                left: function.clone(),
                right: self.cas.handle(output),
                domain,
                domain_contract: DomainContract::SameDefinedDomain,
            },
            &premises,
        )
    }
}

/// Undecided cover evidence and other missing premises stay distinct from mathematical refutations.
fn classify(fault: Fault, task: &Task) -> Fault {
    if crate::case_obligations::unknown(&fault) {
        let code = if matches!(task, Task::Coverage { .. }) {
            InvalidCode::UnknownTotality
        } else {
            InvalidCode::PendingPremise
        };
        Fault::invalid(code, fault.location)
    } else {
        fault
    }
}

/// An unconditional countercell does not refute a request whose extra hypotheses remain undecided.
fn classify_context(
    cas: &mut Cas,
    request: &Request,
    fault: Fault,
    budget: &mut Budget,
) -> Result<Fault, Fault> {
    let refuted = matches!(
        fault.kind,
        crate::error::FaultKind::Invalid(
            InvalidCode::OverlapConflict | InvalidCode::RefutedDomain | InvalidCode::CoverageHole
        )
    );
    if refuted {
        if matches!(
            fault.kind,
            crate::error::FaultKind::Invalid(InvalidCode::RefutedDomain)
        ) && crate::decision_selection::undefined(cas, request, budget)?
        {
            return Ok(fault);
        }
        if request
            .premises
            .iter()
            .any(|proof| !proof.is_discharged() || !proof.hypotheses().is_empty())
        {
            return Ok(pending());
        }
        let mut current = Some(cas.checked(&request.context, budget)?);
        while let Some(id) = current {
            budget.condition(1, Location::new("case context classification"))?;
            let frame = cas.state.context(id, budget)?;
            if !frame.assumptions.is_empty() || !frame.frame.is_empty() {
                return Ok(pending());
            }
            current = frame.parent;
        }
    }
    Ok(classify(fault, &request.task))
}

/// A missing producer or supplied premise never certifies absence.
const fn pending() -> Fault {
    Fault::invalid(InvalidCode::PendingPremise, Location::new("native request"))
}

#[cfg(test)]
mod tests {
    use super::{Plan, Runner};
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::domain_model::{
        AmbientDomain, CaseArmDraft, CasesDraft, ContextDraft, RegionDraft, RegionExpr,
    };
    use crate::error::{FaultKind, InvalidCode};
    use crate::graph::Draft;
    use crate::model::{AtomicSort, Field, PredicateKind, Sort};
    use crate::request_model::Request;
    use crate::search::SearchPolicy;
    use crate::solving::PlacementUse;
    use crate::task::Task;
    use crate::testing::common::TestResult;
    use crate::testing::sorts::{Family, Fixture, admit, reference};

    /// Coverage inspects both stored arms before an unknown-totality refusal.
    #[test]
    #[allow(clippy::too_many_lines)]
    fn family_coverage_refusal_is_independent_of_arm_admission() -> TestResult {
        let mut outcomes = Vec::new();
        let mut depth_outcomes = Vec::new();
        for reversed in [false, true] {
            let mut fixture = Fixture::new()?;
            let family = fixture.family()?;
            let narrow = guarded_region(&mut fixture, &family, PredicateKind::NonZero)?;
            let depth_target = guarded_region(&mut fixture, &family, PredicateKind::Positive)?;
            let order = if reversed {
                [&family, &narrow]
            } else {
                [&narrow, &family]
            };
            let mut arms = Vec::new();
            for shape in order {
                let body = fixture.body(shape)?;
                let piece = fixture.piece(&shape.region)?;
                let arm = admit(
                    &mut fixture.cas,
                    Draft::CaseArm(CaseArmDraft {
                        placements: vec![PlacementUse {
                            operand: reference(&fixture.real),
                            piece: reference(&piece),
                        }],
                        header: reference(&fixture.header),
                        scope: Vec::new(),
                        region: reference(&shape.region),
                        value: reference(&body),
                    }),
                )?;
                arms.push(reference(&arm));
            }
            arms.reverse();
            let cases = admit(
                &mut fixture.cas,
                Draft::Cases(CasesDraft {
                    sort: Sort::Value(AtomicSort::Scalar(Field::Complex)),
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    domain: reference(&family.region),
                    arms,
                }),
            )?;
            let first = fixture
                .cas
                .state
                .expression(cases.logical_id(), &mut Budget::new(Limits::default())?)?
                .arms
                .first()
                .copied()
                .ok_or("missing case arm")?;
            let first_region = fixture
                .cas
                .state
                .arm(first, &mut Budget::new(Limits::default())?)?
                .region;
            assert_eq!(first_region == narrow.region.logical_id(), !reversed);
            let context = admit(
                &mut fixture.cas,
                Draft::Context(ContextDraft::Root {
                    header: reference(&fixture.header),
                    admissible: reference(&family.region),
                    assumptions: Vec::new(),
                }),
            )?;
            let request = Request {
                task: Task::Coverage {
                    domain: family.region.clone(),
                },
                context,
                inputs: Vec::new(),
                premises: Vec::new(),
                limits: crate::budget::LimitsOverride::default(),
            };
            let policy = SearchPolicy::default();
            let mut generation = Budget::new(Limits {
                work: 2,
                ..Limits::default()
            })?;
            let mut checker = Budget::new(Limits::default())?;
            let mut runner = Runner {
                cas: &mut fixture.cas,
                request: &request,
                plan: Plan::new(&policy),
                generation: &mut generation,
                checker: &mut checker,
            };
            let fault = runner
                .coverage(&cases, &family.region)
                .expect_err("narrow arm does not cover the full family region");
            assert!(matches!(
                fault.kind,
                FaultKind::Invalid(InvalidCode::UnknownTotality)
            ));
            outcomes.push((fault.kind, generation.usage().work));
            let mut depth_limited = Budget::new(Limits {
                work: 2,
                depth: 1,
                ..Limits::default()
            })?;
            let depth_request = Request {
                task: Task::Coverage {
                    domain: depth_target.region.clone(),
                },
                context: request.context.clone(),
                inputs: Vec::new(),
                premises: Vec::new(),
                limits: crate::budget::LimitsOverride::default(),
            };
            let mut runner = Runner {
                cas: &mut fixture.cas,
                request: &depth_request,
                plan: Plan::new(&policy),
                generation: &mut depth_limited,
                checker: &mut checker,
            };
            let fault = runner
                .coverage(&cases, &depth_target.region)
                .expect_err("one arm has a deeper left search");
            assert!(
                matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Depth,
                        ..
                    }
                ),
                "unexpected {fault:?}"
            );
            depth_outcomes.push((fault.kind, depth_limited.usage().work));
            assert_eq!(depth_limited.usage().work, 2);
            let mut one_below = Budget::new(Limits {
                work: 1,
                ..Limits::default()
            })?;
            let mut runner = Runner {
                cas: &mut fixture.cas,
                request: &request,
                plan: Plan::new(&policy),
                generation: &mut one_below,
                checker: &mut checker,
            };
            let fault = runner
                .coverage(&cases, &family.region)
                .expect_err("one below both subset entries");
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(one_below.usage().work, 0);
            let mut depth_one_below = Budget::new(Limits {
                work: 1,
                depth: 1,
                ..Limits::default()
            })?;
            let mut runner = Runner {
                cas: &mut fixture.cas,
                request: &depth_request,
                plan: Plan::new(&policy),
                generation: &mut depth_one_below,
                checker: &mut checker,
            };
            let fault = runner
                .coverage(&cases, &depth_target.region)
                .expect_err("one below depth arm entry");
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(depth_one_below.usage().work, 0);
        }
        assert_eq!(
            outcomes,
            [
                (FaultKind::Invalid(InvalidCode::UnknownTotality), 2),
                (FaultKind::Invalid(InvalidCode::UnknownTotality), 2)
            ]
        );
        assert_eq!(depth_outcomes[0], depth_outcomes[1]);
        assert_eq!(depth_outcomes[0].1, 2);
        Ok(())
    }

    fn guarded_region(
        fixture: &mut Fixture,
        family: &Family,
        kind: PredicateKind,
    ) -> TestResult<Family> {
        let predicate = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind,
                arguments: vec![reference(&fixture.real)],
            },
        )?;
        let base_region = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: family.parameters.clone(),
                },
                expression: RegionExpr::GuardTrue {
                    base: reference(&family.base_region),
                    predicate: reference(&predicate),
                },
            }),
        )?;
        let region = admit(
            &mut fixture.cas,
            Draft::FamilyRegion {
                region: RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Product {
                        coordinates: family.total.clone(),
                    },
                    expression: RegionExpr::GuardTrue {
                        base: reference(&family.region),
                        predicate: reference(&predicate),
                    },
                },
                lies_over: crate::solving::LiesOver {
                    family: reference(&family.handle),
                    stratum: reference(&base_region),
                },
            },
        )?;
        Ok(Family {
            parameters: family.parameters.clone(),
            base_region,
            handle: family.handle.clone(),
            region,
            total: family.total.clone(),
        })
    }
}
