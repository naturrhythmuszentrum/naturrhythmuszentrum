// SPDX-License-Identifier: AGPL-3.0-only
//! Untrusted finite proof plans shared by mathematical producers.

use std::collections::{BTreeMap, BTreeSet};

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, FaultKind, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, size};
use crate::model::{Operator, Sort};
use crate::number::Rational;
use crate::proof_model::{ApplicationDraft, Certificate, Statement};
use crate::rule::Primitive;
use crate::rule_check::mismatch;
use crate::scalar_model::{ProofStep, Relation, VerifiedWitness};

/// Producer bookkeeping location.
const AT: Location = Location::new("proof generation");

/// Ordered proposals, carrying no trusted mathematical status.
#[derive(Clone, Debug, Default)]
pub(crate) struct Plan {
    /// Child-before-parent untrusted steps.
    pub(crate) steps: Vec<ProofStep>,
}

impl Plan {
    /// Bound and append a proposal before any checker can accept it.
    pub(crate) fn push(&mut self, step: ProofStep, budget: &mut Budget) -> Result<u32, Fault> {
        let count = size(self.steps.len(), AT)?
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::ProofNodes, AT))?;
        budget.check(BudgetKind::ProofNodes, count, AT)?;
        let mut retained = 0_u64;
        for proposal in self.steps.iter().chain(std::iter::once(&step)) {
            if let Some(value) = &proposal.certificate {
                retained = retained
                    .checked_add(value.payload(budget)?)
                    .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
            }
        }
        let bytes = count
            .checked_mul(1024)
            .and_then(|n| n.checked_add(retained))
            .and_then(|n| n.checked_add(size(step.premises.len(), AT).ok()?.checked_mul(8)?))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.work(bytes, AT)?;
        if let Some(index) = self.steps.iter().position(|previous| *previous == step) {
            return u32::try_from(index).map_err(|_| Fault::capacity(BudgetKind::ProofNodes, AT));
        }
        let index = u32::try_from(self.steps.len())
            .map_err(|_| Fault::capacity(BudgetKind::ProofNodes, AT))?;
        self.steps
            .try_reserve(1)
            .map_err(|_| Fault::allocation(AT))?;
        self.steps.push(step);
        Ok(index)
    }

    /// Select exactly a final proof's dependency closure and remap all premise indices.
    pub(crate) fn selected(&self, root: u32, budget: &mut Budget) -> Result<Self, Fault> {
        let mut reached = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(index) = pending.pop() {
            budget.work(size(self.steps.len(), AT)?, AT)?;
            if !reached.insert(index) {
                continue;
            }
            let step = self.get(index)?;
            pending
                .try_reserve(step.premises.len())
                .map_err(|_| Fault::allocation(AT))?;
            for premise in &step.premises {
                if *premise >= index {
                    return Err(Fault::invalid(InvalidCode::Reference, AT));
                }
                pending.push(*premise);
            }
        }
        let mut result = Self::default();
        let mut positions = BTreeMap::new();
        for index in reached {
            let source = self.get(index)?;
            if let Some(value) = &source.certificate {
                let _bytes = value.payload(budget)?;
            }
            let mut step = source.clone();
            for premise in &mut step.premises {
                *premise = *positions
                    .get(premise)
                    .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?;
            }
            let position = result.push(step, budget)?;
            positions.insert(index, position);
        }
        Ok(result)
    }

    /// Read a checked finite local reference.
    pub(crate) fn get(&self, index: u32) -> Result<&ProofStep, Fault> {
        usize::try_from(index)
            .ok()
            .and_then(|index| self.steps.get(index))
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))
    }

    /// Independently reconstruct every proposal and seal only complete canonical evidence.
    pub(crate) fn check(
        &self,
        cas: &mut Cas,
        context: LogicalId,
        check_budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        let checked = (|| {
            let compiled = crate::proof_check::compile(cas, context, &self.steps, check_budget)?;
            cas.finish_proof(&compiled, check_budget)
        })();
        checked.map_err(replay_fault)
    }

    /// Keep native side conditions and provenance through independent scoped replay.
    pub(crate) fn verify_derivative(
        &self,
        cas: &mut Cas,
        context: LogicalId,
        checker: &mut Budget,
    ) -> Result<crate::proof_model::VerifiedWitness, Fault> {
        if !self.steps.iter().any(|step| {
            step.primitive.unary_chain() || step.primitive == Primitive::DifferentiateOpaque
        }) {
            let scalar = self.verify(cas, context, checker)?;
            return crate::proof_view::native_witness(cas, scalar, checker);
        }
        let context = cas.handle(context);
        let result = (|| {
            let drafts = self.lower(cas, &context, checker)?;
            let theorem = cas.check_proof(&context, &drafts, checker)?;
            let key = crate::wire_build::judgment_key(cas, theorem.judgment(), checker)?;
            let mut receiver = Cas::new(cas.limits.clone())?;
            let proof = receiver.inspect(&theorem.bytes, checker)?;
            let actual = crate::wire_build::judgment_key(&receiver, proof.judgment(), checker)?;
            if key != actual {
                return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
            }
            Ok(theorem)
        })();
        result.map_err(replay_fault)
    }

    /// Expand only selected dependencies. Native guards share child-before-parent indices.
    pub(crate) fn lower(
        &self,
        cas: &mut Cas,
        context: &crate::Handle,
        budget: &mut Budget,
    ) -> Result<Vec<ApplicationDraft>, Fault> {
        let mut drafts = Vec::new();
        let mut positions = Vec::new();
        let mut guards = BTreeMap::new();
        let frame = cas.checked(context, budget)?;
        for source in &self.steps {
            budget.work(1024, AT)?;
            let mut premises = Vec::new();
            for index in &source.premises {
                premises.push(
                    *positions
                        .get(usize::try_from(*index).map_err(|_| mismatch())?)
                        .ok_or_else(mismatch)?,
                );
            }
            if source.primitive == Primitive::DifferentiateOpaque {
                let Relation::Derivative { variable } = &source.relation else {
                    return Err(mismatch());
                };
                let fact = crate::opaque::assumption(
                    cas,
                    context,
                    cas.checked(&source.left, budget)?,
                    variable,
                    budget,
                )?
                .ok_or_else(mismatch)?;
                premises.push(next_index(&drafts, budget)?);
                drafts.push(fact);
            }
            if source.primitive.unary_chain() {
                let argument = crate::exp_log::operand(cas, &source.left, budget)?;
                if let Some(guard) = domain_chain(
                    cas,
                    context,
                    argument.clone(),
                    &mut drafts,
                    &mut guards,
                    budget,
                )? {
                    *premises.first_mut().ok_or_else(mismatch)? = guard;
                }
                if source.primitive == Primitive::DifferentiateLog {
                    premises.push(positive_index(
                        cas,
                        context,
                        &argument,
                        &mut drafts,
                        budget,
                    )?);
                }
            }
            let conclusion = crate::proof_view::scalar_statement(
                cas,
                frame,
                &source.relation,
                source.left.clone(),
                source.right.clone(),
                budget,
            )?;
            let certificate = if let Some(value) = &source.certificate {
                let payload = value.payload(budget)?;
                budget.work(payload, AT)?;
                Certificate::SquareFree(Box::new(value.clone()))
            } else if source.primitive == Primitive::Congruence {
                Certificate::Congruence(source.path.clone())
            } else {
                Certificate::None
            };
            positions.push(next_index(&drafts, budget)?);
            drafts.push(ApplicationDraft {
                rule: source.primitive,
                context: context.clone(),
                conclusion,
                premises,
                substitutions: source.substitutions.clone(),
                certificate,
            });
        }
        Ok(drafts)
    }

    /// A returned best result additionally survives fresh-store canonical byte replay.
    pub(crate) fn verify(
        &self,
        cas: &mut Cas,
        context: LogicalId,
        checker: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        let witness = self.check(cas, context, checker)?;
        cas.recheck_witness(&witness, checker)
            .map_err(replay_fault)?;
        Ok(witness)
    }
}

/// Bound the next native position before extending a selected proof.
fn next_index(drafts: &[ApplicationDraft], budget: &mut Budget) -> Result<u32, Fault> {
    let count = size(drafts.len(), AT)?.saturating_add(1);
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count.saturating_mul(2048),
        AT,
    )?;
    budget.work(count, AT)?;
    u32::try_from(drafts.len()).map_err(|_| mismatch())
}

/// Use the existing exact sign engine with the original admissible region.
fn positive_index(
    cas: &Cas,
    context: &crate::Handle,
    argument: &crate::Handle,
    drafts: &mut Vec<ApplicationDraft>,
    budget: &mut Budget,
) -> Result<u32, Fault> {
    if let Some(fact) = crate::exp_log::defined::assumption(cas, context, argument, budget)? {
        let index = next_index(drafts, budget)?;
        drafts.push(fact);
        return Ok(index);
    }
    let candidate = match crate::strict_sign::proposal(cas, context, argument, budget) {
        Ok(value) => value,
        Err(Fault {
            kind: FaultKind::Invalid(InvalidCode::StrictSignUnavailable),
            ..
        }) => {
            let term = cas
                .state
                .expression(cas.checked(argument, budget)?, budget)?;
            let code = if matches!(&term.operator, Operator::Rational(value) if value.is_zero()) {
                InvalidCode::RefutedDomain
            } else {
                InvalidCode::UnsupportedFragment
            };
            return Err(Fault::invalid(code, AT));
        }
        Err(fault) => return Err(fault),
    };
    let Statement::Solve(statement) = &candidate.conclusion else {
        return Err(mismatch());
    };
    let crate::solving::SolveStatement::RealSign(sign) = statement.as_ref() else {
        return Err(mismatch());
    };
    if sign.conclusion != crate::solving::RealSignConclusion::Positive {
        return Err(Fault::invalid(InvalidCode::RefutedDomain, AT));
    }
    let position = next_index(drafts, budget)?;
    drafts.push(candidate);
    Ok(position)
}

/// Share a totality spine only when its base has unconditional Real totality.
fn domain_chain(
    cas: &mut Cas,
    context: &crate::Handle,
    mut subject: crate::Handle,
    drafts: &mut Vec<ApplicationDraft>,
    guards: &mut BTreeMap<LogicalId, u32>,
    budget: &mut Budget,
) -> Result<Option<u32>, Fault> {
    let mut pending = Vec::new();
    let cached = loop {
        budget.work(size(guards.len(), AT)?.saturating_add(1), AT)?;
        let id = cas.checked(&subject, budget)?;
        let expression = cas.state.expression(id, budget)?;
        let law = crate::exp_log::law(&expression.operator);
        if law.is_none() && !matches!(expression.operator, Operator::Sine | Operator::Cosine) {
            if pending.is_empty()
                || !matches!(
                    expression.operator,
                    Operator::Free(_) | Operator::Rational(_) | Operator::Constant(_)
                )
            {
                return Ok(None);
            }
            break None;
        }
        if let Some(index) = guards.get(&id) {
            if pending.is_empty() {
                return Ok(Some(*index));
            }
            break Some(*index);
        }
        let child = crate::exp_log::operand(cas, &subject, budget)?;
        pending.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        pending.push((subject, law.unwrap_or(Primitive::TrigDefined)));
        subject = child;
    };
    let region = cas.admissible_region(context, budget)?;
    let mut index = if let Some(position) = cached {
        position
    } else {
        let mut draft = ApplicationDraft {
            rule: Primitive::CaseDomain,
            context: context.clone(),
            conclusion: Statement::DefinedDomain {
                function: subject,
                domain: region.clone(),
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        };
        let facts = match crate::case_check::reconstruct(cas, &draft, &[], budget) {
            Ok((facts, _)) => facts,
            Err(Fault {
                kind: FaultKind::Invalid(InvalidCode::UnsupportedFragment),
                ..
            }) => return Ok(None),
            Err(fault) => return Err(fault),
        };
        draft.certificate = Certificate::Cases(Box::new(facts));
        let index = next_index(drafts, budget)?;
        drafts.push(draft);
        index
    };
    for (function, rule) in pending.into_iter().rev() {
        let mut premises = vec![index];
        if rule == Primitive::LogDefined {
            let argument = crate::exp_log::operand(cas, &function, budget)?;
            premises.push(positive_index(cas, context, &argument, drafts, budget)?);
        }
        let predicate = crate::trig::defined::predicate(cas, &function, budget)?;
        index = next_index(drafts, budget)?;
        drafts.push(ApplicationDraft {
            rule,
            context: context.clone(),
            conclusion: Statement::PredicateFact {
                region: region.clone(),
                predicate,
            },
            premises,
            substitutions: Vec::new(),
            certificate: Certificate::None,
        });
        guards.insert(function.logical_id(), index);
    }
    Ok(Some(index))
}

/// Make an untrusted inference with closed endpoints and ordered earlier premises.
pub(crate) fn step(
    cas: &Cas,
    primitive: Primitive,
    relation: Relation,
    left: LogicalId,
    right: LogicalId,
    premises: Vec<u32>,
) -> ProofStep {
    ProofStep {
        primitive,
        relation,
        left: cas.handle(left),
        right: cas.handle(right),
        premises,
        path: Vec::new(),
        substitutions: Vec::new(),
        certificate: None,
    }
}

/// Retain a closed scalar expression using the source term's exact context and sort.
pub(crate) fn term(
    cas: &mut Cas,
    model: LogicalId,
    operator: Operator,
    operands: &[LogicalId],
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    let source = cas.state.expression(model, budget)?;
    if !source.scope.is_empty() {
        return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
    }
    let context = source.header;
    let sort: Sort = source.sort.clone();
    cas.generated(context, operator, sort, operands, budget)
}

/// Construct an exact small integer in the same scalar context.
pub(crate) fn integer(
    cas: &mut Cas,
    model: LogicalId,
    value: i64,
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    let rational = Rational::from_ratio(value, 1, budget)?;
    term(cas, model, Operator::Rational(rational), &[], budget)
}

/// The service checker has an independent work ledger, reported under its own resource name.
pub(crate) fn replay_fault(mut fault: Fault) -> Fault {
    if let crate::error::FaultKind::Exhausted { budget: kind, .. } = &mut fault.kind
        && *kind == BudgetKind::Work
    {
        *kind = BudgetKind::ReplayWork;
    }
    fault
}
