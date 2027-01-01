// SPDX-License-Identifier: AGPL-3.0-only
//! Atomic proof admission and independent canonical replay.

use std::collections::BTreeSet;

use crate::budget::{Budget, BudgetKind};
use crate::conditions::{Conditions, IndexedConditions, Obligation};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, size};
use crate::proof_model::{ApplicationDraft, Certificate};
use crate::rule::Primitive;
use crate::rule_check::{mismatch, premise};
use crate::scalar_model::{
    CheckedStep, Claim, Compiled, Guard, ProofStep, Relation, VerifiedWitness,
};
use crate::substitution::Substitution;

/// Static location for proof transactions.
const AT: Location = Location::new("proof admission");

/// Measure one scalar input through borrowed fields, before any variable-length clone.
fn measure_fields(
    cas: &Cas,
    relation: &Relation,
    premises: &[u32],
    path: &[u32],
    substitutions: &[Substitution],
    certificate: Option<&crate::multiplicity::SquareFreeCertificate>,
    budget: &mut Budget,
) -> Result<u64, Fault> {
    budget.check(BudgetKind::ProofNodes, size(premises.len(), AT)?, AT)?;
    budget.check(BudgetKind::Depth, size(path.len(), AT)?, AT)?;
    budget.check(BudgetKind::Vertices, size(substitutions.len(), AT)?, AT)?;
    if let Relation::Jacobian { variables } = relation {
        budget.check(
            BudgetKind::PolynomialVariables,
            size(variables.len(), AT)?,
            AT,
        )?;
    }
    let certificate_bytes = match certificate {
        Some(value) => value.payload(budget)?,
        None => 0,
    };
    let mut out = crate::encoding::Encoder::new(budget, AT);
    crate::wire::encode_relation(relation, &mut out)?;
    if let Some(value) = certificate {
        value.encode(&mut out)?;
    }
    out.count(premises.len())?;
    for index in premises {
        crate::wire::index(*index, &mut out)?;
    }
    out.count(path.len())?;
    for index in path {
        crate::wire::index(*index, &mut out)?;
    }
    let mut previous: Option<&str> = None;
    out.count(substitutions.len())?;
    for substitution in substitutions {
        if previous.is_some_and(|key| key >= substitution.key.as_str()) {
            return Err(mismatch());
        }
        previous = Some(&substitution.key);
        out.name(&substitution.key)?;
        let id = cas.checked(&substitution.replacement, out.budget())?;
        crate::graph::encode_id(id, &mut out)?;
    }
    size(out.finish().len(), AT)?
        .checked_add(512)
        .and_then(|n| n.checked_add(certificate_bytes))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
}

/// Check the same aggregate payload envelope after measuring every borrowed step.
fn finish_input_measurement(cas: &Cas, total: u64, budget: &mut Budget) -> Result<(), Fault> {
    let peak = total
        .checked_mul(4)
        .and_then(|n| n.checked_add(cas.counts().payload_bytes))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, peak, AT)?;
    budget.work(total, AT)
}

/// Measure all caller-owned collections before cloning proof payloads or reserving stacks.
fn measure_input(cas: &Cas, steps: &[ProofStep], budget: &mut Budget) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        budget.check(BudgetKind::ProofNodes, size(steps.len(), AT)?, AT)?;
        let mut total = 0_u64;
        for step in steps {
            total = total
                .checked_add(measure_fields(
                    cas,
                    &step.relation,
                    &step.premises,
                    &step.path,
                    &step.substitutions,
                    step.certificate.as_ref(),
                    budget,
                )?)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        }
        finish_input_measurement(cas, total, budget)
    })
}

/// Measure scalar draft fields once before their variable-length payloads are cloned.
pub(crate) fn measure_drafts(
    cas: &Cas,
    steps: &[ApplicationDraft],
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        budget.check(BudgetKind::ProofNodes, size(steps.len(), AT)?, AT)?;
        let mut total = 0_u64;
        for step in steps {
            let (relation, _, _) =
                crate::proof_view::scalar_parts(cas, &step.context, &step.conclusion, budget)?;
            let path: &[_] = match &step.certificate {
                Certificate::Congruence(path) => path,
                _ => &[],
            };
            let certificate = match &step.certificate {
                Certificate::SquareFree(value) => Some(value.as_ref()),
                _ => None,
            };
            total = total
                .checked_add(measure_fields(
                    cas,
                    &relation,
                    &step.premises,
                    path,
                    &step.substitutions,
                    certificate,
                    budget,
                )?)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        }
        finish_input_measurement(cas, total, budget)
    })
}

/// Check references, types and complete premise reachability before mathematical work.
fn preflight(
    cas: &Cas,
    context: LogicalId,
    steps: &[ProofStep],
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.check(BudgetKind::ProofNodes, size(steps.len(), AT)?, AT)?;
    let final_index = steps.len().checked_sub(1).ok_or_else(mismatch)?;
    let mut reached = BTreeSet::new();
    let mut pending = vec![final_index];
    while let Some(index) = pending.pop() {
        budget.work_lazy(
            || {
                size(reached.len(), AT)?
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
            },
            AT,
        )?;
        if !reached.insert(index) {
            continue;
        }
        let step = steps.get(index).ok_or_else(mismatch)?;
        pending
            .try_reserve(step.premises.len())
            .map_err(|_| Fault::allocation(AT))?;
        for previous in &step.premises {
            let previous = usize::try_from(*previous).map_err(|_| mismatch())?;
            if previous >= index {
                return Err(mismatch());
            }
            pending.push(previous);
        }
        preflight_step(cas, context, step, budget)?;
    }
    if reached.len() == steps.len() {
        Ok(())
    } else {
        Err(mismatch())
    }
}

/// Validate one scalar schema shape equally for direct admission and wire replay.
pub(crate) fn preflight_step(
    cas: &Cas,
    context: LogicalId,
    step: &ProofStep,
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        // Regularity is available only through the scoped predicate checker.
        if step.primitive == Primitive::DifferentiateOpaque {
            return Err(mismatch());
        }
        if (step.primitive != Primitive::Congruence && !step.path.is_empty())
            || (step.primitive != Primitive::Substitute && !step.substitutions.is_empty())
            || (step.primitive == Primitive::SquareFree) != step.certificate.is_some()
        {
            return Err(mismatch());
        }
        let left = cas
            .state
            .expression(cas.checked(&step.left, budget)?, budget)?;
        let right = cas
            .state
            .expression(cas.checked(&step.right, budget)?, budget)?;
        if left.space.is_some() || right.space.is_some() {
            return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
        }
        for term in [left, right] {
            crate::rule_check::prepay_shape(term, budget)?;
            budget.check(BudgetKind::Depth, term.depth, AT)?;
            budget.check(BudgetKind::Depth, size(term.scope.len(), AT)?, AT)?;
            budget.check(BudgetKind::PeakExpressionSize, term.unfolded, AT)?;
        }
        let context_header = cas.state.context(context, budget)?.header_id;
        if left.scope != right.scope
            || !crate::header::embeds(&cas.state, left.header, context_header, budget)?
            || !crate::header::embeds(&cas.state, right.header, context_header, budget)?
            || (step.primitive != Primitive::Jacobian && left.sort != right.sort)
        {
            return Err(Fault::invalid(InvalidCode::Sort, AT));
        }
        budget.check(BudgetKind::Depth, size(step.path.len(), AT)?, AT)?;
        Ok(())
    })
}

/// Compile every schema without consulting prior proof vertices or a search cache.
pub(crate) fn compile(
    cas: &mut Cas,
    context: LogicalId,
    steps: &[ProofStep],
    budget: &mut Budget,
) -> Result<Compiled, Fault> {
    compile_with_measurement(cas, context, steps, budget, true)
}

/// Compile scalar drafts whose complete borrowed input was already measured.
pub(crate) fn compile_measured(
    cas: &mut Cas,
    context: LogicalId,
    steps: &[ProofStep],
    budget: &mut Budget,
) -> Result<Compiled, Fault> {
    compile_with_measurement(cas, context, steps, budget, false)
}

/// Keep all schema and publication checks identical across both entry routes.
fn compile_with_measurement(
    cas: &mut Cas,
    context: LogicalId,
    steps: &[ProofStep],
    budget: &mut Budget,
    measure: bool,
) -> Result<Compiled, Fault> {
    if measure {
        measure_input(cas, steps, budget)?;
    }
    preflight(cas, context, steps, budget)?;
    let mut result = Compiled {
        steps: Vec::new(),
        premises: Vec::new(),
    };
    result
        .steps
        .try_reserve_exact(steps.len())
        .map_err(|_| Fault::allocation(AT))?;
    result
        .premises
        .try_reserve_exact(steps.len())
        .map_err(|_| Fault::allocation(AT))?;
    let mut pending = 0_u64;
    for step in steps {
        let retained = cas
            .counts()
            .payload_bytes
            .checked_add(pending)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        // Scalar-only graphs have no authenticated strict-sign slot.
        if step.primitive == Primitive::DifferentiateLog {
            return Err(mismatch());
        }
        let previous = budget.reserve_temporary(retained, AT)?;
        let checked = compile_step(cas, context, step, &result.steps, budget);
        budget.restore_limits(previous);
        let checked = checked?;
        pending = pending
            .checked_add(crate::proof_storage::pending_bytes(
                &checked,
                step.premises.len(),
                budget,
            )?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let peak = cas
            .counts()
            .payload_bytes
            .checked_add(pending)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, peak, AT)?;
        result.steps.push(checked);
        result.premises.push(step.premises.clone());
    }
    Ok(result)
}

/// Reconstruct one judgment after every ordered premise has been checked.
pub(crate) fn compile_step(
    cas: &mut Cas,
    context: LogicalId,
    step: &ProofStep,
    earlier: &[CheckedStep],
    budget: &mut Budget,
) -> Result<CheckedStep, Fault> {
    compile_step_with_measurement(cas, context, step, earlier, budget, true)
}

/// Reconstruct one step whose borrowed draft was measured before scalar conversion.
pub(crate) fn compile_step_measured(
    cas: &mut Cas,
    context: LogicalId,
    step: &ProofStep,
    earlier: &[CheckedStep],
    budget: &mut Budget,
) -> Result<CheckedStep, Fault> {
    compile_step_with_measurement(cas, context, step, earlier, budget, false)
}

/// Only checked derivative and Jacobian premises may discharge a unary endpoint.
fn derivative_settles(
    step: &ProofStep,
    earlier: &[CheckedStep],
    guard: &Obligation<LogicalId>,
    ledger: &mut Budget,
) -> Result<bool, Fault> {
    for index in 0..step.premises.len() {
        ledger.work(1, AT)?;
        let previous = premise(step, earlier, index)?;
        if matches!(
            previous.relation,
            Relation::Derivative { .. } | Relation::Jacobian { .. }
        ) && previous.conditions.settles(guard, ledger)?
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Record only subject totality and, for circular functions, the new factor.
fn unary_endpoints(
    cas: &Cas,
    step: &ProofStep,
    earlier: &[CheckedStep],
    conditions: &mut Conditions,
    budget: &mut Budget,
) -> Result<Option<LogicalId>, Fault> {
    if !step.primitive.unary_chain() {
        return Ok(None);
    }
    let left = cas.checked(&step.left, budget)?;
    conditions.retain_total(left, budget)?;
    if matches!(
        step.primitive,
        Primitive::DifferentiateSin | Primitive::DifferentiateCos
    ) {
        let subject = premise(step, earlier, 0)?.left;
        let right = cas.checked(&step.right, budget)?;
        let output = crate::trig::defined::chain_output(cas, left, right, subject, budget)?;
        conditions.retain_total(output, budget)?;
        return Ok(Some(output));
    }
    Ok(Some(left))
}

/// Share step checking while allowing a borrowed draft to supply its measurement.
fn compile_step_with_measurement(
    cas: &mut Cas,
    context: LogicalId,
    step: &ProofStep,
    earlier: &[CheckedStep],
    budget: &mut Budget,
    measure: bool,
) -> Result<CheckedStep, Fault> {
    crate::work_observation::observe!(budget, AT, {
        crate::context::require_closed(&cas.state, context, budget)?;
        if measure {
            measure_input(cas, std::slice::from_ref(step), budget)?;
        }
        preflight_step(cas, context, step, budget)?;
        budget.work(1, AT)?;
        if matches!(step.relation, Relation::SquareFree { .. })
            && step.primitive != Primitive::SquareFree
        {
            return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
        }
        let mut conditions = Conditions::default();
        let mut depth = 1_u64;
        let mut cost = step.primitive.specification().weight;
        for (position, _) in step.premises.iter().enumerate() {
            let previous = premise(step, earlier, position)?;
            let mut out = crate::encoding::Encoder::new(budget, AT);
            crate::wire::encode_relation(&previous.relation, &mut out)?;
            let bytes = size(out.finish().len(), AT)?;
            budget.work(bytes, AT)?;
            depth = depth.max(
                previous
                    .depth
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Depth, AT))?,
            );
            if step.primitive == Primitive::Transitivity {
                cost = cost
                    .checked_add(previous.cost)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Transitions, AT))?;
            }
            if step.primitive != Primitive::Substitute {
                conditions.extend(&previous.conditions, budget)?;
            }
        }
        budget.check(BudgetKind::Depth, depth, AT)?;
        let left = cas.checked(&step.left, budget)?;
        let right = cas.checked(&step.right, budget)?;
        let affine = step.primitive == Primitive::Jets
            && crate::readings::check::applicable(&cas.state, left, right, budget)?;
        // The affine checker traverses every original source in its closed, total grammar.
        if !affine {
            let source = IndexedConditions {
                state: &cas.state,
                context,
            };
            let chain = unary_endpoints(cas, step, earlier, &mut conditions, budget)?;
            // Consult the original premise frames only at unary endpoints. A closed
            // equality may have used a local guard that cannot discharge this walk.
            let settled = |guard: &Obligation<_>, ledger: &mut Budget| {
                if guard.kind == crate::conditions::GuardKind::NonZero {
                    if step.primitive == Primitive::DifferentiateLog
                        && guard.term == premise(step, earlier, 0)?.left
                    {
                        return Ok(true);
                    }
                    return Ok(chain.is_some() && derivative_settles(step, earlier, guard, ledger)?);
                }
                if chain.is_some_and(|output| guard.term == left || guard.term == output) {
                    return Ok(true);
                }
                derivative_settles(step, earlier, guard, ledger)
            };
            conditions.endpoint_impl(&source, left, &settled, None, budget)?;
            conditions.endpoint_impl(&source, right, &settled, None, budget)?;
        }
        if step.primitive == Primitive::Substitute {
            substitute(cas, context, step, earlier, &mut conditions, budget)?;
        } else if step.primitive == Primitive::SquareFree {
            crate::square_free_check::check(cas, context, step, budget)?;
        } else if step.relation == Relation::EqualOnDomain {
            crate::rule_check::equality(cas, step, earlier, context, budget)?;
        } else {
            crate::derivative_check::check(cas, step, earlier, context, budget)?;
        }
        let mut substitutions = Vec::new();
        substitutions
            .try_reserve_exact(step.substitutions.len())
            .map_err(|_| Fault::allocation(AT))?;
        for substitution in &step.substitutions {
            substitutions.push((
                substitution.key.clone(),
                cas.checked(&substitution.replacement, budget)?,
            ));
        }
        Ok(CheckedStep {
            primitive: step.primitive,
            relation: step.relation.clone(),
            context,
            left,
            right,
            premises: Vec::new(),
            path: step.path.clone(),
            substitutions,
            certificate: step.certificate.clone(),
            conditions,
            depth,
            cost,
        })
    })
}

/// Substitute the theorem and every primitive requirement, including formerly assumed guards.
fn substitute(
    cas: &mut Cas,
    context: LogicalId,
    step: &ProofStep,
    earlier: &[CheckedStep],
    conditions: &mut Conditions,
    budget: &mut Budget,
) -> Result<(), Fault> {
    if step.relation != Relation::EqualOnDomain || step.premises.len() != 1 {
        return Err(mismatch());
    }
    let previous = premise(step, earlier, 0)?;
    if previous.relation != Relation::EqualOnDomain {
        return Err(mismatch());
    }
    let left = cas.substitute(&cas.handle(previous.left), &step.substitutions, budget)?;
    let right = cas.substitute(&cas.handle(previous.right), &step.substitutions, budget)?;
    if left != step.left || right != step.right {
        return Err(mismatch());
    }
    for required in &previous.conditions.requirements {
        let term = cas.substitute(&cas.handle(required.term), &step.substitutions, budget)?;
        let id = cas.checked(&term, budget)?;
        let source = IndexedConditions {
            state: &cas.state,
            context,
        };
        conditions.endpoint_with(&source, id, budget)?;
        conditions.require_with(
            &source,
            Obligation {
                kind: required.kind,
                term: id,
            },
            budget,
        )?;
    }
    Ok(())
}

/// Form the public claim after all rule and condition checks succeed.
pub(crate) fn claim(cas: &Cas, step: &CheckedStep, budget: &mut Budget) -> Result<Claim, Fault> {
    claim_with_charge(cas, step, budget, true)
}

/// Candidate view of the same validated claim under the enclosing discovery prepayment.
pub(crate) fn claim_with_charge(
    cas: &Cas,
    step: &CheckedStep,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Claim, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut out = crate::encoding::Encoder::new(budget, AT);
        if !charge_work {
            out = out.for_discovery();
        }
        crate::wire::encode_relation(&step.relation, &mut out)?;
        let bytes = size(out.finish().len(), AT)?;
        if charge_work {
            budget.work(bytes, AT)?;
        }
        let mut residuals = Vec::new();
        residuals
            .try_reserve_exact(step.conditions.residuals.len())
            .map_err(|_| Fault::allocation(AT))?;
        for condition in &step.conditions.residuals {
            residuals.push(Guard {
                kind: condition.kind,
                term: cas.handle(condition.term),
            });
        }
        Ok(Claim {
            context: cas.handle(step.context),
            relation: step.relation.clone(),
            left: cas.handle(step.left),
            right: cas.handle(step.right),
            residuals,
        })
    })
}

/// Keep the whole replay transaction inside its separate allowance, including claim comparison.
pub(crate) fn replay_budget<T>(
    budget: &mut Budget,
    operation: impl FnOnce(&mut Budget) -> Result<T, Fault>,
) -> Result<T, Fault> {
    if budget.work_prepaid() {
        return operation(budget);
    }
    let initial = budget.usage().work;
    let previous = budget.restrict_replay()?;
    let limited_by_replay = budget.limits().work < previous.work;
    let allowance = previous.replay_work;
    let result = operation(budget);
    budget.restore_limits(previous);
    result.map_err(|fault| {
        if limited_by_replay
            && let crate::error::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                needed,
                ..
            } = fault.kind
        {
            return Fault::exhausted(
                BudgetKind::ReplayWork,
                allowance,
                needed.checked_sub(initial).unwrap_or(u64::MAX),
                fault.location,
            );
        }
        fault
    })
}

impl Cas {
    /// Intersect permanent storage ceilings for the complete proof transaction.
    pub(crate) fn proof_limits<T>(
        &mut self,
        budget: &mut Budget,
        operation: impl FnOnce(&mut Self, &mut Budget) -> Result<T, Fault>,
    ) -> Result<T, Fault> {
        let previous = budget.restrict_storage(&self.limits);
        let result = operation(self, budget);
        budget.restore_limits(previous);
        result
    }

    /// Seal only after complete canonical encoding and checked graph publication.
    pub(crate) fn finish_proof(
        &mut self,
        compiled: &Compiled,
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        let final_step = compiled.steps.last().ok_or_else(mismatch)?;
        let claim = claim(self, final_step, budget)?;
        let mut hypotheses = Vec::new();
        hypotheses
            .try_reserve_exact(final_step.conditions.hypotheses.len())
            .map_err(|_| Fault::allocation(AT))?;
        hypotheses.extend(final_step.conditions.hypotheses.iter().cloned());
        let proof = self.publish_proof(compiled, budget)?;
        let bytes = crate::wire::encode(self, proof.logical_id(), budget)?;
        Ok(VerifiedWitness {
            proof,
            claim,
            hypotheses,
            bytes,
        })
    }

    /// Expand a shortcut candidate by replaying its complete bytes in an independent empty store.
    pub(crate) fn recheck_witness(
        &self,
        witness: &VerifiedWitness,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        self.checked(&witness.proof, budget)?;
        let expected = crate::wire::claim_key(self, &witness.claim, budget)?;
        let mut fresh = Self::new(self.limits.clone())?;
        let replayed = fresh.inspect(&witness.bytes, budget)?;
        let actual_claim = crate::proof_view::scalar_claim(&fresh, &replayed.judgment, budget)?;
        let actual = crate::wire::claim_key(&fresh, &actual_claim, budget)?;
        if expected == actual {
            Ok(())
        } else {
            Err(Fault::invalid(InvalidCode::EndpointMismatch, AT))
        }
    }
}
