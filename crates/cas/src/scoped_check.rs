// SPDX-License-Identifier: AGPL-3.0-only
//! Transactional typed primitive checking and sealed public witnesses.

use std::collections::BTreeSet;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Edge, Handle, Vertex, size};
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, Judgment, ScopedConditions, Statement,
    VerifiedWitness,
};
use crate::rule::Primitive;

/// Static location for typed proof checking.
const AT: Location = Location::new("typed proof admission");

/// A statement cannot gain authority from an ill-formed application.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// Check backward references and complete root reachability before any publication.
fn preflight(cas: &Cas, steps: &[ApplicationDraft], budget: &mut Budget) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        budget.check(BudgetKind::ProofNodes, size(steps.len(), AT)?, AT)?;
        let root = steps.len().checked_sub(1).ok_or_else(invalid)?;
        let mut reached = BTreeSet::new();
        let mut pending = vec![root];
        while let Some(index) = pending.pop() {
            budget.work(size(steps.len(), AT)?, AT)?;
            if !reached.insert(index) {
                continue;
            }
            let step = steps.get(index).ok_or_else(invalid)?;
            if let Statement::Series(value) = &step.conclusion {
                crate::series::check::precision(cas, value, budget)?;
            }
            if let Statement::Series(value) = &step.conclusion
                && matches!(
                    value.as_ref(),
                    crate::series::SeriesStatement::Reciprocal { .. }
                        | crate::series::SeriesStatement::Source(_)
                        | crate::series::SeriesStatement::EvaluatedResidual { .. }
                )
                && step.premises.len() != crate::series::check::premise_count(cas, value, budget)?
            {
                return Err(invalid());
            }
            if !step.rule.specification().available {
                return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
            }
            crate::proof_view::measure(cas, step, budget)?;
            pending
                .try_reserve(step.premises.len())
                .map_err(|_| Fault::allocation(AT))?;
            for previous in &step.premises {
                let previous = usize::try_from(*previous).map_err(|_| invalid())?;
                if previous >= index {
                    return Err(invalid());
                }
                pending.push(previous);
            }
        }
        if reached.len() != steps.len() {
            return Err(invalid());
        }
        Ok(())
    })
}

/// Own the complete premise inventory until the checked step has been published.
pub(crate) fn check_supplied(
    cas: &mut Cas,
    step: &ApplicationDraft,
    proofs: &[Handle],
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    crate::proof_view::premise_arity(
        cas,
        step.rule,
        &step.conclusion,
        step.premises.len(),
        budget,
        AT,
    )?;
    let mut ids = Vec::new();
    ids.try_reserve_exact(step.premises.len())
        .map_err(|_| Fault::allocation(AT))?;
    for index in &step.premises {
        let proof = proofs
            .get(usize::try_from(*index).map_err(|_| invalid())?)
            .ok_or_else(invalid)?;
        ids.push(cas.checked(proof, budget)?);
    }
    if let Statement::Series(value) = &step.conclusion
        && let crate::series::SeriesStatement::Source(value) = value.as_ref()
    {
        let proofs: Vec<_> = ids.iter().map(|id| cas.handle(*id)).collect();
        crate::series::source::preflight_slots(cas, value.clause, &proofs, budget)?;
    }
    let bytes = crate::proof_view::premises_bytes(cas, &ids, budget, AT)?;
    budget.with_retained_payload(bytes, AT, |budget| {
        let mut premises = Vec::new();
        premises
            .try_reserve_exact(ids.len())
            .map_err(|_| Fault::allocation(AT))?;
        for id in &ids {
            premises.push(crate::proof_view::application(cas, *id, budget)?);
        }
        let mut application = check_application(cas, step, &premises, budget)?;
        application.premises = ids;
        cas.publish_scoped(application, budget)
    })
}

/// Validate native slots before projecting the scalar formula. Native guards
/// stay in the scoped condition union even when the child proves totality too.
fn chain_sources(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<(), Fault> {
    use crate::proof_model::SemanticPremise;
    use crate::scalar_model::ScalarPremise;

    let Statement::DerivativeOn {
        function,
        coordinate,
        ..
    } = &draft.conclusion
    else {
        return Err(invalid());
    };
    let logarithm = draft.rule == Primitive::DifferentiateLog;
    if premises.len() != ScalarPremise::CHAIN.len() + usize::from(logarithm) {
        return Err(invalid());
    }
    let subject = crate::exp_log::operand(cas, function, budget)?;
    if logarithm {
        let sign = premises.last().ok_or_else(invalid)?;
        crate::exp_log::defined::positive(cas, draft, sign, &subject, budget)?;
    }
    for (role, source) in ScalarPremise::CHAIN.into_iter().zip(premises) {
        crate::proof_view::semantic_premise(
            cas,
            draft.rule.specification().version,
            source,
            &draft.context,
            &subject,
            SemanticPremise::Scalar(role, coordinate),
            budget,
        )?;
    }
    Ok(())
}

/// Preserve native conditions while using the existing exact scalar schema calculation.
fn scalar(
    cas: &mut Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<(ScopedConditions, crate::scalar_model::CheckedStep), Fault> {
    let context = cas.checked(&draft.context, budget)?;
    let measured_draft = budget.work_prepaid();
    if measured_draft {
        crate::proof_check::measure_drafts(cas, std::slice::from_ref(draft), budget)?;
    }
    let mut step = crate::proof_view::scalar_step(cas, draft, budget)?;
    if draft.rule == Primitive::Substitute {
        for previous in premises {
            for used in &previous.conditions.hypotheses {
                if cas
                    .state
                    .context(cas.checked(&used.context, budget)?, budget)?
                    .parent
                    .is_some()
                {
                    return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
                }
            }
        }
    }
    if draft.rule.unary_chain() {
        chain_sources(cas, draft, premises, budget)?;
        // The native sign projection is checked above and merged below.
        step.premises.truncate(3);
    }
    let mut earlier = Vec::new();
    earlier
        .try_reserve_exact(premises.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (index, previous) in premises.iter().enumerate() {
        if previous.judgment.context != draft.context {
            return Err(invalid());
        }
        if draft.rule == Primitive::DifferentiateLog && index == 3 {
            continue;
        }
        // A native domain fact has no scalar endpoints. The checked regularity
        // source independently entails the same guard for scalar replay.
        let previous = if draft.rule.unary_chain()
            && index == 0
            && !matches!(previous.judgment.statement, Statement::DerivativeOn { .. })
        {
            premises.get(1).ok_or_else(invalid)?
        } else {
            previous
        };
        earlier.push(crate::proof_view::scalar_application(
            cas, previous, budget,
        )?);
        let slot = step.premises.get_mut(index).ok_or_else(invalid)?;
        *slot = u32::try_from(index).map_err(|_| invalid())?;
    }
    let checked = if measured_draft {
        crate::proof_check::compile_step_measured(cas, context, &step, &earlier, budget)?
    } else {
        crate::proof_check::compile_step(cas, context, &step, &earlier, budget)?
    };
    let mut result = crate::proof_view::scalar_conditions(cas, &checked, budget)?;
    if draft.rule != Primitive::Substitute {
        for previous in premises {
            crate::statement::merge(cas, &mut result, &previous.conditions, budget)?;
        }
    }
    Ok((result, checked))
}

/// Dispatch each closed native family while keeping scalar projection explicit.
#[expect(
    clippy::too_many_lines,
    reason = "The closed primitive dispatcher keeps every registered checker visible together"
)]
fn rule_conditions(
    cas: &mut Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
    defined_total_owner: crate::defined_total::Owner,
) -> Result<(ScopedConditions, Option<crate::scalar_model::CheckedStep>), Fault> {
    let mut scalar_view = None;
    let conditions = match draft.rule {
        Primitive::DifferentiateOpaque => {
            let checked = crate::opaque::check(cas, draft, premises, budget)?;
            let mut result = crate::proof_view::scalar_conditions(cas, &checked, budget)?;
            crate::statement::merge(cas, &mut result, &premises[0].conditions, budget)?;
            scalar_view = Some(checked);
            result
        }
        Primitive::ChainStep => {
            let (conditions, checked) = crate::chain_step::check(cas, draft, premises, budget)?;
            scalar_view = Some(checked);
            conditions
        }
        Primitive::IntegerEuclideanDivision => {
            crate::integer_check::division(cas, draft, premises, budget)?
        }
        Primitive::IntegerResidueWitness => {
            crate::integer_check::witness(cas, draft, premises, budget)?
        }
        Primitive::IntegerResidueCover => {
            crate::integer_check::cover(cas, draft, premises, budget)?
        }
        Primitive::IntegerAffine => crate::integer_check::affine(cas, draft, premises, budget)?,
        Primitive::IntegerResidueTransport => {
            crate::integer_transport::check(cas, draft, premises, budget)?
        }
        Primitive::SeriesTruncate
        | Primitive::SeriesAdd
        | Primitive::SeriesScale
        | Primitive::SeriesDerive
        | Primitive::SeriesSource
        | Primitive::SeriesIntegrate
        | Primitive::SeriesReciprocal
        | Primitive::SeriesMul
        | Primitive::SeriesResidual
        | Primitive::SeriesCompose
        | Primitive::SeriesCoefficient => {
            crate::series::check::check(cas, draft, premises, budget)?
        }
        Primitive::SinOdd | Primitive::CosEven | Primitive::AtanOdd => {
            crate::trig::parity::check(cas, draft, premises, budget)?
        }
        Primitive::DefinedTotal => {
            crate::defined_total::check(cas, draft, premises, budget, defined_total_owner)?
        }
        Primitive::ExpDefined | Primitive::LogDefined | Primitive::TrigDefined => {
            crate::trig::defined::check(cas, draft, premises, budget)?
        }
        Primitive::TrigJoint => crate::trig::joint::check(cas, draft, premises, budget)?,
        Primitive::TrigSupport => crate::trig::support::check(cas, draft, premises, budget)?,
        Primitive::TrigPhaseArgument => {
            crate::trig::phase::argument::check(cas, draft, premises, budget)?
        }
        Primitive::TrigReduction => crate::trig::reduction::check(cas, draft, premises, budget)?,
        Primitive::HalfPiWitness => crate::trig::check(cas, draft, premises, budget)?,
        Primitive::SymbolicHalfPi => {
            crate::trig::symbolic::check_half_pi(cas, draft, premises, budget)?
        }
        Primitive::TrigQuadrantFixed | Primitive::TrigQuadrantCover | Primitive::TrigPeriodic => {
            crate::trig::symbolic::check_quadrant(cas, draft, premises, budget)?
        }
        Primitive::SinHalfPi | Primitive::CosHalfPi | Primitive::AtanZero | Primitive::AtanOne => {
            crate::trig::value_check(cas, draft, premises, budget)?
        }
        Primitive::Solve(_) => crate::solving::check(cas, draft, premises, budget)?,
        Primitive::LimitCaseRestrict | Primitive::SeriesCaseRestrict => {
            crate::germ_check::check(cas, draft, premises, budget)?
        }
        Primitive::IntegralCaseSplit | Primitive::SumCaseSplit => {
            crate::split_check::check(cas, draft, premises, budget)?
        }
        Primitive::DistAffinePullback
        | Primitive::DistSimpleZeroPullback
        | Primitive::DistPrimitiveUnique
        | Primitive::DistRegular
        | Primitive::DistAe
        | Primitive::DistLinear
        | Primitive::DistDerivative
        | Primitive::DistDeltaPair
        | Primitive::DistSmooth
        | Primitive::DistDeltaMultiply
        | Primitive::DistSupportAction
        | Primitive::DistJump => crate::distribution_check::check(cas, draft, premises, budget)?,
        Primitive::JetPolynomial | Primitive::CaseInterior | Primitive::CaseBoundary => {
            crate::boundary_check::check(cas, draft, premises, budget)?
        }
        Primitive::CaseSelect
            if matches!(
                &draft.conclusion,
                Statement::LatticeSelection(_) | Statement::LatticeNearestSelection(_)
            ) =>
        {
            crate::lattice::selection::check(cas, draft, premises, budget)?
        }
        Primitive::CaseSelect if matches!(&draft.conclusion, Statement::IntegerSelection(_)) => {
            crate::decision_integer_selection::check(cas, draft, premises, budget)?
        }
        Primitive::CaseOrdered
        | Primitive::CaseDomain
        | Primitive::CaseSelect
        | Primitive::CaseCongruence
        | Primitive::CaseEliminate => crate::case_check::check(cas, draft, premises, budget)?,
        Primitive::ContextHypothesis => crate::context_check::hypothesis(cas, draft, budget)?,
        Primitive::ContextWeaken => crate::context_check::weaken(cas, draft, premises, budget)?,
        Primitive::ContextClose if draft.certificate == Certificate::DecisionDischarge => {
            crate::decision_sign::discharge(cas, draft, premises, budget)?
        }
        Primitive::ContextClose => crate::context_check::close(cas, draft, premises, budget)?,
        Primitive::RegionDecide if matches!(&draft.conclusion, Statement::LatticeCover(_)) => {
            crate::lattice::cover::check::check(cas, draft, premises, budget)?
        }
        Primitive::RegionDecide if matches!(&draft.conclusion, Statement::IntegerFamily(_)) => {
            crate::decision_cut::family::check(cas, draft, premises, budget)?
        }
        Primitive::RegionDecide
            if matches!(&draft.certificate, Certificate::DecisionNonZero(_)) =>
        {
            crate::decision_sign::check(cas, draft, premises, budget)?
        }
        Primitive::RegionDecide if matches!(&draft.certificate, Certificate::Decision(_)) => {
            crate::decision_introduction::check(cas, draft, premises, budget)?
        }
        Primitive::RegionDecide if matches!(&draft.certificate, Certificate::Emptiness(_)) => {
            crate::emptiness::check(cas, draft, premises, budget)?
        }
        Primitive::RegionDecide
            if matches!(&draft.certificate, Certificate::SelectorPartition(_)) =>
        {
            crate::region_check::selector_partition(cas, draft, premises, budget)?
        }
        Primitive::RegionDecide | Primitive::RegionConstruct => {
            if !premises.is_empty() || !draft.substitutions.is_empty() {
                return Err(invalid());
            }
            if draft.rule == Primitive::RegionDecide {
                let Certificate::Region(_) = &draft.certificate else {
                    return Err(invalid());
                };
                crate::region_check::decide(cas, &draft.conclusion, &draft.certificate, budget)?;
            } else {
                crate::region_check::construct(cas, &draft.conclusion, &draft.certificate, budget)?;
            }
            ScopedConditions::default()
        }
        _ => {
            let (conditions, checked) = scalar(cas, draft, premises, budget)?;
            scalar_view = Some(checked);
            conditions
        }
    };
    Ok((conditions, scalar_view))
}

/// Replay one rule with already checked premise applications, in an unpublished candidate.
pub(crate) fn check_application(
    cas: &mut Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<CheckedApplication, Fault> {
    check_application_owned(
        cas,
        draft,
        premises,
        budget,
        crate::defined_total::Owner::Independent,
    )
}

/// Check a producer-built defined-total application using its lent local tariff.
pub(crate) fn check_application_with_lent_defined_total(
    cas: &mut Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<CheckedApplication, Fault> {
    check_application_owned(
        cas,
        draft,
        premises,
        budget,
        crate::defined_total::Owner::Lent,
    )
}

/// Keep ordinary checking and the producer's lent owner on one dispatch path.
fn check_application_owned(
    cas: &mut Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
    defined_total_owner: crate::defined_total::Owner,
) -> Result<CheckedApplication, Fault> {
    let _attribution = crate::work_observation::Scope::rule(|| draft.rule.specification().key);
    let owns_phase = matches!(draft.rule, Primitive::Solve(_))
        || matches!(draft.rule, Primitive::RegionDecide)
            && matches!(draft.certificate, Certificate::Emptiness(_));
    let full_work_limit = cas.limits.work;
    let mut check = |budget: &mut Budget| {
        crate::work_observation::observe!(budget, crate::error::Location::new(""), {
            crate::proof_view::measure(cas, draft, budget)?;
            crate::solving::coefficients::scope::check(cas, draft, premises, budget)?;
            let (mut conditions, scalar_view) =
                rule_conditions(cas, draft, premises, budget, defined_total_owner)?;
            conditions.requirements =
                crate::statement::union(cas, &conditions.requirements, budget)?;
            conditions.residuals = crate::statement::union(cas, &conditions.residuals, budget)?;
            crate::statement::canonical_hypotheses(cas, &mut conditions.hypotheses, budget)?;
            for hypothesis in &conditions.hypotheses {
                if !crate::context_check::ancestor(
                    cas,
                    cas.checked(&hypothesis.context, budget)?,
                    cas.checked(&draft.context, budget)?,
                    budget,
                )? {
                    return Err(invalid());
                }
            }
            let mut depth = 1_u64;
            for premise in premises {
                depth = depth.max(
                    premise
                        .depth
                        .checked_add(1)
                        .ok_or_else(|| Fault::capacity(BudgetKind::Depth, AT))?,
                );
            }
            budget.check(BudgetKind::Depth, depth, AT)?;
            let layer = crate::statement::layer(&draft.conclusion);
            let judgment = Judgment {
                context: draft.context.clone(),
                layer,
                space: crate::statement::space(&draft.conclusion),
                statement: draft.conclusion.clone(),
                residuals: conditions.residuals.clone(),
            };
            crate::proof_view::validate_judgment(cas, &judgment, budget)?;
            Ok(CheckedApplication {
                scalar: scalar_view,
                rule: draft.rule,
                judgment,
                premises: Vec::new(),
                substitutions: draft.substitutions.clone(),
                certificate: draft.certificate.clone(),
                conditions,
                depth,
            })
        })
    };
    if owns_phase {
        budget.with_prepaid_work_at_limit(1, full_work_limit, AT, check)
    } else {
        check(budget)
    }
}

/// Bound the caller's complete borrowed judgment before any validation walk.
fn expected_judgment_length(expected: &Judgment, budget: &mut Budget) -> Result<u64, Fault> {
    let _phase = crate::work_observation::Scope::phase("overhead.judgment-comparison");
    crate::work_observation::observe!(budget, AT, {
        let mut out = crate::encoding::Encoder::new(budget, AT);
        crate::statement::judgment(expected, &mut out)?;
        size(out.finish().len(), AT)
    })
}

/// Exact local handles prove identity directly; unequal local views retain portable comparison.
fn local_judgment_equal(
    expected: &Judgment,
    actual: &Judgment,
    expected_length: u64,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let _phase = crate::work_observation::Scope::phase("overhead.judgment-comparison");
    crate::work_observation::observe!(budget, AT, {
        budget.check(BudgetKind::PayloadBytes, expected_length, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, expected_length, AT)?;
        budget.work(expected_length, AT)?;
        Ok(expected == actual)
    })
}

impl Cas {
    /// Retain one checked native application; the caller owns the enclosing transaction.
    pub(crate) fn publish_scoped(
        &mut self,
        mut application: CheckedApplication,
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        if application.scalar.is_none() && !application.rule.native() {
            application.scalar = Some(crate::proof_view::scalar_application(
                self,
                &application,
                budget,
            )?);
        }
        if let Some(checked) = &mut application.scalar {
            checked.premises.clone_from(&application.premises);
        }
        let mut edges = vec![(
            self.checked(&application.judgment.context, budget)?,
            Edge::InContext,
        )];
        if let Certificate::LatticeSelection(value) = &application.certificate {
            crate::lattice::selection::wire::dependencies(self, value, &mut edges, budget)?;
        }
        if let Certificate::IntegerSelection(value) = &application.certificate {
            crate::decision_integer_wire::dependencies(self, value, &mut edges, budget)?;
        }
        if let Certificate::Decision(value) = &application.certificate {
            crate::decision_introduction::dependencies(self, value, &mut edges, budget)?;
        }
        let mut objects = crate::statement::objects(&application.judgment.statement);
        if matches!(&application.judgment.statement, Statement::Cover { .. }) {
            let count = size(objects.len(), AT)?;
            budget.work_lazy(
                || {
                    count
                        .checked_mul(count)
                        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
                },
                AT,
            )?;
            // Set roles use the same local identity order as admitted region constructors.
            objects
                .get_mut(1..)
                .ok_or_else(invalid)?
                .sort_unstable_by_key(|value| value.logical_id());
        }
        edges
            .try_reserve(
                objects
                    .len()
                    .checked_add(application.premises.len())
                    .ok_or_else(invalid)?,
            )
            .map_err(|_| Fault::allocation(AT))?;
        for (index, object) in objects.iter().enumerate() {
            let position = u32::try_from(index).map_err(|_| invalid())?;
            edges.push((
                self.checked(object, budget)?,
                crate::statement::edge_role(&application.judgment.statement, position),
            ));
        }
        for (index, premise) in application.premises.iter().enumerate() {
            edges.push((
                *premise,
                Edge::Premise(u32::try_from(index).map_err(|_| invalid())?),
            ));
        }
        for (index, guarded) in application.conditions.requirements.iter().enumerate() {
            edges.push((
                self.checked(&guarded.predicate, budget)?,
                Edge::Obligation(u32::try_from(index).map_err(|_| invalid())?),
            ));
        }
        if matches!(application.judgment.statement, Statement::Series(_)) {
            return self.publish_series(application, &edges, budget);
        }
        self.with_state(|cas, state| {
            let id = cas.insert(
                state,
                Vertex::ScopedApplication(Box::new(application)),
                &edges,
                0,
                budget,
            )?;
            let proof = cas.insert(
                state,
                Vertex::Proof(id),
                &[(id, Edge::Justifies)],
                0,
                budget,
            )?;
            let proof_count = state.proof_count(budget)?;
            budget.check(BudgetKind::ProofNodes, proof_count, AT)?;
            Ok(cas.handle(proof))
        })
    }

    /// Check a complete typed proof and publish only its fully checked dependency closure.
    ///
    /// # Errors
    /// Refuses invalid scopes, unsupported rules, false certificates and exhausted resources.
    pub fn check_proof(
        &mut self,
        context: &Handle,
        steps: &[ApplicationDraft],
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.proof_limits(budget, |cas, budget| {
            let count = size(steps.len(), AT)?.max(1);
            budget.with_prepaid_work_at_limit(count, cas.limits.work, AT, |budget| {
                preflight(cas, steps, budget)?;
                if steps.last().ok_or_else(invalid)?.context != *context {
                    return Err(invalid());
                }
                cas.transaction(budget, |candidate, budget| {
                    if steps
                        .iter()
                        .all(|step| step.context == *context && !step.rule.native())
                    {
                        crate::proof_check::measure_drafts(candidate, steps, budget)?;
                        let mut scalar = Vec::new();
                        scalar
                            .try_reserve_exact(steps.len())
                            .map_err(|_| Fault::allocation(AT))?;
                        for step in steps {
                            scalar.push(crate::proof_view::scalar_step(candidate, step, budget)?);
                        }
                        let context_id = candidate.checked(context, budget)?;
                        let compiled = crate::proof_check::compile_measured(
                            candidate, context_id, &scalar, budget,
                        )?;
                        let witness = candidate.finish_proof(&compiled, budget)?;
                        let witness = crate::proof_view::native_witness(candidate, witness, budget)?;
                        return Ok(witness);
                    }
                    let mut proofs: Vec<Handle> = Vec::new();
                    proofs
                        .try_reserve_exact(steps.len())
                        .map_err(|_| Fault::allocation(AT))?;
                    for step in steps {
                        if matches!(&step.conclusion, Statement::Series(value) if matches!(value.as_ref(), crate::series::SeriesStatement::Source(_))) {
                            proofs.push(check_source_step(candidate, step, &proofs, budget)?);
                            continue;
                        }
                        let proof = check_supplied(candidate, step, &proofs, budget)?;
                        proofs.push(proof);
                    }
                    let witness = candidate.seal_scoped(proofs.last().ok_or_else(invalid)?, budget)?;
                    Ok(witness)
                })
            })
        })
    }

    /// Encode the checked theorem including every residual and qualified hypothesis.
    pub(crate) fn seal_scoped(
        &self,
        proof: &Handle,
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        let application =
            crate::proof_view::application(self, self.checked(proof, budget)?, budget)?;
        let bytes = crate::wire::encode(self, proof.logical_id(), budget)?;
        Ok(VerifiedWitness {
            proof: proof.clone(),
            judgment: application.judgment,
            hypotheses: application.conditions.hypotheses,
            bytes,
        })
    }

    /// Independently inspect a canonical witness in an unpublished arena.
    ///
    /// # Errors
    /// Refuses malformed or noncanonical records, false rules and exhausted resources.
    pub fn inspect(&mut self, bytes: &[u8], budget: &mut Budget) -> Result<VerifiedWitness, Fault> {
        self.proof_limits(budget, |cas, budget| {
            let work = size(bytes.len(), AT)?.max(1);
            budget.with_prepaid_replay(work, cas.limits.work, AT, |budget| {
                crate::wire_decode::magic(bytes)?;
                cas.transaction(budget, |candidate, budget| {
                    let witness = crate::wire_decode::inspect(candidate, bytes, budget)?;
                    Ok(witness)
                })
            })
        })
    }

    /// Replay against the complete expected typed judgment before publishing any imported record.
    ///
    /// # Errors
    /// Refuses different contexts, regions, layers, spaces, predicates or statements.
    pub fn replay(
        &mut self,
        bytes: &[u8],
        expected: &Judgment,
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.proof_limits(budget, |cas, budget| {
            let work = size(bytes.len(), AT)?.max(1);
            budget.with_prepaid_replay(work, cas.limits.work, AT, |budget| {
                crate::wire_decode::magic(bytes)?;
                let expected_length = expected_judgment_length(expected, budget)?;
                crate::proof_view::validate_judgment(cas, expected, budget)?;
                cas.transaction(budget, |candidate, budget| {
                    let witness = crate::wire_decode::inspect(candidate, bytes, budget)?;
                    if local_judgment_equal(expected, &witness.judgment, expected_length, budget)? {
                        return Ok(witness);
                    }
                    let expected = crate::wire_build::judgment_key(candidate, expected, budget)?;
                    let actual =
                        crate::wire_build::judgment_key(candidate, &witness.judgment, budget)?;
                    if actual != expected {
                        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
                    }
                    Ok(witness)
                })
            })
        })
    }

    /// Copy the current canonical witness after reserving its exact staged payload.
    ///
    /// The copy costs one Work per byte. Use `VerifiedWitness::exported_byte_len`
    /// before export and `Budget::with_retained_payload` while retaining other buffers.
    ///
    /// # Errors
    /// Refuses a foreign proof or a staged, witness, output or Work resource limit.
    pub fn export_witness(
        &self,
        witness: &VerifiedWitness,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, Fault> {
        let previous = budget.restrict_storage(&self.limits);
        let result = (|| {
            self.checked(&witness.proof, budget)?;
            let count = size(witness.bytes.len(), AT)?;
            budget.check(BudgetKind::WitnessBytes, count, AT)?;
            budget.check(BudgetKind::OutputBytes, count, AT)?;
            budget.check(BudgetKind::StagedPayloadBytes, count, AT)?;
            budget.work(count, AT)?;
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(witness.bytes.len())
                .map_err(|_| Fault::allocation(AT))?;
            bytes.extend_from_slice(&witness.bytes);
            Ok(bytes)
        })();
        budget.restore_limits(previous);
        result
    }
}

/// New source paths retain every simultaneous premise copy independently of generic admission.
fn check_source_step(
    cas: &mut Cas,
    step: &ApplicationDraft,
    proofs: &[Handle],
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let Statement::Series(statement) = &step.conclusion else {
        return Err(invalid());
    };
    if step.premises.len() != crate::series::check::premise_count(cas, statement, budget)? {
        return Err(invalid());
    }
    let crate::series::SeriesStatement::Source(source) = statement.as_ref() else {
        return Err(invalid());
    };
    if matches!(
        source.clause,
        crate::series::SourceClause::Reciprocal | crate::series::SourceClause::Quotient
    ) {
        let slots = step
            .premises
            .iter()
            .map(|index| {
                proofs
                    .get(usize::try_from(*index).map_err(|_| invalid())?)
                    .cloned()
                    .ok_or_else(invalid)
            })
            .collect::<Result<Vec<_>, Fault>>()?;
        crate::series::source::preflight_slots(cas, source.clause, &slots, budget)?;
    }
    let mut bytes = crate::series::codec::source_workspace(&step.certificate, budget)?;
    for index in &step.premises {
        let proof = proofs
            .get(usize::try_from(*index).map_err(|_| invalid())?)
            .ok_or_else(invalid)?;
        bytes = bytes
            .checked_add(crate::proof_view::application_bytes(
                cas,
                cas.checked(proof, budget)?,
                budget,
            )?)
            .ok_or_else(invalid)?;
    }
    budget.with_retained_payload(bytes, AT, |budget| {
        let mut premises = Vec::new();
        let mut ids = Vec::new();
        premises
            .try_reserve_exact(step.premises.len())
            .map_err(|_| Fault::allocation(AT))?;
        ids.try_reserve_exact(step.premises.len())
            .map_err(|_| Fault::allocation(AT))?;
        for index in &step.premises {
            let proof = proofs
                .get(usize::try_from(*index).map_err(|_| invalid())?)
                .ok_or_else(invalid)?;
            ids.push(cas.checked(proof, budget)?);
            #[cfg(test)]
            crate::series::source::observe_slot_copy(source.clause);
            premises.push(crate::proof_view::application(
                cas,
                cas.checked(proof, budget)?,
                budget,
            )?);
        }
        let mut application = check_application(cas, step, &premises, budget)?;
        application.premises = ids;
        cas.publish_scoped(application, budget)
    })
}

#[cfg(test)]
mod expected_preflight_tests {
    use super::{expected_judgment_length, local_judgment_equal};
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::domain_model::{HeaderDraft, Layer};
    use crate::error::{Fault, FaultKind};
    use crate::graph::Cas;
    use crate::model::Environment;
    use crate::proof_model::{GuardedObligation, Judgment, Statement};
    use crate::syntax::Draft;
    use crate::testing::common::TestResult;

    #[test]
    fn replay_entry_pays_for_empty_and_malformed_bytes_before_decoding() -> TestResult {
        let mut cas = Cas::new(Limits::default())?;
        for bytes in [&[][..], &[0_u8, 1, 2][..]] {
            let tariff = (bytes.len() as u64).max(1);
            let before = cas.counts();
            let mut exact = Budget::new(Limits {
                work: tariff,
                replay_work: tariff,
                ..Limits::default()
            })?;
            assert!(cas.inspect(bytes, &mut exact).is_err());
            assert_eq!(exact.usage().work, tariff);
            assert_eq!(cas.counts(), before);

            for kind in [BudgetKind::Work, BudgetKind::ReplayWork] {
                let mut limits = Limits {
                    work: tariff,
                    replay_work: tariff,
                    ..Limits::default()
                };
                if kind == BudgetKind::Work {
                    limits.work -= 1;
                } else {
                    limits.replay_work -= 1;
                }
                let mut below = Budget::new(limits)?;
                let fault = cas
                    .inspect(bytes, &mut below)
                    .expect_err("entry must refuse");
                assert!(
                    matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind)
                );
                assert_eq!(below.usage().work, 0);
                assert_eq!(cas.counts(), before);
            }
        }
        Ok(())
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one owner control covers entry, refusal, reuse and borrowed measurement"
    )]
    fn supplied_draft_entry_pays_full_slice_and_nested_owner_borrows() -> TestResult {
        use crate::proof_model::{ApplicationDraft, Certificate, DomainContract};
        use crate::rule::Primitive;

        let mut fixture = crate::testing::native::Fixture::new()?;
        let step = ApplicationDraft {
            rule: Primitive::Reflexivity,
            context: fixture.context.clone(),
            conclusion: Statement::Equality {
                left: fixture.x.clone(),
                right: fixture.x.clone(),
                domain: fixture.domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        };
        let before = fixture.cas.counts();
        let mut empty = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, &[], &mut empty)
            .expect_err("empty batch must refuse after entry payment");
        assert!(matches!(failure.kind, FaultKind::Invalid(_)));
        assert_eq!(empty.usage().work, 1);
        assert_eq!(fixture.cas.counts(), before);

        let two = [step.clone(), step.clone()];
        let mut exact = Budget::new(Limits {
            work: 2,
            ..Limits::default()
        })?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, &two, &mut exact)
            .expect_err("unlinked prefix must refuse");
        assert!(matches!(failure.kind, FaultKind::Invalid(_)));
        assert_eq!(exact.usage().work, 2);
        assert_eq!(fixture.cas.counts(), before);
        let mut below = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, &two, &mut below)
            .expect_err("one below must refuse before checking drafts");
        assert!(matches!(
            failure.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(below.usage().work, 0);
        assert_eq!(fixture.cas.counts(), before);

        let mut prior = Budget::new(Limits {
            work: 3,
            ..Limits::default()
        })?;
        prior.work(1, super::AT)?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, &two, &mut prior)
            .expect_err("unlinked prefix must retain entry after prior spend");
        assert!(matches!(failure.kind, FaultKind::Invalid(_)));
        assert_eq!(prior.usage().work, 3);
        let mut prior_below = Budget::new(Limits {
            work: 2,
            ..Limits::default()
        })?;
        prior_below.work(1, super::AT)?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, &two, &mut prior_below)
            .expect_err("one below with prior spend must refuse at entry");
        assert!(matches!(
            failure.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(prior_below.usage().work, 1);
        assert_eq!(fixture.cas.counts(), before);

        let mut nonwork = Budget::new(Limits {
            work: 1,
            proof_nodes: 0,
            ..Limits::default()
        })?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, std::slice::from_ref(&step), &mut nonwork)
            .expect_err("proof-node failure must retain the draft entry");
        assert!(matches!(
            failure.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::ProofNodes,
                ..
            }
        ));
        assert_eq!(nonwork.usage().work, 1);
        assert_eq!(fixture.cas.counts(), before);

        let mut single = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        fixture
            .cas
            .check_proof(&fixture.context, std::slice::from_ref(&step), &mut single)?;
        assert_eq!(single.usage().work, 1);
        let mut retained = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        fixture
            .cas
            .check_proof(&fixture.context, std::slice::from_ref(&step), &mut retained)?;
        assert_eq!(retained.usage().work, 1);
        let native = ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: fixture.context.clone(),
            conclusion: Statement::Subset {
                subset: fixture.domain.clone(),
                superset: fixture.domain.clone(),
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        };
        let mut native_budget = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        fixture.cas.check_proof(
            &fixture.context,
            std::slice::from_ref(&native),
            &mut native_budget,
        )?;
        assert_eq!(native_budget.usage().work, 1);

        let mut oversized = step.clone();
        oversized
            .substitutions
            .push(crate::substitution::Substitution {
                key: "z".into(),
                replacement: fixture.x.clone(),
            });
        let before_oversized = fixture.cas.counts();
        let mut bounded = Budget::new(Limits {
            work: 1,
            vertices: 0,
            ..Limits::default()
        })?;
        let failure = fixture
            .cas
            .check_proof(&fixture.context, &[oversized], &mut bounded)
            .expect_err("oversized scalar substitutions must refuse before cloning");
        assert!(matches!(
            failure.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Vertices,
                ..
            }
        ));
        assert_eq!(bounded.usage().work, 1);
        assert_eq!(fixture.cas.counts(), before_oversized);

        let mut nested = Budget::new(Limits::default())?;
        nested.with_prepaid_work_at_limit(1, Limits::default().work, super::AT, |budget| {
            fixture.cas.check_proof(&fixture.context, &[step], budget)?;
            Ok::<(), Fault>(())
        })?;
        assert_eq!(nested.usage().work, 1);
        Ok(())
    }

    #[test]
    fn selected_application_entries_precede_rule_validation() -> TestResult {
        use crate::proof_model::{ApplicationDraft, Certificate, DomainContract};
        use crate::rule::Primitive;

        let mut fixture = crate::testing::native::Fixture::new()?;
        let conclusion = Statement::Equality {
            left: fixture.x.clone(),
            right: fixture.x.clone(),
            domain: fixture.domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        };
        for (rule, certificate) in [
            (
                Primitive::Solve(crate::solving::SolveSchema::CoefficientIdentity),
                Certificate::None,
            ),
            (
                Primitive::RegionDecide,
                Certificate::Emptiness(Box::new(crate::emptiness::EmptinessDag {
                    nodes: Vec::new(),
                })),
            ),
        ] {
            let step = ApplicationDraft {
                rule,
                context: fixture.context.clone(),
                conclusion: conclusion.clone(),
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            };
            let mut short = Budget::new(Limits {
                work: 0,
                ..Limits::default()
            })?;
            let fault = super::check_application(&mut fixture.cas, &step, &[], &mut short)
                .expect_err("entry must refuse");
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    needed: 1,
                    ..
                }
            ));
            assert_eq!(short.usage().work, 0);

            let mut exact = Budget::new(Limits {
                work: 1,
                ..Limits::default()
            })?;
            let fault = super::check_application(&mut fixture.cas, &step, &[], &mut exact)
                .expect_err("invalid rule must refuse");
            assert!(!matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(exact.usage().work, 1);
        }
        Ok(())
    }

    #[test]
    fn repeated_expected_members_and_guards_are_bounded_before_validation() -> Result<(), Fault> {
        let mut cas = Cas::new(Limits::default())?;
        let handle = cas
            .admit(
                &[Draft::Header(HeaderDraft::Core(Environment::default()))],
                &mut Budget::new(Limits::default())?,
            )?
            .remove(0);
        let guard = GuardedObligation {
            home: handle.clone(),
            scope: Vec::new(),
            layer: Layer::Logic,
            space: None,
            region: handle.clone(),
            predicate: handle.clone(),
        };
        let expected = Judgment {
            context: handle.clone(),
            layer: Layer::Logic,
            space: None,
            statement: Statement::Cover {
                domain: handle.clone(),
                members: vec![handle; 256],
            },
            residuals: vec![guard; 256],
        };
        let length = expected_judgment_length(&expected, &mut Budget::new(Limits::default())?)?;
        let limits = Limits {
            payload_bytes: length - 1,
            ..Limits::default()
        };
        let mut below = Budget::new(limits)?;
        assert!(matches!(
            expected_judgment_length(&expected, &mut below),
            Err(Fault {
                kind: FaultKind::Exhausted {
                    budget: BudgetKind::PayloadBytes,
                    ..
                },
                ..
            })
        ));
        let mut exact = Budget::new(Limits {
            payload_bytes: length,
            ..Limits::default()
        })?;
        let measured = expected_judgment_length(&expected, &mut exact)?;
        assert_eq!(measured, length);
        assert_eq!(exact.usage().work, length);
        let steps = exact.usage().arithmetic_steps;
        assert!(local_judgment_equal(
            &expected, &expected, measured, &mut exact
        )?);
        assert_eq!(exact.usage().arithmetic_steps, steps);
        assert_eq!(exact.usage().work, length * 2);

        // Magic passes, but the incomplete witness and invalid roles do not:
        // a one-below expected payload must refuse first inside replay.
        let mut replay_below = Budget::new(Limits {
            payload_bytes: length - 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            cas.replay(crate::wire::MAGIC, &expected, &mut replay_below),
            Err(Fault {
                kind: FaultKind::Exhausted {
                    budget: BudgetKind::PayloadBytes,
                    ..
                },
                ..
            })
        ));
        Ok(())
    }

    #[test]
    fn replay_runs_expected_preflight_before_other_payload() -> TestResult {
        use crate::proof_model::{ApplicationDraft, Certificate, DomainContract};
        use crate::rule::Primitive;

        let mut fixture = crate::testing::native::Fixture::new()?;
        let step = ApplicationDraft {
            rule: Primitive::Reflexivity,
            context: fixture.context.clone(),
            conclusion: Statement::Equality {
                left: fixture.x.clone(),
                right: fixture.x.clone(),
                domain: fixture.domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        };
        let witness = fixture.cas.check_proof(
            &fixture.context,
            &[step],
            &mut crate::testing::native::fresh_budget()?,
        )?;
        let bytes = fixture
            .cas
            .export_witness(&witness, &mut Budget::new(Limits::default())?)?;
        let expected = witness.judgment();
        let length = expected_judgment_length(expected, &mut Budget::new(Limits::default())?)?;
        fixture
            .cas
            .replay(&bytes, expected, &mut Budget::new(Limits::default())?)?;
        let mut exact = Budget::new(Limits {
            payload_bytes: length,
            ..Limits::default()
        })?;
        let later = fixture
            .cas
            .replay(&bytes, expected, &mut exact)
            .expect_err("exact expected bound must reach the later structural-key limit");
        assert_eq!(later.location.operation, "structural key");
        assert!(exact.usage().work >= length);
        let mut below = Budget::new(Limits {
            payload_bytes: length - 1,
            ..Limits::default()
        })?;
        let early = fixture
            .cas
            .replay(&bytes, expected, &mut below)
            .expect_err("one-below expected bound must refuse at preflight");
        assert!(matches!(
            &early,
            Fault {
                kind: FaultKind::Exhausted {
                    budget: BudgetKind::PayloadBytes,
                    ..
                },
                ..
            }
        ));
        assert_eq!(early.location.operation, super::AT.operation);
        Ok(())
    }
}
