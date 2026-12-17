// SPDX-License-Identifier: AGPL-3.0-only
//! Native connected frequency publication keeps one original LC evaluation and its complete model.

mod channels;
mod costs;
mod definition;
mod lifecycle;
mod models;
mod numeric;
mod storage;
mod symbols;

use super::{reciprocal_statistics as shared, root_support as inputs};
use crate::{reading_testing::TestResult, spectral_testing::Fixture};
use nrz_bindings::{
    Budget, CheckedDeclarations, Context, ExponentPolicy, Limits, Registry,
    readings::{
        LcFrequencyDefinition,
        algebra::{FaultKind, limits::BudgetKind},
    },
};
use nrz_matrix::{
    ConversionContract, ConversionMode, LcFrequencyDeclaration, LcFrequencyPublication,
    LcSpectralBatch, LcSpectralBatchLimits, LcSpectralRequest, LcSpectralSchema,
    LcStatisticalDeclaration, ReciprocalDerivativeContract, SpectralError,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;

struct Prepared {
    fixture: Fixture,
    derivative: ReciprocalDerivativeContract,
    definition: LcFrequencyDefinition,
    declarations: Rc<CheckedDeclarations>,
}

fn prepared() -> TestResult<Prepared> {
    let mut budget = shared::policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let derivative = shared::derivative(&mut fixture, &mut budget)?;
    let declarations = Rc::new(
        Context::with_real_symbols(
            Registry::with_angle_frequency(ExponentPolicy::Rational)?,
            Limits::default(),
            &[],
        )?
        .freeze()?,
    );
    let graph = Rc::get_mut(&mut fixture.graph).ok_or("unique frequency graph")?;
    let definition = symbols::prepare(graph, fixture.law.clone(), &declarations, &mut budget)?;
    Ok(Prepared {
        fixture,
        derivative,
        definition,
        declarations,
    })
}

fn publication<P: Scalar + 'static>(
    prepared: &Prepared,
    case: &inputs::Case<P>,
    budget: &mut Budget,
) -> TestResult<LcFrequencyPublication<P>> {
    let context = ArithmeticContext::new()?;
    let plan = inputs::plan(&prepared.fixture, case, budget)?;
    let evaluation = case.heap.evaluate_lc_spectrum(&plan, &context, budget)?;
    let conversion = conversion(prepared)?;
    let pi = crate::integration::pi_conversion::pi::<P>(&context, budget)?;
    Ok(LcFrequencyPublication::new(
        evaluation,
        prepared.definition.clone(),
        &conversion,
        &pi,
        &crate::integration::pi_conversion::exact_policy(),
        &context,
        budget,
    )?)
}

fn conversion(prepared: &Prepared) -> TestResult<ConversionContract> {
    let definition = &prepared.definition;
    Ok(ConversionContract::new(
        crate::conversion_testing::shape(
            &prepared.declarations,
            definition.angular().descriptor(),
            1,
        )?,
        crate::conversion_testing::shape(&prepared.declarations, definition.descriptor(), 1)?,
        definition.map().clone(),
        LiteralLimits::default(),
        ConversionMode::Deterministic,
    )?)
}

/// Connected frequency is declared before the batch root and attaches only its retained row.
/// ´test:integration:lc-frequency-forward-declaration-both-formats´
#[test]
fn lc_frequency_forward_declaration_both_formats() -> TestResult {
    let prepared = prepared()?;
    forward::<f32>(&prepared)?;
    forward::<f64>(&prepared)
}

fn forward<P: Scalar + 'static>(prepared: &Prepared) -> TestResult {
    let mut budget = shared::policy()?;
    let mut case = inputs::nominal::<P>(&prepared.fixture, &prepared.derivative, &mut budget)?;
    let context = ArithmeticContext::new()?;
    let schema = LcSpectralSchema::new(
        &prepared.fixture.graph,
        prepared.fixture.law.clone(),
        LiteralLimits::default(),
        &mut budget,
    )?;
    let base = schema.bind(&case.heap, case.original.clone(), &mut budget)?;
    let request = Rc::new(LcStatisticalDeclaration::new(
        base,
        &case.heap,
        prepared.derivative.clone(),
        case.companion,
        &context,
        &mut budget,
    )?);
    let declaration = LcFrequencyDeclaration::new(
        Rc::clone(&request),
        prepared.definition.clone(),
        &conversion(prepared)?,
        &mut budget,
    )?;
    let foreign = Rc::new(LcStatisticalDeclaration::new(
        request.spectrum().clone(),
        &case.heap,
        prepared.derivative.clone(),
        case.companion,
        &context,
        &mut budget,
    )?);
    let foreign_declaration = LcFrequencyDeclaration::new(
        foreign,
        prepared.definition.clone(),
        &conversion(prepared)?,
        &mut budget,
    )?;
    let mut batch = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &[(1, LcSpectralRequest::Statistical(request))],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &context,
        &mut budget,
    )?;
    batch.execute(&case.heap, &context, &mut budget)?;
    let pi = crate::integration::pi_conversion::pi::<P>(&context, &mut budget)?;
    assert!(matches!(
        foreign_declaration.attach(
            &batch,
            0,
            &case.heap,
            &pi,
            &crate::integration::pi_conversion::exact_policy(),
            &context,
            &mut budget,
        ),
        Err(nrz_matrix::SpectralError::Identity)
    ));
    let publication = declaration.attach(
        &batch,
        0,
        &case.heap,
        &pi,
        &crate::integration::pi_conversion::exact_policy(),
        &context,
        &mut budget,
    )?;
    let output = case
        .heap
        .publish_lc_frequency(&publication, &context, &mut budget)?;
    assert_eq!(output.readings().bindings().len(), 5);
    assert_eq!(output.readings().bindings()[0].companions().len(), 7);
    assert_eq!(
        output.assurance(&case.heap, &context)?,
        nrz_matrix::MomentAssurance::LinearizedMoments
    );
    Ok(())
}

/// A frequency consumer reports the statistical refusal retained beside a successful root.
/// ´test:integration:lc-frequency-statistical-refusal-cause´
#[test]
fn lc_frequency_statistical_refusal_cause() -> TestResult {
    let prepared = prepared()?;
    forward_refusal::<f32>(&prepared, true)?;
    forward_refusal::<f64>(&prepared, true)
}

/// An equal-value source write invalidates attachment without restarting the spent root.
/// ´test:integration:lc-frequency-stale-attach-no-retry´
#[test]
fn lc_frequency_stale_attach_no_retry() -> TestResult {
    let prepared = prepared()?;
    forward_refusal::<f32>(&prepared, false)?;
    forward_refusal::<f64>(&prepared, false)
}

fn forward_refusal<P: Scalar + 'static>(prepared: &Prepared, statistical: bool) -> TestResult {
    let mut budget = shared::policy()?;
    let mut case = inputs::nominal::<P>(&prepared.fixture, &prepared.derivative, &mut budget)?;
    let context = ArithmeticContext::new()?;
    let schema = LcSpectralSchema::new(
        &prepared.fixture.graph,
        prepared.fixture.law.clone(),
        LiteralLimits::default(),
        &mut budget,
    )?;
    let base = schema.bind(&case.heap, case.original.clone(), &mut budget)?;
    let request = Rc::new(LcStatisticalDeclaration::new(
        base,
        &case.heap,
        prepared.derivative.clone(),
        case.companion,
        &context,
        &mut budget,
    )?);
    let declaration = LcFrequencyDeclaration::new(
        Rc::clone(&request),
        prepared.definition.clone(),
        &conversion(prepared)?,
        &mut budget,
    )?;
    let mut batch = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &[(1, LcSpectralRequest::Statistical(request))],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &context,
        &mut budget,
    )?;
    let mut short = Budget::new(Limits {
        work: 662,
        ..Limits::default()
    })?;
    batch.execute(
        &case.heap,
        &context,
        if statistical { &mut short } else { &mut budget },
    )?;
    if statistical {
        assert!(batch.result(0, &case.heap, &context, &mut budget).is_ok());
        assert!(batch.failure(0).is_none());
        assert!(
            matches!(batch.statistical_failure(0), Some(SpectralError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
    } else {
        let values = case.heap.reading_entries(&case.original[0])?;
        case.heap
            .replace_reading_entries(&case.original[0], &values, &mut budget)?;
    }
    let pi = crate::integration::pi_conversion::pi::<P>(&context, &mut budget)?;
    let refusal = declaration.attach(
        &batch,
        0,
        &case.heap,
        &pi,
        &crate::integration::pi_conversion::exact_policy(),
        &context,
        &mut budget,
    );
    if statistical {
        assert!(matches!(refusal, Err(SpectralError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })));
    } else {
        assert!(refusal.is_err());
        assert!(batch.execute(&case.heap, &context, &mut budget).is_err());
    }
    Ok(())
}

/// A separate caller ledger measures the declaration before any root attempt.
/// ´test:integration:lc-frequency-forward-admission-boundaries´
#[test]
fn lc_frequency_forward_admission_boundaries() -> TestResult {
    let prepared = prepared()?;
    forward_admission::<f32>(&prepared, 457_008)?;
    forward_admission::<f64>(&prepared, 457_040)
}

fn forward_admission<P: Scalar + 'static>(prepared: &Prepared, bytes: u64) -> TestResult {
    let mut setup = shared::policy()?;
    let case = inputs::nominal::<P>(&prepared.fixture, &prepared.derivative, &mut setup)?;
    let context = ArithmeticContext::new()?;
    let schema = LcSpectralSchema::new(
        &prepared.fixture.graph,
        prepared.fixture.law.clone(),
        LiteralLimits::default(),
        &mut setup,
    )?;
    let base = schema.bind(&case.heap, case.original.clone(), &mut setup)?;
    let request = Rc::new(LcStatisticalDeclaration::new(
        base,
        &case.heap,
        prepared.derivative.clone(),
        case.companion,
        &context,
        &mut setup,
    )?);
    let conversion = conversion(prepared)?;
    let make = |budget: &mut Budget| {
        LcFrequencyDeclaration::new(
            Rc::clone(&request),
            prepared.definition.clone(),
            &conversion,
            budget,
        )
    };
    let mut meter = Budget::new(Limits::default())?;
    make(&mut meter)?;
    let work = meter.usage().work;
    assert_eq!(work, 258);
    let mut short = Budget::new(Limits {
        work: work - 1,
        ..Limits::default()
    })?;
    assert!(
        matches!(make(&mut short), Err(nrz_matrix::SpectralError::Exact(fault))
        if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, needed: 258, ..
        }))
    );
    let mut exact = Budget::new(Limits {
        work,
        ..Limits::default()
    })?;
    make(&mut exact)?;
    let mut below = Budget::new(Limits {
        output_bytes: bytes - 1,
        ..Limits::default()
    })?;
    assert!(
        matches!(make(&mut below), Err(nrz_matrix::SpectralError::Exact(fault))
        if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes, needed, ..
        } if needed == bytes))
    );
    let mut exact_bytes = Budget::new(Limits {
        output_bytes: bytes,
        ..Limits::default()
    })?;
    make(&mut exact_bytes)?;
    assert_eq!(below.usage().work, work);
    Ok(())
}

/// Both frequencies and the complete covariance matrix retain the original root, model and point.
/// ´test:integration:lc-frequency-connected-original-output´
#[test]
fn lc_frequency_connected_original_output() -> TestResult {
    let prepared = prepared()?;
    original::<f32>(&prepared)?;
    original::<f64>(&prepared)
}

fn original<P: Scalar + 'static>(prepared: &Prepared) -> TestResult {
    let mut budget = shared::policy()?;
    let mut case = inputs::nominal::<P>(&prepared.fixture, &prepared.derivative, &mut budget)?;
    let plan = publication(prepared, &case, &mut budget)?;
    let usage = plan.evaluation().usage();
    let context = ArithmeticContext::new()?;
    let output = case
        .heap
        .publish_lc_frequency(&plan, &context, &mut budget)?;
    assert_eq!(output.evaluation(&case.heap, &context)?.usage(), usage);
    assert_eq!(
        output.operating_point(&case.heap, &context)?,
        [P::ONE / P::from_u8(4), P::ONE / P::from_u8(16)]
    );
    assert_eq!(output.readings().bindings().len(), 5);
    assert_eq!(output.readings().bindings()[0].companions().len(), 7);
    assert_eq!(
        output.source_model(&case.heap, &context)?.model().id(),
        case.heap.statistical(case.companion)?.model().id()
    );
    assert_eq!(
        output.assurance(&case.heap, &context)?,
        nrz_matrix::MomentAssurance::LinearizedMoments
    );
    let values = output.values(&case.heap, &context)?;
    crate::integration::pi_conversion::oracle::covers(
        crate::integration::pi_conversion::oracle::factor(4, 1, true, 56)?,
        values[1].center.to_f64(),
        values[1].error.to_f64(),
    )?;
    assert!(values[1].error > P::ZERO);
    assert!(values[1].error <= values[1].total);
    case.heap.compact()?;
    output.covariance(&case.heap, &context)?;
    assert!(
        case.heap
            .publish_lc_frequency(&plan, &context, &mut budget)
            .is_err()
    );
    Ok(())
}
