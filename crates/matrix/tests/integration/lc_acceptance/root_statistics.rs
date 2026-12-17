// SPDX-License-Identifier: AGPL-3.0-only
//! Independent original-coordinate rational covariance oracles cover both signed root blocks.

use super::{reciprocal_statistics as shared, root_support as inputs};
use crate::reading_testing::TestResult;
use crate::reciprocal_testing::oracle::Rational;
use crate::spectral_testing::Fixture;
use nrz_bindings::{
    Budget, Limits,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_matrix::{
    Binding, ExecutionLimits, LcSpectralBatch, LcSpectralBatchLimits, LcSpectralRequest,
    LcSpectralSchema, LcSpectralStatus, LcStatisticalDeclaration, MomentAssurance,
    ReciprocalDerivativeContract,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;

/// Shared rows retain one original statistical request and one root attempt in both formats.
/// ´test:integration:lc-statistical-batch-shares-sealed-request´
#[test]
fn lc_statistical_batch_shares_sealed_request() -> TestResult {
    let mut budget = shared::policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let contract = shared::derivative(&mut fixture, &mut budget)?;
    shared_request::<f32>(&fixture, &contract, &mut budget)?;
    shared_request::<f64>(&fixture, &contract, &mut budget)?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "one request-sharing fixture checks every original row outcome"
)]
fn shared_request<P: Scalar + 'static>(
    fixture: &Fixture,
    contract: &ReciprocalDerivativeContract,
    budget: &mut Budget,
) -> TestResult {
    let case = inputs::nominal::<P>(fixture, contract, budget)?;
    let context = ArithmeticContext::new()?;
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        budget,
    )?;
    let base = schema.bind(&case.heap, case.original.clone(), budget)?;
    let request = Rc::new(LcStatisticalDeclaration::new(
        base,
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        budget,
    )?);
    let distinct = Rc::new(LcStatisticalDeclaration::new(
        request.spectrum().clone(),
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        budget,
    )?);
    let mixed = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &[
            (
                3,
                LcSpectralRequest::Deterministic(request.spectrum().clone()),
            ),
            (4, LcSpectralRequest::Statistical(Rc::clone(&request))),
        ],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 2,
            key_bytes: 4096,
        },
        &context,
        budget,
    )?;
    assert_eq!(mixed.bindings(), 2);
    let separated = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &[
            (1, LcSpectralRequest::Statistical(Rc::clone(&request))),
            (2, LcSpectralRequest::Statistical(Rc::clone(&distinct))),
        ],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 2,
            key_bytes: 4096,
        },
        &context,
        budget,
    )?;
    assert_eq!(separated.bindings(), 2);
    assert!(
        LcSpectralBatch::prepare_requests(
            &schema,
            &case.heap,
            &[
                (1, LcSpectralRequest::Statistical(Rc::clone(&request))),
                (1, LcSpectralRequest::Statistical(Rc::clone(&distinct)))
            ],
            LcSpectralBatchLimits {
                points: 2,
                bindings: 2,
                key_bytes: 4096
            },
            &context,
            budget,
        )
        .is_err()
    );
    let mut batch = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &[
            (1, LcSpectralRequest::Statistical(Rc::clone(&request))),
            (2, LcSpectralRequest::Statistical(Rc::clone(&request))),
        ],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 1,
            key_bytes: 4096,
        },
        &context,
        budget,
    )?;
    assert_eq!(batch.bindings(), 1);
    batch.execute(&case.heap, &context, budget)?;
    let first = batch.statistical_result(0, &case.heap, &context, budget)?;
    let second = batch.statistical_result(1, &case.heap, &context, budget)?;
    assert!(std::ptr::eq(first, second));
    assert_eq!(
        first.moment_assurance(),
        Some(MomentAssurance::LinearizedMoments)
    );
    covariance(
        &first
            .root_covariance(&case.heap, &context)?
            .ok_or("retained root covariance")?,
        &Rational::new(1, 16)?,
    )?;
    assert!(batch.execute(&case.heap, &context, budget).is_err());
    Ok(())
}

/// A spent statistical suffix leaves the already evaluated deterministic root available.
/// ´test:integration:lc-statistical-batch-retains-root-on-statistical-refusal´
#[test]
fn lc_statistical_batch_retains_root_on_statistical_refusal() -> TestResult {
    let mut budget = shared::policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let contract = shared::derivative(&mut fixture, &mut budget)?;
    retained_refusal::<f32>(&fixture, &contract, &mut budget)?;
    retained_refusal::<f64>(&fixture, &contract, &mut budget)
}

fn retained_refusal<P: Scalar + 'static>(
    fixture: &Fixture,
    contract: &ReciprocalDerivativeContract,
    setup: &mut Budget,
) -> TestResult {
    let case = inputs::nominal::<P>(fixture, contract, setup)?;
    let context = ArithmeticContext::new()?;
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        setup,
    )?;
    let base = schema.bind(&case.heap, case.original.clone(), setup)?;
    let request = Rc::new(LcStatisticalDeclaration::new(
        base,
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        setup,
    )?);
    let make = |setup: &mut Budget| {
        LcSpectralBatch::prepare_requests(
            &schema,
            &case.heap,
            &[(1, LcSpectralRequest::Statistical(Rc::clone(&request)))],
            LcSpectralBatchLimits {
                points: 1,
                bindings: 1,
                key_bytes: 4096,
            },
            &context,
            setup,
        )
    };
    let mut full = make(setup)?;
    let mut full_budget = Budget::new(Limits::default())?;
    full.execute(&case.heap, &context, &mut full_budget)?;
    assert_eq!(full.status(0), Some(LcSpectralStatus::Successful));
    full.statistical_result(0, &case.heap, &context, setup)?;
    let required = full_budget.usage().work;
    assert_eq!(required, 663);
    let mut short = make(setup)?;
    let mut short_budget = Budget::new(Limits {
        work: required - 1,
        ..Limits::default()
    })?;
    short.execute(&case.heap, &context, &mut short_budget)?;
    assert_eq!(short.status(0), Some(LcSpectralStatus::Successful));
    assert!(short.statistical_failure(0).is_some());
    short.result(0, &case.heap, &context, setup)?;
    assert!(
        short
            .statistical_result(0, &case.heap, &context, setup)
            .is_err()
    );
    assert!(short.execute(&case.heap, &context, setup).is_err());
    assert_eq!(short_budget.usage().work, 619);
    let distinct = Rc::new(LcStatisticalDeclaration::new(
        request.spectrum().clone(),
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        setup,
    )?);
    let mut suffix = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &[
            (1, LcSpectralRequest::Statistical(Rc::clone(&request))),
            (2, LcSpectralRequest::Statistical(distinct)),
        ],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 2,
            key_bytes: 4096,
        },
        &context,
        setup,
    )?;
    let mut suffix_budget = Budget::new(Limits {
        work: 662,
        ..Limits::default()
    })?;
    suffix.execute(&case.heap, &context, &mut suffix_budget)?;
    assert_eq!(suffix.status(0), Some(LcSpectralStatus::Successful));
    assert!(suffix.statistical_failure(0).is_some());
    assert_eq!(suffix.status(1), Some(LcSpectralStatus::Blocked));
    Ok(())
}

/// A checked request attaches its represented derivative only after the declaration barrier.
/// ´test:integration:lc-statistical-declaration-attaches-both-formats´
#[test]
fn lc_statistical_declaration_attaches_both_formats() -> TestResult {
    let mut budget = shared::policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let contract = shared::derivative(&mut fixture, &mut budget)?;
    attach_declaration::<f32>(&fixture, &contract, &mut budget)?;
    attach_declaration::<f64>(&fixture, &contract, &mut budget)?;
    Ok(())
}

fn attach_declaration<P: Scalar + 'static>(
    fixture: &Fixture,
    contract: &ReciprocalDerivativeContract,
    budget: &mut Budget,
) -> TestResult {
    let case = inputs::nominal::<P>(fixture, contract, budget)?;
    let base = fixture.plan(case.original.clone(), budget)?;
    let context = ArithmeticContext::new()?;
    let foreign = inputs::nominal::<P>(fixture, contract, budget)?;
    assert!(
        LcStatisticalDeclaration::new(
            base.clone(),
            &case.heap,
            contract.clone(),
            foreign.companion,
            &context,
            budget,
        )
        .is_err()
    );
    let declaration = LcStatisticalDeclaration::new(
        base,
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        budget,
    )?;
    assert!(std::ptr::eq(
        declaration.root_jacobian().operator().native(),
        contract.exact().native(),
    ));
    let plan = declaration.attach(&case.heap, &context, budget)?;
    let result = case.heap.evaluate_lc_spectrum(&plan, &context, budget)?;
    assert_eq!(
        result.moment_assurance(),
        Some(MomentAssurance::LinearizedMoments)
    );
    Ok(())
}

/// Declaration and sealed batch admission each retain their own exact caller boundary.
/// ´test:integration:lc-statistical-admission-work-and-bytes´
#[test]
fn lc_statistical_admission_work_and_bytes() -> TestResult {
    let mut setup = shared::policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], setup.limits().clone())?;
    let contract = shared::derivative(&mut fixture, &mut setup)?;
    admission::<f32>(&fixture, &contract, &mut setup, 2408)?;
    admission::<f64>(&fixture, &contract, &mut setup, 2488)
}

#[expect(
    clippy::too_many_lines,
    reason = "one admission fixture pairs all Work and byte allowance twins"
)]
fn admission<P: Scalar + 'static>(
    fixture: &Fixture,
    contract: &ReciprocalDerivativeContract,
    setup: &mut Budget,
    batch_bytes: u64,
) -> TestResult {
    let case = inputs::nominal::<P>(fixture, contract, setup)?;
    let context = ArithmeticContext::new()?;
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        setup,
    )?;
    let base = schema.bind(&case.heap, case.original.clone(), setup)?;
    let mut declaration_budget = Budget::new(Limits::default())?;
    let request = Rc::new(LcStatisticalDeclaration::new(
        base.clone(),
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        &mut declaration_budget,
    )?);
    let work = declaration_budget.usage().work;
    let bytes = u64::try_from(size_of::<LcStatisticalDeclaration<P>>())?
        + request.root_jacobian().retained_payload_bytes();
    assert_eq!(work, 3064);
    assert_eq!(bytes, 720);
    let mut below_work = Budget::new(Limits {
        work: work - 1,
        ..Limits::default()
    })?;
    assert!(matches!(LcStatisticalDeclaration::new(
        base.clone(), &case.heap, contract.clone(), case.companion,
        &context, &mut below_work,
    ), Err(nrz_matrix::SpectralError::Exact(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::Work, .. })));
    let mut exact_work = Budget::new(Limits {
        work,
        ..Limits::default()
    })?;
    LcStatisticalDeclaration::new(
        base.clone(),
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        &mut exact_work,
    )?;
    let mut below_bytes = Budget::new(Limits {
        output_bytes: bytes - 1,
        ..Limits::default()
    })?;
    assert!(matches!(LcStatisticalDeclaration::new(
        base.clone(), &case.heap, contract.clone(), case.companion,
        &context, &mut below_bytes,
    ), Err(nrz_matrix::SpectralError::Exact(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::OutputBytes, needed: 720, .. })));
    let mut exact_bytes = Budget::new(Limits {
        output_bytes: bytes,
        ..Limits::default()
    })?;
    LcStatisticalDeclaration::new(
        base,
        &case.heap,
        contract.clone(),
        case.companion,
        &context,
        &mut exact_bytes,
    )?;
    let points = [(1, LcSpectralRequest::Statistical(Rc::clone(&request)))];
    let limits = LcSpectralBatchLimits {
        points: 1,
        bindings: 1,
        key_bytes: 4096,
    };
    let mut batch_budget = Budget::new(Limits::default())?;
    let batch = LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &points,
        limits,
        &context,
        &mut batch_budget,
    )?;
    let batch_work = batch_budget.usage().work;
    assert_eq!(batch_work, 10);
    let mut batch_below = Budget::new(Limits {
        work: batch_work - 1,
        ..Limits::default()
    })?;
    assert!(matches!(LcSpectralBatch::prepare_requests(
        &schema, &case.heap, &points, limits, &context, &mut batch_below,
    ), Err(nrz_matrix::SpectralError::Exact(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::Work, needed: 10, .. })));
    let mut batch_exact = Budget::new(Limits {
        work: batch_work,
        ..Limits::default()
    })?;
    LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &points,
        limits,
        &context,
        &mut batch_exact,
    )?;
    let logical = batch.inventory().logical_payload_bytes;
    assert_eq!(logical, batch_bytes);
    let mut bytes_below = Budget::new(Limits {
        output_bytes: logical - 1,
        ..Limits::default()
    })?;
    assert!(matches!(LcSpectralBatch::prepare_requests(
        &schema, &case.heap, &points, limits, &context, &mut bytes_below,
    ), Err(nrz_matrix::SpectralError::Exact(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::OutputBytes, needed, .. } if needed == batch_bytes)));
    let mut bytes_exact = Budget::new(Limits {
        output_bytes: logical,
        ..Limits::default()
    })?;
    LcSpectralBatch::prepare_requests(
        &schema,
        &case.heap,
        &points,
        limits,
        &context,
        &mut bytes_exact,
    )?;
    assert_eq!(batch.inventory().key_bytes, 64);
    assert!(
        LcSpectralBatch::prepare_requests(
            &schema,
            &case.heap,
            &points,
            LcSpectralBatchLimits {
                key_bytes: 63,
                ..limits
            },
            &context,
            &mut Budget::new(Limits::default())?,
        )
        .is_err()
    );
    assert_eq!(batch_below.usage().work + 1, batch_work);
    assert_eq!(below_bytes.usage().work, work);
    assert_eq!(bytes_below.usage().work, 1);
    assert_eq!(batch.inventory().points, 1);
    assert_eq!(batch.inventory().binding_capacity, 1);
    Ok(())
}

/// Both formats enclose all four exact original-box corner covariance targets and the nominal one.
/// ´test:integration:lc-root-covariance-encloses-original-corners´
#[test]
fn lc_root_covariance_encloses_original_corners() -> TestResult {
    let mut budget = shared::policy()?;
    for references in [["5", "1/10", "1/2000"], ["10", "1/5", "1/1000"]] {
        let mut fixture = Fixture::with_store_limits(references, budget.limits().clone())?;
        let contract = shared::derivative(&mut fixture, &mut budget)?;
        corners::<f32>(&fixture, &contract, &mut budget)?;
        corners::<f64>(&fixture, &contract, &mut budget)?;
    }
    Ok(())
}

/// Physical fractions are constructed independently of every emitted root or derivative endpoint.
fn corners<P: Scalar + 'static>(
    fixture: &Fixture,
    contract: &ReciprocalDerivativeContract,
    budget: &mut Budget,
) -> TestResult {
    for (inductance, capacitance) in [(15, 15), (15, 17), (17, 15), (17, 17), (16, 16)] {
        let point = [
            P::from_u8(inductance) / P::from_u8(64),
            P::from_u8(capacitance) / (P::from_u8(128) * P::from_u8(2)),
        ];
        let coefficients = [
            P::ONE / P::from_u8(128),
            P::ONE / (P::from_u8(128) * P::from_u8(4)),
        ];
        let case = inputs::prepare(
            fixture,
            contract,
            point.map(|center| [center, P::ZERO, P::ZERO]),
            coefficients,
            true,
            budget,
        )?;
        let plan = inputs::plan(fixture, &case, budget)?;
        let context = ArithmeticContext::new()?;
        let result = case.heap.evaluate_lc_spectrum(&plan, &context, budget)?;
        let values = result
            .root_covariance(&case.heap, &context)?
            .ok_or("root covariance")?;
        let original = [
            Rational::new(i64::from(inductance), 64)?,
            Rational::new(i64::from(capacitance), 256)?,
        ];
        covariance(&values, &oracle(&original)?)?;
        assert_eq!(
            result.moment_assurance(),
            Some(MomentAssurance::LinearizedMoments)
        );
        assert!(std::ptr::eq(
            plan.root_jacobian()
                .ok_or("root adapter")?
                .operator()
                .native(),
            contract.exact().native()
        ));
        assert_eq!(
            plan.statistical_identity().ok_or("model identity")?.0,
            case.heap.statistical(case.companion)?.model().id()
        );
    }
    Ok(())
}

/// For one common fluctuation, variance is `(cL/L+cC/C)^2/(4*L*C)`.
fn oracle(point: &[Rational; 2]) -> TestResult<Rational> {
    let left = Rational::new(1, 128)?.divide(&point[0])?;
    let right = Rational::new(1, 512)?.divide(&point[1])?;
    let sum = left.add(&right)?;
    let denominator = Rational::new(4, 1)?
        .multiply(&point[0])?
        .multiply(&point[1])?;
    sum.multiply(&sum)?.divide(&denominator)
}

/// Real blocks are exact zero; the two imaginary self blocks agree and the cross blocks negate.
fn covariance<P: Scalar>(
    values: &[[nrz_scalar::Enclosure<P>; 4]; 4],
    variance: &Rational,
) -> TestResult {
    for (row, entries) in values.iter().enumerate() {
        for (column, value) in entries.iter().enumerate() {
            let imaginary = row % 2 == 1 && column % 2 == 1;
            let expected = if imaginary {
                variance.multiply(&Rational::new(if row == column { 1 } else { -1 }, 1)?)?
            } else {
                Rational::new(0, 1)?
            };
            assert!(expected.enclosed(value.lower().get().to_f64(), value.upper().get().to_f64())?);
            if !imaginary {
                assert_eq!(value.lower().get().to_f64().to_bits(), 0.0_f64.to_bits());
                assert_eq!(value.upper().get().to_f64().to_bits(), 0.0_f64.to_bits());
            }
        }
    }
    Ok(())
}

/// Operator and published signed roots retain one exact derivative, model and original endpoint scope.
/// ´test:integration:lc-root-publication-shares-original-operator-jacobian´
#[test]
fn lc_root_publication_shares_original_operator_jacobian() -> TestResult {
    let mut budget = shared::policy()?;
    let mut fixture = Fixture::with_output_store_limits(budget.limits().clone())?;
    let contract = shared::derivative(&mut fixture, &mut budget)?;
    published::<f32>(&fixture, &contract, &mut budget)?;
    published::<f64>(&fixture, &contract, &mut budget)
}

/// The statistical branch leaves every deterministic bit unchanged and remains live after compaction.
fn published<P: Scalar + 'static>(
    fixture: &Fixture,
    contract: &ReciprocalDerivativeContract,
    budget: &mut Budget,
) -> TestResult {
    let quarter = P::ONE / P::from_u8(4);
    let sixteenth = P::ONE / P::from_u8(16);
    let mut case = inputs::prepare(
        fixture,
        contract,
        [
            [quarter, P::ONE / P::from_u8(64), P::ZERO],
            [
                sixteenth,
                P::ONE / (P::from_u8(128) * P::from_u8(2)),
                P::ZERO,
            ],
        ],
        [
            P::ONE / P::from_u8(128),
            P::ONE / (P::from_u8(128) * P::from_u8(4)),
        ],
        true,
        budget,
    )?;
    let context = ArithmeticContext::new()?;
    let baseline = fixture.plan(case.original.clone(), budget)?;
    let expected = case
        .heap
        .evaluate_lc_spectrum(&baseline, &context, budget)?;
    let plan = inputs::plan(fixture, &case, budget)?;
    let model = operator(fixture, &mut case, budget)?;
    assert_eq!(plan.statistical_identity().ok_or("identity")?.0, model);
    let publication = fixture.publication(plan, budget)?;
    let roots = case
        .heap
        .publish_lc_spectrum(&publication, &context, budget)?;
    let rates = roots.evaluation().imaginary_rates(&case.heap, &context)?;
    let baseline = expected.imaginary_rates(&case.heap, &context)?;
    for (actual, expected) in rates.into_iter().zip(baseline) {
        assert_eq!(
            [actual.center, actual.total, actual.error].map(|value| value.to_f64().to_bits()),
            [expected.center, expected.total, expected.error].map(|value| value.to_f64().to_bits())
        );
    }
    covariance(
        &roots
            .root_covariance(&case.heap, &context)?
            .ok_or("published covariance")?,
        &Rational::new(1, 16)?,
    )?;
    assert_eq!(
        roots.evaluation().coverage(),
        [nrz_matrix::Coverage::DeclaredBounds; 2]
    );
    partials(&roots, &case.heap, &context)?;
    drop(case.original);
    drop(case.selected);
    drop(case.derivative);
    case.heap.compact()?;
    covariance(
        &roots
            .root_covariance(&case.heap, &context)?
            .ok_or("compacted covariance")?,
        &Rational::new(1, 16)?,
    )
}

/// The native operator publishes the exact shared proof and original model used by the roots.
fn operator<P: Scalar + 'static>(
    fixture: &Fixture,
    case: &mut inputs::Case<P>,
    budget: &mut Budget,
) -> TestResult<nrz_matrix::ModelId> {
    let bound = Binding::from_symbols(
        super::operator(fixture)?,
        case.selected.clone(),
        ExecutionLimits::default(),
    )
    .with_reciprocal_statistics(case.derivative.clone(), budget)?
    .validate_with_resource_budget(&mut case.heap, budget)?;
    let candidate = bound.evaluate(bound.normalized_inputs()?)?;
    let outcome = bound.publish(candidate)?;
    let output = crate::kernel_testing::output(&outcome)?;
    let moments = case
        .heap
        .moments(case.heap.moment_companion(output.value())?)?;
    assert!(std::ptr::eq(
        moments
            .allocation_inventory()
            .operation()
            .ok_or("operation")?
            .reciprocal_jacobian()
            .ok_or("operator Jacobian")?
            .native(),
        case.derivative.contract().exact().native()
    ));
    Ok(moments.model())
}

/// At the nominal point the positive rate partials are exactly -16 and -64.
fn partials<P: Scalar + 'static>(
    roots: &nrz_matrix::PublishedLcSpectrum<P>,
    heap: &nrz_matrix::Heap,
    context: &ArithmeticContext,
) -> TestResult {
    let values = roots
        .evaluation()
        .root_partials(heap, context)?
        .ok_or("root partials")?;
    for (row, expected) in values
        .into_iter()
        .zip([[0, 0], [-16, -64], [0, 0], [16, 64]])
    {
        for (value, numerator) in row.into_iter().zip(expected) {
            assert!(
                Rational::new(numerator, 1)?
                    .enclosed(value.lower().get().to_f64(), value.upper().get().to_f64())?
            );
        }
    }
    Ok(())
}
