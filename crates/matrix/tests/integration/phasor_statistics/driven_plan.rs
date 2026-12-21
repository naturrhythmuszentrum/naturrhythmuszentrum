// SPDX-License-Identifier: AGPL-3.0-only
//! Original shared-voltage moments are a declared later consumer of the finite driven table.

use super::{TestResult, fixture, ledger};
use crate::integration::axis_phase::fixture as axis;
use crate::reciprocal_testing::oracle::Rational;
use nrz_bindings::{
    Budget, Limits,
    readings::{
        ParameterErrorReading,
        algebra::{Fault, FaultKind, Location, limits::BudgetKind},
    },
};
use nrz_matrix::{
    AxisPhasePlan, Heap, LcDrivenContinuations, LcDrivenLimits, LcDrivenPoint, LcDrivenStatistics,
    LcDrivenStatisticsAbsence, LcDrivenStatisticsDeclaration, LcDrivenStatus as Status,
    LcSpectralBatch, LcSpectralBatchLimits, LcSpectralSchema, ReadingBinding,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;

/// One original shared voltage and finite covariance family surround two fixed driven rows.
struct Case<P: Scalar> {
    /// Actual source, current and parameter versions.
    heap: Heap,
    /// Complete predeclared driven and later statistical owner.
    plan: LcDrivenStatistics<P>,
    /// Original voltage, variance and variance-error source readings.
    sources: Vec<ReadingBinding<P>>,
    exact: [Rc<ParameterErrorReading>; 3],
    /// Shared native arithmetic revision.
    context: ArithmeticContext,
}

/// A separate fixture admits the common source while both impedance roots remain unoccupied.
/// ´test:integration:lc-driven-plan-forward-statistics-source-fixture´
#[test]
fn lc_driven_plan_forward_statistics_source_fixture() -> TestResult {
    let mut binary32 = fixture::forward_case::<f32>()?;
    let binary64 = fixture::forward_case::<f64>()?;
    assert_eq!(binary32.sources.len(), 2);
    assert_eq!(binary64.sources.len(), 2);
    let _ = (&binary32.heap, &binary32.graph, &binary32.exact);
    let _ = (&binary64.heap, &binary64.graph, &binary64.exact);
    binary32.impedance_parts(0, &mut ledger()?)?;
    binary32.current_parts(0, &mut ledger()?)?;
    let duplicate = binary32.duplicate_voltage(&mut ledger()?)?;
    assert_eq!(duplicate.whole().reading(), binary32.voltage[0].reading());
    binary64.impedance_parts(1, &mut ledger()?)?;
    binary64.current_parts(1, &mut ledger()?)?;
    Ok(())
}

/// Every equation, covariance law, current and selected branch exists before execution.
fn setup<P: Scalar + 'static>(wide: bool, wrong: bool) -> TestResult<Case<P>> {
    setup_mode(wide, wrong, true)
}

fn setup_mode<P: Scalar + 'static>(wide: bool, wrong: bool, declared: bool) -> TestResult<Case<P>> {
    setup_variant(
        wide,
        declared,
        if wrong {
            Mutation::WrongTargets
        } else {
            Mutation::None
        },
    )
}

#[derive(Clone, Copy)]
enum Mutation {
    None,
    WrongTargets,
    ExchangedRows,
    ForeignLaws,
    ForeignSources,
    ForeignTable,
    RebuiltEquations,
    ChangedPointKeys,
}

#[expect(
    clippy::too_many_lines,
    reason = "the original two-format fixture keeps its mutation and admission checks in one path"
)]
fn setup_variant<P: Scalar + 'static>(
    wide: bool,
    declared: bool,
    mutation: Mutation,
) -> TestResult<Case<P>> {
    let mut shared = if matches!(mutation, Mutation::RebuiltEquations) {
        fixture::axis_case_rebuilt_equations::<P>()?
    } else {
        fixture::axis_case::<P>()?
    };
    let physical = crate::spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?;
    let l = P::parse_nearest("0.025").ok_or("L fixture")?;
    let c = P::parse_nearest("0.00001").ok_or("C fixture")?;
    let le = P::parse_nearest("0.00000001").ok_or("L radius")?;
    let ce = P::parse_nearest("0.00000000001").ok_or("C radius")?;
    let inputs = physical.import_into(
        &mut shared.heap,
        [[l, le, P::ZERO], [c, ce, P::ZERO]],
        &mut ledger()?,
    )?;
    let schema = LcSpectralSchema::new(
        &physical.graph,
        physical.law.clone(),
        LiteralLimits::default(),
        &mut ledger()?,
    )?;
    let spectrum = schema.bind(&shared.heap, inputs, &mut ledger()?)?;
    let context = ArithmeticContext::new()?;
    let other_invariants = if matches!(mutation, Mutation::ChangedPointKeys) {
        Some(LcSpectralBatch::prepare(
            &schema,
            &shared.heap,
            &[(42, spectrum.clone()), (74, spectrum.clone())],
            LcSpectralBatchLimits {
                points: 2,
                bindings: 1,
                key_bytes: 4096,
            },
            &context,
            &mut ledger()?,
        )?)
    } else {
        None
    };
    let invariants = LcSpectralBatch::prepare(
        &schema,
        &shared.heap,
        &[(41, spectrum.clone()), (73, spectrum)],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 1,
            key_bytes: 4096,
        },
        &context,
        &mut ledger()?,
    )?;
    let pi = crate::integration::pi_conversion::pi::<P>(&context, &mut ledger()?)?;
    let mut points = Vec::new();
    for (index, (key, frequency, lower, upper)) in
        [(41, 1000, "-76", "-74"), (73, 4000, "74", "76")]
            .into_iter()
            .enumerate()
    {
        let original = axis::fixture(frequency)?;
        let bounds = if wide && index == 0 {
            ["-152", "2"]
        } else {
            [lower, upper]
        };
        points.push(LcDrivenPoint::new(
            key,
            shared.publications[index].clone(),
            AxisPhasePlan::new(
                original.case.clone(),
                &pi,
                LiteralLimits::new(32, 32, 1024),
                &context,
                &mut ledger()?,
            )?,
            axis::enclosure(&original, bounds[0], bounds[1])?,
            &mut ledger()?,
        )?);
    }
    let driven = LcDrivenContinuations::prepare(
        invariants,
        points,
        &shared.heap,
        &context,
        LcDrivenLimits {
            points: 2,
            table_bytes: 32_768,
        },
        &mut ledger()?,
    )?;
    let mut exact = shared.exact;
    if matches!(mutation, Mutation::WrongTargets) {
        exact.swap(0, 1);
    }
    if matches!(mutation, Mutation::ForeignLaws) {
        exact = fixture::axis_case::<P>()?.exact;
    }
    let sources = if matches!(mutation, Mutation::ForeignSources) {
        let foreign = fixture::axis_case::<P>()?;
        [foreign.bindings[15].clone(), foreign.bindings[16].clone()]
    } else {
        [shared.bindings[15].clone(), shared.bindings[16].clone()]
    };
    let rows = if matches!(mutation, Mutation::ExchangedRows) {
        [1, 0]
    } else {
        [0, 1]
    };
    if matches!(mutation, Mutation::ForeignTable) {
        let other = setup::<P>(false, false)?;
        let declaration = LcDrivenStatisticsDeclaration::new(
            other.plan.driven(),
            other.exact,
            [other.sources[1].clone(), other.sources[2].clone()],
            [0, 1],
            LiteralLimits::default(),
            &mut ledger()?,
        )?;
        assert!(matches!(
            LcDrivenStatistics::prepare_declared(driven, declaration, &mut ledger()?),
            Err(nrz_matrix::LcDrivenError::Identity)
        ));
        return Err("covariance attachment: foreign table".into());
    }
    if let Some(other_invariants) = other_invariants {
        let declaration = LcDrivenStatisticsDeclaration::new(
            &driven,
            exact,
            sources,
            rows,
            LiteralLimits::default(),
            &mut ledger()?,
        )?;
        let mut other_points = Vec::new();
        for (index, key) in [42, 74].into_iter().enumerate() {
            let frequency = if index == 0 { 1000 } else { 4000 };
            let original = axis::fixture(frequency)?;
            other_points.push(LcDrivenPoint::new(
                key,
                shared.publications[index].clone(),
                AxisPhasePlan::new(
                    original.case.clone(),
                    &pi,
                    LiteralLimits::new(32, 32, 1024),
                    &context,
                    &mut ledger()?,
                )?,
                axis::enclosure(
                    &original,
                    if index == 0 { "-76" } else { "74" },
                    if index == 0 { "-74" } else { "76" },
                )?,
                &mut ledger()?,
            )?);
        }
        let other = LcDrivenContinuations::prepare(
            other_invariants,
            other_points,
            &shared.heap,
            &context,
            LcDrivenLimits {
                points: 2,
                table_bytes: 32_768,
            },
            &mut ledger()?,
        )?;
        assert!(matches!(
            LcDrivenStatistics::prepare_declared(other, declaration, &mut ledger()?),
            Err(nrz_matrix::LcDrivenError::Identity)
        ));
        return Err("covariance attachment: changed point keys".into());
    }
    if declared && matches!(mutation, Mutation::None) && !wide {
        let bytes = u64::try_from(std::mem::size_of::<LcDrivenStatisticsDeclaration<P>>())?;
        assert_eq!(bytes, 192);
        let mut bytes_below = Budget::new(Limits {
            output_bytes: bytes - 1,
            ..Limits::default()
        })?;
        let refusal = LcDrivenStatisticsDeclaration::new(
            &driven,
            exact.clone(),
            sources.clone(),
            rows,
            LiteralLimits::default(),
            &mut bytes_below,
        );
        assert!(
            matches!(refusal, Err(nrz_matrix::LcDrivenError::Resources(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed, ..
            } if needed == bytes))
        );
        assert_eq!(bytes_below.usage().work, 9);
        let mut bytes_exact = Budget::new(Limits {
            output_bytes: bytes,
            ..Limits::default()
        })?;
        LcDrivenStatisticsDeclaration::new(
            &driven,
            exact.clone(),
            sources.clone(),
            rows,
            LiteralLimits::default(),
            &mut bytes_exact,
        )?;
        let mut below = Budget::new(Limits {
            work: 8,
            ..Limits::default()
        })?;
        let refusal = LcDrivenStatisticsDeclaration::new(
            &driven,
            exact.clone(),
            sources.clone(),
            rows,
            LiteralLimits::default(),
            &mut below,
        );
        assert!(
            matches!(refusal, Err(nrz_matrix::LcDrivenError::Resources(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 9, ..
            }))
        );
        assert_eq!(below.usage().work, 0);
        let mut exact_stage = Budget::new(Limits {
            work: 9,
            ..Limits::default()
        })?;
        let refusal = LcDrivenStatisticsDeclaration::new(
            &driven,
            exact.clone(),
            sources.clone(),
            rows,
            LiteralLimits::default(),
            &mut exact_stage,
        );
        let mut cause = refusal
            .as_ref()
            .err()
            .map(|error| error as &(dyn std::error::Error + 'static));
        let mut child_exhausted = false;
        while let Some(error) = cause {
            if let Some(fault) = error.downcast_ref::<Fault>() {
                child_exhausted = matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        needed: 10,
                        ..
                    }
                );
                break;
            }
            cause = error.source();
        }
        assert!(child_exhausted, "{refusal:?}");
        assert_eq!(exact_stage.usage().work, 9);
    }
    let retained_exact = exact.clone();
    let plan = if declared {
        let declaration = LcDrivenStatisticsDeclaration::new(
            &driven,
            exact,
            sources,
            rows,
            LiteralLimits::default(),
            &mut ledger()?,
        )
        .map_err(|error| format!("covariance declaration: {error:?}"))?;
        LcDrivenStatistics::prepare_declared(driven, declaration, &mut ledger()?)?
    } else {
        LcDrivenStatistics::prepare(
            driven,
            exact,
            sources,
            rows,
            LiteralLimits::default(),
            &mut ledger()?,
        )?
    };
    Ok(Case {
        heap: shared.heap,
        plan,
        sources: [10, 15, 16]
            .map(|index| shared.bindings[index].clone())
            .to_vec(),
        exact: retained_exact,
        context,
    })
}

/// A checked declaration attaches the two original fixed-block currents by allocation identity.
/// ´test:integration:lc-driven-plan-forward-statistics-fixed-entrance´
#[test]
fn lc_driven_plan_forward_statistics_fixed_entrance() -> TestResult {
    fixed_entrance::<f32>()?;
    fixed_entrance::<f64>()
}

fn fixed_entrance<P: Scalar + 'static>() -> TestResult {
    let mut declared = setup_mode::<P>(false, false, true)?;
    declared
        .plan
        .execute(&mut declared.heap, &declared.context, &mut ledger()?)?;
    assert_eq!(declared.plan.status(), Status::Successful);
    let mut fixed = setup_mode::<P>(false, false, false)?;
    fixed
        .plan
        .execute(&mut fixed.heap, &fixed.context, &mut ledger()?)?;
    assert_eq!(fixed.plan.status(), Status::Successful);
    let forward = declared
        .plan
        .statistics(&declared.heap, &declared.context, &mut ledger()?)?
        .moments(&declared.heap, &declared.context)?;
    let attached = fixed
        .plan
        .statistics(&fixed.heap, &fixed.context, &mut ledger()?)?
        .moments(&fixed.heap, &fixed.context)?;
    assert_eq!(forward, attached);
    Ok(())
}

/// Row order, equations, sources and voltage identity are checked before the driven attempt.
/// ´test:integration:lc-driven-plan-forward-statistics-bind-barrier´
#[test]
fn lc_driven_plan_forward_statistics_bind_barrier() -> TestResult {
    barrier::<f32>()?;
    barrier::<f64>()
}

/// A checked declaration from another unattempted table cannot attach by equal values.
/// ´test:integration:lc-driven-plan-forward-statistics-owner-identity´
#[test]
fn lc_driven_plan_forward_statistics_owner_identity() -> TestResult {
    for mutation in [Mutation::ForeignTable, Mutation::ChangedPointKeys] {
        for binary32 in [true, false] {
            let error = if binary32 {
                setup_variant::<f32>(false, true, mutation).err()
            } else {
                setup_variant::<f64>(false, true, mutation).err()
            }
            .ok_or("foreign table refusal")?;
            assert!(error.to_string().starts_with("covariance attachment:"));
        }
    }
    Ok(())
}

fn barrier<P: Scalar + 'static>() -> TestResult {
    for mutation in [
        Mutation::WrongTargets,
        Mutation::ExchangedRows,
        Mutation::ForeignLaws,
        Mutation::ForeignSources,
        Mutation::RebuiltEquations,
    ] {
        let error = setup_variant::<P>(false, true, mutation)
            .err()
            .ok_or("expected declaration refusal")?;
        assert!(
            error.to_string().starts_with("covariance declaration:"),
            "{error}"
        );
    }
    Ok(())
}

/// The exact `-U_V/5625` cross block follows both actual current producers in one bounded attempt.
/// ´test:integration:lc-driven-plan-shared-voltage-statistics´
#[test]
fn lc_driven_plan_shared_voltage_statistics() -> TestResult {
    nominal::<f32>()?;
    nominal::<f64>()
}

/// Independent scalar rational oracles retain the signed cross block and shared source identity.
fn nominal<P: Scalar + 'static>() -> TestResult {
    let mut case = setup::<P>(false, false)?;
    let mut budget = super::fresh_budget()?;
    case.plan
        .execute(&mut case.heap, &case.context, &mut budget)?;
    assert_eq!(
        case.plan.status(),
        Status::Successful,
        "{:?}",
        reasons(&case)
    );
    assert_eq!(
        case.plan.usage().ok_or("complete attempt")?[1],
        budget.usage()
    );
    assert_eq!(
        case.plan.driven().point_keys().collect::<Vec<_>>(),
        [41, 73]
    );
    let result = case
        .plan
        .statistics(&case.heap, &case.context, &mut budget)?;
    let values = result.moments(&case.heap, &case.context)?;
    let errors = result.parameter_errors(&case.heap, &case.context)?;
    for ((value, error), numerator) in values.into_iter().zip(errors).zip([1, -1, 1]) {
        assert!(Rational::new(numerator, 22_500)?.covered(value.to_f64(), error.to_f64())?);
    }
    assert!(values[1] < P::ZERO);
    let receipt = case
        .plan
        .driven()
        .usage(nrz_matrix::LcDrivenStratum::Phase)
        .ok_or("last driven receipt")?;
    assert!(result.usage()[0].work > receipt[1].work);
    assert!(
        case.plan
            .execute(&mut case.heap, &case.context, &mut super::fresh_budget()?)
            .is_err()
    );
    Ok(())
}

/// A named unresolved current blocks the entire covariance family without a default marginal.
/// ´test:integration:lc-driven-plan-statistics-unavailable-and-refusals´
#[test]
fn lc_driven_plan_statistics_unavailable_and_refusals() -> TestResult {
    unavailable::<f32>()?;
    unavailable::<f64>()?;
    driven_stopped::<f32>()?;
    driven_stopped::<f64>()
}

fn driven_stopped<P: Scalar + 'static>() -> TestResult {
    let mut measured = setup::<P>(false, false)?;
    measured.plan.execute(
        &mut measured.heap,
        &measured.context,
        &mut super::fresh_budget()?,
    )?;
    let current = measured
        .plan
        .driven()
        .usage(nrz_matrix::LcDrivenStratum::Current)
        .ok_or("current receipt")?[0]
        .work;
    let mut case = setup::<P>(false, false)?;
    let mut policy = super::policy();
    policy.work = current + 1;
    let mut budget = Budget::new(policy)?;
    case.plan
        .execute(&mut case.heap, &case.context, &mut budget)?;
    assert_eq!(
        case.plan.absence(),
        Some(LcDrivenStatisticsAbsence::DrivenStopped)
    );
    assert!(
        case.plan
            .statistics(&case.heap, &case.context, &mut ledger()?)
            .is_err()
    );
    assert!(
        case.plan
            .execute(&mut case.heap, &case.context, &mut super::fresh_budget()?)
            .is_err()
    );
    Ok(())
}

/// A stale source before the attempt blocks its current and therefore the family.
/// ´test:integration:lc-driven-plan-forward-statistics-stale-attachment´
#[test]
fn lc_driven_plan_forward_statistics_stale_attachment() -> TestResult {
    stale_before_attempt::<f32>()?;
    stale_before_attempt::<f64>()
}

fn stale_before_attempt<P: Scalar + 'static>() -> TestResult {
    let mut case = setup::<P>(false, false)?;
    let source = case.sources[1].clone();
    let values = case.heap.reading_entries(&source)?;
    case.heap
        .replace_reading_entries(&source, &values, &mut ledger()?)?;
    case.plan
        .execute(&mut case.heap, &case.context, &mut ledger()?)?;
    assert!(matches!(
        case.plan.absence(),
        Some(LcDrivenStatisticsAbsence::CurrentUnavailable {
            row: 0,
            status: Status::Blocked,
        })
    ));
    assert!(
        case.plan
            .statistics(&case.heap, &case.context, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// All declarations are checked before execution, and an admitted wide certificate has no fallback.
fn unavailable<P: Scalar + 'static>() -> TestResult {
    assert!(setup::<P>(false, true).is_err());
    let mut case = setup::<P>(true, false)?;
    case.plan
        .execute(&mut case.heap, &case.context, &mut super::fresh_budget()?)?;
    assert_eq!(case.plan.status(), Status::Blocked, "{:?}", reasons(&case));
    assert_eq!(
        case.plan.absence(),
        Some(LcDrivenStatisticsAbsence::CurrentUnavailable {
            row: 0,
            status: Status::Undecided,
        })
    );
    assert_eq!(
        case.plan.driven().continuation(0),
        Some("retain-unresolved-reactance"),
        "{:?}",
        reasons(&case)
    );
    assert!(
        case.plan
            .statistics(&case.heap, &case.context, &mut ledger()?)
            .is_err()
    );
    case.plan
        .driven()
        .current(1, &case.heap, &case.context, &mut ledger()?)?;
    case.plan
        .driven()
        .invariants()
        .result(0, &case.heap, &case.context, &mut ledger()?)?;
    Ok(())
}

/// Actual shared voltage, source parameter and produced mean revisions retire the complete family.
/// ´test:integration:lc-driven-plan-statistics-source-and-target-lifetime´
#[test]
fn lc_driven_plan_statistics_source_and_target_lifetime() -> TestResult {
    lifetime::<f32>()?;
    lifetime::<f64>()
}

/// Equal-value replacements cannot revive historical successful statistics or their selected branches.
fn lifetime<P: Scalar + 'static>() -> TestResult {
    for index in 0..4 {
        let mut case = setup::<P>(false, false)?;
        case.plan
            .execute(&mut case.heap, &case.context, &mut super::fresh_budget()?)?;
        let target = if index < 3 {
            case.sources[index].clone()
        } else {
            case.plan
                .driven()
                .current(0, &case.heap, &case.context, &mut ledger()?)?
                .readings()
                .bindings()[0]
                .clone()
        };
        let values = case.heap.reading_entries(&target)?;
        case.heap
            .replace_reading_entries(&target, &values, &mut ledger()?)?;
        assert_eq!(case.plan.status(), Status::Successful);
        assert!(
            case.plan
                .statistics(&case.heap, &case.context, &mut ledger()?)
                .is_err()
        );
        case.plan
            .driven()
            .invariants()
            .result(0, &case.heap, &case.context, &mut ledger()?)?;
    }
    Ok(())
}

/// Literal scoped execution twins preserve deterministic current prefixes after a late statistical refusal.
/// ´test:integration:lc-driven-plan-statistics-execution-boundaries´
/// The scoped execution gains 360 receiving-store Work over unchanged operation Work: 124
/// retained-kind counts, 112 identity insertions, 12 retained-kind insertions,
/// and 112 vertex admissions. Lookup floors cancel their old graph counterparts.
#[test]
fn lc_driven_plan_statistics_execution_boundaries() -> TestResult {
    let work = [measure::<f32>()?, measure::<f64>()?];
    assert_eq!(work, [[1_161_547, 4_232], [1_161_643, 4_240]]);
    boundaries::<f32>(work[0][0])?;
    boundaries::<f64>(work[1][0])
}

/// Declaration costs remain outside this scoped execution pin; fixed wrapper bytes exclude child owners.
fn measure<P: Scalar + 'static>() -> TestResult<[u64; 2]> {
    let mut case = setup::<P>(false, false)?;
    let mut budget = super::fresh_budget()?;
    case.plan
        .execute(&mut case.heap, &case.context, &mut budget)?;
    assert_eq!(
        case.plan.status(),
        Status::Successful,
        "{:?}",
        reasons(&case)
    );
    Ok([
        budget.usage().work,
        u64::try_from(case.plan.wrapper_bytes())?,
    ])
}

/// A consumed prefix spends the same finite allowance; no retry or statistical prefix can escape.
fn boundaries<P: Scalar + 'static>(work: u64) -> TestResult {
    for (limit, prefix, success) in [(work, 0, true), (work - 1, 0, false), (work, 1, false)] {
        let mut case = setup::<P>(false, false)?;
        let mut policy = super::policy();
        policy.work = limit;
        let mut budget = Budget::new(policy)?;
        budget.work(prefix, Location::new("earlier driven statistics work"))?;
        case.plan
            .execute(&mut case.heap, &case.context, &mut budget)?;
        assert_eq!(case.plan.status() == Status::Successful, success);
        assert_eq!(
            case.plan
                .statistics(&case.heap, &case.context, &mut ledger()?)
                .is_ok(),
            success
        );
        for row in 0..2 {
            case.plan
                .driven()
                .current(row, &case.heap, &case.context, &mut ledger()?)?;
        }
        assert!(
            case.plan
                .execute(&mut case.heap, &case.context, &mut super::fresh_budget()?)
                .is_err()
        );
    }
    Ok(())
}

/// Retain concise typed child diagnostics when unavailable means block the statistical family.
fn reasons<P: Scalar + 'static>(case: &Case<P>) -> [Option<&nrz_matrix::LcDrivenError>; 3] {
    [
        case.plan.failure(),
        case.plan
            .driven()
            .failure(0, nrz_matrix::LcDrivenStratum::Decision),
        case.plan
            .driven()
            .failure(0, nrz_matrix::LcDrivenStratum::Current),
    ]
}
