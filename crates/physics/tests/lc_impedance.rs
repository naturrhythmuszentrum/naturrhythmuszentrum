// SPDX-License-Identifier: AGPL-3.0-only
//! Original driven impedance through the public physical plan.
#[path = "../../matrix/tests/integration/lc_acceptance/impedance/fixture.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture has crate-visible helpers"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared matrix fixture has other consumers"
)]
mod impedance_fixture;
#[path = "../../matrix/src/testing/phasor_solve.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture has crate-visible helpers"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared matrix fixture has other consumers"
)]
mod phasor_solve_testing;
#[path = "../../matrix/src/testing/phasor.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture has crate-visible helpers"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared matrix fixture has other consumers"
)]
mod phasor_testing;
#[path = "../../matrix/src/testing/readings.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture has crate-visible helpers"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared matrix fixture has other consumers"
)]
mod reading_testing;
#[path = "../../matrix/src/testing/spectral/mod.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture has crate-visible helpers"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared matrix fixture has other consumers"
)]
mod spectral_testing;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture uses a crate-visible import"
)]
mod test_api {
    pub(crate) use nrz_matrix::*;
}

#[path = "../../matrix/tests/integration/axis_phase/fixture.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture has crate-visible helpers"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared matrix fixture has other consumers"
)]
mod axis_fixture;

use nrz_bindings::{
    AxisPhaseImpedance, Budget, CompanionKind, Descriptor, Kind, LcDrivenImpedance, Limits,
    Measure, ReferenceDefinition, Role,
    readings::{
        CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily,
        EntryMeaning, Representation, RepresentationDefinition,
        algebra::{FaultKind, Rational, limits::BudgetKind},
    },
};
use nrz_matrix::{
    AxisPhasePlan, CompanionAdapter, EntryTicket, LcDrivenError, LcDrivenLimits, LcDrivenStatus,
    LcSpectralBatchLimits, LcSpectralSchema, PiConstant, ReadingAdapter, ReadingCoverage,
};
use nrz_physics::{
    LcCurrentSlot, LcImpedanceSlot, LcPhaseValueSlot, LcPlan, LcPlanError, LcPlanSlot,
    LcSlotBinding,
};
use nrz_scalar::{
    ArithmeticContext, Finite, LiteralLimits, NumericLiteral, PiLimits, Precision, Scalar,
};
use reading_testing::TestResult;

fn phase_output<P: Scalar + 'static>(
    plan: &AxisPhasePlan<P>,
    malformed: bool,
) -> TestResult<LcPhaseValueSlot> {
    use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
    use std::rc::Rc;
    let mut budget = budget()?;
    let mut source = reading_testing::Fixture::new(&[
        ("z", reading_testing::matrix(1, 1)),
        ("phase", reading_testing::real()),
        ("selected", reading_testing::real()),
        ("p", reading_testing::matrix(1, 1)),
        ("r", reading_testing::matrix(1, 1)),
        ("e", reading_testing::matrix(1, 1)),
        ("q", reading_testing::matrix(1, 1)),
    ])?;
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let meaning = EntryMeaning::new(
        angle.clone(),
        ReferenceDefinition::unit("phase", &angle)?,
        None,
        &mut budget,
    )?;
    let root = source.symbol("z")?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &root,
        vec![meaning.clone()],
        &mut budget,
    )?;
    let reading = source.define(
        &family,
        "phase",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![meaning],
    )?;
    let selected = source.symbol("selected")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: selected,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )?;
    let ticket = EntryTicket {
        region: 0,
        index: 0,
    };
    let adapter = ReadingAdapter::new(representation, vec![ticket.clone()], &mut budget)?;
    let mut companions = Vec::new();
    for (region, parameter, output, kind) in [
        (1, "p", "r", CompanionKind::DeterministicBound),
        (2, "e", "q", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &source.cas,
            &source.context,
            &source.symbol(parameter)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        let symbol = source.symbol(output)?;
        let companion = CompanionReading::define(
            &mut source.cas,
            &symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        companions.push(CompanionAdapter::new(
            companion,
            vec![EntryTicket { region, index: 0 }],
            vec![adapter.clone()],
            &mut budget,
        )?);
    }
    let coverage = ReadingCoverage::new(vec![ticket], vec![adapter], vec![], &mut budget)?;
    let mut branches = plan.case().phases().clone();
    if malformed {
        branches.swap(0, 1);
    }
    Ok(LcPhaseValueSlot::new(
        branches,
        Rc::new(source.cas),
        coverage,
        companions.try_into().map_err(|_| "phase radii")?,
    ))
}

fn budget() -> TestResult<Budget> {
    Ok(Budget::new(Limits::default())?)
}

fn meaning(kind: Kind) -> TestResult<EntryMeaning> {
    let descriptor = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
    let reference = ReferenceDefinition::unit("original driven coherent reference", &descriptor)?;
    Ok(EntryMeaning::new(
        descriptor,
        reference,
        None,
        &mut budget()?,
    )?)
}

fn pi<P: Scalar + 'static>(context: &ArithmeticContext) -> TestResult<PiConstant<P>> {
    let (tolerance, limits) = match P::PRECISION {
        Precision::F32 => (
            "0.0000003",
            PiLimits {
                work: 668,
                steps: 5,
                staged_bytes: 240,
                output_bytes: 64,
            },
        ),
        Precision::F64 => (
            "0.0000000000000005",
            PiLimits {
                work: 2054,
                steps: 11,
                staged_bytes: 256,
                output_bytes: 80,
            },
        ),
    };
    Ok(PiConstant::new(
        Finite::new(P::parse_nearest(tolerance).ok_or("tolerance")?)?,
        limits,
        context,
        &mut budget()?,
    )?)
}

/// One bound plan owns the original impedance and current strata in both formats.
/// ´test:integration:lc-physics-declared-driven-current´
#[test]
fn lc_physics_declared_driven_current() -> TestResult {
    driven::<f32>(false, false, false, false)?;
    driven::<f64>(false, false, false, false)
}

/// A zero-straddling enclosure leaves the successful impedance and one named continuation.
/// ´test:integration:lc-physics-declared-driven-undecided´
#[test]
fn lc_physics_declared_driven_undecided() -> TestResult {
    driven::<f32>(true, false, false, false)?;
    driven::<f64>(true, false, false, false)
}

/// A point with impedance but no current keeps its separate producer route.
/// ´test:integration:lc-physics-declared-driven-mixed-peer´
#[test]
fn lc_physics_declared_driven_mixed_peer() -> TestResult {
    driven::<f32>(false, true, false, false)?;
    driven::<f64>(false, true, false, false)
}

/// Selected phase groups survive an RHS-only write and retire with their original L/C source.
/// ´test:integration:lc-physics-declared-phase-value-retirement´
#[test]
fn lc_physics_declared_phase_value_retirement() -> TestResult {
    driven::<f32>(false, false, true, false)?;
    driven::<f64>(false, false, true, false)
}

/// A substituted exact branch refuses before the autonomous root is attempted.
/// ´test:integration:lc-physics-phase-alternative-refuses-at-bind´
#[test]
fn lc_physics_phase_alternative_refuses_at_bind() -> TestResult {
    driven::<f32>(false, false, true, true)?;
    driven::<f64>(false, false, true, true)
}

/// A refused RHS-dependent current leaves the independently selected angle available.
/// ´test:integration:lc-physics-phase-survives-current-refusal´
#[test]
fn lc_physics_phase_survives_current_refusal() -> TestResult {
    driven::<f32>(false, true, true, false)?;
    driven::<f64>(false, true, true, false)
}

#[expect(
    clippy::too_many_lines,
    reason = "the fixture binds three complete original equations before the one numerical attempt"
)]
#[expect(
    clippy::fn_params_excessive_bools,
    reason = "four fixture switches isolate independent phase and current refusal controls"
)]
fn driven<P: Scalar + 'static>(
    widen: bool,
    mixed: bool,
    phase_value: bool,
    malformed_phase: bool,
) -> TestResult {
    let context = ArithmeticContext::new()?;
    let physical = spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?;
    let mut values = Vec::new();
    for text in ["1/40", "1/100000"] {
        let decoded =
            NumericLiteral::new(text, LiteralLimits::new(32, 32, 1024))?.decode::<P>(&context)?;
        let error = decoded
            .enclosure()
            .displacement_from(decoded.center(), &context)?
            .get();
        values.push([decoded.center().get(), error, error]);
    }
    let (mut heap, lc) = physical.import(values.try_into().map_err(|_| "two inputs")?)?;
    let schema = LcSpectralSchema::new(
        &physical.graph,
        physical.law.clone(),
        LiteralLimits::default(),
        &mut budget()?,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(9), LcPlanSlot::new(41), LcPlanSlot::new(73)],
        LcSpectralBatchLimits {
            points: 3,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut budget()?,
    )?;
    let driven_limits = LcDrivenLimits {
        points: 3,
        table_bytes: 32_768,
    };
    let mut limits_below = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        plan.clone().with_driven_limits(driven_limits, &mut limits_below),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed: 1, .. })
    ));
    let mut limits_exact = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    let plan = plan.with_driven_limits(driven_limits, &mut limits_exact)?;
    assert_eq!(limits_exact.usage().work, 1);
    let pi = pi::<P>(&context)?;
    let mut inputs = Vec::new();
    let mut voltages = Vec::new();
    for (frequency, reactance, bounds) in [
        (1000, -75, ["-76", "-74"]),
        (2000, 0, ["0", "0"]),
        (4000, 75, ["74", "76"]),
    ] {
        let row = impedance_fixture::Row::<P>::new(
            &mut heap,
            reactance,
            &mut phasor_solve_testing::resources::fresh_budget()?,
        )?;
        let original = axis_fixture::fixture(frequency)?;
        let association = AxisPhaseImpedance::new(
            original.case.clone(),
            row.definition.clone(),
            &mut budget()?,
        )?;
        let definition = LcDrivenImpedance::new(
            physical.law.clone(),
            [
                Rational::parse("1/40", &mut budget()?)?,
                Rational::parse("1/100000", &mut budget()?)?,
            ],
            (
                meaning(Kind::angular_frequency()?)?,
                Rational::from_ratio(frequency, 1, &mut budget()?)?,
            ),
            meaning(Kind::Angle)?,
            association,
            &mut budget()?,
        )?;
        let phase = AxisPhasePlan::new(
            original.case.clone(),
            &pi,
            LiteralLimits::new(32, 32, 1024),
            &context,
            &mut budget()?,
        )?;
        let (transfer, voltage, coverage, companions) = row.current_parts(&mut budget()?)?;
        voltages.push(row.voltage().clone());
        let declared_bounds = if widen && frequency == 1000 {
            ["-152", "2"]
        } else {
            bounds
        };
        let output = phase_value
            .then(|| phase_output(&phase, malformed_phase && frequency == 1000))
            .transpose()?;
        let mut current = LcCurrentSlot::new(
            transfer,
            voltage,
            coverage,
            companions,
            phase,
            axis_fixture::enclosure(&original, declared_bounds[0], declared_bounds[1])?,
            LiteralLimits::default(),
        );
        if let Some(output) = output {
            current = current.with_phase_value(output);
        }
        let impedance = LcImpedanceSlot::new(
            definition,
            row.graph,
            row.impedance,
            row.radii,
            LiteralLimits::new(32, 32, 1024),
        );
        let binding = LcSlotBinding::autonomous(lc.clone()).with_impedance(impedance);
        inputs.push(if mixed && frequency == 2000 {
            binding
        } else {
            binding.with_current(current)
        });
    }
    let mut allowance = Budget::new(Limits {
        work: 10_000_000,
        ..Limits::default()
    })?;
    if malformed_phase {
        let refusal = plan.bind(&heap, &inputs, &context, &mut allowance);
        assert!(matches!(refusal, Err(LcPlanError::Impedance(cause))
            if matches!(cause.as_ref(), LcDrivenError::Decision(_))));
        return Ok(());
    }
    if !mixed {
        let duplicated = vec![inputs[0].clone(), inputs[0].clone(), inputs[2].clone()];
        assert!(matches!(
            plan.bind(&heap, &duplicated, &context, &mut allowance),
            Err(LcPlanError::OutputConflict)
        ));
    }
    let mut bound = plan.bind(&heap, &inputs, &context, &mut allowance)?;
    assert_eq!(bound.driven_statuses(9), Some([LcDrivenStatus::Pending; 4]));
    if mixed && phase_value {
        let original = heap.reading_entries(&voltages[0])?;
        heap.replace_reading_entries(&voltages[0], &original, &mut allowance)?;
        bound.execute(&mut heap, &context, &mut allowance)?;
        assert_eq!(
            bound.driven_statuses(9).map(|row| row[2]),
            Some(LcDrivenStatus::BindingRefused)
        );
        assert_eq!(
            bound.driven_statuses(9).map(|row| row[3]),
            Some(LcDrivenStatus::Successful)
        );
        assert!(bound.current(9, &heap, &context, &mut allowance).is_err());
        bound.phase_value(9, &heap, &context, &mut allowance)?;
        return Ok(());
    }
    bound.execute(&mut heap, &context, &mut allowance)?;
    let mut access_exact = Budget::new(Limits {
        work: 6,
        ..Limits::default()
    })?;
    bound.publish_impedance(9, &mut heap, &context, &mut access_exact)?;
    assert_eq!(access_exact.usage().work, 6);
    let mut access_below = Budget::new(Limits {
        work: 5,
        ..Limits::default()
    })?;
    assert!(matches!(
        bound.publish_impedance(9, &mut heap, &context, &mut access_below),
        Err(LcPlanError::Impedance(cause)) if matches!(cause.as_ref(), LcDrivenError::Resources(fault)
            if matches!(fault.kind, nrz_bindings::readings::algebra::FaultKind::Exhausted {
                budget: nrz_bindings::readings::algebra::limits::BudgetKind::Work, needed: 6, ..
            }))
    ));
    assert_eq!(access_below.usage().work, 5);
    for point in [9, 41, 73] {
        assert_eq!(
            bound.driven_statuses(point).map(|row| row[0]),
            Some(if mixed && point == 41 {
                LcDrivenStatus::NotRequested
            } else {
                LcDrivenStatus::Successful
            })
        );
        bound.publish_impedance(point, &mut heap, &context, &mut allowance)?;
    }
    assert_eq!(
        bound.driven_statuses(41).map(|row| row[2]),
        Some(if mixed {
            LcDrivenStatus::NotRequested
        } else {
            LcDrivenStatus::DomainUnavailable
        })
    );
    if phase_value {
        assert!(
            bound
                .phase_value(41, &heap, &context, &mut allowance)
                .is_err()
        );
    }
    if mixed {
        assert!(matches!(
            bound.current(41, &heap, &context, &mut allowance),
            Err(LcPlanError::NoCurrent)
        ));
    }
    if widen {
        assert_eq!(
            bound.driven_statuses(9).map(|row| row[1]),
            Some(LcDrivenStatus::Undecided)
        );
        assert_eq!(
            bound.driven_statuses(9).map(|row| row[2]),
            Some(LcDrivenStatus::Undecided)
        );
        assert!(bound.current(9, &heap, &context, &mut allowance).is_err());
    }
    for point in if widen { vec![73] } else { vec![9, 73] } {
        bound.current(point, &heap, &context, &mut allowance)?;
        if phase_value {
            bound.phase_value(point, &heap, &context, &mut allowance)?;
        }
    }
    if !widen {
        let original = heap.reading_entries(&voltages[0])?;
        heap.replace_reading_entries(&voltages[0], &original, &mut allowance)?;
        assert!(bound.current(9, &heap, &context, &mut allowance).is_err());
        if phase_value {
            bound.phase_value(9, &heap, &context, &mut allowance)?;
        }
        bound.publish_impedance(9, &mut heap, &context, &mut allowance)?;
        bound.current(73, &heap, &context, &mut allowance)?;
        let original_l = heap.reading_entries(&lc[0])?;
        heap.replace_reading_entries(&lc[0], &original_l, &mut allowance)?;
        assert!(
            bound
                .publish_impedance(9, &mut heap, &context, &mut allowance)
                .is_err()
        );
        assert!(bound.current(73, &heap, &context, &mut allowance).is_err());
        if phase_value {
            assert!(
                bound
                    .phase_value(73, &heap, &context, &mut allowance)
                    .is_err()
            );
        }
    }
    assert!(bound.execute(&mut heap, &context, &mut allowance).is_err());
    Ok(())
}

fn case<P: Scalar + 'static>(changed_source: usize, unrelated: usize) -> TestResult<u64> {
    let context = ArithmeticContext::new()?;
    let physical = spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?;
    let mut values = Vec::new();
    for text in ["1/40", "1/100000"] {
        let decoded =
            NumericLiteral::new(text, LiteralLimits::new(32, 32, 1024))?.decode::<P>(&context)?;
        let error = decoded
            .enclosure()
            .displacement_from(decoded.center(), &context)?
            .get();
        values.push([decoded.center().get(), error, error]);
    }
    let (mut heap, lc) = physical.import(values.try_into().map_err(|_| "two inputs")?)?;
    let schema = LcSpectralSchema::new(
        &physical.graph,
        physical.law.clone(),
        LiteralLimits::default(),
        &mut budget()?,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(41)],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut budget()?,
    )?;
    let row = impedance_fixture::Row::<P>::new(
        &mut heap,
        -75,
        &mut phasor_solve_testing::resources::fresh_budget()?,
    )?;
    let original = axis_fixture::fixture(1000)?;
    let association =
        AxisPhaseImpedance::new(original.case, row.definition.clone(), &mut budget()?)?;
    let definition = LcDrivenImpedance::new(
        physical.law,
        [
            Rational::parse("1/40", &mut budget()?)?,
            Rational::parse("1/100000", &mut budget()?)?,
        ],
        (
            meaning(Kind::angular_frequency()?)?,
            Rational::from_ratio(1000, 1, &mut budget()?)?,
        ),
        meaning(Kind::Angle)?,
        association,
        &mut budget()?,
    )?;
    let input = LcImpedanceSlot::new(
        definition,
        std::rc::Rc::clone(&row.graph),
        row.impedance.clone(),
        row.radii.clone(),
        LiteralLimits::new(32, 32, 1024),
    );
    let binding = LcSlotBinding::autonomous(lc.clone()).with_impedance(input);
    let mut bound = plan.bind(&heap, &[binding], &context, &mut budget()?)?;
    bound.execute(&mut heap, &context, &mut budget()?)?;
    for _ in 0..unrelated {
        spectral_testing::unrelated_readings::<P>(&mut heap, true)?;
    }
    let mut publication_budget = budget()?;
    let output = bound.publish_impedance(41, &mut heap, &context, &mut publication_budget)?;
    let publication_work = publication_budget.usage().work;
    heap.reading_entries(&output.readings().bindings()[0])?;
    let voltage = row.voltage();
    let rhs = heap.reading_entries(voltage)?;
    heap.replace_reading_entries(voltage, &rhs, &mut budget()?)?;
    heap.reading_entries(&output.readings().bindings()[0])?;
    bound.result(41, &heap, &context, &mut budget()?)?;
    let source = &lc[changed_source];
    let original = heap.reading_entries(source)?;
    heap.replace_reading_entries(source, &original, &mut budget()?)?;
    assert!(
        heap.reading_entries(&output.readings().bindings()[0])
            .is_err()
    );
    assert!(bound.result(41, &heap, &context, &mut budget()?).is_err());
    Ok(publication_work)
}

/// A checked plan produces original impedance and preserves it across an unrelated RHS write.
/// ´test:integration:lc-physics-original-impedance-lifecycle´
#[test]
fn lc_physics_original_impedance_lifecycle() -> TestResult {
    for changed_source in 0..2 {
        case::<f32>(changed_source, 0)?;
        case::<f64>(changed_source, 0)?;
    }
    Ok(())
}

/// The composed request pays the same publication Work with many unrelated retained groups.
/// ´test:integration:lc-physics-impedance-root-lookup-locality´
#[test]
fn lc_physics_impedance_root_lookup_locality() -> TestResult {
    for work in [
        [case::<f32>(0, 0)?, case::<f32>(0, 4)?],
        [case::<f64>(0, 0)?, case::<f64>(0, 4)?],
    ] {
        assert_eq!(work[0], work[1]);
    }
    Ok(())
}

/// Shared L/C points publish their own original impedance from the admitted spectrum identity.
/// ´test:integration:lc-physics-shared-lc-impedance-points´
#[test]
fn lc_physics_shared_lc_impedance_points() -> TestResult {
    shared_lc_points::<f32>(false)?;
    shared_lc_points::<f64>(false)
}

/// A foreign original expression refuses during binding, before numerical execution.
/// ´test:integration:lc-physics-impedance-declaration-refused-at-bind´
#[test]
fn lc_physics_impedance_declaration_refused_at_bind() -> TestResult {
    shared_lc_points::<f32>(true)?;
    shared_lc_points::<f64>(true)
}

fn shared_lc_points<P: Scalar + 'static>(mismatched: bool) -> TestResult {
    let context = ArithmeticContext::new()?;
    let physical = spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?;
    let mut values = Vec::new();
    for text in ["1/40", "1/100000"] {
        let decoded =
            NumericLiteral::new(text, LiteralLimits::new(32, 32, 1024))?.decode::<P>(&context)?;
        let error = decoded
            .enclosure()
            .displacement_from(decoded.center(), &context)?
            .get();
        values.push([decoded.center().get(), error, error]);
    }
    let (mut heap, lc) = physical.import(values.try_into().map_err(|_| "two inputs")?)?;
    let schema = LcSpectralSchema::new(
        &physical.graph,
        physical.law.clone(),
        LiteralLimits::default(),
        &mut budget()?,
    )?;
    let foreign = spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(41), LcPlanSlot::new(42)],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut budget()?,
    )?;
    let rows = [-75, 75]
        .map(|reactance| {
            impedance_fixture::Row::<P>::new(
                &mut heap,
                reactance,
                &mut phasor_solve_testing::resources::fresh_budget()?,
            )
        })
        .into_iter()
        .collect::<Result<Vec<_>, _>>()?;
    let mut bindings = Vec::new();
    for (frequency, row) in [1000, 4000].into_iter().zip(&rows) {
        let original = axis_fixture::fixture(frequency)?;
        let association =
            AxisPhaseImpedance::new(original.case, row.definition.clone(), &mut budget()?)?;
        let law = if mismatched && frequency == 4000 {
            foreign.law.clone()
        } else {
            physical.law.clone()
        };
        let definition = LcDrivenImpedance::new(
            law,
            [
                Rational::parse("1/40", &mut budget()?)?,
                Rational::parse("1/100000", &mut budget()?)?,
            ],
            (
                meaning(Kind::angular_frequency()?)?,
                Rational::from_ratio(frequency, 1, &mut budget()?)?,
            ),
            meaning(Kind::Angle)?,
            association,
            &mut budget()?,
        )?;
        bindings.push(
            LcSlotBinding::autonomous(lc.clone()).with_impedance(LcImpedanceSlot::new(
                definition,
                std::rc::Rc::clone(&row.graph),
                row.impedance.clone(),
                row.radii.clone(),
                LiteralLimits::new(32, 32, 1024),
            )),
        );
    }
    if mismatched {
        assert!(matches!(
            plan.bind(&heap, &bindings, &context, &mut budget()?),
            Err(LcPlanError::Impedance(error)) if matches!(&*error, LcDrivenError::Identity)
        ));
        return Ok(());
    }
    let mut bound = plan.bind(&heap, &bindings, &context, &mut budget()?)?;
    bound.execute(&mut heap, &context, &mut budget()?)?;
    for point in [41, 42] {
        let result = bound.publish_impedance(point, &mut heap, &context, &mut budget()?)?;
        heap.reading_entries(&result.readings().bindings()[0])?;
    }
    Ok(())
}
