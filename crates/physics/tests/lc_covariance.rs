// SPDX-License-Identifier: AGPL-3.0-only
//! Original-expression current covariance over one shared voltage in a bound LC plan.

#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/tests/integration/axis_phase/fixture.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod axis_fixture;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/tests/integration/phasor_statistics/blocks.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod blocks;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/tests/integration/phasor_statistics/fixture.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod fixture;
#[path = "../../matrix/tests/integration/lc_acceptance/impedance/fixture.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
mod impedance_fixture;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/src/testing/reciprocal/oracle.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "independent rational oracle has other consumers"
)]
mod oracle;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/tests/integration/phasor_statistics/parameters.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod parameters;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/src/testing/phasor_solve.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod phasor_solve_testing;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/src/testing/phasor.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod phasor_testing;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/src/testing/readings.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod reading_testing;
#[allow(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture has crate-scoped items"
)]
#[path = "../../matrix/src/testing/spectral/mod.rs"]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture supports other matrix tests"
)]
mod spectral_testing;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture imports the matrix surface"
)]
mod test_api {
    pub(crate) use nrz_matrix::*;
}

use nrz_bindings::{
    AxisPhaseImpedance, Budget, Descriptor, Kind, LcDrivenImpedance, Limits, Measure,
    ReferenceDefinition, Role,
    readings::{EntryMeaning, algebra::Rational},
};
use nrz_matrix::{
    AxisPhasePlan, LcDrivenError, LcDrivenLimits, LcDrivenStatisticsAbsence, LcDrivenStatus,
    LcSpectralBatchLimits, LcSpectralSchema, PiConstant,
};
use nrz_physics::{
    LcCurrentCovarianceSlot, LcCurrentSlot, LcImpedanceSlot, LcPlan, LcPlanError, LcPlanSlot,
    LcSlotBinding,
};
use nrz_scalar::{
    ArithmeticContext, Finite, LiteralLimits, NumericLiteral, PiLimits, Precision, Scalar,
};
use phasor_solve_testing::{policy, resources::fresh_budget};
use phasor_testing::{components, tickets};
use reading_testing::{TestResult, ledger};

fn meaning(kind: Kind) -> TestResult<EntryMeaning> {
    let descriptor = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
    let reference = ReferenceDefinition::unit("original driven coherent reference", &descriptor)?;
    Ok(EntryMeaning::new(
        descriptor,
        reference,
        None,
        &mut ledger()?,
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
        &mut ledger()?,
    )?)
}

/// Both original impedance producers feed one retained common-voltage covariance family.
/// ´test:integration:lc-physics-original-current-covariance´
#[test]
fn lc_physics_original_current_covariance() -> TestResult {
    exercise::<f32>(Mode::Nominal, None, false, false)?;
    exercise::<f64>(Mode::Nominal, None, false, false)
}

/// A crossing sign retains typed absence without a covariance prefix.
/// ´test:integration:lc-physics-original-current-covariance-absence´
#[test]
fn lc_physics_original_current_covariance_absence() -> TestResult {
    exercise::<f32>(Mode::Wide, None, false, false)?;
    exercise::<f64>(Mode::Wide, None, false, false)?;
    Ok(())
}

/// Original shared voltage, parameter sources, L/C ancestors and a selected mean retire the family.
/// ´test:integration:lc-physics-original-current-covariance-retirement´
#[test]
fn lc_physics_original_current_covariance_retirement() -> TestResult {
    for source in 0..6 {
        exercise::<f32>(Mode::Nominal, Some(source), false, false)?;
        exercise::<f64>(Mode::Nominal, Some(source), false, false)?;
    }
    Ok(())
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum Mode {
    Nominal,
    Wide,
}

/// A second voltage allocation with equal original meaning refuses at the bind barrier.
/// ´test:integration:lc-physics-original-current-covariance-voltage-identity´
#[test]
fn lc_physics_original_current_covariance_voltage_identity() -> TestResult {
    exercise::<f32>(Mode::Nominal, None, true, false)?;
    exercise::<f64>(Mode::Nominal, None, true, false)
}

/// A proved zero current belongs outside the family over the two other point keys.
/// ´test:integration:lc-physics-original-current-covariance-resonant-peer´
#[test]
fn lc_physics_original_current_covariance_resonant_peer() -> TestResult {
    exercise::<f32>(Mode::Nominal, None, false, true)?;
    exercise::<f64>(Mode::Nominal, None, false, true)
}

#[expect(
    clippy::too_many_lines,
    reason = "one original-expression fixture keeps its source mutation and result checks together"
)]
fn exercise<P: Scalar + 'static>(
    mode: Mode,
    mutation: Option<usize>,
    foreign_voltage: bool,
    resonant_peer: bool,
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
    let mut shared = fixture::forward_case::<P>()?;
    let substituted_voltage = foreign_voltage
        .then(|| shared.duplicate_voltage(&mut ledger()?))
        .transpose()?;
    let lc = physical.import_into(
        &mut shared.heap,
        values.try_into().map_err(|_| "two physical inputs")?,
        &mut ledger()?,
    )?;
    let schema = LcSpectralSchema::new(
        &physical.graph,
        physical.law.clone(),
        LiteralLimits::default(),
        &mut ledger()?,
    )?;
    let points = if resonant_peer {
        vec![
            LcPlanSlot::new(41),
            LcPlanSlot::new(57),
            LcPlanSlot::new(73),
        ]
    } else {
        vec![LcPlanSlot::new(41), LcPlanSlot::new(73)]
    };
    let point_limit = points.len();
    let plan = LcPlan::new(
        schema,
        &points,
        LcSpectralBatchLimits {
            points: point_limit,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut ledger()?,
    )?
    .with_driven_limits(
        LcDrivenLimits {
            points: point_limit,
            table_bytes: 32_768,
        },
        &mut ledger()?,
    )?;
    let pi = pi::<P>(&context)?;
    let mut inputs = Vec::new();
    let first = match mode {
        Mode::Nominal => (1000, ["-76", "-74"]),
        Mode::Wide => (1000, ["-152", "2"]),
    };
    let rows = if resonant_peer {
        vec![(1000, first.1), (2000, ["0", "0"]), (4000, ["74", "76"])]
    } else {
        vec![first, (4000, ["74", "76"])]
    };
    for (index, (frequency, bounds)) in rows.into_iter().enumerate() {
        let original = axis_fixture::fixture(frequency)?;
        let shared_index = if resonant_peer && index == 2 {
            1
        } else {
            index
        };
        let middle = resonant_peer && index == 1;
        let mut construction = Budget::new(Limits {
            work: 10_000_000,
            ..Limits::default()
        })?;
        let separate = middle
            .then(|| impedance_fixture::Row::<P>::new(&mut shared.heap, 0, &mut construction))
            .transpose()?;
        let association = AxisPhaseImpedance::new(
            original.case.clone(),
            separate.as_ref().map_or_else(
                || shared.definitions[shared_index].clone(),
                |row| row.definition.clone(),
            ),
            &mut ledger()?,
        )?;
        let definition = LcDrivenImpedance::new(
            physical.law.clone(),
            [
                Rational::parse("1/40", &mut ledger()?)?,
                Rational::parse("1/100000", &mut ledger()?)?,
            ],
            (
                meaning(Kind::angular_frequency()?)?,
                Rational::from_ratio(frequency, 1, &mut ledger()?)?,
            ),
            meaning(Kind::Angle)?,
            association,
            &mut ledger()?,
        )?;
        let phase = AxisPhasePlan::new(
            original.case.clone(),
            &pi,
            LiteralLimits::new(32, 32, 1024),
            &context,
            &mut ledger()?,
        )?;
        let (transfer, mut voltage, coverage, companions) = if let Some(row) = &separate {
            row.current_parts(&mut ledger()?)?
        } else {
            shared.current_parts(shared_index, &mut ledger()?)?
        };
        if shared_index == 1
            && !middle
            && let Some(substituted) = &substituted_voltage
        {
            voltage = substituted.clone();
        }
        assert!(
            transfer
                .definition()
                .shares_allocation(definition.impedance().equation())
        );
        assert_eq!(
            voltage.whole().adapter().representation().reading(),
            transfer.definition().voltage().reading()
        );
        assert_eq!(
            voltage.whole().adapter().representation().reconstruction(),
            transfer.definition().voltage().reconstruction()
        );
        let (impedance_graph, impedance_coverage, impedance_companions) = if let Some(row) =
            &separate
        {
            (row.graph.clone(), row.impedance.clone(), row.radii.clone())
        } else {
            let (coverage, companions) = shared.impedance_parts(shared_index, &mut ledger()?)?;
            (shared.graph.clone(), coverage, companions)
        };
        let impedance = LcImpedanceSlot::new(
            definition,
            impedance_graph,
            impedance_coverage,
            impedance_companions,
            LiteralLimits::new(32, 32, 1024),
        );
        let current = LcCurrentSlot::new(
            transfer,
            voltage,
            coverage,
            companions,
            phase,
            axis_fixture::enclosure(&original, bounds[0], bounds[1])?,
            LiteralLimits::default(),
        );
        inputs.push(
            LcSlotBinding::autonomous(lc.clone())
                .with_impedance(impedance)
                .with_current(current),
        );
    }
    let covariance = LcCurrentCovarianceSlot::new(
        [41, 73],
        shared.exact.clone(),
        shared.sources.clone(),
        LiteralLimits::default(),
    );
    let mut budget = Budget::new(Limits {
        work: 10_000_000,
        ..Limits::default()
    })?;
    let autonomous_bind = plan.bind(&shared.heap, &inputs, &context, &mut ledger()?);
    assert!(
        autonomous_bind.is_ok(),
        "bind without covariance: {autonomous_bind:?}"
    );
    assert!(matches!(
        autonomous_bind?.current_covariance(&shared.heap, &context, &mut ledger()?),
        Err(LcPlanError::NoCurrent)
    ));
    if !resonant_peer {
        let unknown = LcCurrentCovarianceSlot::new(
            [41, 999],
            shared.exact.clone(),
            shared.sources.clone(),
            LiteralLimits::default(),
        );
        assert!(matches!(
            plan.bind_with_covariance(
                &shared.heap,
                &inputs,
                Some(&unknown),
                &context,
                &mut ledger()?
            ),
            Err(LcPlanError::UnknownPoint)
        ));
    }
    if foreign_voltage {
        let before = format!("{:?}", shared.heap);
        let refusal = plan.bind_with_covariance(
            &shared.heap,
            &inputs,
            Some(&covariance),
            &context,
            &mut budget,
        );
        assert!(matches!(refusal, Err(LcPlanError::Impedance(cause))
            if matches!(cause.as_ref(), LcDrivenError::Identity)));
        assert_eq!(format!("{:?}", shared.heap), before);
        return Ok(());
    }
    let mut bound = plan.bind_with_covariance(
        &shared.heap,
        &inputs,
        Some(&covariance),
        &context,
        &mut budget,
    )?;
    bound.execute(&mut shared.heap, &context, &mut budget)?;
    if resonant_peer {
        assert_eq!(
            bound.driven_statuses(57).ok_or("resonant row")?[0],
            LcDrivenStatus::Successful
        );
        assert_eq!(
            bound.driven_statuses(57).ok_or("resonant row")?[2],
            LcDrivenStatus::DomainUnavailable
        );
        assert!(
            bound
                .current(57, &shared.heap, &context, &mut budget)
                .is_err()
        );
        assert_eq!(bound.current_covariance_absence(), None);
    }
    if mode != Mode::Nominal {
        let expected = LcDrivenStatus::Undecided;
        assert_eq!(
            bound.current_covariance_absence(),
            Some(LcDrivenStatisticsAbsence::CurrentUnavailable {
                row: 0,
                status: expected,
            })
        );
        assert!(
            bound
                .current_covariance(&shared.heap, &context, &mut budget)
                .is_err()
        );
        return Ok(());
    }
    let family = bound.current_covariance(&shared.heap, &context, &mut budget)?;
    let detached = (*family).clone();
    let values = family.moments(&shared.heap, &context)?;
    let errors = family.parameter_errors(&shared.heap, &context)?;
    for ((value, error), numerator) in values.into_iter().zip(errors).zip([1, -1, 1]) {
        assert!(oracle::Rational::new(numerator, 22_500)?.covered(value.to_f64(), error.to_f64())?);
    }
    assert!(values[1] < P::ZERO);
    if let Some(source) = mutation {
        let selected = match source {
            0 => shared.voltage[0].clone(),
            1 => shared.sources[0].clone(),
            2 => shared.sources[1].clone(),
            3 => lc[0].clone(),
            4 => lc[1].clone(),
            5 => bound
                .current(41, &shared.heap, &context, &mut budget)?
                .readings()
                .bindings()[0]
                .clone(),
            _ => return Err("source index".into()),
        };
        let values = shared.heap.reading_entries(&selected)?;
        shared
            .heap
            .replace_reading_entries(&selected, &values, &mut ledger()?)?;
        assert_eq!(bound.current_covariance_absence(), None);
        assert!(
            bound
                .current_covariance(&shared.heap, &context, &mut budget)
                .is_err()
        );
    } else {
        drop(bound);
        detached.moments(&shared.heap, &context)?;
        let source = shared.sources[0].clone();
        let values = shared.heap.reading_entries(&source)?;
        shared
            .heap
            .replace_reading_entries(&source, &values, &mut ledger()?)?;
        assert!(detached.moments(&shared.heap, &context).is_err());
    }
    Ok(())
}
