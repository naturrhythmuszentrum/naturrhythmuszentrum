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
#[path = "../../matrix/src/testing/kernel_oracle.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "the shared oracle also serves matrix crate tests"
)]
#[allow(
    dead_code,
    reason = "the independent pi oracle uses only ordered fractions"
)]
mod kernel_oracle;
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
#[expect(
    clippy::redundant_pub_crate,
    reason = "the shared conversion fixture keeps its crate-scoped import"
)]
mod conversion_testing {
    pub(crate) use super::reading_testing::TestResult;
}
#[path = "../../matrix/src/testing/angular.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared angular fixture")]
#[allow(
    dead_code,
    unused_imports,
    reason = "frequency symbols use its channels"
)]
mod angular_testing;
#[path = "../../matrix/tests/integration/lc_acceptance/energy/recipe.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared native energy recipe")]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared recipe has other matrix controls"
)]
mod energy_recipe;
#[path = "support/frequency.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared frequency fixture")]
#[allow(
    dead_code,
    unused_imports,
    reason = "this fixture uses its joint source"
)]
mod frequency_support;
#[path = "../../matrix/tests/integration/lc_acceptance/cyclic_frequency/symbols.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared frequency symbols")]
#[allow(dead_code, unused_imports, reason = "the fixture uses one output")]
mod frequency_symbols;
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
#[path = "support/phase_output.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "the helper is included by two public integration tests"
)]
mod phase_output;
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
#[path = "../../matrix/tests/integration/pi_conversion/oracle.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "the shared oracle also serves matrix crate tests"
)]
#[allow(dead_code, reason = "the rebound checks one independent pi projection")]
mod pi_oracle;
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
#[path = "../../matrix/src/testing/shapes.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared native energy shapes")]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture has other matrix controls"
)]
mod shape_testing;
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
#[path = "../../matrix/tests/integration/lc_acceptance/support/state_fixture.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared restored state fixture")]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared fixture has other matrix controls"
)]
mod state_fixture;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture imports the matrix surface"
)]
mod test_api {
    pub(crate) use nrz_matrix::*;
}

use nrz_bindings::{
    AdmissionError, AxisPhaseImpedance, Budget, Context, Descriptor, ExponentPolicy, Kind,
    LcDrivenImpedance, Limits, Measure, ReferenceDefinition, Registry, Role,
    readings::{
        EntryMeaning,
        algebra::{FaultKind, Rational, limits::BudgetKind},
    },
};
use nrz_matrix::{
    AxisPhasePlan, ConversionContract, ConversionMode, DependencyPolicy, ExecutionLimits,
    HeapError, LcDrivenError, LcDrivenLimits, LcDrivenStatisticsAbsence, LcDrivenStatus,
    LcDrivenStratum, LcSpectralBatchLimits, LcSpectralSchema, LcSpectralStatus, LiveBindingError,
    LiveDecisionError, PiConstant,
};
use nrz_physics::{
    LcCurrentCovarianceSlot, LcCurrentSlot, LcEnergySlot, LcFrequencySlot, LcImpedanceSlot, LcPlan,
    LcPlanError, LcPlanSlot, LcSlotBinding,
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

/// One shared-voltage three-row rebound retains zero impedance and both outer current laws.
/// ´test:integration:lc-physics-shared-voltage-three-row-rebound´
#[test]
fn lc_physics_shared_voltage_three_row_rebound() -> TestResult {
    exercise::<f32>(Mode::Nominal, None, false, true)?;
    exercise::<f64>(Mode::Nominal, None, false, true)
}

/// The selected restored-state chain publishes beside the current covariance family.
/// ´test:integration:lc-physics-shared-voltage-rebound-energy´
#[test]
fn lc_physics_shared_voltage_rebound_energy() -> TestResult {
    exercise_with_late_phase::<f32>(Mode::Nominal, None, false, true, None, true, 0, 1)?;
    exercise_with_late_phase::<f64>(Mode::Nominal, None, false, true, None, true, 0, 1)?;
    Ok(())
}

/// One checked three-row request executes in three fresh heaps with the same plan and declarations.
/// ´test:integration:lc-physics-complete-request-rebinds-instances´
#[test]
fn lc_physics_complete_request_rebinds_instances() -> TestResult {
    exercise_with_late_phase::<f32>(Mode::Nominal, None, false, true, None, true, 0, 3)?;
    exercise_with_late_phase::<f64>(Mode::Nominal, None, false, true, None, true, 0, 3)?;
    Ok(())
}

/// Connected frequency remains publishable at resonance despite the unavailable current and undefined phase.
/// ´test:integration:lc-physics-resonant-frequency-domain-inventory´
#[test]
fn lc_physics_resonant_frequency_domain_inventory() -> TestResult {
    for row in [1, 2] {
        exercise_with_late_phase::<f32>(Mode::Nominal, None, false, true, None, true, row, 1)?;
        exercise_with_late_phase::<f64>(Mode::Nominal, None, false, true, None, true, row, 1)?;
    }
    Ok(())
}

/// Distinct frequency outputs at all three rows retain one compatible statistical root.
/// ´test:integration:lc-physics-simultaneous-frequency-domain-inventory´
#[test]
fn lc_physics_simultaneous_frequency_domain_inventory() -> TestResult {
    exercise_with_late_phase::<f32>(Mode::Nominal, None, false, true, None, true, 3, 1)?;
    exercise_with_late_phase::<f64>(Mode::Nominal, None, false, true, None, true, 3, 1)?;
    Ok(())
}

/// Equal-value source and either mean-target writes retire only the shared covariance family.
/// ´test:integration:lc-physics-shared-voltage-rebound-retirement´
#[test]
fn lc_physics_shared_voltage_rebound_retirement() -> TestResult {
    for source in 0..7 {
        exercise::<f32>(Mode::Nominal, Some(source), false, true)?;
        exercise::<f64>(Mode::Nominal, Some(source), false, true)?;
    }
    Ok(())
}

/// A consumed caller prefix refuses the late selected phase while preserving prior outputs.
/// ´test:integration:lc-physics-shared-voltage-rebound-late-phase-refusal´
#[test]
fn lc_physics_shared_voltage_rebound_late_phase_refusal() -> TestResult {
    for (binary32, binary64) in [(596_333, 596_477), (596_332, 596_476)] {
        assert_eq!(
            exercise_with_late_phase::<f32>(
                Mode::Nominal,
                None,
                false,
                true,
                Some(binary32),
                false,
                0,
                1
            )?,
            binary32
        );
        assert_eq!(
            exercise_with_late_phase::<f64>(
                Mode::Nominal,
                None,
                false,
                true,
                Some(binary64),
                false,
                0,
                1
            )?,
            binary64
        );
    }
    Ok(())
}

fn exercise<P: Scalar + 'static>(
    mode: Mode,
    mutation: Option<usize>,
    foreign_voltage: bool,
    resonant_peer: bool,
) -> TestResult {
    exercise_with_late_phase::<P>(
        mode,
        mutation,
        foreign_voltage,
        resonant_peer,
        None,
        false,
        0,
        1,
    )
    .map(|_| ())
}

#[expect(
    clippy::too_many_lines,
    reason = "the rebound keeps declaration, one attempt and its exact inventory together"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the shared rebound fixture varies independent refusal and publication dimensions"
)]
fn exercise_with_late_phase<P: Scalar + 'static>(
    mode: Mode,
    mutation: Option<usize>,
    foreign_voltage: bool,
    resonant_peer: bool,
    late_phase: Option<u64>,
    with_energy: bool,
    frequency_row: usize,
    instances: usize,
) -> TestResult<u64> {
    let context = ArithmeticContext::new()?;
    let mut physical = if with_energy {
        spectral_testing::Fixture::with_store_limits(
            ["5", "1/10", "1/2000"],
            Limits {
                work: 16_000_000,
                replay_work: 16_000_000,
                ..Limits::default()
            },
        )?
    } else {
        spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?
    };
    let frequency_plan = if with_energy {
        let mut budget = Budget::new(Limits {
            work: 16_000_000,
            replay_work: 16_000_000,
            ..Limits::default()
        })?;
        let derivative = frequency_support::derivative(&mut physical, &mut budget)?;
        let declarations = std::rc::Rc::new(
            Context::with_real_symbols(
                Registry::with_angle_frequency(ExponentPolicy::Rational)?,
                Limits::default(),
                &[],
            )?
            .freeze()?,
        );
        let mut outputs = Vec::new();
        for index in 0..if frequency_row == 3 { 3 } else { 1 } {
            let suffix = match index {
                0 => "",
                1 => "_middle",
                _ => "_last",
            };
            let definition = frequency_symbols::prepare_named(
                std::rc::Rc::get_mut(&mut physical.graph).ok_or("unique frequency graph")?,
                physical.law.clone(),
                &declarations,
                suffix,
                &mut budget,
            )?;
            let conversion = ConversionContract::new(
                frequency_support::shape(&declarations, definition.angular().descriptor())?,
                frequency_support::shape(&declarations, definition.descriptor())?,
                definition.map().clone(),
                LiteralLimits::default(),
                ConversionMode::Deterministic,
            )?;
            outputs.push((definition, conversion));
        }
        let pi = frequency_support::pi::<P>(&context, &mut budget)?;
        Some((derivative, outputs, pi))
    } else {
        None
    };
    let energy_owner: Option<std::rc::Rc<[nrz_matrix::CheckedOperation; 6]>> = if with_energy {
        Some(std::rc::Rc::new(
            energy_recipe::operations(&physical)?
                .try_into()
                .map_err(|_| "six energy operations")?,
        ))
    } else {
        None
    };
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
    let mut plan = LcPlan::new(
        schema.clone(),
        &points,
        LcSpectralBatchLimits {
            points: point_limit,
            bindings: if with_energy { 2 } else { 1 },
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
    if let Some(owner) = &energy_owner {
        plan = plan.with_energy_recipe(owner.clone(), &mut ledger()?)?;
    }
    let mut last_work = 0;
    for instance in 0..instances {
        let frequency_row = if frequency_row == point_limit {
            point_limit
        } else {
            (frequency_row + instance) % point_limit
        };
        let mut values = Vec::new();
        for text in ["1/40", "1/100000"] {
            let decoded = NumericLiteral::new(text, LiteralLimits::new(32, 32, 1024))?
                .decode::<P>(&context)?;
            let error = decoded
                .enclosure()
                .displacement_from(decoded.center(), &context)?
                .get();
            values.push([decoded.center().get(), error, error]);
        }
        let mut shared = if resonant_peer {
            fixture::rebound_case::<P>()?
        } else {
            fixture::forward_case::<P>()?
        };
        let substituted_voltage = foreign_voltage
            .then(|| shared.duplicate_voltage(&mut ledger()?))
            .transpose()?;
        let lc = physical.import_into(
            &mut shared.heap,
            values.try_into().map_err(|_| "two physical inputs")?,
            &mut ledger()?,
        )?;
        let frequency_joint = if with_energy {
            Some(frequency_support::joint(
                &mut shared.heap,
                &lc,
                &mut ledger()?,
            )?)
        } else {
            None
        };
        let frequency_slot = match (frequency_plan.as_ref(), frequency_joint) {
            (Some((derivative, outputs, frequency_pi)), Some(companion)) => {
                let (definition, conversion) = outputs.first().ok_or("frequency output")?;
                Some(LcFrequencySlot::new(
                    derivative.clone(),
                    companion,
                    definition.clone(),
                    conversion.clone(),
                    frequency_pi.clone(),
                ))
            }
            _ => None,
        };
        let energy_slot = if with_energy {
            let state_plan = state_fixture::plan(physical.law.state().entries())?;
            let state = state_fixture::import_as::<P>(
                &state_plan,
                &mut shared.heap,
                DependencyPolicy::Entries,
                &mut ledger()?,
            )?;
            let elements = [
                shared.heap.select_reading(&lc[0], &mut ledger()?)?,
                shared.heap.select_reading(&lc[1], &mut ledger()?)?,
            ];
            let operations = energy_owner
                .as_ref()
                .ok_or("energy recipe")?
                .as_ref()
                .clone();
            let limits =
                [12, 12, 32, 32, 12, 25].map(|limit| ExecutionLimits::new(4096, limit, limit));
            let slot = LcEnergySlot::new(
                state.bindings()[0].clone(),
                [state.bindings()[1].clone(), state.bindings()[2].clone()],
                state_plan.contract,
                elements,
                operations,
                limits,
                false,
            );
            Some((
                slot,
                energy_owner.as_ref().ok_or("energy recipe")?.clone(),
                state.bindings()[0].clone(),
            ))
        } else {
            None
        };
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
            let shared_index = if resonant_peer {
                [0, 2, 1][index]
            } else {
                index
            };
            let association = AxisPhaseImpedance::new(
                original.case.clone(),
                if shared_index == 2 {
                    shared
                        .resonant_definition()
                        .ok_or("resonant equation")?
                        .clone()
                } else {
                    shared.definitions[shared_index].clone()
                },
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
            let (transfer, mut voltage, coverage, companions) =
                shared.current_parts(shared_index, &mut ledger()?)?;
            if shared_index == 1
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
            let (impedance_coverage, impedance_companions) =
                shared.impedance_parts(shared_index, &mut ledger()?)?;
            let impedance = LcImpedanceSlot::new(
                definition,
                shared.graph.clone(),
                impedance_coverage,
                impedance_companions,
                LiteralLimits::new(32, 32, 1024),
            );
            let phase_value = resonant_peer
                .then(|| phase_output::phase_output(&phase, false))
                .transpose()?;
            let mut current = LcCurrentSlot::new(
                transfer,
                voltage,
                coverage,
                companions,
                phase,
                axis_fixture::enclosure(&original, bounds[0], bounds[1])?,
                LiteralLimits::default(),
            );
            if let Some(output) = phase_value {
                current = current.with_phase_value(output);
            }
            let mut input = LcSlotBinding::autonomous(lc.clone())
                .with_impedance(impedance)
                .with_current(current);
            if index == 0
                && let Some((slot, _, _)) = &energy_slot
            {
                input = input.with_energy(slot.clone());
            }
            if (index == frequency_row || frequency_row == point_limit)
                && let Some(base) = &frequency_slot
            {
                let slot = if frequency_row == point_limit {
                    let (_, outputs, _) = frequency_plan.as_ref().ok_or("frequency plan")?;
                    let (definition, conversion) = outputs.get(index).ok_or("frequency output")?;
                    base.with_output(definition.clone(), conversion.clone())
                } else {
                    base.clone()
                };
                input = input.with_frequency(slot);
            }
            inputs.push(input);
        }
        let covariance = LcCurrentCovarianceSlot::new(
            [41, 73],
            shared.exact.clone(),
            shared.sources.clone(),
            LiteralLimits::default(),
        );
        if with_energy {
            let (_, owner, _) = energy_slot.as_ref().ok_or("energy recipe")?;
            let below_plan = LcPlan::new(
                schema.clone(),
                &points,
                LcSpectralBatchLimits {
                    points: point_limit,
                    bindings: 1,
                    key_bytes: 4096,
                },
                &mut ledger()?,
            )?
            .with_energy_recipe(owner.clone(), &mut ledger()?)?
            .with_driven_limits(
                LcDrivenLimits {
                    points: point_limit,
                    table_bytes: 32_768,
                },
                &mut ledger()?,
            )?;
            let below = below_plan.bind(&shared.heap, &inputs, &context, &mut ledger()?);
            if frequency_row == point_limit {
                assert!(below.is_ok(), "one shared statistical root: {below:?}");
            } else {
                assert!(matches!(
                    below,
                    Err(LcPlanError::Spectral(nrz_matrix::SpectralError::Heap(
                        HeapError::Capacity
                    )))
                ));
            }
        }
        let mut budget = Budget::new(Limits {
            work: late_phase.unwrap_or(10_000_000),
            output_bytes: 4_194_304,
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
            return Ok(0);
        }
        let mut bound = plan.bind_with_covariance(
            &shared.heap,
            &inputs,
            Some(&covariance),
            &context,
            &mut budget,
        )?;
        bound.execute(&mut shared.heap, &context, &mut budget)?;
        let execution_work = budget.usage().work;
        if let Some(limit) = late_phase {
            let phase_exact = match P::PRECISION {
                Precision::F32 => 596_333,
                Precision::F64 => 596_477,
            };
            assert!(limit == phase_exact || limit + 1 == phase_exact);
            let expected = if limit == phase_exact {
                LcDrivenStatus::Successful
            } else {
                LcDrivenStatus::ResourceRefused
            };
            assert_eq!(bound.driven_statuses(73).ok_or("last row")?[3], expected);
            assert_eq!(
                bound.current_covariance_absence(),
                if limit == phase_exact {
                    None
                } else {
                    Some(LcDrivenStatisticsAbsence::DrivenStopped)
                }
            );
            if limit == phase_exact {
                assert!(
                    bound
                        .current_covariance(&shared.heap, &context, &mut budget)
                        .is_err()
                );
            }
            if limit != phase_exact {
                let mut exact_lookup = Budget::new(Limits {
                    work: 4,
                    ..Limits::default()
                })?;
                let refusal = bound
                    .driven_failure(73, LcDrivenStratum::Phase, &mut exact_lookup)?
                    .ok_or("phase failure")?;
                let LcDrivenError::Decision(cause) = refusal else {
                    return Err("phase refusal category".into());
                };
                let LiveDecisionError::Binding(cause) = cause.as_ref() else {
                    return Err("phase binding cause".into());
                };
                let LiveBindingError::Heap(HeapError::Symbols(AdmissionError::Algebra(fault))) =
                    cause.as_ref()
                else {
                    return Err("phase exact cause".into());
                };
                assert!(matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed, ..
            } if needed == phase_exact));
                assert_eq!(exact_lookup.usage().work, 4);
                let mut below_lookup = Budget::new(Limits {
                    work: 3,
                    ..Limits::default()
                })?;
                assert!(matches!(
                    bound.driven_failure(73, LcDrivenStratum::Phase, &mut below_lookup),
                    Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
                        budget: BudgetKind::Work, needed: 4, ..
                    })
                ));
            }
            assert_eq!(
                bound.driven_statuses(41).ok_or("first row")?[3],
                LcDrivenStatus::Successful
            );
            bound.phase_value(41, &shared.heap, &context, &mut ledger()?)?;
            assert_eq!(
                bound
                    .phase_value(73, &shared.heap, &context, &mut ledger()?)
                    .is_ok(),
                limit == phase_exact
            );
            for point in [41, 73] {
                bound.current(point, &shared.heap, &context, &mut ledger()?)?;
                bound.publish_impedance(point, &mut shared.heap, &context, &mut ledger()?)?;
            }
            return Ok(execution_work);
        }
        if resonant_peer {
            assert_eq!(bound.point_keys().collect::<Vec<_>>(), [41, 57, 73]);
            let root = std::ptr::from_ref(bound.result(57, &shared.heap, &context, &mut budget)?);
            let peers = match frequency_row {
                1 => [41, 73],
                2 => [41, 57],
                _ => [57, 73],
            };
            let peer_root =
                std::ptr::from_ref(bound.result(peers[0], &shared.heap, &context, &mut budget)?);
            assert!(std::ptr::eq(
                peer_root,
                bound.result(peers[1], &shared.heap, &context, &mut budget)?,
            ));
            if frequency_row == point_limit {
                assert!(std::ptr::eq(
                    root,
                    bound.result(41, &shared.heap, &context, &mut budget)?,
                ));
            }
            bound.result(41, &shared.heap, &context, &mut budget)?;
            for point in [41, 57, 73] {
                assert_eq!(bound.status(point), Some(LcSpectralStatus::Successful));
                assert_eq!(
                    bound.energy_symbols(point, 0, 0).is_some(),
                    with_energy && point == 41
                );
            }
            if with_energy {
                for point in [57, 73] {
                    assert!(matches!(
                        bound.advance_energy(point, &mut shared.heap, &context, &mut budget),
                        Err(LcPlanError::NoEnergy)
                    ));
                }
            }
            for point in [41, 73] {
                assert_eq!(
                    bound.driven_statuses(point),
                    Some([LcDrivenStatus::Successful; 4])
                );
            }
            assert_eq!(
                bound.driven_statuses(57),
                Some([
                    LcDrivenStatus::Successful,
                    LcDrivenStatus::Successful,
                    LcDrivenStatus::DomainUnavailable,
                    LcDrivenStatus::Undefined,
                ])
            );
            for (point, negative) in [(41, true), (73, false)] {
                let selected = bound.phase_value(point, &shared.heap, &context, &mut budget)?;
                let readings = selected.readings().bindings();
                assert_eq!(readings.len(), 1);
                assert_eq!(readings[0].companions().len(), 2);
                let entry = &readings[0].reading().entries()[0];
                assert_eq!(entry.descriptor().kind(), &Kind::Angle);
                assert_eq!(entry.descriptor().role(), Role::Difference);
                let value = selected.phase(&shared.heap, &context, &mut budget)?;
                let positive = if negative { value.negated() } else { value };
                assert!(positive.lower().get() > P::ZERO);
                let oracle = pi_oracle::factor(1, 2, false, 56)?;
                let lower = kernel_oracle::Rational::binary(positive.lower().get().to_f64())?;
                let upper = kernel_oracle::Rational::binary(positive.upper().get().to_f64())?;
                assert!(lower.at_most(oracle[0])?);
                assert!(oracle[1].at_most(upper)?);
            }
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
            assert_eq!(
                bound.driven_statuses(57).ok_or("resonant row")?[3],
                LcDrivenStatus::Undefined
            );
            assert!(
                bound
                    .phase_value(57, &shared.heap, &context, &mut budget)
                    .is_err()
            );
            for (point, expected) in [(41, -75), (57, 0), (73, 75)] {
                let output =
                    bound.publish_impedance(point, &mut shared.heap, &context, &mut budget)?;
                let readings = output.readings().bindings();
                let values = shared.heap.reading_entries(&readings[0])?;
                let radius = shared.heap.reading_companion_entries(&readings[2], 1)?;
                assert!(
                    kernel_oracle::Rational::new(expected, 1)?
                        .covered(values[1].to_f64(), radius[0].to_f64())?
                );
                if expected == 0 {
                    assert_eq!(values, [P::ZERO; 4]);
                } else {
                    let current = bound.current(point, &shared.heap, &context, &mut budget)?;
                    assert_eq!(current.readings().bindings().len(), 6);
                    assert_eq!(current.readings().bindings()[0].companions().len(), 8);
                }
            }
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
            return Ok(execution_work);
        }
        let frequency_published = if let Some((_, _, frequency_pi)) = &frequency_plan {
            let mut published = Vec::new();
            let mut symbols = Vec::new();
            let frequency_points: &[u64] = if frequency_row == point_limit {
                &[41, 57, 73]
            } else {
                &[match frequency_row {
                    1 => 57,
                    2 => 73,
                    _ => 41,
                }]
            };
            for &point in frequency_points {
                let result = bound.publish_frequency(
                    point,
                    &mut shared.heap,
                    frequency_pi,
                    &frequency_support::exact_policy(),
                    &context,
                    &mut budget,
                )?;
                let values = result.values(&shared.heap, &context)?;
                assert!(
                    oracle::Rational::new(2000, 1)?
                        .covered(values[0].center.to_f64(), values[0].total.to_f64())?
                );
                assert_eq!(result.readings().bindings().len(), 5);
                symbols.push(result.readings().bindings()[0].reading().symbol().clone());
                published.push(result);
            }
            if frequency_row == point_limit {
                assert_eq!(symbols.len(), 3);
                assert_ne!(symbols[0], symbols[1]);
                assert_ne!(symbols[0], symbols[2]);
                assert_ne!(symbols[1], symbols[2]);
            }
            if resonant_peer {
                for point in [41, 57, 73] {
                    assert!(matches!(
                        bound.publish_frequency(
                            point,
                            &mut shared.heap,
                            frequency_pi,
                            &frequency_support::exact_policy(),
                            &context,
                            &mut budget,
                        ),
                        Err(LcPlanError::NoFrequency)
                    ));
                }
            }
            published.into_iter().next()
        } else {
            None
        };
        let family = bound.current_covariance(&shared.heap, &context, &mut budget)?;
        let detached = (*family).clone();
        let means = family.means(&shared.heap, &context)?;
        for ((mean, numerator), point) in means.into_iter().zip([1, -1]).zip([41, 73]) {
            let current = bound.current(point, &shared.heap, &context, &mut budget)?;
            let radius = shared
                .heap
                .reading_companion_entries(&current.readings().bindings()[2], 2)?;
            assert!(
                oracle::Rational::new(numerator, 25)?.covered(mean.to_f64(), radius[0].to_f64(),)?
            );
        }
        let values = family.moments(&shared.heap, &context)?;
        let errors = family.parameter_errors(&shared.heap, &context)?;
        for ((value, error), numerator) in values.into_iter().zip(errors).zip([1, -1, 1]) {
            assert!(
                oracle::Rational::new(numerator, 22_500)?
                    .covered(value.to_f64(), error.to_f64())?
            );
        }
        assert!(values[1] < P::ZERO);
        if with_energy {
            assert!(bound.energy_output(41, 5, 0).is_none());
            let declared = bound
                .energy_symbols(41, 5, 0)
                .ok_or("declared energy output")?
                .value()
                .clone();
            let mut last = None;
            for _ in 0..6 {
                last = bound.advance_energy(41, &mut shared.heap, &context, &mut budget)?;
            }
            let result = last.ok_or("sixth energy result")?;
            let output = result.output().first().ok_or("published energy output")?;
            let binding = bound
                .energy_output(41, 5, 0)
                .ok_or("attached energy output")?;
            assert_eq!(binding.symbol(), &declared);
            shared.heap.value_by_symbol(&declared, binding)?;
            let center = shared
                .heap
                .value(output.value())?
                .region()
                .get(0, 0)?
                .to_f64();
            let radius = shared
                .heap
                .companion(output.bound().ok_or("energy bound")?)?
                .region()
                .get(0, 0)?
                .to_f64();
            assert!(oracle::Rational::new(661, 800_000)?.covered(center, radius)?);
            bound.current_covariance(&shared.heap, &context, &mut budget)?;
            let (_, _, source) = energy_slot.as_ref().ok_or("energy source")?;
            let values = shared.heap.reading_entries(source)?;
            shared
                .heap
                .replace_reading_entries(source, &values, &mut budget)?;
            assert!(shared.heap.value_by_symbol(&declared, binding).is_err());
            bound.current_covariance(&shared.heap, &context, &mut budget)?;
            frequency_published
                .as_ref()
                .ok_or("frequency publication")?
                .covariance(&shared.heap, &context)?;
            last_work = execution_work;
            continue;
        }
        if resonant_peer && mutation.is_none() {
            let selected = bound.phase_value(41, &shared.heap, &context, &mut budget)?;
            let reading = selected.readings().bindings()[0].clone();
            let original = shared.heap.reading_entries(&reading)?;
            shared
                .heap
                .replace_reading_entries(&reading, &original, &mut budget)?;
            assert!(
                bound
                    .phase_value(41, &shared.heap, &context, &mut budget)
                    .is_err()
            );
            bound.phase_value(73, &shared.heap, &context, &mut budget)?;
            bound.current_covariance(&shared.heap, &context, &mut budget)?;
        }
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
                6 => bound
                    .current(73, &shared.heap, &context, &mut budget)?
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
            if resonant_peer {
                for point in [41, 73] {
                    let observed = bound
                        .current(point, &shared.heap, &context, &mut budget)
                        .map(|_| ());
                    assert!(
                        observed.is_err(),
                        "source {source}, point {point}: {observed:?}"
                    );
                    let source_stale = matches!(source, 3 | 4);
                    assert_eq!(
                        bound
                            .phase_value(point, &shared.heap, &context, &mut budget)
                            .is_ok(),
                        !source_stale
                    );
                    assert_eq!(
                        bound
                            .publish_impedance(point, &mut shared.heap, &context, &mut budget)
                            .is_ok(),
                        !source_stale
                    );
                }
            }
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
        last_work = execution_work;
    }
    Ok(last_work)
}
