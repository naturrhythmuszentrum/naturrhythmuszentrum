// SPDX-License-Identifier: AGPL-3.0-only
//! Restored-state energy uses the public physical plan's checked native chain.

#[path = "../../matrix/src/testing/angular.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared angular fixture")]
#[allow(
    dead_code,
    unused_imports,
    reason = "frequency symbols use its channels"
)]
mod angular_testing;
#[path = "support/frequency.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared frequency fixture")]
#[allow(
    dead_code,
    unused_imports,
    reason = "this fixture uses only its joint source"
)]
mod frequency_support;
#[path = "../../matrix/tests/integration/lc_acceptance/cyclic_frequency/symbols.rs"]
#[expect(clippy::redundant_pub_crate, reason = "shared frequency symbols")]
#[allow(dead_code, unused_imports, reason = "the fixture uses one output")]
mod frequency_symbols;
#[path = "../../matrix/src/testing/reciprocal/oracle.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared rational oracle serves public tests"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared oracle has other matrix controls"
)]
mod oracle;
#[path = "../../matrix/src/testing/readings.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared reading fixture serves public tests"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the fixture serves other matrix controls"
)]
mod reading_testing;
#[path = "../../matrix/tests/integration/lc_acceptance/energy/recipe.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared energy recipe serves public tests"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the fixture serves other matrix controls"
)]
mod recipe;
#[path = "../../matrix/src/testing/shapes.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared shape fixture serves public tests"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the fixture serves other matrix controls"
)]
mod shape_testing;
#[path = "../../matrix/src/testing/spectral/mod.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared spectral fixture serves public tests"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the fixture serves other matrix controls"
)]
mod spectral_testing;
#[path = "../../matrix/tests/integration/lc_acceptance/support/state_fixture.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared state fixture serves public tests"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the fixture serves other matrix controls"
)]
mod state_fixture;

use nrz_bindings::{
    Budget, Context, ExponentPolicy, Limits, Registry,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_matrix::{
    CompanionAdapter, ConversionContract, ConversionMode, DependencyPolicy, EntryTicket,
    ExecutionLimits, Extent, Heap, HeapLimits, LcSpectralBatchLimits, LcSpectralSchema,
    LiveBindingError, ReadingAdapterError, ReadingRegion, SpectralError,
};
use nrz_physics::{
    LcBoundPlan, LcEnergySlot, LcFrequencySlot, LcPlan, LcPlanError, LcPlanSlot, LcSlotBinding,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use reading_testing::TestResult;
use spectral_testing::Fixture;

const ADMISSION: [usize; 6] = [12, 12, 32, 32, 12, 25];

fn assert_exhausted(error: &(dyn std::error::Error + 'static), kind: BudgetKind, needed: u64) {
    let mut current = Some(error);
    while let Some(cause) = current {
        if let Some(fault) = cause.downcast_ref::<nrz_bindings::readings::algebra::Fault>() {
            assert!(
                matches!(fault.kind, FaultKind::Exhausted {
                budget, needed: amount, ..
            } if budget == kind && amount == needed),
                "wrong budget refusal: {fault:?}"
            );
            return;
        }
        if let Some(nrz_matrix::HeapError::Symbols(nrz_bindings::AdmissionError::Algebra(fault))) =
            cause.downcast_ref::<nrz_matrix::HeapError>()
        {
            assert!(
                matches!(fault.kind, FaultKind::Exhausted {
                budget, needed: amount, ..
            } if budget == kind && amount == needed),
                "wrong budget refusal: {fault:?}"
            );
            return;
        }
        if let Some(LcPlanError::Energy(inner)) = cause.downcast_ref::<LcPlanError>() {
            current = Some(inner.as_ref());
            continue;
        }
        current = cause.source();
    }
    panic!("missing budget refusal: {error:?}");
}

/// Both formats bind the complete energy chain before any restoration or native operation.
/// ´test:integration:lc-physics-restored-energy-chain´
#[test]
fn lc_physics_restored_energy_chain() -> TestResult {
    energy::<f32>(0.5, true, true, false)?;
    energy::<f64>(0.5, true, true, false)?;
    Ok(())
}

/// Restored energy can attach before the independent autonomous root attempt.
/// ´test:integration:lc-physics-energy-before-root-attempt´
#[test]
fn lc_physics_energy_before_root_attempt() -> TestResult {
    energy::<f32>(0.5, true, false, false)?;
    energy::<f64>(0.5, true, false, false)
}

/// Another checked coefficient cannot be presented as the LC energy half.
/// ´test:integration:lc-physics-energy-exact-half-refusal´
#[test]
fn lc_physics_energy_exact_half_refusal() -> TestResult {
    energy::<f32>(0.75, false, false, false)?;
    energy::<f64>(0.75, false, false, false)?;
    Ok(())
}

/// A statistical L/C joint record leaves the checked deterministic energy chain available.
/// ´test:integration:lc-physics-energy-beside-lc-joint´
#[test]
fn lc_physics_energy_beside_lc_joint() -> TestResult {
    energy::<f32>(0.5, true, true, true)?;
    energy::<f64>(0.5, true, true, true)
}

/// A covariance-bearing restored state refuses at bind before any energy attachment.
/// ´test:integration:lc-physics-statistical-state-energy-refuses-at-bind´
#[test]
fn lc_physics_statistical_state_energy_refuses_at_bind() -> TestResult {
    statistical_state_refusal::<f32>()?;
    statistical_state_refusal::<f64>()
}

fn statistical_state_refusal<P: Scalar + 'static>() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations: [nrz_matrix::CheckedOperation; 6] = recipe::operations(&fixture)?
        .try_into()
        .map_err(|_| "six energy operations")?;
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut Budget::new(Limits::default())?,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(7)],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut Budget::new(Limits::default())?,
    )?
    .with_energy_recipe(
        std::rc::Rc::new(operations.clone()),
        &mut Budget::new(Limits::default())?,
    )?;
    let (mut heap, lc) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = state_fixture::covariance_plan(fixture.law.state().entries())?;
    let mut regions = [[3.0, 0.25], [0.5, 0.0625], [0.125, 0.015_625], [2.0, 0.5]]
        .into_iter()
        .map(|values| {
            Ok(ReadingRegion {
                extent: Extent::new(2, 1)?,
                values: values.into_iter().map(P::from_f64_nearest).collect(),
            })
        })
        .collect::<TestResult<Vec<_>>>()?;
    for _ in 0..3 {
        regions.push(ReadingRegion {
            extent: Extent::new(2, 2)?,
            values: [0.125, -0.015_625, -0.015_625, 0.0625]
                .into_iter()
                .map(P::from_f64_nearest)
                .collect(),
        });
    }
    let state = heap.import_readings(
        std::rc::Rc::clone(&state_plan.graph),
        state_plan.coverage.clone(),
        state_plan.companions.clone(),
        &regions,
        DependencyPolicy::Entries,
        &mut Budget::new(Limits::default())?,
    )?;
    let elements = [
        heap.select_reading(&lc[0], &mut Budget::new(Limits::default())?)?,
        heap.select_reading(&lc[1], &mut Budget::new(Limits::default())?)?,
    ];
    let limits = ADMISSION.map(|limit| ExecutionLimits::new(4096, limit, limit));
    let energy = LcEnergySlot::new(
        state.bindings()[0].clone(),
        [state.bindings()[1].clone(), state.bindings()[2].clone()],
        state_plan.contract,
        elements,
        operations,
        limits,
        false,
    );
    assert!(matches!(
        plan.bind(
            &heap,
            &[LcSlotBinding::autonomous(lc).with_energy(energy)],
            &ArithmeticContext::new()?,
            &mut Budget::new(Limits::default())?
        ),
        Err(LcPlanError::EnergyStatisticalState)
    ));
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "the public energy fixture pins the bind barrier and carries the six-step acceptance through publication"
)]
#[expect(
    clippy::large_unopt_stack_frames,
    reason = "the integration fixture keeps three independent heaps and their refusal ledger together"
)]
fn energy<P: Scalar + 'static>(
    half: f64,
    success: bool,
    attempt_root: bool,
    with_joint: bool,
) -> TestResult {
    let mut fixture = if with_joint {
        Fixture::with_store_limits(
            ["5", "1/10", "1/2000"],
            Limits {
                work: 16_000_000,
                replay_work: 16_000_000,
                ..Limits::default()
            },
        )?
    } else {
        Fixture::new(["5", "1/10", "1/2000"])?
    };
    let frequency = if with_joint {
        let mut budget = Budget::new(Limits {
            work: 16_000_000,
            replay_work: 16_000_000,
            ..Limits::default()
        })?;
        let derivative = frequency_support::derivative(&mut fixture, &mut budget)?;
        let declarations = std::rc::Rc::new(
            Context::with_real_symbols(
                Registry::with_angle_frequency(ExponentPolicy::Rational)?,
                Limits::default(),
                &[],
            )?
            .freeze()?,
        );
        let definition = frequency_symbols::prepare(
            std::rc::Rc::get_mut(&mut fixture.graph).ok_or("unique frequency graph")?,
            fixture.law.clone(),
            &declarations,
            &mut budget,
        )?;
        let conversion = ConversionContract::new(
            frequency_support::shape(&declarations, definition.angular().descriptor())?,
            frequency_support::shape(&declarations, definition.descriptor())?,
            definition.map().clone(),
            LiteralLimits::default(),
            ConversionMode::Deterministic,
        )?;
        let pi = frequency_support::pi::<P>(&ArithmeticContext::new()?, &mut budget)?;
        Some((derivative, definition, conversion, pi))
    } else {
        None
    };
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut Budget::new(Limits::default())?,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(7)],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut Budget::new(Limits::default())?,
    )?;
    let (mut heap, lc) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = state_fixture::plan(fixture.law.state().entries())?;
    let state = state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut Budget::new(Limits::default())?,
    )?;
    let elements = [
        heap.select_reading(&lc[0], &mut Budget::new(Limits::default())?)?,
        heap.select_reading(&lc[1], &mut Budget::new(Limits::default())?)?,
    ];
    let companion = if with_joint {
        Some(frequency_support::joint(
            &mut heap,
            &lc,
            &mut Budget::new(Limits::default())?,
        )?)
    } else {
        None
    };
    let operations: [nrz_matrix::CheckedOperation; 6] =
        recipe::operations_with_half(&fixture, half)?
            .try_into()
            .map_err(|_| "energy recipe must have six checked operations")?;
    if with_joint {
        let mut below_declaration = Budget::new(Limits {
            work: 20_454,
            ..Limits::default()
        })?;
        let declaration_refusal = heap
            .declare_deterministic_reading(
                &lc[0],
                &elements[0],
                &operations[3].inputs()[0],
                &mut below_declaration,
            )
            .expect_err("one-below declaration Work must refuse");
        assert_exhausted(&declaration_refusal, BudgetKind::Work, 20_455);
        assert_eq!(below_declaration.usage().work, 20_454);
        let mut below_declaration_bytes = Budget::new(Limits {
            output_bytes: 2_263,
            ..Limits::default()
        })?;
        assert!(matches!(
            heap.declare_deterministic_reading(
                &lc[0],
                &elements[0],
                &operations[3].inputs()[0],
                &mut below_declaration_bytes,
            ),
            Err(nrz_matrix::CoordinateError::Exact(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::OutputBytes, needed: 2_264, ..
                })
        ));
        let mut declaration_budget = Budget::new(Limits::default())?;
        let projection = heap.declare_deterministic_reading(
            &lc[0],
            &elements[0],
            &operations[3].inputs()[0],
            &mut declaration_budget,
        )?;
        assert_eq!(declaration_budget.usage().work, 20_455);
        assert_eq!(projection.declaration_bytes()?, 2_264);
        let attachment_bytes = if std::mem::size_of::<P>() == 4 {
            4_304
        } else {
            4_328
        };
        assert_eq!(projection.attachment_bytes()?, attachment_bytes);
        let mut below_attachment_bytes = Budget::new(Limits {
            output_bytes: attachment_bytes - 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            heap.attach_deterministic_reading(&projection, &mut below_attachment_bytes),
            Err(nrz_matrix::CoordinateError::Exact(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::OutputBytes, needed, ..
                } if needed == attachment_bytes)
        ));
        let mut below_attachment = Budget::new(Limits {
            work: 1_980,
            ..Limits::default()
        })?;
        let attachment_refusal = heap
            .attach_deterministic_reading(&projection, &mut below_attachment)
            .expect_err("one-below attachment Work must refuse");
        assert_exhausted(&attachment_refusal, BudgetKind::Work, 1_981);
        assert_eq!(below_attachment.usage().work, 1_980);
        let mut attachment_budget = Budget::new(Limits::default())?;
        let value = heap.attach_deterministic_reading(&projection, &mut attachment_budget)?;
        assert_eq!(attachment_budget.usage().work, 1_981);
        heap.value_by_symbol(projection.symbols().value(), &value)?;
    }
    let owner = std::rc::Rc::new(operations.clone());
    let owner_bytes = u64::try_from(std::mem::size_of::<
        std::rc::Rc<[nrz_matrix::CheckedOperation; 6]>,
    >())?;
    let mut exact_owner_bytes = Budget::new(Limits {
        output_bytes: owner_bytes,
        ..Limits::default()
    })?;
    plan.clone()
        .with_energy_recipe(owner.clone(), &mut exact_owner_bytes)?;
    let mut below_owner_bytes = Budget::new(Limits {
        output_bytes: owner_bytes - 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        plan.clone().with_energy_recipe(owner.clone(), &mut below_owner_bytes),
        Err(LcPlanError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed, ..
            } if needed == owner_bytes)
    ));
    assert_eq!(below_owner_bytes.usage().work, 1);
    let mut exact_owner = Budget::new(Limits {
        work: 7,
        ..Limits::default()
    })?;
    plan.clone()
        .with_energy_recipe(owner.clone(), &mut exact_owner)?;
    assert_eq!(exact_owner.usage().work, 7);
    let mut below_owner = Budget::new(Limits {
        work: 6,
        ..Limits::default()
    })?;
    assert!(matches!(
        plan.clone().with_energy_recipe(owner.clone(), &mut below_owner),
        Err(LcPlanError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 7, ..
            })
    ));
    assert_eq!(below_owner.usage().work, 6);
    let plan = plan.with_energy_recipe(owner, &mut Budget::new(Limits::default())?)?;
    if success {
        for (index, operation) in operations.iter().enumerate() {
            assert!(
                operation.is_lc_energy_step(index),
                "wrong native step {index}"
            );
        }
    }
    let limits = ADMISSION.map(|limit| ExecutionLimits::new(4096, limit, limit));
    if success {
        let replacement: [nrz_matrix::CheckedOperation; 6] = recipe::operations(&fixture)?
            .try_into()
            .map_err(|_| "replacement energy recipe must have six checked operations")?;
        let substituted = LcEnergySlot::new(
            state.bindings()[0].clone(),
            [state.bindings()[1].clone(), state.bindings()[2].clone()],
            state_plan.contract.clone(),
            elements.clone(),
            replacement,
            limits,
            false,
        );
        let alternate = [LcSlotBinding::autonomous(lc.clone()).with_energy(substituted)];
        let refusal = plan.bind(
            &heap,
            &alternate,
            &ArithmeticContext::new()?,
            &mut Budget::new(Limits::default())?,
        );
        assert!(matches!(
            refusal,
            Err(LcPlanError::Energy(error))
                if matches!(&*error, nrz_matrix::ForwardError::WrongOperand)
        ));
        heap.value_by_symbol(elements[0].symbol(), &elements[0])?;
        heap.value_by_symbol(elements[1].symbol(), &elements[1])?;
    }
    let energy = LcEnergySlot::new(
        state.bindings()[0].clone(),
        [state.bindings()[1].clone(), state.bindings()[2].clone()],
        state_plan.contract.clone(),
        elements.clone(),
        operations.clone(),
        limits,
        false,
    );
    if with_joint {
        let moments = LcEnergySlot::new(
            state.bindings()[0].clone(),
            [state.bindings()[1].clone(), state.bindings()[2].clone()],
            state_plan.contract.clone(),
            elements.clone(),
            operations.clone(),
            limits,
            true,
        );
        assert!(matches!(
            plan.bind(
                &heap,
                &[LcSlotBinding::autonomous(lc.clone()).with_energy(moments)],
                &ArithmeticContext::new()?,
                &mut Budget::new(Limits::default())?,
            ),
            Err(LcPlanError::EnergyMomentsUnavailable)
        ));
        heap.value_by_symbol(elements[0].symbol(), &elements[0])?;
    }
    if with_joint {
        let other_lc = fixture.import_into(
            &mut heap,
            [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
                .map(|row| row.map(P::from_f64_nearest)),
            &mut Budget::new(Limits::default())?,
        )?;
        let substituted =
            heap.select_reading(&other_lc[0], &mut Budget::new(Limits::default())?)?;
        let wrong = LcEnergySlot::new(
            state.bindings()[0].clone(),
            [state.bindings()[1].clone(), state.bindings()[2].clone()],
            state_plan.contract.clone(),
            [substituted, elements[1].clone()],
            operations.clone(),
            limits,
            false,
        );
        assert!(matches!(
            plan.bind(
                &heap,
                &[LcSlotBinding::autonomous(lc.clone()).with_energy(wrong)],
                &ArithmeticContext::new()?,
                &mut Budget::new(Limits::default())?,
            ),
            Err(LcPlanError::Energy(error))
                if matches!(&*error, nrz_matrix::ForwardError::Coordinate(nrz_matrix::CoordinateError::Identity))
        ));
    }
    let energy_from_first_heap = energy.clone();
    let context = ArithmeticContext::new()?;
    let mut input = LcSlotBinding::autonomous(lc.clone()).with_energy(energy);
    if let (Some((derivative, definition, conversion, pi)), Some(companion)) =
        (frequency.as_ref(), companion)
    {
        input = input.with_frequency(LcFrequencySlot::new(
            derivative.clone(),
            companion,
            definition.clone(),
            conversion.clone(),
            pi.clone(),
        ));
    }
    let inputs = [input];
    if with_joint {
        let energy_only =
            [LcSlotBinding::autonomous(lc.clone()).with_energy(energy_from_first_heap.clone())];
        let mut below_projection_bytes = Budget::new(Limits {
            output_bytes: 12_983,
            ..Limits::default()
        })?;
        let Err(projection_byte_refusal) =
            plan.bind(&heap, &energy_only, &context, &mut below_projection_bytes)
        else {
            panic!("one-below projection inventory must refuse");
        };
        assert_exhausted(&projection_byte_refusal, BudgetKind::OutputBytes, 12_984);
        plan.bind(
            &heap,
            &energy_only,
            &context,
            &mut Budget::new(Limits {
                output_bytes: 12_984,
                ..Limits::default()
            })?,
        )?;
        let bind_bytes = if std::mem::size_of::<P>() == 4 {
            457_008
        } else {
            457_040
        };
        let mut below_bytes = Budget::new(Limits {
            output_bytes: bind_bytes - 1,
            ..Limits::default()
        })?;
        let Err(bind_byte_refusal) = plan.bind(&heap, &inputs, &context, &mut below_bytes) else {
            panic!("one-below combined bind bytes must refuse");
        };
        assert_exhausted(&bind_byte_refusal, BudgetKind::OutputBytes, bind_bytes);
        let mut exact_bytes = Budget::new(Limits {
            output_bytes: bind_bytes,
            ..Limits::default()
        })?;
        plan.bind(&heap, &inputs, &context, &mut exact_bytes)?;
    }
    if success {
        let mut below = Budget::new(Limits {
            work: 10,
            ..Limits::default()
        })?;
        assert!(matches!(
            plan.bind(&heap, &inputs, &context, &mut below),
            Err(LcPlanError::Exact(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, needed: 11, ..
                })
        ));
        assert_eq!(below.usage().work, 10);
        let mut exact = Budget::new(Limits {
            work: 11,
            ..Limits::default()
        })?;
        let exact_refusal = plan.bind(&heap, &inputs, &context, &mut exact);
        assert!(matches!(
            exact_refusal,
            Err(LcPlanError::Spectral(SpectralError::Live(
                LiveBindingError::Adapter(ReadingAdapterError::Resources(fault))
            )))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, needed: 12, ..
                })
        ));
        assert_eq!(exact.usage().work, 11);
    }
    if with_joint {
        let mut below = Budget::new(Limits {
            work: 125_659,
            ..Limits::default()
        })?;
        let bind_refusal = plan
            .bind(&heap, &inputs, &context, &mut below)
            .expect_err("one-below combined bind Work must refuse");
        assert_exhausted(&bind_refusal, BudgetKind::Work, 125_660);
        assert_eq!(below.usage().work, 125_659);
    }
    let mut budget = Budget::new(Limits::default())?;
    let bound = plan.bind(&heap, &inputs, &context, &mut budget);
    if !success {
        assert!(matches!(bound, Err(LcPlanError::EnergyDefinition)));
        return Ok(());
    }
    let mut bound = bound?;
    if with_joint {
        assert_eq!(budget.usage().work, 125_660);
    }
    if attempt_root {
        bound.execute(&mut heap, &context, &mut budget)?;
        bound.result(7, &heap, &context, &mut budget)?;
    }
    let frequency_output = if let Some((_, _, _, pi)) = &frequency {
        Some(bound.publish_frequency(
            7,
            &mut heap,
            pi,
            &frequency_support::exact_policy(),
            &context,
            &mut budget,
        )?)
    } else {
        None
    };
    let declared = bound
        .energy_symbols(7, 5, 0)
        .ok_or("energy declaration")?
        .value()
        .clone();
    assert!(bound.energy_output(7, 5, 0).is_none());
    let mut last = None;
    let mut chain_limits = Limits::default();
    if with_joint {
        chain_limits.work = 68_938;
    }
    let mut chain_budget = Budget::new(chain_limits)?;
    for _ in 0..6 {
        last = bound.advance_energy(7, &mut heap, &context, &mut chain_budget)?;
    }
    if with_joint {
        assert_eq!(chain_budget.usage().work, 68_938);
    }
    let result = last.ok_or("energy result")?;
    let output = result.output().first().ok_or("energy output")?;
    let binding = bound.energy_output(7, 5, 0).ok_or("energy binding")?;
    assert_eq!(binding.symbol(), &declared);
    heap.value_by_symbol(&declared, binding)?;
    let center = heap.value(output.value())?.region().get(0, 0)?.to_f64();
    let total = heap
        .companion(output.bound().ok_or("energy bound")?)?
        .region()
        .get(0, 0)?
        .to_f64();
    assert!(oracle::Rational::new(37, 128)?.covered(center, total)?);
    if let Some(published) = &frequency_output {
        let original = heap.reading_entries(&state.bindings()[0])?;
        heap.replace_reading_entries(&state.bindings()[0], &original, &mut budget)?;
        assert!(heap.value_by_symbol(&declared, binding).is_err());
        heap.reading_entries(&published.readings().bindings()[0])?;
        let stale_projection = heap.declare_deterministic_reading(
            &lc[0],
            &elements[0],
            &operations[3].inputs()[0],
            &mut Budget::new(Limits::default())?,
        )?;
        let companion = heap.reading_companion_entries(&lc[0], 0)?;
        heap.replace_reading_companion_entries(&lc[0], 0, &companion, &mut budget)?;
        let before = format!("{heap:?}");
        assert!(
            heap.attach_deterministic_reading(&stale_projection, &mut budget)
                .is_err()
        );
        assert_eq!(format!("{heap:?}"), before);
    }
    let (mut second_heap, second_lc) = fixture.import::<P>(
        [[0.125, 0.007_812_5, 0.0], [0.031_25, 0.001_953_125, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let second_state = state_fixture::import_as::<P>(
        &state_plan,
        &mut second_heap,
        DependencyPolicy::Entries,
        &mut Budget::new(Limits::default())?,
    )?;
    let second_elements = [
        second_heap.select_reading(&second_lc[0], &mut Budget::new(Limits::default())?)?,
        second_heap.select_reading(&second_lc[1], &mut Budget::new(Limits::default())?)?,
    ];
    let second_energy = LcEnergySlot::new(
        second_state.bindings()[0].clone(),
        [
            second_state.bindings()[1].clone(),
            second_state.bindings()[2].clone(),
        ],
        state_plan.contract.clone(),
        second_elements,
        operations.clone(),
        limits,
        false,
    );
    let foreign =
        [LcSlotBinding::autonomous(second_lc.clone()).with_energy(energy_from_first_heap)];
    let before_foreign = format!("{second_heap:?}");
    let foreign_result = plan.bind(
        &second_heap,
        &foreign,
        &context,
        &mut Budget::new(Limits::default())?,
    );
    assert!(
        foreign_result.is_err(),
        "foreign energy slot bound successfully"
    );
    assert_eq!(format!("{second_heap:?}"), before_foreign);
    let mut second_input = LcSlotBinding::autonomous(second_lc.clone()).with_energy(second_energy);
    if let Some((derivative, definition, conversion, pi)) = &frequency {
        let companion = frequency_support::joint(
            &mut second_heap,
            &second_lc,
            &mut Budget::new(Limits::default())?,
        )?;
        second_input = second_input.with_frequency(LcFrequencySlot::new(
            derivative.clone(),
            companion,
            definition.clone(),
            conversion.clone(),
            pi.clone(),
        ));
    }
    let second_inputs = [second_input];
    let mut second_budget = Budget::new(Limits::default())?;
    let mut second = plan.bind(&second_heap, &second_inputs, &context, &mut second_budget)?;
    second.execute(&mut second_heap, &context, &mut second_budget)?;
    second.result(7, &second_heap, &context, &mut second_budget)?;
    let second_frequency = if let Some((_, _, _, pi)) = &frequency {
        Some(second.publish_frequency(
            7,
            &mut second_heap,
            pi,
            &frequency_support::exact_policy(),
            &context,
            &mut second_budget,
        )?)
    } else {
        None
    };
    assert!(second.energy_output(7, 5, 0).is_none());
    let mut second_result = None;
    for _ in 0..6 {
        second_result = second.advance_energy(7, &mut second_heap, &context, &mut second_budget)?;
    }
    let second_output = *second_result
        .ok_or("second energy result")?
        .output()
        .first()
        .ok_or("second energy output")?;
    let second_center = second_heap
        .value(second_output.value())?
        .region()
        .get(0, 0)?
        .to_f64();
    let second_total = second_heap
        .companion(second_output.bound().ok_or("second energy bound")?)?
        .region()
        .get(0, 0)?
        .to_f64();
    assert!(oracle::Rational::new(37, 256)?.covered(second_center, second_total)?);
    if let Some(published) = &second_frequency {
        let energy_binding = second
            .energy_output(7, 5, 0)
            .ok_or("second energy binding")?;
        let original = second_heap.reading_entries(&second_lc[0])?;
        second_heap.replace_reading_entries(&second_lc[0], &original, &mut second_budget)?;
        assert!(
            second_heap
                .value_by_symbol(energy_binding.symbol(), energy_binding)
                .is_err()
        );
        assert!(
            second_heap
                .reading_entries(&published.readings().bindings()[0])
                .is_err()
        );
    }
    if with_joint {
        let (mut refusal_heap, refusal_lc) = fixture.import::<P>(
            [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
                .map(|row| row.map(P::from_f64_nearest)),
        )?;
        frequency_support::joint(
            &mut refusal_heap,
            &refusal_lc,
            &mut Budget::new(Limits::default())?,
        )?;
        let refusal_state = state_fixture::import_as::<P>(
            &state_plan,
            &mut refusal_heap,
            DependencyPolicy::Entries,
            &mut Budget::new(Limits::default())?,
        )?;
        let refusal_elements = [
            refusal_heap.select_reading(&refusal_lc[0], &mut Budget::new(Limits::default())?)?,
            refusal_heap.select_reading(&refusal_lc[1], &mut Budget::new(Limits::default())?)?,
        ];
        let refusal_energy = LcEnergySlot::new(
            refusal_state.bindings()[0].clone(),
            [
                refusal_state.bindings()[1].clone(),
                refusal_state.bindings()[2].clone(),
            ],
            state_plan.contract.clone(),
            refusal_elements,
            operations.clone(),
            limits,
            false,
        );
        let mut refusal = plan.bind(
            &refusal_heap,
            &[LcSlotBinding::autonomous(refusal_lc).with_energy(refusal_energy)],
            &context,
            &mut Budget::new(Limits::default())?,
        )?;
        let mut below_chain = Budget::new(Limits {
            work: 68_937,
            ..Limits::default()
        })?;
        let mut refused = None;
        for _ in 0..6 {
            match refusal.advance_energy(7, &mut refusal_heap, &context, &mut below_chain) {
                Ok(Some(_)) => {}
                Err(error) => {
                    assert_exhausted(&error, BudgetKind::Work, 68_938);
                    refused = Some(error);
                    break;
                }
                Ok(None) => return Err("energy chain ended before six operations".into()),
            }
        }
        let saved_request_error = refused.ok_or("expected final Work refusal")?;
        assert_eq!(below_chain.usage().work, 68_937);
        assert!(refusal.energy_output(7, 5, 0).is_none());
        assert!(refusal.energy_output(7, 0, 0).is_some());
        assert!(
            refusal
                .advance_energy(7, &mut refusal_heap, &context, &mut below_chain)
                .is_err()
        );
        let original_error = format!("{saved_request_error:?}");
        let retained = refusal
            .energy_projection_output(7, 0)
            .ok_or("retained first projection")?
            .clone();
        for step in (0..6).rev() {
            if let Some(binding) = refusal.energy_output(7, step, 0) {
                refusal_heap
                    .retire_by_symbol(binding.symbol(), binding)
                    .map_err(|error| format!("retire operation {step}: {error:?}"))?;
            }
        }
        for index in (0..2).rev() {
            if let Some(binding) = refusal.energy_restored_output(7, index) {
                let retired = refusal_heap.retire_by_symbol(binding.symbol(), binding);
                assert!(retired.is_ok(), "retire selection {index}: {retired:?}");
            }
        }
        for index in (0..2).rev() {
            if let Some(binding) = refusal.energy_projection_output(7, index) {
                refusal_heap
                    .retire_by_symbol(binding.symbol(), binding)
                    .map_err(|error| format!("retire projection {index}: {error:?}"))?;
            }
        }
        assert!(
            refusal_heap
                .retire_by_symbol(retained.symbol(), &retained)
                .is_err()
        );
        assert_eq!(format!("{saved_request_error:?}"), original_error);
        let chain_bytes = if std::mem::size_of::<P>() == 4 {
            72_322
        } else {
            72_498
        };
        let Err(chain_byte_refusal) = energy_chain_with_bytes::<P>(
            &fixture,
            &state_plan,
            &plan,
            &operations,
            limits,
            chain_bytes - 1,
        )?
        else {
            panic!("one-below chain bytes must refuse");
        };
        assert_exhausted(&chain_byte_refusal, BudgetKind::OutputBytes, chain_bytes);
        assert!(
            energy_chain_with_bytes::<P>(
                &fixture,
                &state_plan,
                &plan,
                &operations,
                limits,
                chain_bytes,
            )?
            .is_ok()
        );
        stale_projection_retry::<P>(&fixture, &state_plan, &plan, &operations, limits)?;
        for keep_bound in [false, true] {
            let mut missing_heap = Heap::new(HeapLimits::default())?;
            let sources = fixture
                .companions
                .iter()
                .enumerate()
                .filter(|(index, _)| *index >= 2 || (keep_bound && *index == 0));
            let companions = sources
                .enumerate()
                .map(|(index, (_, source))| {
                    Ok(CompanionAdapter::new(
                        source.companion().clone(),
                        vec![EntryTicket {
                            region: 2,
                            index: u64::try_from(index)?,
                        }],
                        source.targets().to_vec(),
                        &mut Budget::new(Limits::default())?,
                    )?)
                })
                .collect::<TestResult<Vec<_>>>()?;
            let mut radius_values = Vec::new();
            if keep_bound {
                radius_values.push(P::from_f64_nearest(0.015_625));
            }
            radius_values.extend([P::from_f64_nearest(0.003_906_25), P::ZERO]);
            let regions = [
                ReadingRegion {
                    extent: Extent::new(1, 1)?,
                    values: vec![P::from_f64_nearest(0.25)],
                },
                ReadingRegion {
                    extent: Extent::new(1, 1)?,
                    values: vec![P::from_f64_nearest(0.0625)],
                },
                ReadingRegion {
                    extent: Extent::new(radius_values.len(), 1)?,
                    values: radius_values,
                },
            ];
            let missing_lc: [nrz_matrix::ReadingBinding<P>; 2] = missing_heap
                .import_readings(
                    std::rc::Rc::clone(&fixture.graph),
                    fixture.coverage.clone(),
                    companions,
                    &regions,
                    DependencyPolicy::WholeBase,
                    &mut Budget::new(Limits::default())?,
                )?
                .bindings()
                .to_vec()
                .try_into()
                .map_err(|_| "two original operands")?;
            let missing_value = missing_heap
                .select_reading(&missing_lc[0], &mut Budget::new(Limits::default())?)?;
            assert!(matches!(
                missing_heap.declare_deterministic_reading(
                    &missing_lc[0],
                    &missing_value,
                    &operations[3].inputs()[0],
                    &mut Budget::new(Limits::default())?,
                ),
                Err(nrz_matrix::CoordinateError::UnsupportedCompanion)
            ));
        }
    }
    Ok(())
}

fn stale_projection_retry<P: Scalar + 'static>(
    fixture: &Fixture,
    state_plan: &state_fixture::Plan,
    plan: &LcPlan,
    operations: &[nrz_matrix::CheckedOperation; 6],
    limits: [ExecutionLimits; 6],
) -> TestResult {
    for (source, companion) in [
        (0, None),
        (1, None),
        (0, Some(0)),
        (0, Some(1)),
        (1, Some(2)),
        (1, Some(3)),
    ] {
        for after_success in [false, true] {
            let (mut heap, lc) = fixture.import_with_policy::<P>(
                [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
                    .map(|row| row.map(P::from_f64_nearest)),
                DependencyPolicy::Entries,
                &mut Budget::new(Limits::default())?,
            )?;
            let state = state_fixture::import_as::<P>(
                state_plan,
                &mut heap,
                DependencyPolicy::Entries,
                &mut Budget::new(Limits::default())?,
            )?;
            let elements = [
                heap.select_reading(&lc[0], &mut Budget::new(Limits::default())?)?,
                heap.select_reading(&lc[1], &mut Budget::new(Limits::default())?)?,
            ];
            let energy = LcEnergySlot::new(
                state.bindings()[0].clone(),
                [state.bindings()[1].clone(), state.bindings()[2].clone()],
                state_plan.contract.clone(),
                elements,
                operations.clone(),
                limits,
                false,
            );
            let context = ArithmeticContext::new()?;
            let mut bound = plan.bind(
                &heap,
                &[LcSlotBinding::autonomous(lc.clone()).with_energy(energy)],
                &context,
                &mut Budget::new(Limits::default())?,
            )?;
            let published = if after_success {
                for _ in 0..6 {
                    bound.advance_energy(
                        7,
                        &mut heap,
                        &context,
                        &mut Budget::new(Limits::default())?,
                    )?;
                }
                let binding = bound
                    .energy_output(7, 5, 0)
                    .ok_or("published energy")?
                    .clone();
                heap.value_by_symbol(binding.symbol(), &binding)?;
                Some(binding)
            } else {
                None
            };
            if let Some(companion) = companion {
                let values = heap.reading_companion_entries(&lc[source], companion)?;
                heap.replace_reading_companion_entries(
                    &lc[source],
                    companion,
                    &values,
                    &mut Budget::new(Limits::default())?,
                )?;
            } else {
                let values = heap.reading_entries(&lc[source])?;
                heap.replace_reading_entries(
                    &lc[source],
                    &values,
                    &mut Budget::new(Limits::default())?,
                )?;
            }
            if let Some(binding) = published {
                assert!(heap.value_by_symbol(binding.symbol(), &binding).is_err());
                continue;
            }
            check_stale_projection(&mut heap, &mut bound, &context, source, companion)?;
        }
    }
    Ok(())
}

fn check_stale_projection<P: Scalar + 'static>(
    heap: &mut Heap,
    bound: &mut LcBoundPlan<P>,
    context: &ArithmeticContext,
    source: usize,
    companion: Option<usize>,
) -> TestResult {
    assert!(matches!(
        bound.advance_energy(7, heap, context, &mut Budget::new(Limits::default())?),
        Err(LcPlanError::Energy(error))
            if matches!(error.as_ref(), nrz_matrix::ForwardError::Coordinate(_))
    ));
    assert!(bound.energy_projection_output(7, 1).is_none());
    let refused_projection = usize::from(source == 0);
    assert!(matches!(
        bound.energy_projection_status(7, refused_projection),
        Some(nrz_matrix::ForwardStatus::Refused {
            producer: nrz_matrix::ForwardProducer::Projection(index),
            class: nrz_matrix::ForwardRefusalClass::Coordinate,
        }) if index == refused_projection
    ));
    if source == 0 {
        assert!(
            bound.energy_projection_output(7, 0).is_some(),
            "source={source} companion={companion:?}"
        );
        assert_eq!(
            bound.energy_projection_status(7, 0),
            Some(nrz_matrix::ForwardStatus::Published)
        );
    } else {
        assert_eq!(
            bound.energy_projection_status(7, 1),
            Some(nrz_matrix::ForwardStatus::BlockedBy(
                nrz_matrix::ForwardProducer::Projection(0)
            ))
        );
    }
    assert_eq!(
        bound.energy_restore_status(7),
        Some(nrz_matrix::ForwardStatus::Pending)
    );
    assert_eq!(
        bound.energy_operation_status(7, 0),
        Some(nrz_matrix::ForwardStatus::BlockedBy(
            nrz_matrix::ForwardProducer::Projection(refused_projection)
        ))
    );
    assert!(bound.energy_output(7, 5, 0).is_none());
    let before = format!("{heap:?}");
    let mut retry_budget = Budget::new(Limits::default())?;
    assert!(matches!(
        bound.advance_energy(7, heap, context, &mut retry_budget),
        Err(LcPlanError::Energy(error))
            if matches!(error.as_ref(), nrz_matrix::ForwardError::BlockedByProjection(index) if *index == refused_projection)
    ));
    assert_eq!(retry_budget.usage().work, 3);
    assert_eq!(format!("{heap:?}"), before);
    Ok(())
}

/// A refused prefix remains admitted until the caller retires its complete groups.
/// ´test:integration:lc-physics-prefix-retirement-restores-admission´
#[test]
fn lc_physics_prefix_retirement_restores_admission() -> TestResult {
    prefix_retirement::<f32>()?;
    prefix_retirement::<f64>()
}

/// A same-shape selected value from another LC instance cannot authorize a projection.
/// ´test:integration:lc-physics-projected-operand-substitution-refuses´
#[test]
fn lc_physics_projected_operand_substitution_refuses() -> TestResult {
    fn run<P: Scalar + 'static>() -> TestResult {
        let (heap, plan, input) = prefix_case::<P>(true)?;
        let before = format!("{heap:?}");
        let refusal = plan.bind(
            &heap,
            std::slice::from_ref(&input),
            &ArithmeticContext::new()?,
            &mut Budget::new(Limits::default())?,
        );
        assert!(matches!(
            refusal,
            Err(LcPlanError::Energy(error))
                if matches!(error.as_ref(), nrz_matrix::ForwardError::Coordinate(nrz_matrix::CoordinateError::Identity))
        ));
        assert_eq!(format!("{heap:?}"), before);
        Ok(())
    }
    run::<f32>()?;
    run::<f64>()
}

/// A retained deterministic projection cannot become a statistical target.
/// ´test:integration:lc-physics-projected-statistical-target-refuses´
#[test]
fn lc_physics_projected_statistical_target_refuses() -> TestResult {
    fn run<P: Scalar + 'static>() -> TestResult {
        let (mut heap, plan, input) = prefix_case::<P>(false)?;
        let mut bound = plan.bind(
            &heap,
            std::slice::from_ref(&input),
            &ArithmeticContext::new()?,
            &mut Budget::new(Limits::default())?,
        )?;
        let refusal = bound.advance_energy(
            7,
            &mut heap,
            &ArithmeticContext::new()?,
            &mut Budget::new(Limits {
                work: 1_984,
                ..Limits::default()
            })?,
        );
        assert!(refusal.is_err());
        assert!(bound.energy_output(7, 0, 0).is_none());
        let projected = bound
            .energy_projection_output(7, 0)
            .ok_or("retained projection")?;
        assert!(matches!(
            nrz_matrix::TargetMap::capture_binding(&heap, projected),
            Err(nrz_matrix::JointError::UnsupportedMode)
        ));
        let layout = heap
            .value_by_symbol(projected.symbol(), projected)?
            .region()
            .layout()
            .clone();
        let alias = heap.alias_by_symbol(projected, &layout)?;
        assert!(matches!(
            nrz_matrix::TargetMap::capture(&heap, alias),
            Err(nrz_matrix::JointError::UnsupportedMode)
        ));
        Ok(())
    }
    run::<f32>()?;
    run::<f64>()
}

/// A later native result over a deterministic projection loses authority when it retires.
/// ´test:integration:lc-physics-retired-projection-invalidates-consumer´
#[test]
fn lc_physics_retired_projection_invalidates_consumer() -> TestResult {
    fn run<P: Scalar + 'static>() -> TestResult {
        let (mut heap, plan, input) = prefix_case::<P>(false)?;
        let context = ArithmeticContext::new()?;
        let mut budget = Budget::new(Limits::default())?;
        let mut bound = plan.bind(&heap, std::slice::from_ref(&input), &context, &mut budget)?;
        for _ in 0..3 {
            bound.advance_energy(7, &mut heap, &context, &mut budget)?;
        }
        let output = bound.energy_output(7, 2, 0).ok_or("projection consumer")?;
        let source = bound
            .energy_projection_output(7, 0)
            .ok_or("projection source")?;
        assert!(heap.value_by_symbol(output.symbol(), output).is_ok());
        heap.retire_by_symbol(source.symbol(), source)?;
        assert!(heap.value_by_symbol(output.symbol(), output).is_err());
        Ok(())
    }
    run::<f32>()?;
    run::<f64>()
}

fn prefix_case<P: Scalar + 'static>(
    substitute: bool,
) -> TestResult<(Heap, LcPlan, LcSlotBinding<P>)> {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations: [nrz_matrix::CheckedOperation; 6] = recipe::operations(&fixture)?
        .try_into()
        .map_err(|_| "six energy operations")?;
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut Budget::new(Limits::default())?,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(7)],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut Budget::new(Limits::default())?,
    )?
    .with_energy_recipe(
        std::rc::Rc::new(operations.clone()),
        &mut Budget::new(Limits::default())?,
    )?;
    let mut heap = Heap::new(HeapLimits::new(64, 1_048_576, 4096))?;
    let lc = fixture.import_into(
        &mut heap,
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
        &mut Budget::new(Limits::default())?,
    )?;
    let state_plan = state_fixture::plan(fixture.law.state().entries())?;
    let state = state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut Budget::new(Limits::default())?,
    )?;
    let mut elements = [
        heap.select_reading(&lc[0], &mut Budget::new(Limits::default())?)?,
        heap.select_reading(&lc[1], &mut Budget::new(Limits::default())?)?,
    ];
    if substitute {
        let other_lc = fixture.import_into(
            &mut heap,
            [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
                .map(|row| row.map(P::from_f64_nearest)),
            &mut Budget::new(Limits::default())?,
        )?;
        elements[0] = heap.select_reading(&other_lc[0], &mut Budget::new(Limits::default())?)?;
    }
    let energy = LcEnergySlot::new(
        state.bindings()[0].clone(),
        [state.bindings()[1].clone(), state.bindings()[2].clone()],
        state_plan.contract,
        elements,
        operations,
        ADMISSION.map(|limit| ExecutionLimits::new(4096, limit, limit)),
        false,
    );
    Ok((
        heap,
        plan,
        LcSlotBinding::autonomous(lc).with_energy(energy),
    ))
}

fn prefix_retirement<P: Scalar + 'static>() -> TestResult {
    let (mut heap, plan, input) = prefix_case::<P>(false)?;
    let context = ArithmeticContext::new()?;
    let mut reached_admission = false;
    for attempt in 0..64 {
        let mut bound = plan
            .bind(
                &heap,
                std::slice::from_ref(&input),
                &context,
                &mut Budget::new(Limits::default())?,
            )
            .map_err(|error| format!("unretired bind {attempt}: {error:?}"))?;
        let mut budget = Budget::new(Limits {
            work: 1_984,
            ..Limits::default()
        })?;
        let refusal = bound.advance_energy(7, &mut heap, &context, &mut budget);
        if bound.energy_projection_output(7, 0).is_none() {
            assert!(matches!(refusal, Err(LcPlanError::Energy(_))));
            reached_admission = true;
            break;
        }
        assert!(refusal.is_err());
        assert!(bound.energy_projection_output(7, 1).is_none());
        drop(bound);
    }
    assert!(reached_admission);
    let (mut heap, plan, input) = prefix_case::<P>(false)?;
    let mut warmed_bytes = None;
    for attempt in 0..64 {
        let mut bound = plan
            .bind(
                &heap,
                std::slice::from_ref(&input),
                &context,
                &mut Budget::new(Limits::default())?,
            )
            .map_err(|error| format!("retired bind {attempt}: {error:?}"))?;
        let mut budget = Budget::new(Limits {
            work: 1_984,
            ..Limits::default()
        })?;
        assert!(
            bound
                .advance_energy(7, &mut heap, &context, &mut budget)
                .is_err()
        );
        let retained = bound
            .energy_projection_output(7, 0)
            .ok_or("retained prefix")?;
        heap.retire_by_symbol(retained.symbol(), retained)?;
        assert!(bound.energy_projection_output(7, 1).is_none());
        let bytes = heap.resource_bytes()?;
        if let Some(warmed) = warmed_bytes {
            assert_eq!(bytes, warmed);
        }
        warmed_bytes = Some(bytes);
    }
    Ok(())
}

fn energy_chain_with_bytes<P: Scalar + 'static>(
    fixture: &Fixture,
    state_plan: &state_fixture::Plan,
    plan: &LcPlan,
    operations: &[nrz_matrix::CheckedOperation; 6],
    limits: [ExecutionLimits; 6],
    output_bytes: u64,
) -> TestResult<Result<(), LcPlanError>> {
    let (mut heap, lc) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    frequency_support::joint(&mut heap, &lc, &mut Budget::new(Limits::default())?)?;
    let state = state_fixture::import_as::<P>(
        state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut Budget::new(Limits::default())?,
    )?;
    let elements = [
        heap.select_reading(&lc[0], &mut Budget::new(Limits::default())?)?,
        heap.select_reading(&lc[1], &mut Budget::new(Limits::default())?)?,
    ];
    let energy = LcEnergySlot::new(
        state.bindings()[0].clone(),
        [state.bindings()[1].clone(), state.bindings()[2].clone()],
        state_plan.contract.clone(),
        elements,
        operations.clone(),
        limits,
        false,
    );
    let context = ArithmeticContext::new()?;
    let mut bound = plan.bind(
        &heap,
        &[LcSlotBinding::autonomous(lc).with_energy(energy)],
        &context,
        &mut Budget::new(Limits::default())?,
    )?;
    let mut budget = Budget::new(Limits {
        output_bytes,
        ..Limits::default()
    })?;
    for _ in 0..6 {
        if let Err(error) = bound.advance_energy(7, &mut heap, &context, &mut budget) {
            assert!(bound.energy_projection_output(7, 0).is_some());
            assert!(bound.energy_projection_output(7, 1).is_some());
            assert!(bound.energy_output(7, 5, 0).is_none());
            return Ok(Err(error));
        }
    }
    Ok(Ok(()))
}
