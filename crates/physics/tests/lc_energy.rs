// SPDX-License-Identifier: AGPL-3.0-only
//! Restored-state energy uses the public physical plan's checked native chain.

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
    Budget, Limits,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_matrix::{
    DependencyPolicy, ExecutionLimits, LcSpectralBatchLimits, LcSpectralSchema, LiveBindingError,
    ReadingAdapterError, SpectralError,
};
use nrz_physics::{LcEnergySlot, LcPlan, LcPlanError, LcPlanSlot, LcSlotBinding};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use reading_testing::TestResult;
use spectral_testing::Fixture;

const ADMISSION: [usize; 6] = [12, 12, 32, 32, 12, 25];

/// Both formats bind the complete energy chain before any restoration or native operation.
/// ´test:integration:lc-physics-restored-energy-chain´
#[test]
fn lc_physics_restored_energy_chain() -> TestResult {
    energy::<f32>(0.5, true, true)?;
    energy::<f64>(0.5, true, true)?;
    Ok(())
}

/// Restored energy can attach before the independent autonomous root attempt.
/// ´test:integration:lc-physics-energy-before-root-attempt´
#[test]
fn lc_physics_energy_before_root_attempt() -> TestResult {
    energy::<f32>(0.5, true, false)?;
    energy::<f64>(0.5, true, false)
}

/// Another checked coefficient cannot be presented as the LC energy half.
/// ´test:integration:lc-physics-energy-exact-half-refusal´
#[test]
fn lc_physics_energy_exact_half_refusal() -> TestResult {
    energy::<f32>(0.75, false, false)?;
    energy::<f64>(0.75, false, false)?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "the public energy fixture pins the bind barrier and carries the six-step acceptance through publication"
)]
fn energy<P: Scalar + 'static>(half: f64, success: bool, attempt_root: bool) -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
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
    let operations: [nrz_matrix::CheckedOperation; 6] =
        recipe::operations_with_half(&fixture, half)?
            .try_into()
            .map_err(|_| "energy recipe must have six checked operations")?;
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
        elements,
        operations.clone(),
        limits,
    );
    let energy_from_first_heap = energy.clone();
    let context = ArithmeticContext::new()?;
    let inputs = [LcSlotBinding::autonomous(lc.clone()).with_energy(energy)];
    if success {
        let mut below = Budget::new(Limits {
            work: 8,
            ..Limits::default()
        })?;
        assert!(matches!(
            plan.bind(&heap, &inputs, &context, &mut below),
            Err(LcPlanError::Exact(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, needed: 9, ..
                })
        ));
        assert_eq!(below.usage().work, 8);
        let mut exact = Budget::new(Limits {
            work: 9,
            ..Limits::default()
        })?;
        let exact_refusal = plan.bind(&heap, &inputs, &context, &mut exact);
        assert!(matches!(
            exact_refusal,
            Err(LcPlanError::Spectral(SpectralError::Live(
                LiveBindingError::Adapter(ReadingAdapterError::Resources(fault))
            )))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, needed: 10, ..
                })
        ));
        assert_eq!(exact.usage().work, 9);
    }
    let mut budget = Budget::new(Limits::default())?;
    let bound = plan.bind(&heap, &inputs, &context, &mut budget);
    if !success {
        assert!(matches!(bound, Err(LcPlanError::EnergyDefinition)));
        return Ok(());
    }
    let mut bound = bound?;
    if attempt_root {
        bound.execute(&mut heap, &context, &mut budget)?;
        bound.result(7, &heap, &context, &mut budget)?;
    }
    let declared = bound
        .energy_symbols(7, 5, 0)
        .ok_or("energy declaration")?
        .value()
        .clone();
    assert!(bound.energy_output(7, 5, 0).is_none());
    let mut last = None;
    for _ in 0..6 {
        last = bound.advance_energy(7, &mut heap, &context, &mut budget)?;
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
        operations,
        limits,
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
    let second_inputs = [LcSlotBinding::autonomous(second_lc).with_energy(second_energy)];
    let mut second_budget = Budget::new(Limits::default())?;
    let mut second = plan.bind(&second_heap, &second_inputs, &context, &mut second_budget)?;
    second.execute(&mut second_heap, &context, &mut second_budget)?;
    second.result(7, &second_heap, &context, &mut second_budget)?;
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
    Ok(())
}
