// SPDX-License-Identifier: AGPL-3.0-only
//! Public controls for the first checked LC plan owner.

#[path = "../../matrix/src/testing/spectral/mod.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "the shared matrix fixture exposes helpers across its test modules"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the shared original-law fixture has other matrix consumers"
)]
mod spectral_testing;

use nrz_bindings::{
    Budget, Limits,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_matrix::{
    Heap, LcDrivenStratum, LcSpectralBatchLimits, LcSpectralSchema, LcSpectralStatus, SpectralError,
};
use nrz_physics::{LcBoundPlan, LcPlan, LcPlanError, LcPlanSlot, LcSlotBinding};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use spectral_testing::{Fixture, TestResult};

fn schema(fixture: &Fixture) -> TestResult<LcSpectralSchema> {
    Ok(LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut Budget::new(Limits::default())?,
    )?)
}

const fn limits() -> LcSpectralBatchLimits {
    LcSpectralBatchLimits {
        points: 2,
        bindings: 1,
        key_bytes: 4096,
    }
}

fn plan(schema: LcSpectralSchema) -> TestResult<LcPlan> {
    Ok(LcPlan::new(
        schema,
        &[LcPlanSlot::new(7), LcPlanSlot::new(19)],
        limits(),
        &mut Budget::new(Limits::default())?,
    )?)
}

/// A checked declaration rebinds two actual heaps and shares one compatible root per heap.
/// ´test:integration:lc-physics-plan-rebinds-autonomous-slots´
#[test]
fn lc_physics_plan_rebinds_autonomous_slots() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let plan = plan(schema(&fixture)?)?;
    assert_eq!(plan.slots(), &[LcPlanSlot::new(7), LcPlanSlot::new(19)]);
    rebinds::<f32>(&fixture, &plan)?;
    rebinds::<f64>(&fixture, &plan)
}

fn check_unmetered_and_empty_energy<P: Scalar + 'static>(
    bound: &mut LcBoundPlan<P>,
    heap: &mut Heap,
    context: &ArithmeticContext,
    budget: &Budget,
) -> TestResult {
    let before_getters = budget.usage().work;
    assert_eq!(bound.status(7), Some(LcSpectralStatus::Pending));
    assert_eq!(bound.status(8), None);
    assert_eq!(budget.usage().work, before_getters);
    let mut no_energy = Budget::new(Limits {
        work: 4,
        ..Limits::default()
    })?;
    assert!(matches!(
        bound.advance_energy(7, heap, context, &mut no_energy),
        Err(LcPlanError::NoEnergy)
    ));
    assert_eq!(no_energy.usage().work, 4);
    let mut no_energy_below = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    })?;
    assert!(matches!(
        bound.advance_energy(7, heap, context, &mut no_energy_below),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, needed: 4, ..
        })
    ));
    assert_eq!(no_energy_below.usage().work, 3);
    Ok(())
}

fn rebinds<P: Scalar + 'static>(fixture: &Fixture, plan: &LcPlan) -> TestResult {
    let context = ArithmeticContext::new()?;
    for (quarter, expected) in [(P::ONE / P::from_u8(4), 8.0), (P::ONE, 4.0)] {
        let (mut heap, pair) = fixture.import::<P>([
            [quarter, P::ZERO, P::ZERO],
            [P::ONE / P::from_u8(16), P::ZERO, P::ZERO],
        ])?;
        let mut budget = Budget::new(Limits::default())?;
        let mut bound = plan.bind(
            &heap,
            &[
                LcSlotBinding::autonomous(pair.clone()),
                LcSlotBinding::autonomous(pair),
            ],
            &context,
            &mut budget,
        )?;
        assert_eq!(bound.point_keys().collect::<Vec<_>>(), [7, 19]);
        check_unmetered_and_empty_energy(&mut bound, &mut heap, &context, &budget)?;
        assert_eq!(bound.current_covariance_absence(), None);
        assert!(matches!(
            bound.driven_failure(7, LcDrivenStratum::Phase, &mut budget),
            Err(LcPlanError::NoCurrent)
        ));
        assert!(matches!(
            bound.driven_failure(20, LcDrivenStratum::Phase, &mut budget),
            Err(LcPlanError::UnknownPoint)
        ));
        let mut no_covariance = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            bound.current_covariance(&heap, &context, &mut no_covariance),
            Err(LcPlanError::NoCurrent)
        ));
        assert_eq!(no_covariance.usage().work, 1);
        let mut covariance_below = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(
            matches!(bound.current_covariance(&heap, &context, &mut covariance_below),
            Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 1, ..
            }))
        );
        let mut missing = Budget::new(Limits {
            work: 3,
            ..Limits::default()
        })?;
        assert!(matches!(
            bound.publish_impedance(7, &mut heap, &context, &mut missing),
            Err(LcPlanError::NoImpedance)
        ));
        assert_eq!(missing.usage().work, 3);
        let mut short = Budget::new(Limits {
            work: 2,
            ..Limits::default()
        })?;
        assert!(matches!(
            bound.publish_impedance(7, &mut heap, &context, &mut short),
            Err(LcPlanError::Exact(_))
        ));
        assert_eq!(short.usage().work, 0);
        bound.execute(&mut heap, &context, &mut budget)?;
        assert_eq!(bound.status(7), Some(LcSpectralStatus::Successful));
        assert_eq!(bound.status(19), Some(LcSpectralStatus::Successful));
        assert!(std::ptr::eq(
            bound.result(7, &heap, &context, &mut budget)?,
            bound.result(19, &heap, &context, &mut budget)?,
        ));
        let roots = bound
            .result(7, &heap, &context, &mut budget)?
            .imaginary_rates(&heap, &context)?;
        for (root, sign) in roots.into_iter().zip([1.0, -1.0]) {
            let target = sign * expected;
            let error = root.center.to_f64() - target;
            assert!(error.abs() <= root.total.to_f64());
        }
        assert!(bound.execute(&mut heap, &context, &mut budget).is_err());
    }
    Ok(())
}

/// Order, cardinality and foreign selections refuse before numerical execution.
/// ´test:integration:lc-physics-plan-refuses-wrong-bindings´
#[test]
fn lc_physics_plan_refuses_wrong_bindings() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let schema = declaration_refusals(schema(&fixture)?)?;
    let plan = plan(schema)?;
    binding_refusals(&fixture, &plan)?;
    binding_bytes::<f32>(&fixture)?;
    binding_bytes::<f64>(&fixture)
}

/// Bind retained publication handles check their exact byte ceiling before child work.
fn binding_bytes<P: Scalar + 'static>(fixture: &Fixture) -> TestResult {
    let context = ArithmeticContext::new()?;
    let (heap, pair) = fixture.import::<P>([[P::ONE, P::ZERO, P::ZERO]; 2])?;
    let slots = (0..64).map(LcPlanSlot::new).collect::<Vec<_>>();
    let plan = LcPlan::new(
        schema(fixture)?,
        &slots,
        LcSpectralBatchLimits {
            points: 64,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut Budget::new(Limits::default())?,
    )?;
    let inputs = (0..64)
        .map(|_| LcSlotBinding::autonomous(pair.clone()))
        .collect::<Vec<_>>();
    let needed = u64::try_from(64 * size_of::<Option<nrz_matrix::LcImpedancePublication<P>>>())?;
    assert_eq!(needed, 512);
    let mut below = Budget::new(Limits {
        output_bytes: 511,
        ..Limits::default()
    })?;
    assert!(matches!(
        plan.bind(&heap, &inputs, &context, &mut below),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            needed: 512,
            ..
        })
    ));
    assert_eq!(below.usage().work, 1);
    let mut exact = Budget::new(Limits {
        output_bytes: needed,
        ..Limits::default()
    })?;
    let refusal = plan.bind(&heap, &inputs, &context, &mut exact);
    assert!(matches!(
        &refusal,
        Err(LcPlanError::Spectral(SpectralError::Exact(fault)))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed, ..
            } if needed > 512)
    ));
    assert!(exact.usage().work > below.usage().work);
    plan.bind(
        &heap,
        &inputs,
        &context,
        &mut Budget::new(Limits::default())?,
    )?;
    Ok(())
}

fn declaration_refusals(schema: LcSpectralSchema) -> TestResult<LcSpectralSchema> {
    let reversed = [LcPlanSlot::new(19), LcPlanSlot::new(7)];
    assert!(matches!(
        LcPlan::new(
            schema.clone(),
            &reversed,
            limits(),
            &mut Budget::new(Limits::default())?
        ),
        Err(LcPlanError::PointOrder)
    ));
    let mut short = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    assert!(matches!(
        LcPlan::new(
            schema.clone(),
            &[LcPlanSlot::new(7), LcPlanSlot::new(19)],
            limits(),
            &mut short,
        ),
        Err(LcPlanError::Exact(_))
    ));
    assert_eq!(short.usage().work, 2);
    let mut exact = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    })?;
    let slots = [LcPlanSlot::new(7), LcPlanSlot::new(19)];
    LcPlan::new(schema.clone(), &slots, limits(), &mut exact)?;
    assert_eq!(exact.usage().work, 3);
    assert!(matches!(
        LcPlan::new(
            schema.clone(),
            &slots,
            LcSpectralBatchLimits {
                points: 1,
                ..limits()
            },
            &mut Budget::new(Limits::default())?,
        ),
        Err(LcPlanError::Capacity)
    ));
    let mut short_bytes = Budget::new(Limits {
        output_bytes: 15,
        ..Limits::default()
    })?;
    assert!(matches!(
        LcPlan::new(schema.clone(), &slots, limits(), &mut short_bytes),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            limit: 15,
            needed: 16,
            ..
        })
    ));
    assert_eq!(short_bytes.usage().work, 1);
    let mut exact_bytes = Budget::new(Limits {
        output_bytes: 16,
        ..Limits::default()
    })?;
    LcPlan::new(schema.clone(), &slots, limits(), &mut exact_bytes)?;
    assert_eq!(exact_bytes.usage().work, 3);
    let duplicate = [LcPlanSlot::new(7), LcPlanSlot::new(7)];
    assert!(matches!(
        LcPlan::new(
            schema.clone(),
            &duplicate,
            limits(),
            &mut Budget::new(Limits::default())?
        ),
        Err(LcPlanError::PointOrder)
    ));
    Ok(schema)
}

fn binding_refusals(fixture: &Fixture, plan: &LcPlan) -> TestResult {
    let context = ArithmeticContext::new()?;
    let (heap, pair) = fixture.import::<f64>([[0.25, 0.0, 0.0], [0.0625, 0.0, 0.0]])?;
    assert!(matches!(
        plan.bind(
            &heap,
            &[LcSlotBinding::autonomous(pair.clone())],
            &context,
            &mut Budget::new(Limits::default())?
        ),
        Err(LcPlanError::Capacity)
    ));
    let mut bind_short = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        plan.bind(
            &heap,
            &[
                LcSlotBinding::autonomous(pair.clone()),
                LcSlotBinding::autonomous(pair.clone()),
            ],
            &context,
            &mut bind_short,
        ),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work,
            limit: 1,
            needed: 2,
            ..
        })
    ));
    assert_eq!(bind_short.usage().work, 1);
    let bound = plan.bind(
        &heap,
        &[
            LcSlotBinding::autonomous(pair.clone()),
            LcSlotBinding::autonomous(pair.clone()),
        ],
        &context,
        &mut Budget::new(Limits::default())?,
    )?;
    let mut lookup_exact = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    })?;
    assert!(matches!(
        bound.result(99, &heap, &context, &mut lookup_exact),
        Err(LcPlanError::UnknownPoint)
    ));
    assert_eq!(lookup_exact.usage().work, 3);
    let mut lookup_short = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    assert!(matches!(
        bound.result(99, &heap, &context, &mut lookup_short),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work,
            limit: 2,
            needed: 3,
            ..
        })
    ));
    assert_eq!(lookup_short.usage().work, 0);
    let (_, foreign) = fixture.import::<f64>([[0.25, 0.0, 0.0], [0.0625, 0.0, 0.0]])?;
    assert!(matches!(
        plan.bind(
            &heap,
            &[
                LcSlotBinding::autonomous(pair),
                LcSlotBinding::autonomous(foreign),
            ],
            &context,
            &mut Budget::new(Limits::default())?
        ),
        Err(LcPlanError::Spectral(_))
    ));
    Ok(())
}
