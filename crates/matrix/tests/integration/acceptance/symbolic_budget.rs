// SPDX-License-Identifier: AGPL-3.0-only
//! The unreduced ladder exhausts the integrated default symbolic policy.

#[path = "symbolic_budget/limits.rs"]
mod limits;

use super::{oracle, support::ResultOf};
use nrz_bindings::Descriptor;
use nrz_matrix::{
    Binding, CompanionSetDraft, CovarianceBlock, ExecutionLimits, Extent, Handle, Heap, HeapLimits,
    JointLimits, JointModel, Source, SourceFactor, TargetMap, Value,
};

/// The full five-by-five system now completes and publishes under unchanged defaults.
/// ´test:integration:integrated-full-ladder-succeeds-at-default´
#[test]
fn integrated_full_ladder_succeeds_at_default() -> ResultOf {
    let operator = [
        1.0, -1.0, 0.0, 0.0, 1.0, -1.0, 3.0, -1.0, 0.0, 0.0, 0.0, -1.0, 3.0, -1.0, 0.0, 0.0, 0.0,
        -1.0, 2.0, 0.0, 1.0, 0.0, 0.0, 0.0, 0.0,
    ];
    let rhs = [0.0, 0.0, 0.0, 0.0, 1.0];
    let exact = crate::solve_public::exact(&operator, &rhs, 5)?;
    let expected = oracle::fractions(&[(1, 1), (5, 13), (2, 13), (1, 13), (-8, 13)])?;
    for (actual, expected) in exact.iter().zip(&expected) {
        assert_eq!(actual.subtract(*expected)?.numerator, 0);
    }
    let mut heap = Heap::new(HeapLimits::default())?;
    let matrix = heap.import_represented(Extent::new(5, 5)?, &Descriptor::ratio(), &operator)?;
    let load = heap.import_represented(Extent::new(5, 1)?, &Descriptor::ratio(), &rhs)?;
    attach(&mut heap, [matrix.value(), load.value()])?;
    let limits = ExecutionLimits::default();
    let operation = crate::solve_testing::draft(5, 1)?.check(limits)?;
    let bound =
        Binding::new(operation, vec![matrix.value(), load.value()], limits).validate(&mut heap)?;
    let factor = bound.factor()?;
    let candidate = bound.evaluate_factored(&bound.normalized_inputs()?, &factor)?;
    let outcome = bound.publish(candidate)?;
    let result = crate::kernel_testing::output(&outcome)?;
    crate::solve_public::check(&heap, result, &operator, &rhs, 5)?;
    assert!(heap.provenance_usage().records() > 0);
    Ok(())
}

/// One exact shared source suffices to trigger the same descriptor-only dense derivative schedule.
fn attach(heap: &mut Heap, inputs: [Handle<Value, f64>; 2]) -> ResultOf {
    let limits = JointLimits::default();
    let sources = (0..30)
        .map(|_| Source::new(&Descriptor::ratio(), 1))
        .collect::<Result<Vec<_>, _>>()?;
    let mut coefficients = vec![0.0; 30];
    *coefficients.last_mut().ok_or("source")? = 1.0;
    let blocks = vec![CovarianceBlock::Known; 900];
    let model = JointModel::from_factor(
        &sources,
        SourceFactor::new(30, &coefficients, &[0.0625], limits)?,
        &blocks,
        limits,
    )?;
    let targets = [
        TargetMap::capture(heap, inputs[0])?,
        TargetMap::capture(heap, inputs[1])?,
    ];
    heap.publish_joint(
        CompanionSetDraft::new(model, targets, [(0..25).collect(), (25..30).collect()]),
        limits,
    )?;
    Ok(())
}
