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
    AxisPhaseImpedance, Budget, Descriptor, Kind, LcDrivenImpedance, Limits, Measure,
    ReferenceDefinition, Role,
    readings::{EntryMeaning, algebra::Rational},
};
use nrz_matrix::{LcDrivenError, LcSpectralBatchLimits, LcSpectralSchema};
use nrz_physics::{LcImpedanceSlot, LcPlan, LcPlanError, LcPlanSlot, LcSlotBinding};
use nrz_scalar::{ArithmeticContext, LiteralLimits, NumericLiteral, Scalar};
use reading_testing::TestResult;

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
    bound.execute(&heap, &context, &mut budget()?)?;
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
    bound.execute(&heap, &context, &mut budget()?)?;
    for point in [41, 42] {
        let result = bound.publish_impedance(point, &mut heap, &context, &mut budget()?)?;
        heap.reading_entries(&result.readings().bindings()[0])?;
    }
    Ok(())
}
