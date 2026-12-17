// SPDX-License-Identifier: AGPL-3.0-only
//! Connected frequency through the public checked physical plan in both formats.

#[path = "../../matrix/src/testing/angular.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix helpers are imported into this crate"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared angular helpers cover other matrix controls"
)]
mod angular_testing;
#[path = "../../matrix/tests/integration/axis_phase/fixture.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture crosses test modules"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared axis fixture has other consumers"
)]
mod axis_fixture;
#[path = "../../matrix/tests/integration/lc_acceptance/impedance/fixture.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture crosses test modules"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared impedance fixture has other consumers"
)]
mod impedance_fixture;
#[path = "../../matrix/src/testing/phasor_solve.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture crosses test modules"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared phasor fixture has other consumers"
)]
mod phasor_solve_testing;
#[path = "../../matrix/src/testing/phasor.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix fixture crosses test modules"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared phasor fixture has other consumers"
)]
mod phasor_testing;
#[path = "../../matrix/src/testing/readings.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix helpers are imported into this crate"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared reading helpers cover other matrix controls"
)]
mod reading_testing;
#[path = "../../matrix/src/testing/spectral/mod.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "the shared matrix fixture exposes helpers across test modules"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "the shared original-law fixture has other matrix consumers"
)]
mod spectral_testing;
#[path = "../../matrix/tests/integration/lc_acceptance/cyclic_frequency/symbols.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared matrix helpers are imported into this crate"
)]
#[allow(
    dead_code,
    unused_imports,
    reason = "shared frequency symbol helpers cover mutation controls"
)]
mod symbols;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared fixture uses crate-visible imports"
)]
mod test_api {
    pub(crate) use nrz_matrix::*;
}

use nrz_bindings::{
    AxisPhaseImpedance, Budget, CheckedDeclarations, Context, Descriptor, ExponentPolicy, Kind,
    LcDrivenImpedance, Limits, LimitsOverride, Measure, ReferenceDefinition, Registry, Role,
    readings::{
        EntryMeaning, ReciprocalJacobianCache, ReciprocalJacobianKey,
        algebra::{FaultKind, Rational, limits::BudgetKind},
    },
};
use nrz_matrix::{
    Axis, AxisEntry, Binding, BlockDraft, CheckedShape, CompanionSetDraft, ConversionContract,
    ConversionMode, CovarianceBlock, EntryDraft, EntryTicket, ExecutionLimits, Heap, JointLimits,
    JointModel, LcFrequencyDeclaration, LcImpedancePublication, LcSpectralBatchLimits,
    LcSpectralSchema, OperationDraft, Partition, PiConstant, ReadingAdapter, ReadingCoverage,
    ReciprocalDerivativeContract, ShapeDraft, ShapeLimits, Source, SourceFactor, StructureScope,
    TargetMap, ValueBinding,
};
use nrz_physics::{
    LcFrequencySlot, LcImpedanceSlot, LcPlan, LcPlanError, LcPlanSlot, LcSlotBinding,
};
use nrz_scalar::{
    ArithmeticContext, Finite, LiteralLimits, NumericLiteral, PiLimits, Precision, Scalar,
};
use reading_testing::TestResult;
use spectral_testing::Fixture;
use std::rc::Rc;

fn policy() -> TestResult<Budget> {
    Ok(Budget::new(Limits {
        work: 16_000_000,
        replay_work: 16_000_000,
        ..Limits::default()
    })?)
}

fn shape(
    owner: &Rc<CheckedDeclarations>,
    quantity: &nrz_bindings::Descriptor,
) -> TestResult<CheckedShape> {
    let limits = ShapeLimits::default();
    let quantity = quantity.difference().coherent();
    let domain = Axis::new(
        vec![AxisEntry::new("column", nrz_bindings::Descriptor::ratio())?],
        Partition::whole(1, limits)?,
        limits,
    )?;
    let codomain = Axis::new(
        vec![AxisEntry::new("row", quantity.clone())?],
        Partition::whole(1, limits)?,
        limits,
    )?;
    Ok(ShapeDraft::new(
        domain,
        codomain,
        vec![BlockDraft::new(
            0..1,
            0..1,
            vec![EntryDraft::Declared(quantity)],
        )],
        StructureScope::CenterOnly,
    )
    .check(Rc::clone(owner), limits)?)
}

fn derivative(
    fixture: &mut Fixture,
    budget: &mut Budget,
) -> TestResult<ReciprocalDerivativeContract> {
    let graph = Rc::get_mut(&mut fixture.graph).ok_or("unique original graph")?;
    let key = ReciprocalJacobianKey::new(graph, fixture.law.operator(), &[], budget)?;
    let mut cache = ReciprocalJacobianCache::new();
    let exact = cache.get_or_derive(graph, &key, budget)?;
    Ok(ReciprocalDerivativeContract::new(
        graph,
        exact,
        LiteralLimits::default(),
        budget,
    )?)
}

fn joint<P: Scalar + 'static>(
    heap: &mut Heap,
    original: &[nrz_matrix::ReadingBinding<P>; 2],
    budget: &mut Budget,
) -> TestResult<nrz_matrix::CompanionRef<P>> {
    let selected = original
        .iter()
        .map(|reading| heap.select_reading(reading, budget))
        .collect::<Result<Vec<ValueBinding<P>>, _>>()?;
    let owner = Rc::new(
        Context::new(
            Registry::new(ExponentPolicy::Rational),
            Limits::default(),
            nrz_bindings::readings::algebra::syntax::Environment::default(),
        )?
        .freeze()?,
    );
    let shapes = selected
        .iter()
        .map(|value| shape(&owner, value.symbol().descriptor()))
        .collect::<TestResult<Vec<_>>>()?;
    let operation = OperationDraft::copy(shapes).check(ExecutionLimits::default())?;
    let bound = Binding::from_symbols(operation, selected.clone(), ExecutionLimits::default())
        .validate(heap)?;
    let handles = [
        bound.dependencies()[0].handle(),
        bound.dependencies()[1].handle(),
    ];
    let targets = [
        TargetMap::capture(heap, handles[0])?,
        TargetMap::capture(heap, handles[1])?,
    ];
    let sources = selected
        .iter()
        .map(|value| Source::new(value.symbol().descriptor(), 1))
        .collect::<Result<Vec<_>, _>>()?;
    let limits = JointLimits::default();
    let model = JointModel::from_factor(
        &sources,
        SourceFactor::new(
            2,
            &[
                P::ONE / P::from_u8(128),
                P::ONE / P::from_u8(128) / P::from_u8(4),
            ],
            &[P::ONE],
            limits,
        )?,
        &std::array::from_fn::<_, 4, _>(|_| CovarianceBlock::Known),
        limits,
    )?;
    Ok(heap.publish_joint(
        CompanionSetDraft::new(model, targets, [vec![0], vec![1]]),
        limits,
    )?)
}

fn pi<P: Scalar + 'static>(
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> TestResult<PiConstant<P>> {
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
        budget,
    )?)
}

fn exact_policy() -> LimitsOverride {
    LimitsOverride {
        staged_payload_bytes: Some(65_536),
        output_bytes: Some(16_384),
        ..LimitsOverride::default()
    }
}

/// Two distinct output definitions share one native statistical root and publish independently.
/// ´test:integration:lc-physics-frequency-reuses-sealed-root´
#[test]
fn lc_physics_frequency_reuses_sealed_root() -> TestResult {
    run::<f32>()?;
    run::<f64>()
}

#[expect(
    clippy::too_many_lines,
    reason = "one public two-point fixture checks request reuse and both publications"
)]
fn run<P: Scalar + 'static>() -> TestResult {
    let mut budget = policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let derivative = derivative(&mut fixture, &mut budget)?;
    let declarations = Rc::new(
        Context::with_real_symbols(
            Registry::with_angle_frequency(ExponentPolicy::Rational)?,
            Limits::default(),
            &[],
        )?
        .freeze()?,
    );
    let graph = Rc::get_mut(&mut fixture.graph).ok_or("unique frequency graph")?;
    let first = symbols::prepare(graph, fixture.law.clone(), &declarations, &mut budget)?;
    let second = symbols::prepare_named(
        graph,
        fixture.law.clone(),
        &declarations,
        "_second",
        &mut budget,
    )?;
    let conversion = |definition: &nrz_bindings::readings::LcFrequencyDefinition| -> TestResult<ConversionContract> {
        Ok(ConversionContract::new(
            shape(&declarations, definition.angular().descriptor())?,
            shape(&declarations, definition.descriptor())?,
            definition.map().clone(), LiteralLimits::default(), ConversionMode::Deterministic,
        )?)
    };
    let context = ArithmeticContext::new()?;
    let pi = pi::<P>(&context, &mut budget)?;
    let (mut heap, pair) = fixture.import_with_budget::<P>(
        [
            [P::ONE / P::from_u8(4), P::ONE / P::from_u8(64), P::ZERO],
            [
                P::ONE / P::from_u8(16),
                P::ONE / P::from_u8(128) / P::from_u8(2),
                P::ZERO,
            ],
        ],
        &mut budget,
    )?;
    let companion = joint(&mut heap, &pair, &mut budget)?;
    let source = LcFrequencySlot::new(
        derivative,
        companion,
        first.clone(),
        conversion(&first)?,
        pi.clone(),
    );
    let other = source.with_output(second.clone(), conversion(&second)?);
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut budget,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(1), LcPlanSlot::new(2)],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut budget,
    )?;
    let inputs = [
        LcSlotBinding::autonomous(pair.clone()).with_frequency(source.clone()),
        LcSlotBinding::autonomous(pair.clone()).with_frequency(other),
    ];
    let needed = u64::try_from(
        2 * (size_of::<Option<LcFrequencyDeclaration<P>>>() + size_of::<PiConstant<P>>()),
    )?;
    assert_eq!(needed, 8384);
    let mut below = Budget::new(Limits {
        output_bytes: needed - 1,
        ..Limits::default()
    })?;
    assert!(matches!(plan.bind(&heap, &inputs, &context, &mut below),
        Err(LcPlanError::Exact(fault)) if matches!(fault.kind,
            FaultKind::Exhausted { budget: BudgetKind::OutputBytes, needed: amount, .. }
            if amount == needed)));
    assert_eq!(below.usage().work, 1);
    let mut exact_bytes = Budget::new(Limits {
        output_bytes: needed,
        ..Limits::default()
    })?;
    assert!(
        matches!(plan.bind(&heap, &inputs, &context, &mut exact_bytes),
        Err(LcPlanError::Spectral(nrz_matrix::SpectralError::Exact(fault)))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed: amount, ..
            } if amount > needed))
    );
    assert!(exact_bytes.usage().work > below.usage().work);
    let mut bound = plan.bind(&heap, &inputs, &context, &mut budget)?;
    assert_eq!(bound.status(1), Some(nrz_matrix::LcSpectralStatus::Pending));
    bound.execute(&mut heap, &context, &mut budget)?;
    assert!(std::ptr::eq(
        bound.result(1, &heap, &context, &mut budget)?,
        bound.result(2, &heap, &context, &mut budget)?,
    ));
    let other_pi = self::pi::<P>(&context, &mut budget)?;
    assert!(matches!(
        bound.publish_frequency(
            1,
            &mut heap,
            &other_pi,
            &exact_policy(),
            &context,
            &mut budget
        ),
        Err(LcPlanError::Spectral(nrz_matrix::SpectralError::Identity))
    ));
    let mut short = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        bound.publish_frequency(1, &mut heap, &pi, &exact_policy(), &context, &mut short),
        Err(LcPlanError::Spectral(nrz_matrix::SpectralError::Exact(fault)))
            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
    ));
    assert_eq!(short.usage().work, 1);
    let first =
        bound.publish_frequency(1, &mut heap, &pi, &exact_policy(), &context, &mut budget)?;
    let second =
        bound.publish_frequency(2, &mut heap, &pi, &exact_policy(), &context, &mut budget)?;
    assert_eq!(first.readings().bindings().len(), 5);
    assert_eq!(second.readings().bindings().len(), 5);
    assert!(matches!(
        bound.publish_frequency(1, &mut heap, &pi, &exact_policy(), &context, &mut budget),
        Err(LcPlanError::NoFrequency),
    ));
    assert!(bound.execute(&mut heap, &context, &mut budget).is_err());
    let repeated = [
        LcSlotBinding::autonomous(pair.clone()).with_frequency(source.clone()),
        LcSlotBinding::autonomous(pair).with_frequency(source),
    ];
    assert!(matches!(
        plan.bind(&heap, &repeated, &context, &mut budget),
        Err(LcPlanError::OutputConflict),
    ));
    Ok(())
}

fn impedance_meaning(kind: Kind) -> TestResult<EntryMeaning> {
    let descriptor = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
    let reference = ReferenceDefinition::unit("original driven coherent reference", &descriptor)?;
    Ok(EntryMeaning::new(
        descriptor,
        reference,
        None,
        &mut policy()?,
    )?)
}

/// A point cannot reserve one frequency output for its impedance publication.
/// ´test:integration:lc-physics-frequency-impedance-output-conflict´
#[test]
fn lc_physics_frequency_impedance_output_conflict() -> TestResult {
    conflict::<f32>()?;
    conflict::<f64>()
}

fn conflict<P: Scalar + 'static>() -> TestResult {
    let mut budget = policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let derivative = derivative(&mut fixture, &mut budget)?;
    let declarations = Rc::new(
        Context::with_real_symbols(
            Registry::with_angle_frequency(ExponentPolicy::Rational)?,
            Limits::default(),
            &[],
        )?
        .freeze()?,
    );
    let graph = Rc::get_mut(&mut fixture.graph).ok_or("unique frequency graph")?;
    let output = symbols::prepare(graph, fixture.law.clone(), &declarations, &mut budget)?;
    let context = ArithmeticContext::new()?;
    let pi = pi::<P>(&context, &mut budget)?;
    let (mut heap, pair) = fixture.import_with_budget::<P>(
        [
            [P::ONE / P::from_u8(4), P::ZERO, P::ZERO],
            [P::ONE / P::from_u8(16), P::ZERO, P::ZERO],
        ],
        &mut budget,
    )?;
    let companion = joint(&mut heap, &pair, &mut budget)?;
    let row = impedance_fixture::Row::<P>::new(&mut heap, -75, &mut budget)?;
    let axis = axis_fixture::fixture(1000)?;
    let association = AxisPhaseImpedance::new(axis.case, row.definition, &mut budget)?;
    let driven = LcDrivenImpedance::new(
        fixture.law.clone(),
        [
            Rational::parse("1/40", &mut budget)?,
            Rational::parse("1/100000", &mut budget)?,
        ],
        (
            impedance_meaning(Kind::angular_frequency()?)?,
            Rational::from_ratio(1000, 1, &mut budget)?,
        ),
        impedance_meaning(Kind::Angle)?,
        association,
        &mut budget,
    )?;
    let ticket = EntryTicket {
        region: 0,
        index: 0,
    };
    let reading = ReadingAdapter::new(
        output.angular().symbols().value.clone(),
        vec![ticket.clone()],
        &mut budget,
    )?;
    let reused = ReadingCoverage::new(vec![ticket], vec![reading], vec![], &mut budget)?;
    let impedance = LcImpedanceSlot::new(
        driven,
        Rc::clone(&fixture.graph),
        reused,
        vec![],
        LiteralLimits::default(),
    );
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut budget,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(1)],
        LcSpectralBatchLimits {
            points: 1,
            bindings: 1,
            key_bytes: 4096,
        },
        &mut budget,
    )?;
    let frequency = LcFrequencySlot::new(
        derivative,
        companion,
        output.clone(),
        ConversionContract::new(
            shape(&declarations, output.angular().descriptor())?,
            shape(&declarations, output.descriptor())?,
            output.map().clone(),
            LiteralLimits::default(),
            ConversionMode::Deterministic,
        )?,
        pi,
    );
    let binding = LcSlotBinding::autonomous(pair)
        .with_frequency(frequency)
        .with_impedance(impedance);
    assert!(matches!(
        plan.bind(&heap, &[binding], &context, &mut budget),
        Err(LcPlanError::OutputConflict)
    ));
    Ok(())
}

/// A statistical point publishes the same original impedance as a deterministic peer.
/// ´test:integration:lc-physics-frequency-impedance-parity´
#[test]
fn lc_physics_frequency_impedance_parity() -> TestResult {
    mixed_parity::<f32>()?;
    mixed_parity::<f64>()
}

#[expect(
    clippy::too_many_lines,
    reason = "two complete output owners and a foreign-base probe share one retained root"
)]
fn mixed_parity<P: Scalar + 'static>() -> TestResult {
    let mut budget = policy()?;
    let mut fixture = Fixture::with_store_limits(["5", "1/10", "1/2000"], budget.limits().clone())?;
    let derivative = derivative(&mut fixture, &mut budget)?;
    let declarations = Rc::new(
        Context::with_real_symbols(
            Registry::with_angle_frequency(ExponentPolicy::Rational)?,
            Limits::default(),
            &[],
        )?
        .freeze()?,
    );
    let output = symbols::prepare(
        Rc::get_mut(&mut fixture.graph).ok_or("unique frequency graph")?,
        fixture.law.clone(),
        &declarations,
        &mut budget,
    )?;
    let context = ArithmeticContext::new()?;
    let pi = pi::<P>(&context, &mut budget)?;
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
    let (mut heap, pair) = fixture
        .import_with_budget::<P>(values.try_into().map_err(|_| "two inputs")?, &mut budget)?;
    let mut inputs = Vec::new();
    let mut foreign_parts = None;
    for point in 0..2 {
        let row = impedance_fixture::Row::<P>::new(&mut heap, -75, &mut budget)
            .map_err(|error| format!("impedance output row {point}: {error:?}"))?;
        let output_graph = Rc::clone(&row.graph);
        let axis = axis_fixture::fixture(1000)?;
        let association = AxisPhaseImpedance::new(axis.case, row.definition, &mut budget)?;
        let driven = LcDrivenImpedance::new(
            fixture.law.clone(),
            [
                Rational::parse("1/40", &mut budget)?,
                Rational::parse("1/100000", &mut budget)?,
            ],
            (
                impedance_meaning(Kind::angular_frequency()?)?,
                Rational::from_ratio(1000, 1, &mut budget)?,
            ),
            impedance_meaning(Kind::Angle)?,
            association,
            &mut budget,
        )?;
        if point == 0 {
            foreign_parts = Some((
                driven.clone(),
                Rc::clone(&output_graph),
                row.impedance.clone(),
                row.radii.clone(),
            ));
        }
        let impedance = LcImpedanceSlot::new(
            driven,
            output_graph,
            row.impedance,
            row.radii,
            LiteralLimits::default(),
        );
        let binding = LcSlotBinding::autonomous(pair.clone()).with_impedance(impedance);
        inputs.push(binding);
    }
    let companion = joint(&mut heap, &pair, &mut budget)?;
    let frequency = LcFrequencySlot::new(
        derivative,
        companion,
        output.clone(),
        ConversionContract::new(
            shape(&declarations, output.angular().descriptor())?,
            shape(&declarations, output.descriptor())?,
            output.map().clone(),
            LiteralLimits::default(),
            ConversionMode::Deterministic,
        )?,
        pi.clone(),
    );
    inputs[0] = inputs[0].clone().with_frequency(frequency);
    let schema = LcSpectralSchema::new(
        &fixture.graph,
        fixture.law.clone(),
        LiteralLimits::default(),
        &mut budget,
    )?;
    let plan = LcPlan::new(
        schema,
        &[LcPlanSlot::new(1), LcPlanSlot::new(2)],
        LcSpectralBatchLimits {
            points: 2,
            bindings: 2,
            key_bytes: 4096,
        },
        &mut budget,
    )?;
    let mut bound = plan.bind(&heap, &inputs, &context, &mut budget)?;
    bound.execute(&mut heap, &context, &mut budget)?;
    let (definition, graph, coverage, companions) = foreign_parts.ok_or("first output")?;
    let foreign_base = bound
        .result(2, &heap, &context, &mut budget)?
        .plan()
        .clone();
    let foreign = LcImpedancePublication::new(
        foreign_base,
        definition,
        graph,
        coverage,
        companions,
        LiteralLimits::default(),
        &mut budget,
    )?;
    let root = bound.result(1, &heap, &context, &mut budget)?;
    assert!(matches!(
        heap.publish_lc_impedance_reusing(&foreign, root, &context, &mut budget),
        Err(nrz_matrix::LcDrivenError::Identity)
    ));
    let first = bound.publish_impedance(1, &mut heap, &context, &mut budget)?;
    let second = bound.publish_impedance(2, &mut heap, &context, &mut budget)?;
    bound.publish_frequency(1, &mut heap, &pi, &exact_policy(), &context, &mut budget)?;
    assert_eq!(
        heap.reading_entries(&first.readings().bindings()[0])?,
        heap.reading_entries(&second.readings().bindings()[0])?
    );
    Ok(())
}
