// SPDX-License-Identifier: AGPL-3.0-only
//! Shared connected-frequency declaration fixture for physical plan tests.

use crate::reading_testing::TestResult;
use crate::spectral_testing::Fixture;
use nrz_bindings::{
    Budget, CheckedDeclarations, Context, ExponentPolicy, Limits, LimitsOverride, Registry,
    readings::{ReciprocalJacobianCache, ReciprocalJacobianKey},
};
use nrz_matrix::{
    Axis, AxisEntry, Binding, BlockDraft, CheckedShape, CompanionSetDraft, CovarianceBlock,
    EntryDraft, ExecutionLimits, Heap, JointLimits, JointModel, OperationDraft, Partition,
    PiConstant, ReciprocalDerivativeContract, ShapeDraft, ShapeLimits, Source, SourceFactor,
    StructureScope, TargetMap, ValueBinding,
};
use nrz_scalar::{ArithmeticContext, Finite, LiteralLimits, PiLimits, Precision, Scalar};
use std::rc::Rc;

pub(crate) fn shape(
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

pub(crate) fn derivative(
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

pub(crate) fn joint<P: Scalar + 'static>(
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

pub(crate) fn pi<P: Scalar + 'static>(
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

pub(crate) fn exact_policy() -> LimitsOverride {
    LimitsOverride {
        staged_payload_bytes: Some(65_536),
        output_bytes: Some(16_384),
        ..LimitsOverride::default()
    }
}
