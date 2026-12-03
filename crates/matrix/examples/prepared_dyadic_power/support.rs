// SPDX-License-Identifier: AGPL-3.0-only
//! Public fixture construction for the retained power measurement.

use nrz_bindings::{
    BindingSymbols, Budget, CheckedDeclarations, Context, Descriptor, ExponentPolicy, Limits,
    Registry,
    readings::algebra::{
        Cas, Handle, Rational, Reference,
        domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr},
        enclosure::RefinementPolicy,
        syntax::{
            AtomicSort, Declaration, Draft, Environment, ExpressionDraft, Field, Operator, Sort,
        },
    },
};
use nrz_matrix::{
    Axis, AxisEntry, BlockDraft, CheckedShape, EntryDraft, ExecutionAccount, Heap, HeapLimits,
    Partition, ShapeDraft, ShapeLimits, StructureScope,
};
use nrz_scalar::DyadicPowerLimits;
use std::rc::Rc;

/// Preserve the ordinary typed cause when a public fixture operation refuses.
pub(super) type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Explicit store and account capacities shared by all cases.
pub(super) fn limits() -> Limits {
    Limits {
        work: 2_000_000_000,
        arithmetic_steps: 50_000_000,
        output_bytes: 4_194_304,
        staged_payload_bytes: 64_000_000,
        witness_bytes: 4_194_304,
        ..Limits::default()
    }
}

/// The same one-round policy used by the retained member's public controls.
pub(super) const fn policy() -> RefinementPolicy {
    RefinementPolicy {
        version: 1,
        precision: 16,
        grid_ceiling: 256,
        rounds: 1,
        reduction_ceiling: 8,
        term_ceiling: 64,
        checking_work: 0,
    }
}

/// Explicit native program limits.
pub(super) const fn scalar_limits() -> DyadicPowerLimits {
    DyadicPowerLimits {
        exponent_bits: 63,
        root_steps: 63,
        product_steps: 128,
    }
}

/// Closed dyadic recipe values are exactly represented in binary64.
pub(super) fn exponent_value(numerator: i64, denominator: u64) -> TestResult<f64> {
    match (numerator, denominator) {
        (1, 1) => Ok(1.0),
        (1, 2) => Ok(0.5),
        (1, 4) => Ok(0.25),
        (1, 8) => Ok(0.125),
        (3, 4) => Ok(0.75),
        (7, 8) => Ok(0.875),
        _ => Err("exponent must be one of the six declared dyadic recipes".into()),
    }
}

/// A fresh exact graph with one original positive-power request.
pub(super) fn original(numerator: i64, denominator: u64) -> TestResult<(Cas, Handle, Handle)> {
    let mut budget = Budget::new(limits())?;
    let exponent = Rational::from_ratio(numerator, denominator, &mut budget)?;
    let mut cas = Cas::new(limits())?;
    let sort = Sort::Value(AtomicSort::Scalar(Field::Real));
    let mut environment = Environment::default();
    environment.declarations.push(Declaration {
        key: "x".into(),
        display_name: "x".into(),
        sort: sort.clone(),
    });
    let drafts = [
        Draft::Header(HeaderDraft::Core(environment)),
        Draft::Region(RegionDraft {
            header: Reference::Local(0),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
        Draft::Context(ContextDraft::Root {
            header: Reference::Local(0),
            admissible: Reference::Local(1),
            assumptions: Vec::new(),
        }),
    ];
    let [header, _, context]: [Handle; 3] = cas
        .admit(&drafts, &mut budget)?
        .try_into()
        .map_err(|_| "original header")?;
    let make = |operator: Operator, operands: Vec<Handle>| {
        Draft::Expression(ExpressionDraft {
            space: None,
            operator,
            sort: sort.clone(),
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            binding: None,
            operands: operands.into_iter().map(Reference::Existing).collect(),
        })
    };
    let base = cas
        .admit(&[make(Operator::Free("x".into()), Vec::new())], &mut budget)?
        .remove(0);
    let exponent = cas
        .admit(
            &[make(Operator::Rational(exponent), Vec::new())],
            &mut budget,
        )?
        .remove(0);
    let target = cas
        .admit(
            &[make(Operator::PositivePower, vec![base, exponent])],
            &mut budget,
        )?
        .remove(0);
    Ok((cas, target, context))
}

/// Construct the exact and managed owners with finite declared capacities.
pub(super) fn owners() -> TestResult<(Heap, ExecutionAccount)> {
    Ok((
        Heap::new(HeapLimits::default())?,
        ExecutionAccount::new(Budget::new(limits())?)?,
    ))
}

/// One declaration owner shared by input and output shape contracts.
#[expect(
    clippy::default_trait_access,
    reason = "bindings infers two distinct default policy types"
)]
fn declarations() -> TestResult<Rc<CheckedDeclarations>> {
    Ok(Rc::new(
        Context::new(
            Registry::new(ExponentPolicy::Rational),
            Default::default(),
            Default::default(),
        )?
        .freeze()?,
    ))
}

/// A public ratio axis with stable coordinate order.
fn axis(length: usize) -> TestResult<Axis> {
    let limits = ShapeLimits::default();
    let entries = (0..length)
        .map(|index| AxisEntry::new(format!("coordinate-{index}"), Descriptor::ratio()))
        .collect::<Result<_, _>>()?;
    Ok(Axis::new(
        entries,
        Partition::whole(length, limits)?,
        limits,
    )?)
}

/// The checked identity-incidence rectangle required by the element law.
pub(super) fn shape(cells: usize, components: usize) -> TestResult<CheckedShape> {
    let owner = declarations()?;
    let domain = axis(components)?;
    let codomain = axis(cells)?;
    let blocks = if cells == 0 || components == 0 {
        Vec::new()
    } else {
        vec![BlockDraft::new(
            0..cells,
            0..components,
            vec![EntryDraft::Declared(Descriptor::ratio()); cells * components],
        )]
    };
    Ok(
        ShapeDraft::new(domain, codomain, blocks, StructureScope::WholeFamily)
            .check(owner, ShapeLimits::default())?,
    )
}

/// Original represented host inputs and outputs use distinct declaration identities.
pub(super) fn symbols(
    cells: usize,
    components: usize,
    budget: &mut Budget,
) -> TestResult<(BindingSymbols, BindingSymbols)> {
    let shape = [u32::try_from(cells)?, u32::try_from(components)?];
    Ok((
        BindingSymbols::declare(&Descriptor::ratio(), shape, [false; 2], budget)?,
        BindingSymbols::declare(&Descriptor::ratio(), shape, [true; 2], budget)?,
    ))
}

/// Distinct positive represented inputs, with replacements preserving population size.
#[expect(
    clippy::cast_precision_loss,
    reason = "admitted count and permutation indices are at most 4096"
)]
pub(super) fn inputs(count: usize) -> TestResult<Vec<f64>> {
    if count > 4096
        || (count > 1 && count < 4)
        || (count > 1 && !count.is_power_of_two() && !matches!(count, 63 | 65))
    {
        return Err("unsupported population".into());
    }
    let mut values = (0..count)
        .map(|i| 1.0 + ((i * 11) % count) as f64 / count as f64)
        .collect::<Vec<_>>();
    if count >= 4 {
        values.swap(0, count - 2);
        values[count - 1] = 2.0_f64.next_down();
    }
    Ok(values)
}
