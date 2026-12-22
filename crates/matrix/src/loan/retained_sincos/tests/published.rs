// SPDX-License-Identifier: AGPL-3.0-only
//! Published source admissions keep the original member and pins together.

use super::{TestResult, limits, original};
use crate::loan::{
    GeneralBundlePin, GeneralHandbackOutcome, GeneralInputUse, GeneralLoanRequest,
    GeneralNativeRequest, GeneralTileDeclaration, LoanError, ManagedMembershipOutcome,
    ManagedMembershipRequest,
    declaration::{GeneralChannelGeometry, GeneralScalarFormat},
    lifecycle::publication::closure::ExternalPinSelection,
    registry::GeneralTargetChannel,
    retained_sincos::{
        PreparedSincosOperation, SincosEndpointPair, SincosPreparationSpec,
        SincosPublishedDependency, payload::MemberRequest,
    },
};
use crate::reading_testing::{Fixture, matrix, real};
use crate::{
    DependencyPolicy, EntryTicket, ExecutionAccount, Extent, Heap, HeapLimits, Layout,
    NumericalInputEnvelope, PreparedTrigFailure, PublishedNumericalLeaf, ReadingAdapter,
    ReadingCoverage, ReadingRegion,
};
use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_bindings::readings::algebra::{Cas, Rational};
use nrz_bindings::readings::algebra::{FaultKind, Location, limits::BudgetKind};
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
    Representation, RepresentationDefinition,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedDeclarations, CheckedExpression, CheckedNumericalInput,
    CheckedNumericalInputSources, CheckedSincosInterval, CheckedSincosNamedPoint,
    CheckedTrigLowering, CompanionKind, Descriptor, LcQuantity, LcRelation, LcWaveformBinding,
    LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformEmbedding, LcWaveformOccurrence,
    LcWaveformPosition, LcWaveformRole, ManagedChannel, ManagedInventory, ManagedRole,
    ManagedSymbol, ManagedTarget, NamedPointError, NamedPointRole, NamedPointSupport,
    NumericalInputNode, NumericalInputRequest, ParameterEntry, ParameterSymbol, ParameterTarget,
    ReferenceDefinition, TrigApplication, TrigBuiltin,
};
use nrz_scalar::{ArithmeticContext, Enclosure, PiBudget, PiLimits, Scalar, SincosCriticalStatus};
use std::rc::Rc;

type SourceFixture = (
    LcWaveformBinding,
    Rc<CheckedNumericalInputSources>,
    Rc<Cas>,
    ReadingCoverage<usize>,
);

/// Fresh roles share one receiver and retain the exact original target.
/// ´test:unit:sincos-named-point-receiver´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the receiver control checks construction and all resource boundaries together"
)]
fn sincos_named_point_receiver() -> TestResult {
    let (owner, original, _) = original()?;
    let (binding, source, _, _) = source(&owner, &original, true)?;
    let sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut Budget::new(limits())?,
    )?);
    let bindings = [binding];
    let functions = [Rc::clone(&sine)];
    let mut budget = Budget::new(limits())?;
    let point = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut budget,
    )?;
    assert_eq!(budget.usage().work, 15_804);
    assert_eq!(point.retained_bytes(), 8_580);
    assert_eq!(point.outputs().len(), 5);
    for (symbol, role) in point.outputs().iter().zip([
        NamedPointRole::Center,
        NamedPointRole::Total,
        NamedPointRole::Error,
        NamedPointRole::Lower,
        NamedPointRole::Upper,
    ]) {
        let target = symbol
            .named_point_target()
            .ok_or("missing named-point target")?;
        assert_eq!(target.role(), role);
        assert_eq!(target.function(), 0);
        assert_eq!(target.entries(), &[(0, 0)]);
        assert_eq!(target.source_leaves(), &[0]);
        assert!(target.same_origin(&point));
        assert!(symbol.shares_graph(&point.outputs()[0]));
    }
    assert_eq!(point.outputs()[1].target(), Some(point.outputs()[0].node()));
    assert_eq!(point.outputs()[2].target(), Some(point.outputs()[0].node()));
    for (index, left) in point.outputs().iter().enumerate() {
        for right in &point.outputs()[..index] {
            assert_ne!(left.node(), right.node());
        }
    }
    let cosine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Cosine, &original),
        &mut Budget::new(limits())?,
    )?);
    let pair = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(point.source()),
        &original,
        &bindings,
        &[Rc::clone(&sine), Rc::clone(&cosine)],
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(limits())?,
    )?;
    assert_eq!(pair.outputs().len(), 10);
    let mut rational_budget = Budget::new(limits())?;
    let lower = Rational::parse("0", &mut rational_budget)?;
    let upper = Rational::parse("1", &mut rational_budget)?;
    let mut interval_budget = Budget::new(limits())?;
    let interval = CheckedSincosInterval::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        lower.clone(),
        upper.clone(),
        true,
        true,
        &mut interval_budget,
    )?;
    assert_eq!(interval_budget.usage().work, 15_989);
    assert_eq!(interval.point().retained_bytes(), 8_604);
    let mut interval_work_limit = limits();
    interval_work_limit.work = 15_988;
    assert!(matches!(
        CheckedSincosInterval::new(
            &owner, Rc::clone(&source), &original, &bindings, &functions,
            [1, 1], &[(0, 0)], lower.clone(), upper.clone(), true, true,
            &mut Budget::new(interval_work_limit)?,
        ),
        Err(NamedPointError::Admission(nrz_bindings::AdmissionError::Algebra(fault))) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, limit: 15_988, needed: 15_989, .. })
    ));
    let mut interval_byte_limit = limits();
    interval_byte_limit.output_bytes = 8_603;
    assert!(matches!(
        CheckedSincosInterval::new(
            &owner, Rc::clone(&source), &original, &bindings, &functions,
            [1, 1], &[(0, 0)], lower.clone(), upper.clone(), true, true,
            &mut Budget::new(interval_byte_limit)?,
        ),
        Err(NamedPointError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::OutputBytes, .. })
    ));
    let mut interval_byte_limit = limits();
    interval_byte_limit.output_bytes = 8_604;
    CheckedSincosInterval::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        lower.clone(),
        upper.clone(),
        true,
        true,
        &mut Budget::new(interval_byte_limit)?,
    )?;
    assert!(matches!(
        interval.point().outputs()[0].named_point_target().ok_or("interval target")?.support(),
        NamedPointSupport::DeclaredInterval { lower: l, upper: u, lower_closed: true, upper_closed: true }
            if l == &lower && u == &upper
    ));
    let interval_target = interval.point().outputs()[0]
        .named_point_target()
        .ok_or("interval target")?;
    assert!(!interval_target.same_origin(interval.point()));
    assert!(interval_target.same_interval_origin(&interval));
    assert!(
        !point.outputs()[0]
            .named_point_target()
            .ok_or("singleton target")?
            .same_interval_origin(&interval)
    );
    assert!(matches!(
        interval
            .point()
            .check_expected(&owner, &original, &source, &functions, &[(0, 0)]),
        Err(NamedPointError::Correspondence)
    ));
    interval.check_expected(
        &owner,
        &original,
        &source,
        &functions,
        &[(0, 0)],
        interval.support(),
        &mut Budget::new(limits())?,
    )?;
    let wrong_support = NamedPointSupport::DeclaredInterval {
        lower: lower.clone(),
        upper: Rational::parse("2", &mut rational_budget)?,
        lower_closed: true,
        upper_closed: true,
    };
    assert!(matches!(
        interval.check_expected(
            &owner,
            &original,
            &source,
            &functions,
            &[(0, 0)],
            &wrong_support,
            &mut Budget::new(limits())?
        ),
        Err(NamedPointError::Correspondence)
    ));
    assert!(matches!(
        CheckedSincosInterval::replay(&mut Budget::new(limits())?),
        Err(NamedPointError::ReplayUnavailable)
    ));
    let (foreign_owner, foreign_original, _) = super::original()?;
    assert!(matches!(
        interval.check_expected(
            &foreign_owner,
            &foreign_original,
            &source,
            &functions,
            &[(0, 0)],
            interval.support(),
            &mut Budget::new(limits())?
        ),
        Err(NamedPointError::Correspondence)
    ));
    assert!(matches!(
        CheckedSincosInterval::new(
            &owner,
            Rc::clone(&source),
            &original,
            &bindings,
            &functions,
            [1, 1],
            &[(0, 0)],
            upper.clone(),
            lower.clone(),
            true,
            true,
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    let singleton_interval = CheckedSincosInterval::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        upper.clone(),
        upper.clone(),
        true,
        true,
        &mut Budget::new(limits())?,
    )?;
    assert!(
        matches!(singleton_interval.support(), NamedPointSupport::DeclaredInterval { lower: l, upper: u, .. } if l == u)
    );
    let (composite_owner, composite_original, _) = super::original_expression("angle + angle")?;
    let (composite_binding, composite_source, _, _) = source_with_nodes(
        &composite_owner,
        &composite_original,
        vec![NumericalInputNode::Leaf(0), NumericalInputNode::Add(0, 0)],
    )?;
    let composite_sine = Rc::new(CheckedTrigLowering::new(
        &composite_owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &composite_original),
        &mut Budget::new(limits())?,
    )?);
    assert!(matches!(
        CheckedSincosInterval::new(
            &composite_owner,
            composite_source,
            &composite_original,
            &[composite_binding],
            &[composite_sine],
            [1, 1],
            &[(0, 0)],
            Rational::parse("0", &mut Budget::new(limits())?)?,
            Rational::parse("1", &mut Budget::new(limits())?)?,
            true,
            true,
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    assert!(matches!(
        CheckedSincosInterval::new(
            &owner,
            Rc::clone(&source),
            &original,
            &bindings,
            &functions,
            [1, 1],
            &[(0, 0)],
            lower.clone(),
            upper.clone(),
            false,
            true,
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    assert!(matches!(
        CheckedSincosInterval::new(
            &owner,
            Rc::clone(&source),
            &original,
            &bindings,
            &functions,
            [1, 1],
            &[(0, 0)],
            lower,
            upper,
            true,
            false,
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    for (index, left) in pair.outputs().iter().enumerate() {
        for right in &pair.outputs()[..index] {
            assert_ne!(left.node(), right.node());
        }
    }
    assert!(matches!(
        CheckedSincosNamedPoint::new(
            &owner,
            Rc::clone(point.source()),
            &original,
            &bindings,
            &[Rc::clone(&cosine), Rc::clone(&sine)],
            [1, 1],
            &[(0, 0)],
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    // This fixture's angle input cannot form a checked arctangent lowering.
    assert!(matches!(
        CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Arctangent, &original),
            &mut Budget::new(limits())?,
        ),
        Err(nrz_bindings::TrigLoweringError::KindMismatch)
    ));
    for (shape, entries) in [
        ([0, 1], vec![(0, 0)]),
        ([1, 2], vec![(0, 0)]),
        ([2, 1], vec![(0, 0)]),
        ([1, 1], vec![(0, 1)]),
        ([1, 1], vec![(0, 0), (0, 0)]),
    ] {
        assert!(matches!(
            CheckedSincosNamedPoint::new(
                &owner,
                Rc::clone(&source),
                &original,
                &bindings,
                &functions,
                shape,
                &entries,
                &mut Budget::new(limits())?,
            ),
            Err(NamedPointError::Correspondence)
        ));
    }
    let mut short_work = limits();
    short_work.work = 15_803;
    let error = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(short_work)?,
    )
    .err()
    .ok_or("one-below Work accepted")?;
    assert!(
        matches!(&error, NamedPointError::Admission(nrz_bindings::AdmissionError::Algebra(fault))
        if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, limit: 15_803, needed: 15_804, .. })),
        "{error:?}"
    );
    let mut short_bytes = limits();
    short_bytes.output_bytes = 8_579;
    let error = CheckedSincosNamedPoint::new(
        &owner,
        source,
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(short_bytes)?,
    )
    .err()
    .ok_or("one-below output bytes accepted")?;
    assert!(
        matches!(error, NamedPointError::Algebra(fault) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::OutputBytes, .. }))
    );
    let mut short_bytes = limits();
    short_bytes.output_bytes = 8_580;
    CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(point.source()),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(short_bytes)?,
    )?;
    let another = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(point.source()),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(limits())?,
    )?;
    assert!(!point.outputs()[0].shares_graph(&another.outputs()[0]));
    assert!(
        !point.outputs()[0]
            .named_point_target()
            .ok_or("missing target")?
            .same_origin(&another)
    );
    assert!(matches!(
        point.check_expected(&owner, &original, point.source(), &functions, &[(0, 1)]),
        Err(NamedPointError::Correspondence)
    ));
    let (foreign, foreign_original, _) = super::original()?;
    assert!(matches!(
        CheckedSincosNamedPoint::new(
            &foreign,
            Rc::clone(point.source()),
            &foreign_original,
            &bindings,
            &functions,
            [1, 1],
            &[(0, 0)],
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    Ok(())
}

/// Direct member dependencies authenticate the general owner's retained pins.
/// ´test:unit:retained-sincos-named-dependencies´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "both formats share one complete named-point admission fixture"
)]
#[expect(
    clippy::approx_constant,
    reason = "the outward decimal bounds deliberately bracket the independent rational face"
)]
fn retained_sincos_named_dependencies() -> TestResult {
    macro_rules! run {
        ($float:ty, $other:ty, $variant:ident, $format:ident, $goal:expr, $write:ident, $read:ident, $to32:expr, $to64:expr) => {{
            let mut sweep_done = false;
            for case in 0..112 {
                if sweep_done && (16..101).contains(&case) {
                    continue;
                }
                let paired = (11..=13).contains(&case);
                let leaf_count = if matches!(case, 6 | 7 | 10) { 3 } else { 1 };
                let (owner, original, mut support) = if leaf_count == 3 {
                    super::original_expression("(angle + angle) + angle")?
                } else {
                    original()?
                };
                if case == 15 {
                    support.intervals[0].upper = super::exact(2, 1)?;
                }
                if matches!(case, 101 | 102 | 103 | 107) {
                    support.intervals[0].upper = super::exact(2, 1)?;
                    support.sine[0].last = super::exact(1, 1)?;
                }
                if matches!(case, 105 | 110) {
                    support.intervals[0].upper = super::exact(2, 1)?;
                }
                if case == 110 {
                    support.sine[0].last = super::exact(1, 1)?;
                }
                if matches!(case, 108 | 111) {
                    support.intervals[0].upper = super::exact(4, 1)?;
                    support.cosine[0].last = super::exact(1, 1)?;
                }
                let (binding, semantic, _, _) = source_with_leaves(&owner, &original, true, leaf_count)?;
                let bindings = (0..leaf_count).map(|occurrence| {
                    let mut leaf = binding.clone();
                    leaf.occurrence = occurrence;
                    leaf
                }).collect::<Vec<_>>();
                let mut heap = Heap::new(HeapLimits::default())?;
                let mut account_limits = limits();
                if (12..=13).contains(&case) {
                    account_limits.staged_payload_bytes = if std::mem::size_of::<$float>() == 4 {
                        if case == 12 { 384_605 } else { 384_606 }
                    } else if case == 12 {
                        384_813
                    } else {
                        384_814
                    };
                }
                let mut account = ExecutionAccount::new(Budget::new(account_limits)?)?;
                let mut foreign = ExecutionAccount::new(Budget::new(limits())?)?;
                let source_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
                let wrong_format_pin = if paired { None } else {
                    Some(pin::<$other>(&mut heap, &mut account, &binding.symbols, true)?)
                };
                let foreign_pin = if paired { None } else {
                    Some(pin::<$float>(&mut heap, &mut foreign, &binding.symbols, true)?)
                };
                let (replacement, _, _, _) = source_with_leaves(&owner, &original, true, leaf_count)?;
                let wrong_pin = if paired { None } else {
                    Some(pin::<$float>(&mut heap, &mut account, &replacement.symbols, true)?)
                };
                let arithmetic = ArithmeticContext::new()?;
                let envelopes = vec![NumericalInputEnvelope {
                    domain: Enclosure::new(0.0 as $float, if matches!(case, 108 | 111) { 4.0 as $float } else if matches!(case, 15 | 101 | 102 | 103 | 105 | 107 | 110) { 2.0 as $float } else if leaf_count == 3 { 0.2 as $float } else { 1.0 as $float })?,
                    diameter: 0.01 as $float,
                }; leaf_count];
                let mut pi_budget = PiBudget::new(PiLimits {
                    work: 10_000_000,
                    steps: 100,
                    staged_bytes: 4096,
                    output_bytes: 8192,
                });
                let law = heap.prepare_retained_sincos(
                    &owner,
                    &original,
                    support,
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        semantic: Rc::clone(&semantic),
                        bindings: &bindings,
                        envelopes: &envelopes,
                        max_degree: 12,
                        sine_target: (!matches!(case, 15 | 108 | 111)).then_some(1.0 as $float),
                        cosine_target: (paired || matches!(case, 15 | 108 | 111)).then_some(1.0 as $float),
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )?;
                if case == 0 {
                    let super::NativeLaw::$format(native) = &law.frozen()?.native else {
                        return Err("endpoint format".into());
                    };
                    let (support, _) = law.critical_support()?;
                    native.check_declared_interval(
                        support,
                        &super::exact(0, 1)?,
                        &super::exact(1, 1)?,
                        &mut Budget::new(limits())?,
                    )?;
                    assert!(matches!(
                        native.check_declared_interval(
                            support,
                            &super::exact(0, 1)?,
                            &super::exact(2, 1)?,
                            &mut Budget::new(limits())?,
                        ),
                        Err(PreparedTrigFailure::SupportMismatch)
                    ));
                    let mut gapped = support.clone();
                    gapped.intervals.push(nrz_bindings::readings::algebra::SupportInterval {
                        lower: super::exact(2, 1)?,
                        upper: super::exact(3, 1)?,
                        lower_closed: true,
                        upper_closed: true,
                    });
                    assert!(matches!(
                        native.check_declared_interval(
                            &gapped,
                            &super::exact(0, 1)?,
                            &super::exact(3, 1)?,
                            &mut Budget::new(limits())?,
                        ),
                        Err(PreparedTrigFailure::SupportMismatch)
                    ));
                    let mut open_upper = support.clone();
                    open_upper.intervals[0].upper_closed = false;
                    assert!(matches!(
                        native.check_declared_interval(
                            &open_upper,
                            &super::exact(0, 1)?,
                            &super::exact(1, 1)?,
                            &mut Budget::new(limits())?,
                        ),
                        Err(PreparedTrigFailure::SupportMismatch)
                    ));
                    gapped.intervals[0].lower_closed = false;
                    assert!(matches!(
                        native.check_declared_interval(
                            &gapped,
                            &super::exact(0, 1)?,
                            &super::exact(0, 1)?,
                            &mut Budget::new(limits())?,
                        ),
                        Err(PreparedTrigFailure::SupportMismatch)
                    ));
                    let at_zero = native.apply_endpoint(
                        Enclosure::new(0.0 as $float, 0.0 as $float)?,
                        &arithmetic,
                    )?;
                    assert!(at_zero.sine.lower().get() <= 0.0 as $float);
                    assert!(at_zero.sine.upper().get() >= 0.0 as $float);
                    assert!(native.apply_endpoint(
                        Enclosure::new(100.0 as $float, 100.0 as $float)?,
                        &arithmetic,
                    ).is_err());
                }
                let source_pin = if case == 109 {
                    drop(source_pin);
                    pin_value::<$float>(&mut heap, &mut account, &binding.symbols, true, ($to32)(0.0), ($to64)(0.0))?
                } else if case == 105 {
                    drop(source_pin);
                    pin_value::<$float>(&mut heap, &mut account, &binding.symbols, true, ($to32)(2.0), ($to64)(2.0))?
                } else if case == 106 {
                    drop(source_pin);
                    pin::<$float>(&mut heap, &mut account, &binding.symbols, false)?
                } else if case == 15 {
                    let super::NativeGuards::$format(guards) = &law.frozen()?.guards else {
                        return Err("critical guard format".into());
                    };
                    let argument = guards[1].ok_or("sine guard")?.argument();
                    assert_eq!(
                        guards[1].ok_or("sine guard")?.classify(argument, argument, true, true),
                        SincosCriticalStatus::Unresolved,
                    );
                    let critical = (argument.lower().get() + argument.upper().get())
                        * (0.5 as $float);
                    drop(source_pin);
                    pin_value::<$float>(
                        &mut heap,
                        &mut account,
                        &binding.symbols,
                        true,
                        ($to32)(critical),
                        ($to64)(critical),
                    )?
                } else {
                    source_pin
                };
                let (sine, cosine) = law.checked_functions()?;
                let functions = if paired {
                    vec![Rc::clone(sine), Rc::clone(cosine)]
                } else if matches!(case, 15 | 108 | 111) {
                    vec![Rc::clone(cosine)]
                } else {
                    vec![Rc::clone(sine)]
                };
                if case == 0 {
                    let interval = Rc::new(CheckedSincosInterval::new(
                        &owner,
                        Rc::clone(&semantic),
                        &original,
                        &bindings,
                        &functions,
                        [1, 1],
                        &[(0, 0)],
                        super::exact(0, 1)?,
                        super::exact(1, 1)?,
                        true,
                        true,
                        &mut Budget::new(limits())?,
                    )?);
                    let fresh = || PreparedSincosOperation::new(
                        &law, Rc::clone(&original), &mut Budget::new(limits())?,
                    );
                    let mut operation_budget = Budget::new(limits())?;
                    let operation = PreparedSincosOperation::new(
                        &law, Rc::clone(&original), &mut Budget::new(limits())?,
                    )?.with_interval(
                        &law, Rc::clone(&interval),
                        SincosEndpointPair::$format([
                            Enclosure::new(0.0 as $float, 0.0 as $float)?,
                            Enclosure::new(1.0 as $float, 1.0 as $float)?,
                        ]),
                        &arithmetic,
                        &mut operation_budget,
                    )?;
                    assert_eq!(operation_budget.usage().work, 256_707);
                    let super::NativeLaw::$format(native) = &law.frozen()?.native else {
                        return Err("interval tariff format".into());
                    };
                    let (support, _) = law.critical_support()?;
                    let mut tariff = Budget::new(limits())?;
                    native.check_declared_interval(
                        support, &super::exact(0, 1)?, &super::exact(1, 1)?, &mut tariff,
                    )?;
                    let support_work = tariff.usage().work;
                    native.check_endpoint_import(
                        &super::exact(0, 1)?, Enclosure::new(0.0 as $float, 0.0 as $float)?,
                        &arithmetic, &mut tariff,
                    )?;
                    let lower_work = tariff.usage().work - support_work;
                    native.check_endpoint_import(
                        &super::exact(1, 1)?, Enclosure::new(1.0 as $float, 1.0 as $float)?,
                        &arithmetic, &mut tariff,
                    )?;
                    let upper_work = tariff.usage().work - support_work - lower_work;
                    assert_eq!((support_work, lower_work, upper_work), (769, 244_353, 11_585));
                    assert_eq!(support_work + lower_work + upper_work, operation_budget.usage().work);
                    let mut short_operation = limits();
                    short_operation.work = 256_706;
                    assert!(matches!(
                        fresh()?.with_interval(
                            &law, Rc::clone(&interval),
                            SincosEndpointPair::$format([
                                Enclosure::new(0.0 as $float, 0.0 as $float)?,
                                Enclosure::new(1.0 as $float, 1.0 as $float)?,
                            ]),
                            &arithmetic, &mut Budget::new(short_operation)?,
                        ),
                        Err(crate::loan::RetainedSincosError::Prepared(PreparedTrigFailure::Exact(fault)))
                            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
                    ));
                    assert!(operation.interval().is_some());
                    assert!(operation.endpoints().is_some());
                    assert!(matches!(
                        fresh()?.with_interval(
                            &law, Rc::clone(&interval),
                            SincosEndpointPair::$format([
                                Enclosure::new(0.5 as $float, 0.5 as $float)?,
                                Enclosure::new(1.0 as $float, 1.0 as $float)?,
                            ]),
                            &arithmetic, &mut Budget::new(limits())?,
                        ),
                        Err(crate::loan::RetainedSincosError::Prepared(PreparedTrigFailure::InputMapMismatch))
                    ));
                    assert!(matches!(
                        fresh()?.with_interval(
                            &law, Rc::clone(&interval),
                            SincosEndpointPair::$format([
                                Enclosure::new(0.0 as $float, 0.0 as $float)?,
                                Enclosure::new(0.5 as $float, 0.5 as $float)?,
                            ]),
                            &arithmetic, &mut Budget::new(limits())?,
                        ),
                        Err(crate::loan::RetainedSincosError::Prepared(PreparedTrigFailure::InputMapMismatch))
                    ));
                    let foreign_format = if std::mem::size_of::<$float>() == 4 {
                        SincosEndpointPair::Binary64([
                            Enclosure::new(0.0_f64, 0.0_f64)?,
                            Enclosure::new(1.0_f64, 1.0_f64)?,
                        ])
                    } else {
                        SincosEndpointPair::Binary32([
                            Enclosure::new(0.0_f32, 0.0_f32)?,
                            Enclosure::new(1.0_f32, 1.0_f32)?,
                        ])
                    };
                    assert!(matches!(
                        fresh()?.with_interval(&law, Rc::clone(&interval), foreign_format,
                            &arithmetic, &mut Budget::new(limits())?),
                        Err(crate::loan::RetainedSincosError::Ownership(LoanError::TargetMismatch))
                    ));
                    let singleton = Rc::new(CheckedSincosNamedPoint::new(
                        &owner, Rc::clone(&semantic), &original, &bindings, &functions,
                        [1, 1], &[(0, 0)], &mut Budget::new(limits())?,
                    )?);
                    assert!(matches!(
                        fresh()?.with_named_point(&law, Rc::clone(&singleton))?
                            .with_interval(&law, Rc::clone(&interval),
                                SincosEndpointPair::$format([
                                    Enclosure::new(0.0 as $float, 0.0 as $float)?,
                                    Enclosure::new(1.0 as $float, 1.0 as $float)?,
                                ]), &arithmetic, &mut Budget::new(limits())?),
                        Err(crate::loan::RetainedSincosError::Ownership(LoanError::UnsupportedContract))
                    ));
                    assert!(matches!(
                        operation.with_named_point(&law, singleton),
                        Err(LoanError::UnsupportedContract)
                    ));
                    let outside = Rc::new(CheckedSincosInterval::new(
                        &owner, Rc::clone(&semantic), &original, &bindings, &functions,
                        [1, 1], &[(0, 0)], super::exact(0, 1)?, super::exact(2, 1)?,
                        true, true, &mut Budget::new(limits())?,
                    )?);
                    assert!(matches!(
                        PreparedSincosOperation::new(&law, Rc::clone(&original), &mut Budget::new(limits())?)?
                            .with_interval(
                                &law, outside,
                                SincosEndpointPair::$format([
                                    Enclosure::new(0.0 as $float, 0.0 as $float)?,
                                    Enclosure::new(2.0 as $float, 2.0 as $float)?,
                                ]),
                                &arithmetic, &mut Budget::new(limits())?,
                            ),
                        Err(crate::loan::RetainedSincosError::Prepared(PreparedTrigFailure::SupportMismatch))
                    ));
                }
                let named = Rc::new(CheckedSincosNamedPoint::new(
                    &owner,
                    Rc::clone(&semantic),
                    &original,
                    &bindings,
                    &functions,
                    [1, 1],
                    &[(0, 0)],
                    &mut Budget::new(limits())?,
                )?);
                let interval = if case >= 101 {
                    Some(Rc::new(CheckedSincosInterval::new(
                        &owner, Rc::clone(&semantic), &original, &bindings, &functions,
                        [1, 1], &[(0, 0)], super::exact(if case == 110 { 1 } else { 0 }, 1)?, if case == 107 {
                            super::exact(15_707_963_267_948_966, 10_000_000_000_000_000)?
                        } else {
                            super::exact(if case == 109 { 0 } else if matches!(case, 108 | 111) { 4 } else if matches!(case, 101..=103 | 110) { 2 } else { 1 }, 1)?
                        },
                        true, true, &mut account.ledger,
                    )?))
                } else {
                    None
                };
                let operation =
                    PreparedSincosOperation::new(&law, Rc::clone(&original), &mut account.ledger)?;
                let operation = if let Some(interval) = &interval {
                    let upper_endpoint = if case == 107 {
                        Enclosure::new(1.570_796_3 as $float, 1.570_796_4 as $float)?
                    } else {
                        let upper = if case == 109 { 0.0 as $float } else if matches!(case, 108 | 111) { 4.0 as $float } else if matches!(case, 101..=103 | 110) { 2.0 as $float } else { 1.0 as $float };
                        Enclosure::new(upper, upper)?
                    };
                    operation.with_interval(
                        &law, Rc::clone(interval),
                        SincosEndpointPair::$format([
                            Enclosure::new(if case == 110 { 1.0 as $float } else { 0.0 as $float }, if case == 110 { 1.0 as $float } else { 0.0 as $float })?,
                            upper_endpoint,
                        ]),
                        &arithmetic,
                        &mut account.ledger,
                    )?
                } else if case >= 4 {
                    operation.with_named_point(&law, Rc::clone(&named))?
                } else {
                    operation
                };
                let member = MemberRequest::new(law, operation, 1, 1, 1, 1, 0, Vec::new())?
                    .with_dependencies(vec![SincosPublishedDependency {
                        value: ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                        error: ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                    }; leaf_count])?;
                let mut semantic_budget = Budget::new(limits())?;
                let mut channels = Vec::new();
                let mut selected = Vec::new();
                let outputs = interval.as_ref().map_or(named.outputs(), |interval| interval.point().outputs());
                for (ordinal, symbol) in outputs.iter().enumerate() {
                    let role = match ordinal % 5 {
                        1 => ManagedRole::DeterministicBound,
                        2 => ManagedRole::NumericalError,
                        _ => ManagedRole::Value,
                    };
                    let targets = if matches!(ordinal % 5, 1 | 2) {
                        vec![ManagedTarget::Local {
                            channel: 5 * (ordinal / 5),
                            entry: 0,
                        }]
                    } else {
                        Vec::new()
                    };
                    let managed = ManagedSymbol::Quantity(symbol.clone());
                    channels.push(ManagedChannel::new(managed.clone(), role, vec![targets]));
                    selected.push(managed);
                }
                let inventory = ManagedInventory::check(channels, &mut semantic_budget)?;
                if case == 101 {
                    let singleton_symbols = named.outputs().iter()
                        .cloned().map(ManagedSymbol::Quantity).collect::<Vec<_>>();
                    assert!(matches!(
                        member.operation.authenticate_named_point(
                            &inventory, &singleton_symbols, &mut Budget::new(limits())?,
                        ),
                        Err(LoanError::TargetMismatch)
                    ));
                }
                let validation_inventory = (case == 14).then(|| inventory.clone());
                let validation_selected = (case == 14).then(|| selected.clone());
                let membership = match heap.prepare_managed_membership(
                    ManagedMembershipRequest::new(selected.clone(), inventory),
                    &mut account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
                };
                let axis = heap.create_cell_axis(1, &mut semantic_budget)?;
                let geometry = (0..named.outputs().len())
                    .map(|_| {
                        Ok(GeneralChannelGeometry::new(
                            axis,
                            Layout::contiguous(Extent::new(1, 1)?)?,
                            GeneralScalarFormat::$format,
                        ))
                    })
                    .collect::<Result<Vec<_>, LoanError>>()?;
                let mut external = Vec::new();
                external.push(GeneralInputUse::General(source_pin));
                if paired {
                    external.try_reserve_exact(513)?;
                    for _ in 0..512 {
                        let GeneralInputUse::General(source) = &external[0] else {
                            return Err("named source pin form".into());
                        };
                        external.push(GeneralInputUse::General(heap.retain_general_pin(source, &mut account)?));
                    }
                }
                let mut request = GeneralNativeRequest::new(
                    GeneralTileDeclaration::from_membership(membership),
                    selected,
                    geometry,
                    vec![true; named.outputs().len()],
                    external,
                    Vec::new(),
                )
                .with_sincos(member);
                if paired {
                    let mut loan = match heap.request_general_loan(request, &mut account) {
                        GeneralLoanRequest::Granted(loan) => loan,
                        GeneralLoanRequest::Refused(LoanError::Heap(crate::HeapError::ResourceBytes { staged: true, used, limit }), returned) if case == 12 => {
                            let expected = if std::mem::size_of::<$float>() == 4 { 384_478 } else { 384_686 };
                            assert_eq!((used, limit), (expected, expected - 1));
                            assert_eq!(returned.external.len(), 513);
                            assert!(returned.sincos.is_some());
                            continue;
                        }
                        GeneralLoanRequest::Refused(cause, _) => return Err(format!("paired named admission: {cause:?}").into()),
                    };
                    if case == 12 {
                        return Err("paired one-below admission succeeded".into());
                    }
                    if case == 13 {
                        assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                        continue;
                    }
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let (_, retained) = loan.sincos_payload().ok_or("paired named point")?;
                    let record_set = retained.records.borrow();
                    let crate::loan::retained_sincos::payload::NativeRecords::$format(records) = &*record_set else {
                        return Err("paired point record format".into());
                    };
                    assert_eq!(records.outcomes[0], crate::loan::retained_sincos::payload::CellOutcome::Completed);
                    drop(record_set);
                    match heap.handback_general_loan(loan, &mut account) {
                        GeneralHandbackOutcome::Published(_) => {},
                        GeneralHandbackOutcome::Repair(cause, loan) => {
                            drop(heap.cancel_general_loan(loan, &mut account));
                            return Err(format!("paired named publication: {cause:?}").into());
                        }
                    }
                    continue;
                }
                let prior = std::mem::replace(
                    &mut request.external[0],
                    GeneralInputUse::General(foreign_pin.ok_or("foreign fixture pin")?),
                );
                let GeneralLoanRequest::Refused(LoanError::ForeignAccount, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("foreign direct dependency admitted".into());
                };
                drop(std::mem::replace(&mut request.external[0], prior));
                let prior = std::mem::replace(
                    &mut request.external[0],
                    GeneralInputUse::General(wrong_pin.ok_or("substituted fixture pin")?),
                );
                let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("substituted direct dependency admitted".into());
                };
                drop(std::mem::replace(&mut request.external[0], prior));
                let dependency = &mut request.sincos.as_mut().ok_or("member request")?.dependencies[0];
                std::mem::swap(&mut dependency.value, &mut dependency.error);
                let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("exchanged value and error admitted".into());
                };
                let dependency = &mut request.sincos.as_mut().ok_or("member request")?.dependencies[0];
                std::mem::swap(&mut dependency.value, &mut dependency.error);
                let prior = std::mem::replace(
                    &mut request.sincos.as_mut().ok_or("member request")?.dependencies[0].value,
                    ExternalPinSelection::new(9, GeneralTargetChannel::General(0)),
                );
                let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("out-of-range dependency use admitted".into());
                };
                request.sincos.as_mut().ok_or("member request")?.dependencies[0].value = prior;
                request.external.push(GeneralInputUse::General(wrong_format_pin.ok_or("format fixture pin")?));
                request.sincos.as_mut().ok_or("member request")?.dependencies[0].value =
                    ExternalPinSelection::new(1, GeneralTargetChannel::General(0));
                let GeneralLoanRequest::Refused(LoanError::LayoutMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("wrong-format dependency admitted".into());
                };
                drop(request.external.pop().ok_or("wrong-format use")?);
                request.external = vec![request.external.pop().ok_or("original use")?];
                request.sincos.as_mut().ok_or("member request")?.dependencies[0].value = prior;
                let extra_dependency = request.sincos.as_ref().ok_or("member request")?.dependencies[0];
                request.sincos.as_mut().ok_or("member request")?.dependencies.push(extra_dependency);
                let GeneralLoanRequest::Refused(LoanError::LayoutMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("wrong dependency count admitted".into());
                };
                request.sincos.as_mut().ok_or("member request")?.dependencies = vec![extra_dependency; leaf_count];
                request.roots[1] = false;
                let GeneralLoanRequest::Refused(LoanError::LayoutMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("mixed named-point roots admitted".into());
                };
                request.roots[1] = true;
                request.sincos.as_mut().ok_or("member request")?.mapped.push(PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 0,
                });
                let GeneralLoanRequest::Refused(LoanError::LayoutMismatch, mut request) =
                    heap.request_general_loan(request, &mut account)
                else {
                    return Err("mixed named-point source forms admitted".into());
                };
                request.sincos.as_mut().ok_or("member request")?.mapped = Vec::new();
                if case == 6 {
                    let repeated = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
                    request.external.push(GeneralInputUse::General(repeated));
                    let saved = request.sincos.as_ref().ok_or("member request")?.dependencies[1];
                    request.sincos.as_mut().ok_or("member request")?.dependencies[1] = SincosPublishedDependency {
                        value: ExternalPinSelection::new(1, GeneralTargetChannel::General(0)),
                        error: ExternalPinSelection::new(1, GeneralTargetChannel::General(2)),
                    };
                    let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut returned) =
                        heap.request_general_loan(request, &mut account)
                    else {
                        return Err("repeated leaf crossed publications".into());
                    };
                    returned.sincos.as_mut().ok_or("member request")?.dependencies[1] = saved;
                    drop(returned.external.pop().ok_or("repeated use")?);
                    request = returned;
                }
                if (4..101).contains(&case) {
                    request.sincos.as_mut().ok_or("member request")?.point_selections[0].role =
                        crate::loan::retained_sincos::payload::PointRole::Upper;
                    let GeneralLoanRequest::Refused(LoanError::TargetMismatch, returned) =
                        heap.request_general_loan(request, &mut account)
                    else {
                        return Err("substituted named-point role admitted".into());
                    };
                    request = returned;
                    request.sincos.as_mut().ok_or("member request")?.point_selections[0].role =
                        crate::loan::retained_sincos::payload::PointRole::Lower;
                    // The request and its original pins survive the preflight refusal.
                    assert_eq!(request.external.len(), 1);
                }
                if matches!(case, 5 | 7) {
                    // The five-role semantic tariff composes with the charged
                    // law, point records and source preflight.
                    let independent = if leaf_count == 3 {
                        40 + 7 + 3 + 7
                    } else {
                        40 + 7 + 3 + 3
                    };
                    assert_eq!(
                        (independent, independent - 1, independent - 14),
                        if leaf_count == 3 { (57, 56, 43) } else { (53, 52, 39) }
                    );
                    let remaining = account.ledger.limits().work - account.ledger.usage().work;
                    account.ledger.work(remaining - (independent - 1), Location::new("named point one below"))?;
                    let before = account.ledger.usage().work;
                    let GeneralLoanRequest::Refused(LoanError::Budget(fault), returned) =
                        heap.request_general_loan(request, &mut account)
                    else {
                        return Err("named point one-below admitted".into());
                    };
                    assert!(matches!(fault.kind, FaultKind::Exhausted {
                        budget: BudgetKind::Work, ..
                    }));
                    assert_eq!(account.ledger.usage().work - before, independent - 14, "case {case}");
                    assert_eq!(returned.external.len(), 1);
                    assert!(returned.sincos.is_some());
                    continue;
                }
                if case == 3 {
                    // This publication reuses the same symbols, so symbol matching alone
                    // cannot bind the value and error to one immutable bundle.
                    let duplicate = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
                    request.external.push(GeneralInputUse::General(duplicate));
                    request.sincos.as_mut().ok_or("member request")?.dependencies[0].error =
                        ExternalPinSelection::new(1, GeneralTargetChannel::General(2));
                    let GeneralLoanRequest::Refused(LoanError::TargetMismatch, returned) =
                        heap.request_general_loan(request, &mut account)
                    else {
                        return Err("cross-publication companion admitted".into());
                    };
                    assert_eq!(returned.external.len(), 2);
                    assert!(returned.sincos.is_some());
                    continue;
                }
                if matches!(case, 2 | 8) {
                    let missing = pin::<$float>(&mut heap, &mut account, &binding.symbols, false)?;
                    drop(std::mem::replace(
                        &mut request.external[0],
                        GeneralInputUse::General(missing),
                    ));
                }
                if case == 1 {
                    let remaining = account.ledger.limits().work - account.ledger.usage().work;
                    account
                        .ledger
                        .work(remaining - 49, Location::new("named admission one below"))?;
                    let before = account.ledger.usage().work;
                    let GeneralLoanRequest::Refused(LoanError::Budget(fault), returned) =
                        heap.request_general_loan(request, &mut account)
                    else {
                        return Err("one-below named admission succeeded".into());
                    };
                    assert!(matches!(
                        fault.kind,
                        FaultKind::Exhausted {
                            budget: BudgetKind::Work,
                            ..
                        }
                    ));
                    assert_eq!(account.ledger.usage().work - before, 36);
                    assert!(returned.sincos.is_some());
                    assert_eq!(returned.external.len(), 1);
                    continue;
                }
                if case >= 101 {
                    if case == 101 {
                        request.sincos.as_mut().ok_or("interval member")?.point_selections[0].role =
                            crate::loan::retained_sincos::payload::PointRole::LiteralUpper;
                        let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut returned) =
                            heap.request_general_loan(request, &mut account)
                        else {
                            return Err("swapped interval selector admitted".into());
                        };
                        returned.sincos.as_mut().ok_or("interval member")?.point_selections[0].role =
                            crate::loan::retained_sincos::payload::PointRole::LiteralLower;
                        request = returned;
                    }
                    if case == 102 {
                        let remaining = account.ledger.limits().work - account.ledger.usage().work;
                        account.ledger.work(remaining - 53, Location::new("interval admission one below"))?;
                        let before = account.ledger.usage().work;
                        let GeneralLoanRequest::Refused(LoanError::Budget(fault), returned) =
                            heap.request_general_loan(request, &mut account)
                        else {
                            return Err("interval one-below admitted".into());
                        };
                        assert!(matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }));
                        assert_eq!(account.ledger.usage().work - before, 39);
                        assert!(returned.sincos.is_some());
                        continue;
                    }
                    let before = account.ledger.usage().work;
                    let loan = match heap.request_general_loan(request, &mut account) {
                        GeneralLoanRequest::Granted(loan) => loan,
                        GeneralLoanRequest::Refused(cause, _) => return Err(format!("interval admission: {cause:?}").into()),
                    };
                    if matches!(case, 101 | 103 | 108 | 111) {
                        assert_eq!(
                            account.ledger.usage().work - before,
                            54,
                            "case {case}"
                        );
                    }
                    let mut loan = loan;
                    if matches!(case, 103 | 111) {
                        let remaining = account.ledger.limits().work - account.ledger.usage().work;
                        account.ledger.work(remaining - 5_658, Location::new("interval traversal one below"))?;
                        let before_eval = account.ledger.usage().work;
                        let Err(LoanError::Budget(fault)) = loan.evaluate_named_point_sincos(&arithmetic, &mut account) else {
                            return Err("interval traversal one-below succeeded".into());
                        };
                        assert!(matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }));
                        assert_eq!(account.ledger.usage().work - before_eval, 5_656);
                        assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                        continue;
                    }
                    let before_eval = account.ledger.usage().work;
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    if matches!(case, 105 | 110) {
                        let (_, retained) = loan.sincos_payload().ok_or("outside nominal payload")?;
                        let record_set = retained.records.borrow();
                        let refused = match &*record_set {
                            crate::loan::retained_sincos::payload::NativeRecords::Binary32(records) => &records.outcomes[0],
                            crate::loan::retained_sincos::payload::NativeRecords::Binary64(records) => &records.outcomes[0],
                        };
                        assert!(matches!(refused, crate::loan::retained_sincos::payload::CellOutcome::Refused { stage: crate::loan::retained_sincos::payload::RefusalStage::Point, .. }));
                        drop(record_set);
                        assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                        continue;
                    }
                    if case == 106 {
                        let (_, retained) = loan.sincos_payload().ok_or("missing nominal payload")?;
                        let record_set = retained.records.borrow();
                        let missing = match &*record_set {
                            crate::loan::retained_sincos::payload::NativeRecords::Binary32(records) => &records.outcomes[0],
                            crate::loan::retained_sincos::payload::NativeRecords::Binary64(records) => &records.outcomes[0],
                        };
                        assert_eq!(*missing, crate::loan::retained_sincos::payload::CellOutcome::MissingInput);
                        drop(record_set);
                        assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                        continue;
                    }
                    if case == 107 {
                        let (_, retained) = loan.sincos_payload().ok_or("boundary payload")?;
                        let record_set = retained.records.borrow();
                        let refused = match &*record_set {
                            crate::loan::retained_sincos::payload::NativeRecords::Binary32(records) => &records.outcomes[0],
                            crate::loan::retained_sincos::payload::NativeRecords::Binary64(records) => &records.outcomes[0],
                        };
                        assert!(matches!(refused, crate::loan::retained_sincos::payload::CellOutcome::Refused { stage: crate::loan::retained_sincos::payload::RefusalStage::Critical, .. }));
                        drop(record_set);
                        assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                        continue;
                    }
                    if matches!(case, 101 | 108) {
                        assert_eq!(account.ledger.usage().work - before_eval, 5_659);
                    }
                    let (_, retained) = loan.sincos_payload().ok_or("interval payload")?;
                    let record_set = retained.records.borrow();
                    match &*record_set {
                        crate::loan::retained_sincos::payload::NativeRecords::Binary32(records) => assert_eq!(records.outcomes[0], crate::loan::retained_sincos::payload::CellOutcome::Completed),
                        crate::loan::retained_sincos::payload::NativeRecords::Binary64(records) => assert_eq!(records.outcomes[0], crate::loan::retained_sincos::payload::CellOutcome::Completed),
                    }
                    drop(record_set);
                    match heap.handback_general_loan(loan, &mut account) {
                        GeneralHandbackOutcome::Published(tile) => {
                            let bundle = tile.pin().record.bundle.payload.get().ok_or("published interval bundle")?;
                            for selected in bundle.declaration.original() {
                                let ManagedSymbol::Quantity(symbol) = selected else {
                                    return Err("published interval symbol form".into());
                                };
                                let target = symbol.named_point_target().ok_or("published interval target")?;
                                assert!(matches!(target.support(), NamedPointSupport::DeclaredInterval { .. }));
                            }
                            let reader = tile.pin().historical_reader(&mut account)?;
                            if matches!(case, 101 | 108) {
                                assert!(matches!(reader.named_point_support(0), Some(NamedPointSupport::DeclaredInterval { lower_closed: true, upper_closed: true, .. })));
                            }
                            let upper = reader.$read(4, 0, 0, &mut account)?;
                            if case == 108 {
                                let lower = reader.$read(3, 0, 0, &mut account)?;
                                assert_eq!(lower, -1.0 as $float);
                                assert_eq!(upper, 1.0 as $float);
                            } else if case == 109 {
                                let lower = reader.$read(3, 0, 0, &mut account)?;
                                assert!(lower <= 0.0 as $float && upper >= 0.0 as $float);
                            } else if case == 104 {
                                assert!(upper >= 0.84 as $float && upper <= 1.0 as $float, "{upper:?}");
                            } else {
                                assert_eq!(upper, 1.0 as $float);
                            }
                        },
                        GeneralHandbackOutcome::Repair(cause, loan) => {
                            drop(heap.cancel_general_loan(loan, &mut account));
                            return Err(format!("interval publication: {cause:?}").into());
                        }
                    }
                    continue;
                }
                if case >= 16 {
                    let after = case - 16;
                    let resident = heap.loans.groups.iter().filter(|group| group.is_some()).count();
                    let injection = crate::loan::fault::Injection::after(after);
                    assert!(crate::loan::fault::Injection::active());
                    let outcome = heap.request_general_loan(request, &mut account);
                    let attempts = crate::loan::fault::Injection::attempts();
                    let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
                    drop(injection);
                    match outcome {
                        GeneralLoanRequest::Refused(cause, returned) => {
                            assert!(matches!(cause, LoanError::AllocationRefused | LoanError::Heap(crate::HeapError::Capacity)), "unexpected injected refusal {cause:?}");
                            assert_eq!(attempts, after + 1);
                            assert_eq!(acquired, retained + destroyed);
                            assert_eq!(returned.external.len(), 1);
                            assert!(returned.sincos.is_some());
                            assert_eq!(heap.loans.groups.iter().filter(|group| group.is_some()).count(), resident);
                        }
                        GeneralLoanRequest::Granted(loan) => {
                            assert!(after > 0, "allocation sweep reached no injected boundary");
                            assert_eq!(attempts, after);
                            assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                            sweep_done = true;
                            continue;
                        }
                    }
                    if case == 100 {
                        return Err("named allocation prefix sweep did not complete".into());
                    }
                    continue;
                }
                let before = account.ledger.usage().work;
                let mut loan = match heap.request_general_loan(request, &mut account) {
                    GeneralLoanRequest::Granted(loan) => loan,
                    GeneralLoanRequest::Refused(cause, _) => {
                        return Err(format!("named dependency admission case {case}: {cause:?}").into());
                    }
                };
                let delta = account.ledger.usage().work - before;
                if matches!(case, 4 | 6 | 8 | 9 | 10 | 14 | 15) {
                    let sources = 1_u64 + 2 * u64::try_from(leaf_count)?;
                    assert_eq!(delta, 40 + 7 + 3 + sources);
                } else if !paired {
                    assert_eq!(delta, 50);
                }
                let (detached, _) = loan.sincos_payload().ok_or("named member payload")?;
                assert_eq!(detached.demand[0], 1);
                assert_eq!(detached.ready[0], u64::from(!matches!(case, 2 | 8)));
                if case == 4 {
                    let GeneralHandbackOutcome::Repair(LoanError::CoverageMismatch, returned) =
                        heap.handback_general_loan(loan, &mut account)
                    else {
                        return Err("unfinished named point published".into());
                    };
                    loan = returned;
                }
                if matches!(case, 9 | 10) {
                    // Independently: J_point=1,796 at degree one; J_component
                    // =3*1,796+16*2+64*3=5,612. The stage adds six mask
                    // visits, 6L source loads, five roles, eleven sidecar
                    // visits and two cell visits. The map pass is 5L-2.
                    let stage = 6 + 5_612 + 6 * leaf_count + 5 + 11 + 2;
                    let expected = 1 + stage + 3 * (5 * leaf_count - 2);
                    assert_eq!(
                        (expected, expected - 1, 1 + stage),
                        if leaf_count == 3 { (5_694, 5_693, 5_655) } else { (5_652, 5_651, 5_643) }
                    );
                    let remaining = account.ledger.limits().work - account.ledger.usage().work;
                    account.ledger.work(remaining - (u64::try_from(expected)? - 1), Location::new("named traversal one below"))?;
                    let before_eval = account.ledger.usage().work;
                    let Err(LoanError::Budget(fault)) = loan.evaluate_named_point_sincos(&arithmetic, &mut account) else {
                        return Err("named traversal one-below succeeded".into());
                    };
                    assert!(matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }));
                    assert_eq!(account.ledger.usage().work - before_eval, u64::try_from(1 + stage)?);
                    assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                    continue;
                }
                if case == 8 {
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let (_, retained) = loan.sincos_payload().ok_or("missing point record")?;
                    let record_set = retained.records.borrow();
                    let outcome = match &*record_set {
                        crate::loan::retained_sincos::payload::NativeRecords::Binary32(rows) => rows.outcomes[0],
                        crate::loan::retained_sincos::payload::NativeRecords::Binary64(rows) => rows.outcomes[0],
                    };
                    assert_eq!(outcome, crate::loan::retained_sincos::payload::CellOutcome::MissingInput);
                }
                let mut nominal_bounds = None;
                if matches!(case, 4 | 6 | 11 | 14 | 15) {
                    if case == 4 {
                        let before_write = account.ledger.usage().work;
                        assert!(matches!(loan.$write(0, 0, 0, 0.0 as $float, &mut account), Err(LoanError::UnsupportedContract)));
                        assert!(matches!(loan.clear_cell(0, 0, &mut account), Err(LoanError::UnsupportedContract)));
                        assert_eq!(account.ledger.usage().work, before_write);
                    }
                    let before_eval = account.ledger.usage().work;
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let (_, retained) = loan.sincos_payload().ok_or("evaluated member")?;
                    if case != 11 {
                        let stage = 6 + 5_612 + 6 * leaf_count + 5 + 11 + 2;
                        let expected = 1 + stage + 3 * (5 * leaf_count - 2);
                        assert_eq!(expected, if leaf_count == 3 { 5_694 } else { 5_652 });
                        assert_eq!(account.ledger.usage().work - before_eval, u64::try_from(expected)?);
                    }
                    let record_set = retained.records.borrow();
                    let crate::loan::retained_sincos::payload::NativeRecords::$format(records) = &*record_set else {
                        return Err("named point record format".into());
                    };
                    assert_eq!(records.outcomes[0], crate::loan::retained_sincos::payload::CellOutcome::Completed);
                    if case == 4 {
                        let first = records.alternatives[4].ok_or("nominal alternative")?;
                        let second = records.alternatives[5];
                        let mut lower = first.sine.lower().get();
                        let mut upper = first.sine.upper().get();
                        if let Some(alternative) = second {
                            lower = lower.min(alternative.sine.lower().get());
                            upper = upper.max(alternative.sine.upper().get());
                        }
                        nominal_bounds = Some((lower, upper));
                    }
                    if case == 15 {
                        assert!(!records.critical[1].active, "unrequested sine row was traversed");
                    }
                }
                if matches!(case, 4 | 6 | 11 | 14 | 15) {
                    if case == 14 {
                        // A newer publication may carry identical symbols while the
                        // captured historical pin remains the loan's source. A pin
                        // carrying different symbols cannot replace that source.
                        let _newer = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
                        let substitute_pin = pin::<$float>(&mut heap, &mut account, &replacement.symbols, true)?;
                        let substituted = [crate::loan::registry::GeneralExternalUse::General(substitute_pin.record)];
                        let (_, retained) = loan.sincos_payload().ok_or("historical member")?;
                        let error = crate::loan::retained_sincos::validate_named_point_publication(
                            retained,
                            &substituted,
                            validation_inventory.as_ref().ok_or("historical inventory")?,
                            validation_selected.as_deref().ok_or("historical symbols")?,
                            account.identity,
                            true,
                            true,
                            true,
                            &mut account.ledger,
                        )
                        .expect_err("new publication replaced the retained historical source");
                        assert!(matches!(error, LoanError::TargetMismatch));
                    }
                    match heap.handback_general_loan(loan, &mut account) {
                        GeneralHandbackOutcome::Published(tile) => {
                            if let Some((lower, upper)) = nominal_bounds {
                                let reader = tile.pin().historical_reader(&mut account)?;
                                let center = reader.$read(0, 0, 0, &mut account)?;
                                let error = reader.$read(2, 0, 0, &mut account)?;
                                assert_eq!(center, upper.mul_add(0.5 as $float, lower * (0.5 as $float)));
                                assert!(center - error <= lower && upper <= center + error);
                            }
                        },
                        GeneralHandbackOutcome::Repair(cause, loan) => {
                            drop(heap.cancel_general_loan(loan, &mut account));
                            return Err(format!("named point publication: {cause:?}").into());
                        }
                    }
                } else {
                    assert!(matches!(
                        heap.cancel_general_loan(loan, &mut account),
                        crate::loan::GeneralCancelOutcome::Cancelled(_)
                    ));
                }
            }
        }};
    }
    run!(
        f32,
        f64,
        Published32,
        Binary32,
        0.000_000_3_f32,
        write_f32,
        read_f32,
        |x: f32| x,
        |_: f32| 0.0_f64
    );
    run!(
        f64,
        f32,
        Published64,
        Binary64,
        5e-16_f64,
        write_f64,
        read_f64,
        |_: f64| 0.0_f32,
        |x: f64| x
    );
    Ok(())
}

fn source(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
) -> TestResult<SourceFixture> {
    source_with_leaves(owner, original, companions_required, 1)
}

fn source_with_leaves(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
    leaf_count: usize,
) -> TestResult<SourceFixture> {
    source_with_leaves_and_nodes(owner, original, companions_required, leaf_count, None)
}

fn source_with_nodes(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    nodes: Vec<NumericalInputNode>,
) -> TestResult<SourceFixture> {
    source_with_leaves_and_nodes(owner, original, true, 1, Some(nodes))
}

#[expect(
    clippy::too_many_lines,
    reason = "the reading and companion fixture builds one checked source graph"
)]
fn source_with_leaves_and_nodes(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
    leaf_count: usize,
    nodes_override: Option<Vec<NumericalInputNode>>,
) -> TestResult<SourceFixture> {
    let mut budget = Budget::new(limits())?;
    let quantity = LcQuantity::InitialPhase.descriptor()?;
    let mut source = Fixture::with_limits(
        &[
            ("z", matrix(1, 1)),
            ("angle", real()),
            ("p", matrix(1, 1)),
            ("r", matrix(1, 1)),
            ("e", matrix(1, 1)),
            ("q", matrix(1, 1)),
        ],
        limits(),
    )?;
    let entry = EntryMeaning::new(
        quantity.clone(),
        ReferenceDefinition::unit("angle", &quantity)?,
        None,
        &mut budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        &mut budget,
    )?;
    let reading = source.define(
        &family,
        "angle",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![entry],
    )?;
    let represented = source.symbol("angle")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: represented,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )?;
    let adapter = ReadingAdapter::new(
        representation,
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        &mut budget,
    )?;
    let coverage = ReadingCoverage::new(
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        vec![adapter],
        Vec::new(),
        &mut budget,
    )?;
    let mut companions = Vec::new();
    for (input, output, kind) in [
        ("p", "r", CompanionKind::DeterministicBound),
        ("e", "q", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &source.cas,
            &source.context,
            &source.symbol(input)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        let output_symbol = source.symbol(output)?;
        companions.push(CompanionReading::define(
            &mut source.cas,
            &output_symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )?);
    }
    let graph = Rc::new(source.cas);
    let symbols = BindingSymbols::from_reading(Rc::clone(&graph), &reading, &mut budget)?;
    let symbols = if companions_required {
        symbols.with_reading_companions(&[&companions[0], &companions[1]], &mut budget)?
    } else {
        symbols
    };
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        LcWaveformPosition::new(
            LcWaveformRole::Inductance,
            0,
            None,
            None,
            None,
            LcQuantity::Inductance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::Capacitance,
            0,
            None,
            None,
            None,
            LcQuantity::Capacitance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::InitialAngle,
            0,
            None,
            None,
            Some(0),
            quantity.clone(),
        )?,
    ];
    let occurrences = (0..leaf_count)
        .map(|_| LcWaveformOccurrence {
            position: 2,
            source: 0,
            support: nrz_bindings::LcInterval::unbounded(),
        })
        .collect::<Vec<_>>();
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 2,
            quantity: LcQuantity::InitialPhase,
            root_input: None,
        },
    ];
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: Some(owner.id().clone()),
        original_key: Some("angle".into()),
        conversion: quantity.conversion_to(&quantity.coherent())?,
    };
    let leaves = (0..leaf_count)
        .map(|occurrence| {
            let mut leaf = binding.clone();
            leaf.occurrence = occurrence;
            leaf
        })
        .collect::<Vec<_>>();
    let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &leaves,
        std::slice::from_ref(original),
        &mut budget,
    )?);
    let token = LcWaveformDeclarationToken::admit(&declaration, &leaves, &mut budget)?;
    let nodes = nodes_override.unwrap_or(match leaf_count {
        1 => vec![NumericalInputNode::Leaf(0)],
        3 => vec![
            NumericalInputNode::Leaf(0),
            NumericalInputNode::Leaf(1),
            NumericalInputNode::Add(0, 1),
            NumericalInputNode::Leaf(2),
            NumericalInputNode::Add(2, 3),
        ],
        _ => return Err("unsupported fixture leaf count".into()),
    });
    let semantic = Rc::new(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(owner),
                original: Rc::clone(original),
                requested: 0,
                declaration,
                token: &token,
                leaves: &leaves,
                nodes: &nodes,
            },
            &mut budget,
        )?
        .authenticate_reading_sources(&mut budget)?,
    );
    Ok((binding, semantic, graph, coverage))
}

fn pin<P: Scalar + From<f32> + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
    companion: bool,
) -> TestResult<GeneralBundlePin> {
    pin_value::<P>(heap, account, symbols, companion, 0.125, 0.125)
}

fn pin_value<P: Scalar + From<f32> + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
    companion: bool,
    value32: f32,
    value64: f64,
) -> TestResult<GeneralBundlePin> {
    let mut semantic = Budget::new(limits())?;
    let value = symbols.value().clone();
    let bound = symbols.bound().ok_or("source bound")?.clone();
    let error = symbols.error().ok_or("source error")?.clone();
    let mut selected = Vec::new();
    let mut channels = Vec::new();
    for (symbol, role, targets) in [
        (value, ManagedRole::Value, vec![]),
        (
            bound,
            ManagedRole::DeterministicBound,
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
        ),
        (
            error,
            ManagedRole::NumericalError,
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
        ),
    ] {
        let selected_symbol = ManagedSymbol::Quantity(symbol);
        channels.push(ManagedChannel::new(
            selected_symbol.clone(),
            role,
            vec![targets],
        ));
        selected.push(selected_symbol);
    }
    let inventory = ManagedInventory::check(channels, &mut semantic)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
    };
    let axis = heap.create_cell_axis(1, &mut semantic)?;
    let format = if std::mem::size_of::<P>() == 4 {
        GeneralScalarFormat::Binary32
    } else {
        GeneralScalarFormat::Binary64
    };
    let geometry = (0..3)
        .map(|_| {
            Ok(GeneralChannelGeometry::new(
                axis,
                Layout::contiguous(Extent::new(1, 1)?)?,
                format,
            ))
        })
        .collect::<Result<Vec<_>, LoanError>>()?;
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        vec![true; 3],
        Vec::new(),
        Vec::new(),
    );
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
    };
    if std::mem::size_of::<P>() == 4 {
        loan.write_f32(0, 0, 0, value32, account)?;
        loan.write_f32(1, 0, 0, 0.0, account)?;
        if companion {
            loan.write_f32(2, 0, 0, 0.0, account)?;
        }
    } else {
        loan.write_f64(0, 0, 0, value64, account)?;
        loan.write_f64(1, 0, 0, 0.0, account)?;
        if companion {
            loan.write_f64(2, 0, 0, 0.0, account)?;
        }
    }
    match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        other @ GeneralHandbackOutcome::Repair(..) => {
            Err(format!("source publication: {other:?}").into())
        }
    }
}

/// The request owns incidence ordinals and pins together through common admission.
/// ´test:unit:retained-sincos-published-admission´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "both formats share one original pin fixture"
)]
fn retained_sincos_published_admission() -> TestResult {
    macro_rules! run {
        ($float:ty, $variant:ident, $live_variant:ident, $format:ident, $goal:expr) => {{
            let (owner, original, support) = original()?;
            let (binding, semantic, _, _) = source(&owner, &original, true)
                .map_err(|error| format!("published source: {error}"))?;
            let (live_binding, live_semantic, graph, coverage) =
                source(&owner, &original, false)
                    .map_err(|error| format!("live source: {error}"))?;
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let mut foreign_account = ExecutionAccount::new(Budget::new(limits())?)?;
            let mut import_budget = Budget::new(limits())?;
            let imported = heap.import_readings(
                graph,
                coverage,
                Vec::new(),
                &[ReadingRegion {
                    extent: Extent::new(1, 1)?,
                    values: vec![0.125 as $float],
                }],
                DependencyPolicy::Entries,
                &mut import_budget,
            )?;
            let live_selection =
                [heap.select_reading(&imported.bindings()[0], &mut import_budget)?];
            let source_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let foreign_pin =
                pin::<$float>(&mut heap, &mut foreign_account, &binding.symbols, true)?;
            // A second checked realization has fresh original symbol nodes even
            // when its numerical cell and physical descriptor are the same.
            let (replacement, _, _, _) = source(&owner, &original, true)?;
            let other_pin = pin::<$float>(&mut heap, &mut account, &replacement.symbols, true)?;
            let missing_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, false)?;
            let short_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let reordered_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let missing_use = GeneralInputUse::General(missing_pin);
            assert!(!missing_use.qualified_external(
                GeneralTargetChannel::General(2),
                &ManagedSymbol::Quantity(binding.symbols.error().ok_or("error")?.clone()),
                0,
            )?);
            let arithmetic = ArithmeticContext::new()?;
            let envelopes = [NumericalInputEnvelope {
                domain: Enclosure::new(0.0 as $float, 1.0 as $float)?,
                diameter: 0.01 as $float,
            }];
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 10_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let law = heap
                .prepare_retained_sincos(
                    &owner,
                    &original,
                    support.clone(),
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        semantic: Rc::clone(&semantic),
                        bindings: std::slice::from_ref(&binding),
                        envelopes: &envelopes,
                        max_degree: 12,
                        sine_target: Some(1.0 as $float),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )
                .map_err(|error| format!("published law: {error:?}"))?;
            let live_law = heap
                .prepare_retained_sincos(
                    &owner,
                    &original,
                    support,
                    SincosPreparationSpec::$live_variant {
                        pi_goals: &[$goal],
                        semantic: live_semantic,
                        bindings: std::slice::from_ref(&live_binding),
                        selections: &live_selection,
                        max_degree: 12,
                        sine_target: Some(1.0 as $float),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )
                .map_err(|error| format!("live law: {error:?}"))?;
            let live_operation =
                PreparedSincosOperation::new(&live_law, Rc::clone(&original), &mut account.ledger)?;
            let operation =
                PreparedSincosOperation::new(&law, Rc::clone(&original), &mut account.ledger)?;
            let member = MemberRequest::new(
                law,
                operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 1,
                }],
            )?;
            let mut semantic_budget = Budget::new(limits())?;
            let mut selected = Vec::new();
            let mut channels = Vec::new();
            for symbol in [
                binding.symbols.value(),
                binding.symbols.error().ok_or("error")?,
            ] {
                let parameter = ParameterSymbol::declare(
                    [1, 1],
                    vec![ParameterEntry::value(ParameterTarget::new(
                        symbol.clone(),
                        0,
                    )?)],
                    &mut semantic_budget,
                )?;
                let selected_symbol = ManagedSymbol::Parameter(parameter);
                channels.push(ManagedChannel::new(
                    selected_symbol.clone(),
                    ManagedRole::Parameter,
                    vec![vec![ManagedTarget::External {
                        symbol: ManagedSymbol::Quantity(symbol.clone()),
                        entry: 0,
                    }]],
                ));
                selected.push(selected_symbol);
            }
            for _ in 0..3 {
                let symbols = BindingSymbols::declare(
                    &Descriptor::ratio(),
                    [1, 1],
                    [false, false],
                    &mut semantic_budget,
                )?;
                let symbol = ManagedSymbol::Quantity(symbols.value().clone());
                channels.push(ManagedChannel::new(
                    symbol.clone(),
                    ManagedRole::Value,
                    vec![vec![]],
                ));
                selected.push(symbol);
            }
            let inventory = ManagedInventory::check(channels, &mut semantic_budget)?;
            let membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected.clone(), inventory),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let axis = heap.create_cell_axis(1, &mut semantic_budget)?;
            let geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership),
                selected,
                geometry,
                vec![true; 5],
                vec![GeneralInputUse::General(source_pin)],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                ],
            )
            .with_sincos(member);
            let mut request = request;
            let duplicate = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let groups_before = heap
                .loans
                .groups
                .iter()
                .filter(|group| group.is_some())
                .count();
            let prior = std::mem::replace(
                &mut request.external[0],
                GeneralInputUse::General(foreign_pin),
            );
            let GeneralLoanRequest::Refused(LoanError::ForeignAccount, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("foreign pin was admitted".into());
            };
            assert!(request.sincos.is_some());
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before
            );
            let foreign = std::mem::replace(&mut request.external[0], prior);
            drop(foreign);
            let prior = std::mem::replace(
                &mut request.external[0],
                GeneralInputUse::General(other_pin),
            );
            let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("substituted pin was admitted".into());
            };
            assert!(request.sincos.is_some());
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before
            );
            let other = std::mem::replace(&mut request.external[0], prior);
            drop(other);
            request.external.push(GeneralInputUse::General(duplicate));
            request.selections[1] = ExternalPinSelection::new(1, GeneralTargetChannel::General(2));
            let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("mapped companion from another publication admitted".into());
            };
            assert!(request.sincos.is_some());
            drop(request.external.pop().ok_or("duplicate published use")?);
            request.external = vec![request.external.pop().ok_or("original published use")?];
            request.selections[1] = ExternalPinSelection::new(0, GeneralTargetChannel::General(2));
            let member = request.sincos.as_mut().ok_or("member request")?;
            let published_law = std::mem::replace(&mut member.law, live_law);
            let published_operation = std::mem::replace(&mut member.operation, live_operation);
            let GeneralLoanRequest::Refused(LoanError::UnsupportedContract, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("live map was admitted".into());
            };
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before
            );
            let member = request.sincos.as_mut().ok_or("member request")?;
            let live_law = std::mem::replace(&mut member.law, published_law);
            let _live_operation = std::mem::replace(&mut member.operation, published_operation);
            heap.release_retained_sincos(live_law, &mut account)
                .map_err(|(error, _)| error)?;
            let missing_law = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let missing_operation = PreparedSincosOperation::new(
                &missing_law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            let missing_member = MemberRequest::new(
                missing_law,
                missing_operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 1,
                }],
            )?;
            let missing_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(
                    request.selected.clone(),
                    request.declaration.inventory().clone(),
                ),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let missing_geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let missing_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(missing_membership),
                request.selected.clone(),
                missing_geometry,
                vec![true; 5],
                vec![missing_use],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                ],
            )
            .with_sincos(missing_member);
            let before_missing = account.ledger.usage().work;
            let missing_loan = match heap.request_general_loan(missing_request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => {
                    return Err(format!("missing companion admission: {cause:?}").into());
                }
            };
            let missing_delta = account.ledger.usage().work - before_missing;
            assert!(matches!(
                heap.cancel_general_loan(missing_loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_),
            ));
            let reordered_law = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let reordered_operation = PreparedSincosOperation::new(
                &reordered_law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            let reordered_member = MemberRequest::new(
                reordered_law,
                reordered_operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 1,
                    error_incidence: 0,
                }],
            )?;
            let mut reordered_channels = request.declaration.inventory().channels().to_vec();
            reordered_channels.swap(0, 1);
            let reordered_inventory =
                ManagedInventory::check(reordered_channels, &mut semantic_budget)?;
            let mut reordered_selected = request.selected.clone();
            reordered_selected.swap(0, 1);
            let reordered_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(reordered_selected.clone(), reordered_inventory),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let reordered_geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let reordered_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(reordered_membership),
                reordered_selected,
                reordered_geometry,
                vec![true; 5],
                vec![GeneralInputUse::General(reordered_pin)],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                ],
            )
            .with_sincos(reordered_member);
            let reordered_loan = match heap.request_general_loan(reordered_request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => {
                    return Err(format!("reordered incidence: {cause:?}").into());
                }
            };
            assert!(matches!(
                heap.cancel_general_loan(reordered_loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_),
            ));
            let (unrelated, _, _, _) = source(&owner, &original, true)?;
            let _unrelated_pin = pin::<$float>(&mut heap, &mut account, &unrelated.symbols, true)?;
            let short_law = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let short_operation = PreparedSincosOperation::new(
                &short_law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            let short_member = MemberRequest::new(
                short_law,
                short_operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 1,
                }],
            )?;
            let short_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(
                    request.selected.clone(),
                    request.declaration.inventory().clone(),
                ),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let short_geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let short_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(short_membership),
                request.selected.clone(),
                short_geometry,
                vec![true; 5],
                vec![GeneralInputUse::General(short_pin)],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                ],
            )
            .with_sincos(short_member);
            let before = account.ledger.usage().work;
            let loan = match heap.request_general_loan(request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
            };
            let delta = account.ledger.usage().work - before;
            assert_eq!(delta, 50);
            assert_eq!(delta, missing_delta);
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_),
            ));
            let groups_before_short = heap
                .loans
                .groups
                .iter()
                .filter(|group| group.is_some())
                .count();
            let remaining = account.ledger.limits().work - account.ledger.usage().work;
            account.ledger.work(
                remaining - 49,
                Location::new("published admission one below"),
            )?;
            let prior_work = account.ledger.usage().work;
            let GeneralLoanRequest::Refused(LoanError::Budget(fault), returned) =
                heap.request_general_loan(short_request, &mut account)
            else {
                return Err("one-below published admission succeeded".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert!(returned.sincos.is_some());
            assert_eq!(returned.external.len(), 1);
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before_short
            );
            assert_eq!(account.ledger.usage().work - prior_work, 36);
        }};
    }
    run!(f32, Published32, Composite32, Binary32, 0.000_000_3_f32);
    run!(f64, Published64, Composite64, Binary64, 5e-16_f64);
    Ok(())
}
