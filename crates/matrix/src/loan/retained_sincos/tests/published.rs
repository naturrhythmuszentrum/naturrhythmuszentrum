// SPDX-License-Identifier: AGPL-3.0-only
//! Published source admissions keep the original member and pins together.
//!
//! # Test index
//!
//! | Test | Area | Claim |
//! |------|------|-------|
//! | [`entry_preflight_tests::entry_dependency_coverage_and_versions`] | tile | Coverage and source versions agree across broadcast rows. |
//! | [`entry_preflight_tests::distinct_entry_row_schedules`] | tile | Distinct rows retain separate leaf schedules. |
//! | [`entry_preflight_tests::distinct_cell_sources`] | tile | Missing coverage stays local to its cell and a stale source refuses. |
//! | [`entry_admission_tests::multirow_tile_admission`] | tile | Both formats publish multirow extrema and pin adjacent member bytes. |
//! | [`entry_admission_tests::entry_loan_byte_boundaries`] | tile | General loan admission checks both byte ceilings. |
//! | [`entry_row_invalidation_tests::endpoint_overlap_is_cell_local`] | tile | A critical overlap leaves the other cell complete. |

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
use crate::{
    DependencyPolicy, ExecutionAccount, Extent, Heap, HeapLimits, Layout, NumericalInputEnvelope,
    PreparedTrigFailure, PublishedNumericalLeaf, ReadingRegion,
};
use nrz_bindings::readings::algebra::Rational;
use nrz_bindings::readings::algebra::{FaultKind, Location, limits::BudgetKind};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedSincosInterval, CheckedSincosNamedPoint, CheckedTrigLowering,
    Descriptor, ManagedChannel, ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget,
    NamedPointError, NamedPointRole, NamedPointSupport, NumericalInputNode, ParameterEntry,
    ParameterSymbol, ParameterTarget, TrigApplication, TrigBuiltin,
};
use nrz_scalar::{ArithmeticContext, Enclosure, PiBudget, PiLimits, Scalar, SincosCriticalStatus};
use std::rc::Rc;

use crate::published_source_testing::{source, source_with_leaves, source_with_nodes};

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
                            _ => return Err("unexpected tile records".into()),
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
                            _ => return Err("unexpected tile records".into()),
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
                            _ => return Err("unexpected tile records".into()),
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
                        _ => return Err("unexpected tile records".into()),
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
                        _ => return Err("unexpected tile records".into()),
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

#[cfg(test)]
mod entry_preflight_tests {
    use super::TestResult;
    use crate::loan::retained_sincos::payload::{EntryTileRecords, PointRecord};
    use crate::loan::{GeneralTargetChannel, LoanError, SincosPublishedDependency};
    use crate::prepared_numerical_input::{SourceUse, preflight_entry_dependencies};
    use crate::published_source_testing::{entry_source, original_pair, scaled_entry_source};
    use crate::storage::Format;
    use crate::{ExternalPinSelection, NumericalInputEnvelope, PreparedPublishedEntryRow};
    use nrz_bindings::{
        Budget, CheckedNumericalInputEntries, ManagedSymbol, NumericalInputEntry,
        NumericalInputRequest,
    };
    use nrz_scalar::{ArithmeticContext, Enclosure, Finite, Scalar};
    use std::rc::Rc;
    #[derive(Clone, Copy)]
    struct MockUse {
        version: u8,
        covered: bool,
        format: Format,
        stale: bool,
    }

    impl SourceUse for MockUse {
        fn original_account(&self) -> Result<u64, LoanError> {
            Ok(7)
        }
        fn selected_format(&self, _: GeneralTargetChannel) -> Result<Format, LoanError> {
            Ok(self.format)
        }
        fn qualified_external(
            &self,
            _: GeneralTargetChannel,
            _: &ManagedSymbol,
            _: usize,
        ) -> Result<bool, LoanError> {
            if self.stale {
                Err(LoanError::StaleOccupation)
            } else {
                Ok(self.covered)
            }
        }
        fn same_publication(&self, other: &Self) -> bool {
            self.version == other.version
        }
    }

    /// Distinct source rows preserve one cell's coverage when another is stale.
    /// ´test:unit:sincos-entry-distinct-cell-sources´
    #[test]
    fn distinct_cell_sources() -> TestResult {
        check_distinct_cell_sources::<f32>()?;
        check_distinct_cell_sources::<f64>()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "four sealed rows need a complete tile fixture"
    )]
    fn check_distinct_cell_sources<P: Scalar + 'static>() -> TestResult {
        let (owner, single, composite) = original_pair()?;
        let first = entry_source(&owner, &single, 1)?;
        let second = entry_source(&owner, &single, 1)?;
        let third = scaled_entry_source(&owner, &composite, 3)?;
        let fourth = scaled_entry_source(&owner, &composite, 3)?;
        let fixtures = [&first, &second, &third, &fourth];
        let originals = [&single, &single, &composite, &composite];
        let selections = [
            NumericalInputEntry {
                cell: 0,
                component: 0,
                row: 0,
            },
            NumericalInputEntry {
                cell: 1,
                component: 0,
                row: 1,
            },
            NumericalInputEntry {
                cell: 0,
                component: 1,
                row: 2,
            },
            NumericalInputEntry {
                cell: 1,
                component: 1,
                row: 3,
            },
        ];
        let requests = fixtures
            .iter()
            .zip(originals)
            .map(|(fixture, original)| NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(original),
                requested: 0,
                declaration: Rc::clone(&fixture.declaration),
                token: &fixture.token,
                leaves: &fixture.leaves,
                nodes: &fixture.nodes,
            })
            .collect();
        let expected = fixtures.map(|fixture| fixture.leaves.as_slice());
        let families = fixtures.map(|fixture| fixture.source.0.symbols.clone());
        let entries = Rc::new(CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&single), Rc::clone(&composite)],
            requests,
            &selections,
            &expected,
            &families,
            &[&[0], &[1], &[2, 2, 2], &[3, 3, 3]],
            &mut Budget::new(super::limits())?,
        )?);
        assert_eq!(entries.row_count(), 4);
        let context = ArithmeticContext::new()?;
        let envelope = NumericalInputEnvelope {
            domain: Enclosure::new(-P::ONE, P::ONE)?,
            diameter: P::ONE,
        };
        let rows = fixtures
            .iter()
            .zip(originals)
            .enumerate()
            .map(|(ordinal, (fixture, original))| {
                PreparedPublishedEntryRow::new(
                    Rc::clone(&entries),
                    ordinal,
                    Rc::clone(original),
                    &fixture.leaves,
                    &vec![envelope; fixture.leaves.len()],
                    &context,
                    &mut Budget::new(super::limits())?,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let dependency = |use_ordinal| SincosPublishedDependency {
            value: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(0)),
            error: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(2)),
        };
        let dep0 = [dependency(0)];
        let dep1 = [dependency(1)];
        let dep2 = [dependency(2); 3];
        let dep3 = [dependency(3); 3];
        let dependencies = [&dep0[..], &dep1[..], &dep2[..], &dep3[..]];
        let format = Format::of::<P>();
        let mut uses = [
            MockUse {
                version: 0,
                covered: true,
                format,
                stale: false,
            },
            MockUse {
                version: 1,
                covered: true,
                format,
                stale: false,
            },
            MockUse {
                version: 2,
                covered: true,
                format,
                stale: false,
            },
            MockUse {
                version: 3,
                covered: false,
                format,
                stale: false,
            },
        ];
        assert_eq!(
            preflight_entry_dependencies(&entries, &rows, &dependencies, &uses, 7)?,
            vec![true, false]
        );
        let row_bytes = rows[3].direct_bytes();
        uses[3].stale = true;
        assert!(matches!(
            preflight_entry_dependencies(&entries, &rows, &dependencies, &uses, 7),
            Err(LoanError::StaleOccupation)
        ));
        assert_eq!(rows[3].direct_bytes(), row_bytes);
        assert_eq!(entries.row_count(), 4);
        uses[3].stale = false;
        uses[3].covered = true;
        assert_eq!(
            preflight_entry_dependencies(&entries, &rows, &dependencies, &uses, 7)?,
            vec![true, true]
        );
        Ok(())
    }

    /// Broadcast rows still authenticate every cell/component and its source version.
    /// ´test:unit:sincos-entry-dependency-coverage-and-versions´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the coverage matrix checks each row and source version"
    )]
    fn entry_dependency_coverage_and_versions() -> TestResult {
        let (owner, original, _) = super::original()?;
        let fixture = entry_source(&owner, &original, 1)?;
        let selections = [
            NumericalInputEntry {
                cell: 0,
                component: 0,
                row: 0,
            },
            NumericalInputEntry {
                cell: 1,
                component: 0,
                row: 0,
            },
            NumericalInputEntry {
                cell: 0,
                component: 1,
                row: 0,
            },
            NumericalInputEntry {
                cell: 1,
                component: 1,
                row: 0,
            },
        ];
        let expected = [&fixture.leaves[..]; 4];
        let entries = Rc::new(CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            vec![NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&fixture.declaration),
                token: &fixture.token,
                leaves: &fixture.leaves,
                nodes: &fixture.nodes,
            }],
            &selections,
            &expected,
            std::slice::from_ref(&fixture.source.0.symbols),
            &[&[0]],
            &mut Budget::new(super::limits())?,
        )?);
        let context = ArithmeticContext::new()?;
        let envelope = [NumericalInputEnvelope {
            domain: Enclosure::new(-1.0_f32, 1.0_f32)?,
            diameter: 1.0,
        }];
        let row = PreparedPublishedEntryRow::new(
            Rc::clone(&entries),
            0,
            Rc::clone(&original),
            &fixture.leaves,
            &envelope,
            &context,
            &mut Budget::new(super::limits())?,
        )?;
        let dependency = |use_ordinal| SincosPublishedDependency {
            value: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(0)),
            error: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(2)),
        };
        let first = [dependency(0)];
        let second = [dependency(1)];
        let dependencies = [&first[..], &second[..], &first[..], &second[..]];
        let uses = [
            MockUse {
                version: 1,
                covered: true,
                format: Format::Binary32,
                stale: false,
            },
            MockUse {
                version: 1,
                covered: false,
                format: Format::Binary32,
                stale: false,
            },
        ];
        let rows = [row];
        assert_eq!(
            preflight_entry_dependencies(&entries, &rows, &dependencies, &uses, 7)?,
            vec![true, false]
        );
        let mixed = [
            MockUse {
                version: 1,
                covered: true,
                format: Format::Binary32,
                stale: false,
            },
            MockUse {
                version: 2,
                covered: true,
                format: Format::Binary32,
                stale: false,
            },
        ];
        assert!(matches!(
            preflight_entry_dependencies(&entries, &rows, &dependencies, &mixed, 7),
            Err(LoanError::TargetMismatch)
        ));
        Ok(())
    }

    /// Two component originals retain distinct row schedules and leaf counts.
    /// ´test:unit:sincos-distinct-entry-row-schedules´
    #[test]
    fn distinct_entry_row_schedules() -> TestResult {
        check_distinct_rows::<f32>()?;
        check_distinct_rows::<f64>()
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the fixture authenticates two complete row schedules"
    )]
    fn check_distinct_rows<P: Scalar + 'static>() -> TestResult {
        let (owner, single, composite) = original_pair()?;
        let first = entry_source(&owner, &single, 1)?;
        let second = scaled_entry_source(&owner, &composite, 3)
            .map_err(|error| std::io::Error::other(format!("scaled source: {error:?}")))?;
        let selections = [
            NumericalInputEntry {
                cell: 0,
                component: 0,
                row: 0,
            },
            NumericalInputEntry {
                cell: 1,
                component: 0,
                row: 0,
            },
            NumericalInputEntry {
                cell: 0,
                component: 1,
                row: 1,
            },
            NumericalInputEntry {
                cell: 1,
                component: 1,
                row: 1,
            },
        ];
        let expected = [
            &first.leaves[..],
            &first.leaves[..],
            &second.leaves[..],
            &second.leaves[..],
        ];
        let requests = vec![
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&single),
                requested: 0,
                declaration: Rc::clone(&first.declaration),
                token: &first.token,
                leaves: &first.leaves,
                nodes: &first.nodes,
            },
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&composite),
                requested: 0,
                declaration: Rc::clone(&second.declaration),
                token: &second.token,
                leaves: &second.leaves,
                nodes: &second.nodes,
            },
        ];
        let families = [
            first.source.0.symbols.clone(),
            second.source.0.symbols.clone(),
        ];
        let entries = Rc::new(
            CheckedNumericalInputEntries::new(
                [2, 2],
                &owner,
                &[Rc::clone(&single), Rc::clone(&composite)],
                requests,
                &selections,
                &expected,
                &families,
                &[&[0], &[1, 1, 1]],
                &mut Budget::new(super::limits())?,
            )
            .map_err(|error| std::io::Error::other(format!("entry table: {error:?}")))?,
        );
        let context = ArithmeticContext::new()?;
        let envelope = NumericalInputEnvelope {
            domain: Enclosure::new(-P::ONE, P::ONE)?,
            diameter: P::ONE,
        };
        let rows = [
            PreparedPublishedEntryRow::new(
                Rc::clone(&entries),
                0,
                Rc::clone(&single),
                &first.leaves,
                &[envelope],
                &context,
                &mut Budget::new(super::limits())?,
            )?,
            PreparedPublishedEntryRow::new(
                Rc::clone(&entries),
                1,
                Rc::clone(&composite),
                &second.leaves,
                &[envelope; 3],
                &context,
                &mut Budget::new(super::limits())?,
            )?,
        ];
        assert!(rows[1].point_scratch_slots()? > rows[0].point_scratch_slots()?);
        assert!(rows[1].point_work()? > rows[0].point_work()?);
        for (row, multiplier) in rows.iter().zip([1.0, 0.003]) {
            let mut scratch = Vec::with_capacity(row.point_scratch_slots()?);
            let value = row.evaluate_point(&context, &mut scratch, |_, _| {
                Ok((P::from_f64_nearest(0.125), P::ZERO))
            })?;
            assert!(value.contains(Finite::new(P::from_f64_nearest(0.125 * multiplier))?));
        }
        let first_dependency = [SincosPublishedDependency {
            value: ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
            error: ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
        }];
        let second_dependency = [SincosPublishedDependency {
            value: ExternalPinSelection::new(1, GeneralTargetChannel::General(0)),
            error: ExternalPinSelection::new(1, GeneralTargetChannel::General(2)),
        }; 3];
        let dependencies = [
            &first_dependency[..],
            &first_dependency[..],
            &second_dependency[..],
            &second_dependency[..],
        ];
        let uses = [
            MockUse {
                version: 1,
                covered: true,
                format: Format::of::<P>(),
                stale: false,
            },
            MockUse {
                version: 2,
                covered: true,
                format: Format::of::<P>(),
                stale: false,
            },
        ];
        assert_eq!(
            preflight_entry_dependencies(&entries, &rows, &dependencies, &uses, 7)?,
            vec![true, true]
        );
        let flat_dependencies = dependencies
            .iter()
            .flat_map(|row| row.iter().copied())
            .collect();
        let mut points = Vec::new();
        for (offset, count) in [(0, 1), (1, 1), (2, 3), (5, 3)] {
            let mut selected = PointRecord::named(count);
            for role in &mut selected {
                role.dependency_start = offset;
            }
            points.extend(selected);
        }
        let moved = points.as_ptr();
        let table = EntryTileRecords::new(
            Rc::clone(&entries),
            &[0, 0, 1, 1],
            &[None; 4],
            flat_dependencies,
            points,
            2,
        )?;
        assert_eq!(table.rows.len(), 5);
        assert_eq!(table.dependencies.len(), 8);
        assert_eq!(table.points.as_ptr(), moved);
        assert_eq!(table.rows[4].dependency_offset, 8);
        Ok(())
    }
}

#[cfg(test)]
mod entry_admission_tests {
    //! # Test index
    //!
    //! | Test | Area | Claim |
    //! |------|------|-------|
    //! | [`multirow_tile_admission`] | tile | Both formats publish multirow results. |
    //! | [`entry_loan_byte_boundaries`] | tile | General loan admission observes adjacent byte ceilings. |

    use super::*;
    use crate::loan::retained_sincos::payload::{
        EntryPreparedRows, EntryTileRecords, NativeRecords, PointRecord,
    };
    use crate::published_source_testing::{angle_pair, entry_source};
    use nrz_bindings::{
        CheckedNumericalInputEntries, CheckedSincosNamedPointEntries, NumericalInputEntry,
        NumericalInputRequest, SincosEntryRow,
    };

    macro_rules! run {
            ($p:ty, $variant:ident, $format:ident, $goal:expr, $record:ident, $entry:ident, $read:ident, $case:expr) => {{
                let case = $case;
                let wide = case == 11;
                let (owner, single, triple) = angle_pair()?;
                let first = entry_source(&owner, &single, 1)?;
                let second = entry_source(&owner, &triple, 3)?;
                let selections = [
                    NumericalInputEntry {
                        cell: 0,
                        component: 0,
                        row: 0,
                    },
                    NumericalInputEntry {
                        cell: 1,
                        component: 0,
                        row: 0,
                    },
                    NumericalInputEntry {
                        cell: 0,
                        component: 1,
                        row: 1,
                    },
                    NumericalInputEntry {
                        cell: 1,
                        component: 1,
                        row: 1,
                    },
                ];
                let expected = [
                    &first.leaves[..],
                    &first.leaves[..],
                    &second.leaves[..],
                    &second.leaves[..],
                ];
                let requests = vec![
                    NumericalInputRequest {
                        owner: Rc::clone(&owner),
                        original: Rc::clone(&single),
                        requested: 0,
                        declaration: Rc::clone(&first.declaration),
                        token: &first.token,
                        leaves: &first.leaves,
                        nodes: &first.nodes,
                    },
                    NumericalInputRequest {
                        owner: Rc::clone(&owner),
                        original: Rc::clone(&triple),
                        requested: 0,
                        declaration: Rc::clone(&second.declaration),
                        token: &second.token,
                        leaves: &second.leaves,
                        nodes: &second.nodes,
                    },
                ];
                let families = [
                    first.source.0.symbols.clone(),
                    second.source.0.symbols.clone(),
                ];
                let entries = Rc::new(CheckedNumericalInputEntries::new(
                    [2, 2],
                    &owner,
                    &[Rc::clone(&single), Rc::clone(&triple)],
                    requests,
                    &selections,
                    &expected,
                    &families,
                    &[&[0], &[1, 1, 1]],
                    &mut Budget::new(limits())?,
                )?);
                let sine_first = Rc::new(CheckedTrigLowering::new(
                    &owner,
                    TrigApplication::builtin(TrigBuiltin::Sine, &single),
                    &mut Budget::new(limits())?,
                )?);
                let sine_second = Rc::new(CheckedTrigLowering::new(
                    &owner,
                    TrigApplication::builtin(TrigBuiltin::Sine, &triple),
                    &mut Budget::new(limits())?,
                )?);
                let point = Rc::new(CheckedSincosNamedPointEntries::new(
                    &owner,
                    Rc::clone(&entries),
                    &[TrigBuiltin::Sine],
                    vec![vec![sine_first], vec![sine_second]],
                    vec![
                        SincosEntryRow {
                            original: Rc::clone(&single),
                            support: if case >= 4 && !wide {
                                NamedPointSupport::Singleton
                            } else {
                                NamedPointSupport::DeclaredInterval {
                                    lower: if wide { super::super::exact(-4, 1)? } else { nrz_bindings::Rational::zero() },
                                upper: if wide { super::super::exact(4, 1)? } else { nrz_bindings::Rational::from_ratio(3, 16, &mut Budget::new(limits())?)? },
                                lower_closed: true,
                                upper_closed: true,
                                }
                            },
                        },
                        SincosEntryRow {
                            original: Rc::clone(&triple),
                            support: NamedPointSupport::Singleton,
                        },
                    ],
                    &mut Budget::new(limits())?,
                )?);
                if case < 4 || wide {
                for role in [3, 4] {
                    let target = point.outputs()[role]
                        .named_point_target()
                        .ok_or("interval role")?;
                    assert!(matches!(
                        target.support_at(0, 0),
                        Some(NamedPointSupport::DeclaredInterval {
                            lower_closed: true,
                            upper_closed: true,
                            ..
                        })
                    ));
                }
                }
                let arithmetic = ArithmeticContext::new()?;
                let envelope = NumericalInputEnvelope {
                    domain: Enclosure::new(0.0 as $p, 0.2 as $p)?,
                    diameter: 0.01 as $p,
                };
                let first_envelope = if wide {
                    NumericalInputEnvelope {
                        domain: Enclosure::new(-4.0 as $p, 4.0 as $p)?,
                        diameter: 0.01 as $p,
                    }
                } else {
                    envelope
                };
                let rows = [
                    crate::PreparedPublishedEntryRow::new(
                        Rc::clone(&entries),
                        0,
                        Rc::clone(&single),
                        &first.leaves,
                        &[first_envelope],
                        &arithmetic,
                        &mut Budget::new(limits())?,
                    )?,
                    crate::PreparedPublishedEntryRow::new(
                        Rc::clone(&entries),
                        1,
                        Rc::clone(&triple),
                        &second.leaves,
                        &[envelope; 3],
                        &arithmetic,
                        &mut Budget::new(limits())?,
                    )?,
                ];
                let row_scratch = rows
                    .iter()
                    .map(|row| row.point_scratch_slots())
                    .collect::<Result<Vec<_>, _>>()?;
                let expected_scratch = row_scratch.iter().copied().max().unwrap_or(0);
                assert!(expected_scratch > 0);
                assert!(expected_scratch < row_scratch.iter().sum());
                let mut heap = Heap::new(HeapLimits::default())?;
                let mut account_limits = limits();
                if case == 13 { account_limits.output_bytes = if std::mem::size_of::<$p>() == 4 { 164_749 } else { 165_861 }; }
                if case == 14 { account_limits.output_bytes = if std::mem::size_of::<$p>() == 4 { 164_750 } else { 165_862 }; }
                if case == 15 { account_limits.staged_payload_bytes = if std::mem::size_of::<$p>() == 4 { 367_551 } else { 368_663 }; }
                if case == 16 { account_limits.staged_payload_bytes = if std::mem::size_of::<$p>() == 4 { 367_552 } else { 368_664 }; }
                let mut account = ExecutionAccount::new(Budget::new(account_limits)?)?;
                let mut pi_budget = PiBudget::new(PiLimits {
                    work: 10_000_000,
                    steps: 100,
                    staged_bytes: 4096,
                    output_bytes: 8192,
                });
                let mut support_first = super::super::support_for(&owner, &single)?;
                if wide {
                    support_first.intervals = vec![nrz_bindings::readings::algebra::SupportInterval {
                        lower: super::super::exact(-4, 1)?,
                        upper: super::super::exact(4, 1)?,
                        lower_closed: true,
                        upper_closed: true,
                    }];
                    support_first.sine = vec![nrz_bindings::readings::algebra::CriticalIndexRange {
                        first: super::super::exact(-1, 1)?,
                        last: super::super::exact(0, 1)?,
                    }];
                    support_first.cosine = vec![nrz_bindings::readings::algebra::CriticalIndexRange {
                        first: super::super::exact(-1, 1)?,
                        last: super::super::exact(1, 1)?,
                    }];
                }
                let law_first = heap.prepare_retained_sincos(
                    &owner,
                    &single,
                    support_first,
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        semantic: Rc::clone(&first.source.1),
                        bindings: &first.leaves,
                        envelopes: &[first_envelope],
                        max_degree: 12,
                        sine_target: Some(1.0 as $p),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )?;
                let law_second = heap.prepare_retained_sincos(
                    &owner,
                    &triple,
                    super::super::support_for(&owner, &triple)?,
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        semantic: Rc::clone(&second.source.1),
                        bindings: &second.leaves,
                        envelopes: &[envelope; 3],
                        max_degree: 12,
                        sine_target: Some(1.0 as $p),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )?;
                let operation_first = PreparedSincosOperation::new(
                    &law_first,
                    Rc::clone(&single),
                    &mut account.ledger,
                )?;
                let operation_second = PreparedSincosOperation::new(
                    &law_second,
                    Rc::clone(&triple),
                    &mut account.ledger,
                )?;
                let source_first =
                    pin::<$p>(&mut heap, &mut account, &first.source.0.symbols, true)?;
                let source_second =
                    pin::<$p>(&mut heap, &mut account, &second.source.0.symbols, case != 2)?;
                let dependency = |use_ordinal| SincosPublishedDependency {
                    value: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(0)),
                    error: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(2)),
                };
                let mut dependencies = vec![dependency(0); 2];
                dependencies.extend([dependency(1); 6]);
                let mut points = Vec::new();
                for (index, (offset, count)) in
                    [(0, 1), (1, 1), (2, 3), (5, 3)].into_iter().enumerate()
                {
                    let mut selected = if index < 2 && (case < 4 || wide) {
                        PointRecord::interval(count)
                    } else {
                        PointRecord::named(count)
                    };
                    for role in &mut selected {
                        role.dependency_start = offset;
                    }
                    points.extend(selected);
                }
                let interval_endpoints = SincosEndpointPair::$format([
                    Enclosure::new(if wide { -4.0 as $p } else { 0.0 as $p }, if wide { -4.0 as $p } else { 0.0 as $p })?,
                    Enclosure::new(if wide { 4.0 as $p } else { 0.1875 as $p }, if wide { 4.0 as $p } else { 0.1875 as $p })?,
                ]);
                let records = EntryTileRecords::new(
                    Rc::clone(&entries),
                    &[0, 0, 1, 1],
                    &[
                        (case < 4 || wide).then_some(interval_endpoints),
                        (case < 4 || wide).then_some(interval_endpoints),
                        None,
                        None,
                    ],
                    dependencies,
                    points,
                    2,
                )?;
                let mut request_limits = limits();
                if case == 4 {
                    request_limits.work = 0;
                }
                let mut request_budget = Budget::new(request_limits)?;
                let member_result =
                    MemberRequest::new(law_first, operation_first, 2, 2, 1, 2, 0, Vec::new())?
                        .with_entries(
                            Rc::clone(&point),
                            records,
                            EntryPreparedRows::$format(rows.into()),
                            vec![law_second],
                            vec![operation_second],
                            if case == 3 { 1 } else { 2 },
                            &arithmetic,
                            &mut request_budget,
                        );
                if case == 4 {
                    assert!(matches!(
                        member_result,
                        Err(LoanError::Budget(fault))
                            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
                    ));
                    assert_eq!(request_budget.usage().work, 0);
                    continue;
                }
                let mut member = member_result?;
                if case == 5 {
                    assert_eq!(request_budget.usage().work, 1);
                    continue;
                }
                assert_eq!(member.scratch_slots, expected_scratch);
                assert_eq!(std::mem::size_of::<NativeRecords>(), 104);
                let tile_plan = member.tile.as_ref().ok_or("tile plan")?.plan;
                assert_eq!(tile_plan.row_records, 5);
                assert_eq!(tile_plan.dependency_records, 8);
                if !wide {
                    assert_eq!(tile_plan.native.critical, 8);
                    assert_eq!(tile_plan.initialization, 61);
                }
                assert_eq!(
                    tile_plan.initialization,
                    2 + 2 + 12 + 24 + tile_plan.native.critical + 5 + 8
                );
                assert!(tile_plan.map_evaluation > 0);
                let resources = member.inventory()?;
                assert_eq!(
                    resources.core_bytes,
                    if std::mem::size_of::<$p>() == 4 {
                        80
                    } else {
                        144
                    }
                );
                if !wide { assert_eq!(
                    resources.bundle_bytes,
                    if std::mem::size_of::<$p>() == 4 {
                        4596
                    } else {
                        5644
                    }
                );
                }
                if !wide {
                    assert_eq!(resources.elements, 144);
                    assert_eq!(resources.allocations, 15);
                }
                if !wide {
                    use crate::heap::resources::{ResourcePlan, ResourcePolicy};
                    let bytes = u64::try_from(resources.bundle_bytes)?;
                    for (output, staged, expected_staged) in [
                        (bytes, bytes, None),
                        (bytes - 1, bytes, Some(false)),
                        (bytes, bytes - 1, Some(true)),
                    ] {
                        let mut byte_limits = limits();
                        byte_limits.output_bytes = output;
                        byte_limits.staged_payload_bytes = staged;
                        let mut byte_budget = Budget::new(byte_limits)?;
                        byte_budget.work(7, Location::new("tile byte prior spend"))?;
                        let plan = ResourcePlan {
                            retained: resources.bundle_bytes,
                            ..ResourcePlan::default()
                        };
                        let result = heap.preflight_resources_scoped(
                            plan,
                            ResourcePolicy::from_budget(&byte_budget),
                            None,
                        );
                        match expected_staged {
                            None => { result?; }
                            Some(staged) => assert!(matches!(
                                result,
                                Err(crate::HeapError::ResourceBytes {
                                    staged: actual,
                                    used,
                                    limit,
                                }) if actual == staged && used == bytes
                                    && limit == bytes - 1
                            )),
                        }
                        assert_eq!(byte_budget.usage().work, 7);
                    }
                }
                let mut semantic_budget = Budget::new(limits())?;
                let mut channels = Vec::new();
                let mut selected = Vec::new();
                for (ordinal, symbol) in point.outputs().iter().enumerate() {
                    let role = match ordinal % 5 {
                        1 => ManagedRole::DeterministicBound,
                        2 => ManagedRole::NumericalError,
                        _ => ManagedRole::Value,
                    };
                    let targets = (0..4)
                        .map(|entry| {
                            if matches!(ordinal % 5, 1 | 2) {
                                vec![ManagedTarget::Local { channel: 0, entry }]
                            } else {
                                Vec::new()
                            }
                        })
                        .collect();
                    let managed = ManagedSymbol::Quantity(symbol.clone());
                    channels.push(ManagedChannel::new(managed.clone(), role, targets));
                    selected.push(managed);
                }
                let inventory = ManagedInventory::check(channels, &mut semantic_budget)?;
                let work_before = Budget::new(limits())?;
                let mut preflight_budget = work_before;
                let validation_external = [
                    crate::loan::registry::GeneralExternalUse::General(Rc::clone(&source_first.record)),
                    crate::loan::registry::GeneralExternalUse::General(Rc::clone(&source_second.record)),
                ];
                let validation_inventory = inventory.clone();
                let validation_selected = selected.clone();
                let mut uses = vec![
                    GeneralInputUse::General(source_first),
                    GeneralInputUse::General(source_second),
                ];
                assert_eq!(
                    member.preflight_entries(
                        &inventory,
                        &selected,
                        &uses,
                        account.identity,
                        &mut preflight_budget,
                    )?,
                    if case == 2 { vec![false, false] } else { vec![true, true] }
                );
                assert_eq!(preflight_budget.usage().work, 2 + 2 * 8 + 12 + 4 + 5);
                for (limit, succeeds) in [(46, true), (45, false)] {
                    let mut boundary = limits();
                    boundary.work = limit;
                    let mut budget = Budget::new(boundary)?;
                    budget.work(7, Location::new("tile preflight prior spend"))?;
                    let result = member.preflight_entries(
                        &inventory,
                        &selected,
                        &uses,
                        account.identity,
                        &mut budget,
                    );
                    if succeeds {
                        assert_eq!(
                            result?,
                            if case == 2 { vec![false, false] } else { vec![true, true] }
                        );
                        assert_eq!(budget.usage().work, 46);
                    } else {
                        assert!(matches!(
                            result,
                            Err(LoanError::Budget(fault))
                                if matches!(fault.kind, FaultKind::Exhausted {
                                    budget: BudgetKind::Work,
                                    limit: 45,
                                    needed: 46,
                                    ..
                                })
                        ));
                        assert_eq!(budget.usage().work, 7);
                    }
                }
                let wrong_entries = Rc::new(CheckedNumericalInputEntries::new(
                    [0, 2],
                    &owner,
                    &[Rc::clone(&single), Rc::clone(&triple)],
                    Vec::new(),
                    &[],
                    &[],
                    &[],
                    &[],
                    &mut Budget::new(limits())?,
                )?);
                let correct_entries = std::mem::replace(
                    &mut member.tile.as_mut().ok_or("tile")?.records.entries,
                    wrong_entries,
                );
                assert!(
                    member
                        .preflight_entries(
                            &inventory,
                            &selected,
                            &uses,
                            account.identity,
                            &mut Budget::new(limits())?
                        )
                        .is_err()
                );
                member.tile.as_mut().ok_or("tile")?.records.entries = correct_entries;
                member.components = 1;
                assert!(
                    member
                        .preflight_entries(
                            &inventory,
                            &selected,
                            &uses,
                            account.identity,
                            &mut Budget::new(limits())?
                        )
                        .is_err()
                );
                member.components = 2;
                uses.swap(0, 1);
                assert!(
                    member
                        .preflight_entries(
                            &inventory,
                            &selected,
                            &uses,
                            account.identity,
                            &mut Budget::new(limits())?
                        )
                        .is_err()
                );
                uses.swap(0, 1);
                selected.swap(0, 1);
                assert!(
                    member
                        .preflight_entries(
                            &inventory,
                            &selected,
                            &uses,
                            account.identity,
                            &mut Budget::new(limits())?
                        )
                        .is_err()
                );
                selected.swap(0, 1);
                assert!(
                    member
                        .preflight_entries(
                            &inventory,
                            &selected,
                            &uses,
                            account.identity + 1,
                            &mut Budget::new(limits())?
                        )
                        .is_err()
                );
                let original = member.tile.as_ref().ok_or("tile")?.records.dependencies[0].value;
                member.tile.as_mut().ok_or("tile")?.records.dependencies[0].value =
                    ExternalPinSelection::new(1, GeneralTargetChannel::General(0));
                assert!(
                    member
                        .preflight_entries(
                            &inventory,
                            &selected,
                            &uses,
                            account.identity,
                            &mut Budget::new(limits())?
                        )
                        .is_err()
                );
                member.tile.as_mut().ok_or("tile")?.records.dependencies[0].value = original;
                let membership = match heap.prepare_managed_membership(
                    ManagedMembershipRequest::new(selected.clone(), inventory),
                    &mut account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
                };
                let axis = heap.create_cell_axis(2, &mut semantic_budget)?;
                let geometry = (0..5)
                    .map(|_| {
                        Ok(GeneralChannelGeometry::new(
                            axis,
                            Layout::contiguous(Extent::new(2, 2)?)?,
                            GeneralScalarFormat::$record,
                        ))
                    })
                    .collect::<Result<Vec<_>, LoanError>>()?;
                let mut roots = Vec::with_capacity(if (15..=16).contains(&case) { 262_144 } else if (13..=14).contains(&case) { 131_072 } else { 10 });
                roots.extend((0..10).map(|index| case != 1 || index % 2 == 0));
                let request = GeneralNativeRequest::new(
                    GeneralTileDeclaration::from_membership(membership),
                    selected,
                    geometry,
                    roots,
                    uses,
                    Vec::new(),
                )
                .with_sincos(member);
                if (13..=16).contains(&case) {
                    account.ledger.work(7, Location::new("tile admission prior spend"))?;
                }
                let before_byte_request = account.ledger.usage().work;
                let mut loan = match heap.request_general_loan(request, &mut account) {
                    GeneralLoanRequest::Granted(loan) if case != 3 && case != 13 && case != 15 => loan,
                    GeneralLoanRequest::Refused(LoanError::Heap(crate::HeapError::ResourceBytes { staged, used, limit }), returned) if case == 13 || case == 15 => {
                        assert!(returned.sincos.is_some());
                        assert!(account.ledger.usage().work > before_byte_request);
                        if case == 13 {
                            let exact = if std::mem::size_of::<$p>() == 4 { 164_750 } else { 165_862 };
                            assert!(!staged);
                            assert_eq!((used, limit), (exact, exact - 1));
                        } else {
                            assert!(staged);
                            let exact = if std::mem::size_of::<$p>() == 4 { 367_424 } else { 368_536 };
                            assert_eq!((used, limit), (exact, exact - 1));
                        }
                        continue;
                    },
                    GeneralLoanRequest::Granted(_) => return Err("underdeclared ready cells admitted".into()),
                    GeneralLoanRequest::Refused(LoanError::LayoutMismatch, _) if case == 3 => continue,
                    GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
                };
                if matches!(case, 14 | 16) {
                    assert!(account.ledger.usage().work > before_byte_request);
                    assert!(matches!(heap.cancel_general_loan(loan, &mut account), crate::loan::GeneralCancelOutcome::Cancelled(_)));
                    continue;
                }
                let (detached, retained) = loan.sincos_payload().ok_or("tile payload")?;
                assert_eq!(detached.demand[0], if case == 1 { 1 } else { 3 });
                assert_eq!(detached.ready[0], if case == 2 { 0 } else if case == 1 { 1 } else { 3 });
                if wide {
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let (_, retained) = loan.sincos_payload().ok_or("wide tile result")?;
                    let borrowed = retained.records.borrow();
                    let NativeRecords::$entry(tile) = &*borrowed else {
                        return Err("wide tile format".into());
                    };
                    let stride = tile.native.critical.len() / 4;
                    assert!(stride >= 2);
                    for cell in 0..2 {
                        assert!(tile.native.critical[cell * stride..(cell + 1) * stride]
                            .iter().filter(|row| row.active).count() >= 2);
                    }
                    drop(borrowed);
                    match heap.handback_general_loan(loan, &mut account) {
                        GeneralHandbackOutcome::Published(tile) => {
                            let reader = tile.pin().historical_reader(&mut account)?;
                            for cell in 0..2 {
                                let lower = reader.$read(3, cell, 0, &mut account)?;
                                let upper = reader.$read(4, cell, 0, &mut account)?;
                                assert_eq!(lower.to_bits(), (-1.0 as $p).to_bits());
                                assert_eq!(upper.to_bits(), (1.0 as $p).to_bits());
                            }
                        }
                        GeneralHandbackOutcome::Repair(cause, loan) => {
                            drop(heap.cancel_general_loan(loan, &mut account));
                            return Err(format!("wide tile publication: {cause:?}").into());
                        }
                    }
                    continue;
                }
                if case == 8 {
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let (_, retained) = loan.sincos_payload().ok_or("tile recheck payload")?;
                    let mut measured = Budget::new(limits())?;
                    crate::loan::retained_sincos::validate_named_point_publication(
                        retained, &validation_external, &validation_inventory,
                        &validation_selected, account.identity, true, true, true,
                        &mut measured,
                    )?;
                    let exact = measured.usage().work;
                    assert_eq!(exact, 29);
                    for (allowance, succeeds) in [(exact, true), (exact - 1, false)] {
                        let mut boundary = limits();
                        boundary.work = allowance + 7;
                        let mut budget = Budget::new(boundary)?;
                        budget.work(7, Location::new("tile recheck prior spend"))?;
                        let outcome = crate::loan::retained_sincos::validate_named_point_publication(
                            retained, &validation_external, &validation_inventory,
                            &validation_selected, account.identity, true, true, true,
                            &mut budget,
                        );
                        if succeeds {
                            outcome?;
                        } else {
                            assert!(matches!(
                                outcome,
                                Err(LoanError::Budget(fault))
                                    if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
                            ));
                        }
                        assert_eq!(budget.usage().work, 7 + if succeeds { exact } else { exact - 1 });
                    }
                    continue;
                }
                if matches!(case, 9 | 10) {
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let terminal = 2 + 5 * 2 * 2;
                    let allowance = terminal - usize::from(case == 9);
                    let remaining = account.ledger.limits().work - account.ledger.usage().work;
                    account.ledger.work(
                        remaining - u64::try_from(allowance)?,
                        Location::new("tile terminal prior spend"),
                    )?;
                    let before = account.ledger.usage().work;
                    let outcome = heap.handback_general_loan(loan, &mut account);
                    let GeneralHandbackOutcome::Repair(LoanError::Budget(_), _loan) = outcome else {
                        return Err("tile terminal boundary did not refuse".into());
                    };
                    assert_eq!(
                        account.ledger.usage().work - before,
                        if case == 9 { 0 } else { u64::try_from(terminal)? },
                    );
                    continue;
                }
                if matches!(case, 6 | 7) {
                    let expected = tile_plan.native.evaluation + 2;
                    let allowance = expected - u64::from(case == 6);
                    let remaining = account.ledger.limits().work - account.ledger.usage().work;
                    account.ledger.work(
                        remaining - allowance,
                        Location::new("entry tile evaluation boundary prefix"),
                    )?;
                    let before = account.ledger.usage().work;
                    let result = loan.evaluate_named_point_sincos(&arithmetic, &mut account);
                    if case == 6 {
                        assert!(matches!(result, Err(LoanError::Budget(_))));
                        assert_eq!(account.ledger.usage().work - before, 2);
                    } else {
                        result?;
                        assert_eq!(account.ledger.usage().work - before, expected);
                    }
                    continue;
                }
                if matches!(case, 1 | 2) {
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                    let (_, retained) = loan.sincos_payload().ok_or("sparse tile result")?;
                    let borrowed = retained.records.borrow();
                    let NativeRecords::$entry(tile) = &*borrowed else {
                        return Err("sparse tile format".into());
                    };
                    let expected = if case == 1 {
                        [
                            crate::loan::retained_sincos::payload::CellOutcome::Completed,
                            crate::loan::retained_sincos::payload::CellOutcome::NotRequested,
                        ]
                    } else {
                        [crate::loan::retained_sincos::payload::CellOutcome::MissingInput; 2]
                    };
                    assert_eq!(tile.native.outcomes, expected);
                    drop(borrowed);
                    match heap.handback_general_loan(loan, &mut account) {
                        GeneralHandbackOutcome::Published(tile) => {
                            let reader = tile.pin().historical_reader(&mut account)?;
                            assert!(reader.$read(0, 1, 0, &mut account).is_err());
                            if case == 1 {
                                reader.$read(0, 0, 0, &mut account)?;
                            } else {
                                assert!(reader.$read(0, 0, 0, &mut account).is_err());
                            }
                        }
                        GeneralHandbackOutcome::Repair(cause, loan) => {
                            drop(heap.cancel_general_loan(loan, &mut account));
                            return Err(format!("sparse tile publication: {cause:?}").into());
                        }
                    }
                    continue;
                }
                let borrowed = retained.records.borrow();
                let NativeRecords::$entry(tile) = &*borrowed else {
                    return Err("tile format".into());
                };
                assert_eq!(tile.records.rows.len(), 5);
                assert_eq!(tile.records.dependencies.len(), 8);
                assert_eq!(tile.native.points.len(), 12);
                assert_eq!(tile.laws.len(), 2);
                let before_refusal = tile.native.outcomes.clone();
                drop(borrowed);
                {
                    let (_, retained) = loan.sincos_payload().ok_or("tile payload")?;
                    let mut borrowed = retained.records.borrow_mut();
                    let NativeRecords::$entry(tile) = &mut *borrowed else {
                        return Err("tile format".into());
                    };
                    tile.records.rows[0].law_ordinal = 2;
                }
                assert!(matches!(
                    loan.evaluate_named_point_sincos(&arithmetic, &mut account),
                    Err(LoanError::TargetMismatch)
                ));
                {
                    let (_, retained) = loan.sincos_payload().ok_or("tile payload")?;
                    let mut borrowed = retained.records.borrow_mut();
                    let NativeRecords::$entry(tile) = &mut *borrowed else {
                        return Err("tile format".into());
                    };
                    assert_eq!(tile.native.outcomes, before_refusal);
                    tile.records.rows[0].law_ordinal = 0;
                }
                loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                let (_, retained) = loan.sincos_payload().ok_or("tile result")?;
                let borrowed = retained.records.borrow();
                let NativeRecords::$entry(tile) = &*borrowed else {
                    return Err("tile format".into());
                };
                assert_eq!(
                    tile.native.outcomes,
                    [crate::loan::retained_sincos::payload::CellOutcome::Completed; 2]
                );
                drop(borrowed);
                {
                    let (_, retained) = loan.sincos_payload().ok_or("tile result")?;
                    let mut borrowed = retained.records.borrow_mut();
                    let NativeRecords::$entry(tile) = &mut *borrowed else {
                        return Err("tile format".into());
                    };
                    tile.native.outcomes[0] =
                        crate::loan::retained_sincos::payload::CellOutcome::Pending;
                }
                let loan = match heap.handback_general_loan(loan, &mut account) {
                    GeneralHandbackOutcome::Repair(LoanError::CoverageMismatch, loan) => loan,
                    other => return Err(format!("entry tile terminal repair: {other:?}").into()),
                };
                {
                    let (_, retained) = loan.sincos_payload().ok_or("tile result")?;
                    let mut borrowed = retained.records.borrow_mut();
                    let NativeRecords::$entry(tile) = &mut *borrowed else {
                        return Err("tile format".into());
                    };
                    tile.native.outcomes[0] =
                        crate::loan::retained_sincos::payload::CellOutcome::Completed;
                }
                match heap.handback_general_loan(loan, &mut account) {
                    GeneralHandbackOutcome::Published(tile) => {
                        let bundle = tile
                            .pin()
                            .record
                            .bundle
                            .payload
                            .get()
                            .ok_or("entry tile bundle")?;
                        for selected in bundle.declaration.original() {
                            let ManagedSymbol::Quantity(symbol) = selected else {
                                return Err("entry tile symbol form".into());
                            };
                            let target = symbol.named_point_target().ok_or("entry tile target")?;
                            for cell in 0..2 {
                                assert!(matches!(
                                    target.support_at(cell, 0),
                                    Some(NamedPointSupport::DeclaredInterval {
                                        lower_closed: true,
                                        upper_closed: true,
                                        ..
                                    })
                                ));
                                assert!(matches!(
                                    target.support_at(cell, 1),
                                    Some(NamedPointSupport::Singleton)
                                ));
                            }
                        }
                        let reader = tile.pin().historical_reader(&mut account)?;
                        for component in 0..2 {
                                let expected = if component == 0 {
                                0.125 as $p
                            } else {
                                0.375 as $p
                            };
                            for cell in 0..2 {
                                let center = reader.$read(0, cell, component, &mut account)?;
                                let error = reader.$read(2, cell, component, &mut account)?;
                                let lower = reader.$read(3, cell, component, &mut account)?;
                                let upper = reader.$read(4, cell, component, &mut account)?;
                                let oracle = expected.sin();
                                assert!(center - error <= oracle && oracle <= center + error);
                                assert!(lower <= oracle && oracle <= upper);
                            }
                        }
                    }
                    GeneralHandbackOutcome::Repair(cause, loan) => {
                        drop(heap.cancel_general_loan(loan, &mut account));
                        return Err(format!("entry tile publication: {cause:?}").into());
                    }
                }
                let empty_entries = Rc::new(CheckedNumericalInputEntries::new(
                    [0, 1],
                    &owner,
                    &[Rc::clone(&single)],
                    Vec::new(),
                    &[],
                    &[],
                    &[],
                    &[],
                    &mut Budget::new(limits())?,
                )?);
                let empty_lowering = Rc::new(CheckedTrigLowering::new(
                    &owner,
                    TrigApplication::builtin(TrigBuiltin::Sine, &single),
                    &mut Budget::new(limits())?,
                )?);
                let empty_point = Rc::new(CheckedSincosNamedPointEntries::new(
                    &owner,
                    Rc::clone(&empty_entries),
                    &[TrigBuiltin::Sine],
                    vec![vec![empty_lowering]],
                    Vec::new(),
                    &mut Budget::new(limits())?,
                )?);
                let empty_law = heap.prepare_retained_sincos(
                    &owner,
                    &single,
                    super::super::support_for(&owner, &single)?,
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        semantic: Rc::clone(&first.source.1),
                        bindings: &first.leaves,
                        envelopes: &[envelope],
                        max_degree: 12,
                        sine_target: Some(1.0 as $p),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )?;
                let empty_operation = PreparedSincosOperation::new(
                    &empty_law,
                    Rc::clone(&single),
                    &mut account.ledger,
                )?;
                let empty_records = EntryTileRecords::new(
                    Rc::clone(&empty_entries),
                    &[],
                    &[],
                    Vec::new(),
                    Vec::new(),
                    1,
                )?;
                let empty_member =
                    MemberRequest::new(empty_law, empty_operation, 0, 1, 1, 0, 0, Vec::new())?
                        .with_entries(
                            Rc::clone(&empty_point),
                            empty_records,
                            EntryPreparedRows::$format(Vec::new()),
                            Vec::new(),
                            Vec::new(),
                            0,
                            &arithmetic,
                            &mut Budget::new(limits())?,
                        )?;
                assert_eq!(empty_member.inventory()?.allocations, 6);
                assert_eq!(
                    empty_member
                        .tile
                        .as_ref()
                        .ok_or("empty tile")?
                        .plan
                        .map_evaluation,
                    0
                );
                let mut empty_channels = Vec::new();
                let mut empty_selected = Vec::new();
                for (ordinal, symbol) in empty_point.outputs().iter().enumerate() {
                    let role = match ordinal % 5 {
                        1 => ManagedRole::DeterministicBound,
                        2 => ManagedRole::NumericalError,
                        _ => ManagedRole::Value,
                    };
                    let managed = ManagedSymbol::Quantity(symbol.clone());
                    empty_channels.push(ManagedChannel::new(managed.clone(), role, Vec::new()));
                    empty_selected.push(managed);
                }
                let empty_inventory =
                    ManagedInventory::check(empty_channels, &mut Budget::new(limits())?)?;
                let mut empty_preflight = Budget::new(limits())?;
                assert!(
                    empty_member
                        .preflight_entries(
                            &empty_inventory,
                            &empty_selected,
                            &[],
                            account.identity,
                            &mut empty_preflight,
                        )?
                        .is_empty()
                );
                assert_eq!(empty_preflight.usage().work, 5);
                let empty_membership = match heap.prepare_managed_membership(
                    ManagedMembershipRequest::new(empty_selected.clone(), empty_inventory),
                    &mut account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
                };
                let empty_axis = heap.create_cell_axis(0, &mut semantic_budget)?;
                let empty_geometry = (0..5)
                    .map(|_| {
                        Ok(GeneralChannelGeometry::new(
                            empty_axis,
                            Layout::contiguous(Extent::new(0, 1)?)?,
                            GeneralScalarFormat::$record,
                        ))
                    })
                    .collect::<Result<Vec<_>, LoanError>>()?;
                let empty_request = GeneralNativeRequest::new(
                    GeneralTileDeclaration::from_membership(empty_membership),
                    empty_selected,
                    empty_geometry,
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                )
                .with_sincos(empty_member);
                let mut empty_loan = match heap.request_general_loan(empty_request, &mut account) {
                    GeneralLoanRequest::Granted(loan) => loan,
                    GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
                };
                empty_loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
                match heap.handback_general_loan(empty_loan, &mut account) {
                    GeneralHandbackOutcome::Published(_) => {}
                    GeneralHandbackOutcome::Repair(cause, loan) => {
                        drop(heap.cancel_general_loan(loan, &mut account));
                        return Err(format!("empty tile publication: {cause:?}").into());
                    }
                }
            }};
        }
    /// ´test:unit:sincos-multirow-tile-admission´
    #[test]
    fn multirow_tile_admission() -> TestResult {
        for case in 0..12 {
            run!(
                f32,
                Published32,
                Binary32,
                1e-6_f32,
                Binary32,
                Entry32,
                read_f32,
                case
            );
        }
        for case in 0..12 {
            run!(
                f64,
                Published64,
                Binary64,
                5e-16_f64,
                Binary64,
                Entry64,
                read_f64,
                case
            );
        }
        Ok(())
    }
    /// ´test:unit:sincos-entry-loan-byte-boundaries´
    #[test]
    fn entry_loan_byte_boundaries() -> TestResult {
        for case in 13..=16 {
            for _ in 0..1 {
                run!(
                    f32,
                    Published32,
                    Binary32,
                    1e-6_f32,
                    Binary32,
                    Entry32,
                    read_f32,
                    case
                );
            }
            for _ in 0..1 {
                run!(
                    f64,
                    Published64,
                    Binary64,
                    5e-16_f64,
                    Binary64,
                    Entry64,
                    read_f64,
                    case
                );
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod entry_row_invalidation_tests {
    //! # Test index
    //!
    //! | Test | Area | Claim |
    //! |------|------|-------|
    //! | [`row_local_invalidation_releases_pins`] | tile | Missing coverage stays local to its cell and cancellation releases its funded use. |
    //! | [`endpoint_overlap_is_cell_local`] | tile | An unresolved critical row refuses only its cell. |

    use super::*;
    use crate::loan::retained_sincos::payload::{
        EntryPreparedRows, EntryTileRecords, NativeRecords, PointRecord,
    };
    use crate::published_source_testing::{angle_pair, entry_source};
    use nrz_bindings::{
        CheckedNumericalInputEntries, CheckedSincosNamedPointEntries, NumericalInputEntry,
        NumericalInputRequest, SincosEntryRow,
    };

    macro_rules! run {
        ($p:ty, $variant:ident, $rows:ident, $format:ident, $record:ident, $goal:expr, $critical:expr) => {{
            let critical = $critical;
            let (owner, original, _) = angle_pair()?;
            let first = entry_source(&owner, &original, 1)?;
            let second = entry_source(&owner, &original, 1)?;
            let entries = Rc::new(CheckedNumericalInputEntries::new(
                [2, 1],
                &owner,
                &[Rc::clone(&original)],
                vec![
                    NumericalInputRequest {
                        owner: Rc::clone(&owner),
                        original: Rc::clone(&original),
                        requested: 0,
                        declaration: Rc::clone(&first.declaration),
                        token: &first.token,
                        leaves: &first.leaves,
                        nodes: &first.nodes,
                    },
                    NumericalInputRequest {
                        owner: Rc::clone(&owner),
                        original: Rc::clone(&original),
                        requested: 0,
                        declaration: Rc::clone(&second.declaration),
                        token: &second.token,
                        leaves: &second.leaves,
                        nodes: &second.nodes,
                    },
                ],
                &[
                    NumericalInputEntry {
                        cell: 0,
                        component: 0,
                        row: 0,
                    },
                    NumericalInputEntry {
                        cell: 1,
                        component: 0,
                        row: 1,
                    },
                ],
                &[&first.leaves, &second.leaves],
                &[
                    first.source.0.symbols.clone(),
                    second.source.0.symbols.clone(),
                ],
                &[&[0], &[1]],
                &mut Budget::new(limits())?,
            )?);
            let sine = Rc::new(CheckedTrigLowering::new(
                &owner,
                TrigApplication::builtin(TrigBuiltin::Sine, &original),
                &mut Budget::new(limits())?,
            )?);
            let point = Rc::new(CheckedSincosNamedPointEntries::new(
                &owner,
                Rc::clone(&entries),
                &[TrigBuiltin::Sine],
                vec![vec![sine]],
                vec![
                    SincosEntryRow {
                        original: Rc::clone(&original),
                        support: if critical {
                            NamedPointSupport::DeclaredInterval {
                                lower: nrz_bindings::Rational::zero(),
                                upper: super::super::exact(
                                    15_707_963_267_948_966,
                                    10_000_000_000_000_000,
                                )?,
                                lower_closed: true,
                                upper_closed: true,
                            }
                        } else {
                            NamedPointSupport::Singleton
                        },
                    },
                    SincosEntryRow {
                        original: Rc::clone(&original),
                        support: NamedPointSupport::Singleton,
                    },
                ],
                &mut Budget::new(limits())?,
            )?);
            let arithmetic = ArithmeticContext::new()?;
            let envelope = NumericalInputEnvelope {
                domain: Enclosure::new(0.0 as $p, if critical { 2.0 as $p } else { 0.2 as $p })?,
                diameter: 0.01 as $p,
            };
            let rows = [
                crate::PreparedPublishedEntryRow::new(
                    Rc::clone(&entries),
                    0,
                    Rc::clone(&original),
                    &first.leaves,
                    &[envelope],
                    &arithmetic,
                    &mut Budget::new(limits())?,
                )?,
                crate::PreparedPublishedEntryRow::new(
                    Rc::clone(&entries),
                    1,
                    Rc::clone(&original),
                    &second.leaves,
                    &[envelope],
                    &arithmetic,
                    &mut Budget::new(limits())?,
                )?,
            ];
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 10_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let mut support = super::super::support_for(&owner, &original)?;
            if critical {
                support.intervals[0].upper = super::super::exact(2, 1)?;
                support.sine[0].last = super::super::exact(1, 1)?;
            }
            let law = heap.prepare_retained_sincos(
                &owner,
                &original,
                support,
                SincosPreparationSpec::$variant {
                    pi_goals: &[$goal],
                    semantic: Rc::clone(&first.source.1),
                    bindings: &first.leaves,
                    envelopes: &[envelope],
                    max_degree: 12,
                    sine_target: Some(1.0 as $p),
                    cosine_target: None,
                },
                &mut pi_budget,
                &arithmetic,
                &mut account,
            )?;
            let operation =
                PreparedSincosOperation::new(&law, Rc::clone(&original), &mut account.ledger)?;
            let live = pin::<$p>(&mut heap, &mut account, &first.source.0.symbols, true)?;
            let stale = pin::<$p>(&mut heap, &mut account, &second.source.0.symbols, critical)?;
            let stale_use = Rc::downgrade(&stale.record);
            let dependency = |use_ordinal| SincosPublishedDependency {
                value: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(0)),
                error: ExternalPinSelection::new(use_ordinal, GeneralTargetChannel::General(2)),
            };
            let mut points = Vec::new();
            for index in 0..2 {
                let mut selected = if critical && index == 0 {
                    PointRecord::interval(1)
                } else {
                    PointRecord::named(1)
                };
                for role in &mut selected {
                    role.dependency_start = index;
                }
                points.extend(selected);
            }
            let records = EntryTileRecords::new(
                Rc::clone(&entries),
                &[0, 0],
                &[
                    critical.then_some(SincosEndpointPair::$format([
                        Enclosure::new(0.0 as $p, 0.0 as $p)?,
                        Enclosure::new(
                            <$p>::from_f64_nearest(1_570_796_3_f64 / 10_000_000_f64),
                            <$p>::from_f64_nearest(1_570_796_4_f64 / 10_000_000_f64),
                        )?,
                    ])),
                    None,
                ],
                vec![dependency(0), dependency(1)],
                points,
                1,
            )?;
            let member = MemberRequest::new(law, operation, 2, 1, 1, 0, 0, Vec::new())?
                .with_entries(
                    Rc::clone(&point),
                    records,
                    EntryPreparedRows::$rows(rows.into()),
                    Vec::new(),
                    Vec::new(),
                    2,
                    &arithmetic,
                    &mut Budget::new(limits())?,
                )?;
            let mut selected = Vec::new();
            let mut channels = Vec::new();
            for (ordinal, symbol) in point.outputs().iter().enumerate() {
                let role = match ordinal {
                    1 => ManagedRole::DeterministicBound,
                    2 => ManagedRole::NumericalError,
                    _ => ManagedRole::Value,
                };
                let managed = ManagedSymbol::Quantity(symbol.clone());
                let targets = (0..2)
                    .map(|entry| {
                        if matches!(ordinal, 1 | 2) {
                            vec![ManagedTarget::Local { channel: 0, entry }]
                        } else {
                            Vec::new()
                        }
                    })
                    .collect();
                channels.push(ManagedChannel::new(managed.clone(), role, targets));
                selected.push(managed);
            }
            let inventory = ManagedInventory::check(channels, &mut Budget::new(limits())?)?;
            let uses = vec![
                GeneralInputUse::General(live),
                GeneralInputUse::General(stale),
            ];
            assert_eq!(
                member.preflight_entries(
                    &inventory,
                    &selected,
                    &uses,
                    account.identity,
                    &mut Budget::new(limits())?,
                )?,
                if critical {
                    vec![true, true]
                } else {
                    vec![true, false]
                },
            );
            let membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected.clone(), inventory),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let axis = heap.create_cell_axis(2, &mut Budget::new(limits())?)?;
            let geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(2, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership),
                selected,
                geometry,
                vec![true; 10],
                uses,
                Vec::new(),
            )
            .with_sincos(member);
            let mut loan = match heap.request_general_loan(request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
            };
            let (detached, _) = loan.sincos_payload().ok_or("row-local payload")?;
            assert_eq!(detached.ready[0], if critical { 3 } else { 1 });
            loan.evaluate_named_point_sincos(&arithmetic, &mut account)?;
            let (_, retained) = loan.sincos_payload().ok_or("row-local result")?;
            let borrowed = retained.records.borrow();
            let NativeRecords::$record(tile) = &*borrowed else {
                return Err("row-local format".into());
            };
            if critical {
                assert!(matches!(
                    tile.native.outcomes[0],
                    crate::loan::retained_sincos::payload::CellOutcome::Refused {
                        stage: crate::loan::retained_sincos::payload::RefusalStage::Critical,
                        ..
                    }
                ));
                assert_eq!(
                    tile.native.outcomes[1],
                    crate::loan::retained_sincos::payload::CellOutcome::Completed
                );
            } else {
                assert_eq!(
                    tile.native.outcomes,
                    [
                        crate::loan::retained_sincos::payload::CellOutcome::Completed,
                        crate::loan::retained_sincos::payload::CellOutcome::MissingInput,
                    ],
                );
            }
            drop(borrowed);
            assert!(stale_use.upgrade().is_some());
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_)
            ));
            assert!(stale_use.upgrade().is_none());
        }};
    }
    /// ´test:unit:sincos-entry-row-local-invalidation-pin-release´
    #[test]
    fn row_local_invalidation_releases_pins() -> TestResult {
        run!(
            f32,
            Published32,
            Binary32,
            Binary32,
            Entry32,
            1e-6_f32,
            false
        );
        run!(
            f64,
            Published64,
            Binary64,
            Binary64,
            Entry64,
            5e-16_f64,
            false
        );
        Ok(())
    }
    /// ´test:unit:sincos-entry-critical-overlap-local´
    #[test]
    fn endpoint_overlap_is_cell_local() -> TestResult {
        run!(
            f32,
            Published32,
            Binary32,
            Binary32,
            Entry32,
            1e-6_f32,
            true
        );
        run!(
            f64,
            Published64,
            Binary64,
            Binary64,
            Entry64,
            5e-16_f64,
            true
        );
        Ok(())
    }
}
