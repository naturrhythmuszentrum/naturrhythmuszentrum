// SPDX-License-Identifier: AGPL-3.0-only
//! Complete physical associations are matched to the actual versioned LC inputs.

use super::decision_fixture::{SelectionFixture, fixture, ledger};
use crate::binding_testing::TestResult;
use nrz_bindings::{
    BaseDimension, Context, CountDomain, DecisionExpression, DecisionInputs, Declaration,
    Descriptor, Dimension, Evidence, ExponentPolicy, IntegerDecisionCase, IntegerDecisionSpec,
    Kind, Measure, Observable, Registry, Role, Scale,
    readings::algebra::{
        ExactConstant, FaultKind, Rational,
        limits::BudgetKind,
        proof::{Certificate, Statement},
        syntax::Constant,
    },
};
use nrz_matrix::{
    Binding, Coverage, DecisionSnapshotError, ExecutionLimits, Extent, Heap, HeapError, HeapLimits,
    ValueBinding,
};
use std::rc::Rc;

/// Exact duration and original full-period map, retained by one physical decision owner.
pub(super) fn decision_source() -> TestResult<(DecisionInputs, SelectionFixture)> {
    decision_source_map(false)
}

/// Equal coherent period with a distinct original exact measure.
pub(super) fn decision_source_map(doubled: bool) -> TestResult<(DecisionInputs, SelectionFixture)> {
    decision_source_budget(doubled, &mut ledger()?)
}

/// Prepare physical checking, case correspondence and association on one caller ledger.
pub(super) fn decision_source_budget(
    doubled: bool,
    caller: &mut nrz_bindings::Budget,
) -> TestResult<(DecisionInputs, SelectionFixture)> {
    let source = fixture(false, "3", "10/Pi")?;
    let mut budget = ledger()?;
    let time = Kind::Named(
        "duration".into(),
        Box::new(Dimension::base(BaseDimension::Time)),
    );
    let second = Descriptor::new(time.clone(), Measure::coherent(), Role::Difference)?;
    let pi = ExactConstant::named(Constant::Pi, &mut budget)?;
    let divisor = Rational::from_ratio(if doubled { 500 } else { 1000 }, 1, &mut budget)?;
    let period = Descriptor::new(
        time,
        Measure::new(
            "period coordinate",
            Scale::Expression(pi.div(&divisor.into(), &mut budget)?),
            Rational::zero(),
        )?,
        Role::Difference,
    )?;
    let mut owner = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        nrz_bindings::Limits::default(),
        &["duration", "period", "quotient"],
    )?;
    for (name, descriptor, value) in [
        (
            "duration",
            second,
            Rational::from_ratio(1, 100, &mut budget)?,
        ),
        (
            "period",
            period,
            Rational::from_ratio(1, if doubled { 2 } else { 1 }, &mut budget)?,
        ),
    ] {
        owner.declare(
            name.into(),
            Declaration::Constant {
                descriptor,
                value,
                evidence: Evidence::default(),
            },
        )?;
    }
    let expression = owner.parse("original LC ratio", "duration/period")?;
    owner.declare(
        "quotient".into(),
        Declaration::Derived(Observable {
            descriptor: Descriptor::ratio(),
            expression,
            evidence: Evidence::default(),
        }),
    )?;
    let physical = DecisionExpression::declared(Rc::new(owner.freeze()?), "quotient", caller)?;
    let proposal = source.steps.last().ok_or("missing selection")?;
    let Statement::IntegerSelection(selection) = &proposal.conclusion else {
        return Err("missing Integer selection".into());
    };
    let Certificate::IntegerSelection(enclosure) = &proposal.certificate else {
        return Err("missing enclosure".into());
    };
    let case = IntegerDecisionCase::declare(
        &source.frame.cas,
        physical,
        IntegerDecisionSpec {
            context: source.context.clone(),
            family: selection.family.clone(),
            target: enclosure.target.clone(),
            parameters: Vec::new(),
            count: Descriptor::new(
                Kind::Count("complete_lc_cycles".into(), CountDomain::NONNEGATIVE),
                Measure::coherent(),
                Role::Difference,
            )?,
        },
        caller,
    )?;
    Ok((case.associate_inputs(caller)?, source))
}

/// Snapshot-only tests do not require retaining the separate mathematical selection fixture.
fn association() -> TestResult<DecisionInputs> {
    Ok(decision_source()?.0)
}

/// Import against the designated symbols; equal independently declared inputs cannot substitute.
pub(super) fn inputs(
    heap: &mut Heap,
    association: &DecisionInputs,
) -> TestResult<Vec<ValueBinding<f64>>> {
    association
        .operands()
        .iter()
        .map(|operand| {
            let center = match operand.name() {
                "duration" => 1311.0_f64 / 131_072.0,
                "period" => 103.0_f64 / 32_768.0,
                _ => return Err("unexpected original input".into()),
            };
            Ok(heap.import_symbols(
                operand.symbols(),
                &[center],
                Some(&[1.0 / 262_144.0]),
                Some(&[0.0]),
                Coverage::DeclaredBounds,
            )?)
        })
        .collect()
}

/// Probe the standalone snapshot owner, separately from the preexisting copy lease.
/// ´test:integration:decision-frozen-inputs-costs´
#[test]
fn decision_frozen_inputs_costs() -> TestResult {
    let association = association()?;
    let mut heap = Heap::new(HeapLimits::default())?;
    let inputs = inputs(&mut heap, &association)?;
    let before = heap.provenance_usage();
    let mut budget = ledger()?;
    let frozen = heap.freeze_decision_inputs(&association, &inputs, &mut budget)?;
    let capture = budget.usage().work;
    heap.check_decision_inputs(&frozen, &mut budget)?;
    assert_eq!(frozen.operands().len(), 2);
    assert_eq!(heap.provenance_usage(), before);
    assert_eq!(capture, 75);
    assert_eq!(budget.usage().work - capture, 65);
    assert_eq!(frozen.retained_payload_bytes(), 2880);
    Ok(())
}

/// Unrelated retained provenance cannot change the cost of the same input capture.
/// ´test:integration:decision-frozen-inputs-provenance-locality´
#[test]
fn decision_frozen_inputs_provenance_locality() -> TestResult {
    let association = association()?;
    let mut baseline = None;
    let mut usages = Vec::new();
    for unrelated in [0, 8] {
        let mut heap = Heap::new(HeapLimits::default())?;
        let bindings = inputs(&mut heap, &association)?;
        for _ in 0..unrelated {
            let source =
                heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[2.0_f64])?;
            let bound = Binding::new(
                crate::binding_testing::operation(1, 1)?,
                vec![source.value()],
                ExecutionLimits::default(),
            )
            .validate(&mut heap)?;
            let candidate = bound.evaluate(bound.normalized_inputs()?)?;
            bound.publish(candidate)?;
        }
        usages.push(heap.provenance_usage());
        let mut budget = ledger()?;
        heap.freeze_decision_inputs(&association, &bindings, &mut budget)?;
        let exact = budget.usage().work;
        if let Some(expected) = baseline {
            assert_eq!(exact, expected);
        } else {
            baseline = Some(exact);
        }
        for (limit, accepted) in [(exact, true), (74, false)] {
            let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits {
                work: limit,
                ..nrz_bindings::Limits::default()
            })?;
            let result = heap.freeze_decision_inputs(&association, &bindings, &mut budget);
            assert_eq!(result.is_ok(), accepted);
            if accepted {
                assert_eq!(budget.usage().work, exact);
            } else {
                assert!(matches!(
                    result,
                    Err(DecisionSnapshotError::Resources(fault))
                        if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })
                ));
            }
        }
    }
    assert_eq!(usages[1].work() - usages[0].work(), 8 * 3);
    assert_eq!(usages[1].records() - usages[0].records(), 8 * 2);
    assert_eq!(baseline, Some(75));
    Ok(())
}

/// Foreign heaps and radius-only alias writes invalidate the complete frozen input authority.
/// ´test:integration:decision-frozen-inputs-lifetime´
#[test]
fn decision_frozen_inputs_lifetime() -> TestResult {
    let association = association()?;
    let mut heap = Heap::new(HeapLimits::default())?;
    let bindings = inputs(&mut heap, &association)?;
    let frozen = heap.freeze_decision_inputs(&association, &bindings, &mut ledger()?)?;
    let foreign = Heap::new(HeapLimits::default())?;
    assert!(matches!(
        foreign.check_decision_inputs(&frozen, &mut ledger()?),
        Err(DecisionSnapshotError::Heap(HeapError::ForeignHandle))
    ));
    let original = frozen.operands()[0].input();
    let handle = original.handle();
    let stamp = original.stamp();
    let alias = heap.alias(handle, original.layout())?;
    let coordinates = frozen.operands()[0].coordinates();
    let before = heap.provenance_usage();
    heap.replace_declared_bounds(alias, stamp.version(), &[coordinates[0]], &[1.0 / 1024.0])?;
    assert_eq!(
        heap.value(handle)?.region().get(0, 0)?.to_bits(),
        coordinates[0].to_bits()
    );
    assert!(matches!(
        heap.check_decision_inputs(&frozen, &mut ledger()?),
        Err(DecisionSnapshotError::Heap(HeapError::StaleEvidence))
    ));
    let stale = heap
        .freeze_decision_inputs(&association, &bindings, &mut ledger()?)
        .is_err();
    assert!(stale);
    assert_eq!(
        frozen.operands()[0].coordinates()[1].to_bits(),
        (1.0_f64 / 262_144.0).to_bits()
    );
    assert_eq!(heap.provenance_usage(), before);
    Ok(())
}

/// Snapshot Work and both payload ceilings have literal success and one-below boundaries.
/// ´test:integration:decision-frozen-inputs-boundaries´
#[test]
fn decision_frozen_inputs_boundaries() -> TestResult {
    let association = association()?;
    let mut heap = Heap::new(HeapLimits::default())?;
    let inputs = inputs(&mut heap, &association)?;
    let before = heap.provenance_usage();
    for (work, staged, output, accepted) in [
        (92, 2909, 2880, true),
        (91, 2909, 2880, false),
        (92, 2908, 2880, false),
        (92, 2909, 2879, false),
    ] {
        let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits {
            work,
            staged_payload_bytes: staged,
            output_bytes: output,
            ..nrz_bindings::Limits::default()
        })?;
        let at = nrz_bindings::readings::algebra::Location::new("prior snapshot caller");
        budget.work(17, at)?;
        let result = budget.with_retained_payload(13, at, |budget| {
            heap.freeze_decision_inputs(&association, &inputs, budget)
        });
        if accepted {
            assert_eq!(result?.operands().len(), 2);
            assert_eq!(budget.usage().work, 92);
        } else {
            assert!(matches!(result, Err(DecisionSnapshotError::Resources(_))));
        }
        let monotone = budget.usage().work >= 17 && budget.usage().work <= work;
        assert!(monotone);
        assert_eq!(heap.provenance_usage(), before);
    }
    let frozen = heap.freeze_decision_inputs(&association, &inputs, &mut ledger()?)?;
    for (work, accepted) in [(82, true), (81, false)] {
        let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits {
            work,
            ..nrz_bindings::Limits::default()
        })?;
        budget.work(
            17,
            nrz_bindings::readings::algebra::Location::new("prior recheck caller"),
        )?;
        let result = heap.check_decision_inputs(&frozen, &mut budget);
        assert_eq!(result.is_ok(), accepted);
        if accepted {
            assert_eq!(budget.usage().work, 82);
        }
        let monotone = budget.usage().work >= 17 && budget.usage().work <= work;
        assert!(monotone);
    }
    heap.check_decision_inputs(&frozen, &mut ledger()?)?;
    assert_eq!(heap.provenance_usage(), before);
    Ok(())
}

/// Capture emits a layout observation without changing the owner ledger.
/// ´test:integration:decision-capture-observation-equivalence´
#[test]
fn decision_capture_observation_equivalence() -> TestResult {
    #[derive(Clone)]
    struct Observer(std::sync::Arc<std::sync::atomic::AtomicBool>);
    struct Operation(bool);
    impl tracing::field::Visit for Operation {
        fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
            self.0 |=
                field.name() == "operation" && format!("{value:?}") == "\"decision input capture\"";
        }
    }
    impl tracing::Subscriber for Observer {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            let mut operation = Operation(false);
            event.record(&mut operation);
            if event.metadata().name() == "nrz.layout" && operation.0 {
                self.0.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }
    let run = || -> TestResult<(u64, u64)> {
        let association = association()?;
        let mut heap = Heap::new(HeapLimits::default())?;
        let inputs = inputs(&mut heap, &association)?;
        let mut budget = ledger()?;
        let frozen = heap.freeze_decision_inputs(&association, &inputs, &mut budget)?;
        Ok((budget.usage().work, frozen.retained_payload_bytes()))
    };
    let seen = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let enabled = crate::observer_dispatch::with_observer(Observer(seen.clone()), || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })?;
    let disabled =
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::default(), run)?;
    assert!(seen.load(std::sync::atomic::Ordering::Relaxed));
    assert_eq!(enabled, disabled);
    Ok(())
}
