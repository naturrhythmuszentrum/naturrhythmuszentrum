// SPDX-License-Identifier: AGPL-3.0-only
//! Projected traversal phase names remain observable at the prepaid Work boundary.

use super::super::{Setup, TestResult, candidate};
use crate::{ApplicationRequest, Elementwise};
use std::sync::{Arc, Mutex};
use tracing::{
    Event, Metadata, Subscriber,
    field::{Field, Visit},
    span::{Attributes, Id, Record},
};

/// Each observation uses one synchronous dispatcher.
static DISPATCHERS: Mutex<()> = Mutex::new(());

/// Structured fields retained for one entered interval.
#[derive(Default)]
struct Fields {
    operation: String,
    family: String,
    ledger: u64,
    work: u64,
}
impl Visit for Fields {
    fn record_str(&mut self, field: &Field, value: &str) {
        match field.name() {
            "operation" => self.operation = value.to_owned(),
            "family" => self.family = value.to_owned(),
            _ => {}
        }
    }
    fn record_u64(&mut self, field: &Field, value: u64) {
        match field.name() {
            "ledger" => self.ledger = value,
            "work" => self.work = value,
            _ => {}
        }
    }
    fn record_debug(&mut self, _field: &Field, _value: &dyn std::fmt::Debug) {}
}

struct Receipt {
    fields: Fields,
    before: u64,
    after: u64,
    parent: Option<usize>,
}
#[derive(Default)]
struct State {
    receipts: Vec<Receipt>,
    active: Vec<usize>,
    lost: bool,
}
/// Native evaluation exposes named Work phases.
struct Observer(Arc<Mutex<State>>);
impl Subscriber for Observer {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        metadata.target() == "nrz::work" || metadata.name() == "nrz.kernel"
    }
    fn new_span(&self, attributes: &Attributes<'_>) -> Id {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        if state.receipts.len() >= 64 {
            state.lost = true;
            return Id::from_u64(65);
        }
        let mut fields = Fields::default();
        attributes.record(&mut fields);
        state.receipts.push(Receipt {
            fields,
            before: 0,
            after: 0,
            parent: None,
        });
        Id::from_u64(u64::try_from(state.receipts.len()).unwrap_or(65))
    }
    fn record(&self, id: &Id, values: &Record<'_>) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX);
        if let Some(receipt) = state.receipts.get_mut(index) {
            values.record(&mut receipt.fields);
        } else {
            state.lost = true;
        }
    }
    fn record_follows_from(&self, _span: &Id, _follows: &Id) {}
    fn event(&self, _event: &Event<'_>) {}
    fn enter(&self, id: &Id) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX);
        let parent = state.active.last().copied();
        if let Some(receipt) = state.receipts.get_mut(index) {
            receipt.before = receipt.fields.work;
            receipt.parent = parent;
            state.active.push(index);
        } else {
            state.lost = true;
        }
    }
    fn exit(&self, id: &Id) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX);
        if state.active.pop() != Some(index) {
            state.lost = true;
        }
        if let Some(receipt) = state.receipts.get_mut(index) {
            receipt.after = receipt.fields.work;
        } else {
            state.lost = true;
        }
    }
}

fn phase<'a>(state: &'a State, operation: &str) -> &'a Receipt {
    state
        .receipts
        .iter()
        .find(|receipt| receipt.fields.operation == operation)
        .expect("named phase")
}
fn check_evaluation(state: &State, native: &str, work: u64, affine: bool) {
    assert!(!state.lost);
    assert_eq!(state.active, [] as [usize; 0]);
    let evaluation = phase(state, "pointwise evaluation");
    let (native_index, native_phase) = state
        .receipts
        .iter()
        .enumerate()
        .find(|(_, receipt)| receipt.fields.operation == native)
        .expect("native phase");
    assert_ne!(evaluation.fields.ledger, 0);
    assert_eq!(native_phase.fields.ledger, evaluation.fields.ledger);
    assert_eq!(evaluation.after - evaluation.before, work);
    assert_eq!(native_phase.after - native_phase.before, 0);
    if affine {
        let binding = state
            .receipts
            .iter()
            .find(|receipt| receipt.fields.family == "affine tile binding")
            .expect("affine tile binding");
        assert_eq!(binding.parent, Some(native_index));
    }
}

/// Two selected two-component cells cost the design's 78 units with either traversal name.
/// ´test:unit:loan-projected-unary-work-phases´
#[test]
fn loan_projected_unary_work_phases() -> TestResult {
    let _guard = DISPATCHERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    for (function, phase) in [
        (Elementwise::Reciprocal, "projected reciprocal traversal"),
        (Elementwise::SquareRoot, "projected square root traversal"),
    ] {
        let Setup {
            mut heap,
            mut account,
            mut request,
            ..
        } = super::super::setup::<f64>()?;
        super::unary::operation(&mut request, function)?;
        let owner = match heap.request_projected_elementwise(request, &mut account) {
            ApplicationRequest::ApplicationReady(owner) => owner,
            other @ ApplicationRequest::ApplicationRefused(..) => {
                return Err(format!("{other:?}").into());
            }
        };
        let operations = Arc::new(Mutex::new(State::default()));
        let before = account.usage().work;
        let owner =
            crate::observer_dispatch::with_observer(Observer(Arc::clone(&operations)), || {
                candidate(owner, &mut account)
            })?;
        let observed_work = account.usage().work - before;
        assert_eq!(observed_work, 78);
        let observed_result = format!("{:?}", owner.core.evidence.outcomes);
        let operations = operations
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        check_evaluation(&operations, phase, 78, false);
        drop(operations);
        drop(owner);
        let Setup {
            mut heap,
            mut account,
            mut request,
            ..
        } = super::super::setup::<f64>()?;
        super::unary::operation(&mut request, function)?;
        let owner = match heap.request_projected_elementwise(request, &mut account) {
            ApplicationRequest::ApplicationReady(owner) => owner,
            other @ ApplicationRequest::ApplicationRefused(..) => {
                return Err(format!("{other:?}").into());
            }
        };
        let before = account.usage().work;
        let owner = tracing::subscriber::with_default(
            tracing::subscriber::NoSubscriber::default(),
            || candidate(owner, &mut account),
        )?;
        assert_eq!(account.usage().work - before, observed_work);
        assert_eq!(
            format!("{:?}", owner.core.evidence.outcomes),
            observed_result
        );
    }
    Ok(())
}

/// The affine traversal attributes its complete literal 115-unit inventory to evaluation.
/// ´test:unit:loan-projected-affine-work-phases´
#[test]
fn loan_projected_affine_work_phases() -> TestResult {
    let _guard = DISPATCHERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let Setup {
        mut heap,
        mut account,
        mut request,
        ..
    } = super::super::setup::<f64>()?;
    let prelude = super::affine::prelude::<f64>(1, &mut account.ledger)?;
    super::affine::operation(&mut request, &prelude)?;
    let admission = Arc::new(Mutex::new(State::default()));
    let result = crate::observer_dispatch::with_observer(Observer(Arc::clone(&admission)), || {
        heap.request_projected_affine(request, &mut account)
    });
    {
        let admission = admission
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        assert!(!admission.lost);
        assert_eq!(admission.active, [] as [usize; 0]);
        assert_ne!(
            phase(&admission, "affine prelude retention").fields.ledger,
            0
        );
        drop(admission);
    }
    let owner = match result {
        ApplicationRequest::ApplicationReady(owner) => owner,
        other @ ApplicationRequest::ApplicationRefused(..) => {
            return Err(format!("{other:?}").into());
        }
    };
    let operations = Arc::new(Mutex::new(State::default()));
    let before = account.usage().work;
    let owner = crate::observer_dispatch::with_observer(Observer(Arc::clone(&operations)), || {
        candidate(owner, &mut account)
    })?;
    let observed_work = account.usage().work - before;
    assert_eq!(observed_work, 115);
    let observed_result = format!("{:?}", owner.core.evidence.outcomes);
    let operations = operations
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    check_evaluation(&operations, "projected affine traversal", 115, true);
    drop(operations);
    drop(owner);
    let Setup {
        mut heap,
        mut account,
        mut request,
        ..
    } = super::super::setup::<f64>()?;
    let prelude = super::affine::prelude::<f64>(1, &mut account.ledger)?;
    super::affine::operation(&mut request, &prelude)?;
    let owner = match heap.request_projected_affine(request, &mut account) {
        ApplicationRequest::ApplicationReady(owner) => owner,
        other @ ApplicationRequest::ApplicationRefused(..) => {
            return Err(format!("{other:?}").into());
        }
    };
    let before = account.usage().work;
    let owner =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), || {
            candidate(owner, &mut account)
        })?;
    assert_eq!(account.usage().work - before, observed_work);
    assert_eq!(
        format!("{:?}", owner.core.evidence.outcomes),
        observed_result
    );
    Ok(())
}

/// Exact export and numerical coefficient preparation report distinct cumulative Work phases.
/// ´test:unit:loan-affine-prelude-work-phases´
#[test]
fn loan_affine_prelude_work_phases() -> TestResult {
    let _guard = DISPATCHERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let context = nrz_scalar::ArithmeticContext::new()?;
    let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let circle = super::affine::circle::<f64>(&context, &mut budget)?;
    let definitions = super::affine::definitions(0)?;
    let operations = Arc::new(Mutex::new(State::default()));
    let before = budget.usage().work;
    let observed_prelude =
        crate::observer_dispatch::with_observer(Observer(Arc::clone(&operations)), || {
            crate::AffinePrelude::new(
                definitions,
                &circle,
                &nrz_bindings::LimitsOverride {
                    staged_payload_bytes: Some(65_536),
                    output_bytes: Some(16_384),
                    ..nrz_bindings::LimitsOverride::default()
                },
                nrz_scalar::LiteralLimits::default(),
                &context,
                &mut budget,
            )
        })?;
    let observed_work = budget.usage().work - before;
    assert_eq!(observed_work, 156);
    let operations = operations
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    assert!(!operations.lost);
    assert_eq!(operations.active, [] as [usize; 0]);
    let ledger = phase(&operations, "coefficient owner admission")
        .fields
        .ledger;
    assert_ne!(ledger, 0);
    for operation in ["exact coefficient export", "native coefficient lowering"] {
        assert_eq!(phase(&operations, operation).fields.ledger, ledger);
    }
    drop(operations);
    let mut disabled_budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let disabled_circle = super::affine::circle::<f64>(&context, &mut disabled_budget)?;
    let disabled_definitions = super::affine::definitions(0)?;
    let disabled_before = disabled_budget.usage().work;
    let disabled_prelude =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), || {
            crate::AffinePrelude::new(
                disabled_definitions,
                &disabled_circle,
                &nrz_bindings::LimitsOverride {
                    staged_payload_bytes: Some(65_536),
                    output_bytes: Some(16_384),
                    ..nrz_bindings::LimitsOverride::default()
                },
                nrz_scalar::LiteralLimits::default(),
                &context,
                &mut disabled_budget,
            )
        })?;
    assert_eq!(
        disabled_budget.usage().work - disabled_before,
        observed_work
    );
    assert_eq!(
        format!("{observed_prelude:?}"),
        format!("{disabled_prelude:?}")
    );
    Ok(())
}
