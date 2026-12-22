// SPDX-License-Identifier: AGPL-3.0-only
//! Endpoint conversion phases expose their prepaid native Work.

use super::{TestResult, publish};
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
    ledger: u64,
    work: u64,
}
impl Visit for Fields {
    fn record_str(&mut self, field: &Field, value: &str) {
        if field.name() == "operation" {
            self.operation = value.to_owned();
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
        if state.receipts.len() >= 32 {
            state.lost = true;
            return Id::from_u64(33);
        }
        let mut fields = Fields::default();
        attributes.record(&mut fields);
        state.receipts.push(Receipt {
            fields,
            before: 0,
            after: 0,
        });
        Id::from_u64(u64::try_from(state.receipts.len()).unwrap_or(33))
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
        if let Some(receipt) = state.receipts.get_mut(index) {
            receipt.before = receipt.fields.work;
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

/// Binding and conversion record distinct phases without changing their literal Work.
/// ´test:unit:loan-endpoint-view-work-phases´
#[test]
fn loan_endpoint_view_work_phases() -> TestResult {
    let _guard = DISPATCHERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let (heap, mut account, tile, mask) = publish(&[[1.0_f64; 3]])?;
    let source = tile.reader(&heap, &mut account)?;
    let selected = source.masked_view(heap.mask(mask, mask.layout())?, &mut account)?;
    let operations = Arc::new(Mutex::new(State::default()));
    let before = account.usage().work;
    crate::observer_dispatch::with_observer(
        Observer(Arc::clone(&operations)),
        || -> TestResult {
            let reader = selected.into_endpoint_view(&mut account)?;
            super::oracle(&reader.read_component(0, 0, &mut account)?, [1.0; 3])
        },
    )?;
    assert_eq!(account.usage().work - before, 38);
    let operations = operations
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    assert!(!operations.lost);
    assert_eq!(operations.active, [] as [usize; 0]);
    let binding = operations
        .receipts
        .iter()
        .find(|r| r.fields.operation == "endpoint view binding")
        .ok_or("binding receipt")?;
    let conversion = operations
        .receipts
        .iter()
        .find(|r| r.fields.operation == "endpoint view conversion")
        .ok_or("conversion receipt")?;
    assert_ne!(binding.fields.ledger, 0);
    assert_eq!(binding.fields.ledger, conversion.fields.ledger);
    assert_eq!(binding.after - binding.before, 4);
    assert_eq!(conversion.after - conversion.before, 34);
    drop(operations);
    let (heap, mut disabled_account, tile, mask) = publish(&[[1.0_f64; 3]])?;
    let source = tile.reader(&heap, &mut disabled_account)?;
    let selected = source.masked_view(heap.mask(mask, mask.layout())?, &mut disabled_account)?;
    let disabled_before = disabled_account.usage().work;
    tracing::subscriber::with_default(
        tracing::subscriber::NoSubscriber::default(),
        || -> TestResult {
            let reader = selected.into_endpoint_view(&mut disabled_account)?;
            super::oracle(
                &reader.read_component(0, 0, &mut disabled_account)?,
                [1.0; 3],
            )
        },
    )?;
    assert_eq!(
        disabled_account.usage().work - disabled_before,
        account.usage().work - before
    );
    Ok(())
}
