// SPDX-License-Identifier: AGPL-3.0-only
//! A scoped subscriber retains ordinary production spans and their joined events.

use std::{
    collections::BTreeMap,
    sync::{Arc, Mutex},
};
use tracing::{
    Event, Metadata, Subscriber,
    field::{Field, Visit},
    span::{Attributes, Id, Record},
};
pub(super) static DISPATCHERS: Mutex<()> = Mutex::new(());

/// Captured structured fields with the original entered parent and Work interval.
#[derive(Default, Debug)]
pub(super) struct Entry {
    /// Fixed production vocabulary.
    pub(super) name: String,
    /// Actual field values, including opaque attachment diagnostics.
    pub(super) fields: BTreeMap<String, String>,
    /// Entered parent, resolved by the subscriber rather than inferred from event order.
    pub(super) parent: Option<u64>,
    /// First and final cumulative Work observations.
    pub(super) work: Option<[u64; 2]>,
}
impl Visit for Entry {
    fn record_str(&mut self, field: &Field, value: &str) {
        self.fields
            .insert(field.name().to_owned(), value.to_owned());
    }
    fn record_u64(&mut self, field: &Field, value: u64) {
        if field.name() == "work" {
            self.work.get_or_insert([value; 2])[1] = value;
        }
        self.fields
            .insert(field.name().to_owned(), value.to_string());
    }
    fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
        self.fields
            .insert(field.name().to_owned(), format!("{value:?}"));
    }
}
/// One run owns its entries; production code never writes this test storage directly.
#[derive(Default, Debug)]
pub(super) struct Records {
    /// Index plus one is a subscriber span identifier.
    pub(super) spans: Vec<Entry>,
    /// Ordered production events.
    pub(super) events: Vec<Entry>,
    /// Synchronous entered stack, including nested Work phases.
    stack: Vec<u64>,
    pub(super) lost: bool,
}
struct Observer {
    /// Test-owned bounded storage.
    records: Arc<Mutex<Records>>,
}
impl Observer {
    /// Poisoning cannot turn a tracing callback into a second panic.
    fn records(&self) -> std::sync::MutexGuard<'_, Records> {
        self.records
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }
}
impl Subscriber for Observer {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        matches!(metadata.target(), "nrz::lc" | "nrz::work")
    }
    fn register_callsite(
        &self,
        _metadata: &'static Metadata<'static>,
    ) -> tracing::subscriber::Interest {
        tracing::subscriber::Interest::sometimes()
    }
    fn new_span(&self, attributes: &Attributes<'_>) -> Id {
        let mut records = self.records();
        let mut entry = Entry {
            name: attributes.metadata().name().to_owned(),
            parent: attributes
                .parent()
                .map(Id::into_u64)
                .or_else(|| records.stack.last().copied()),
            ..Entry::default()
        };
        attributes.record(&mut entry);
        if records.spans.len() >= 256 {
            records.lost = true;
            return Id::from_u64(257);
        }
        records.spans.push(entry);
        Id::from_u64(
            u64::try_from(records.spans.len())
                .unwrap_or(u64::MAX)
                .max(1),
        )
    }
    fn record(&self, id: &Id, values: &Record<'_>) {
        let mut records = self.records();
        if let Some(entry) = records
            .spans
            .get_mut(usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX))
        {
            values.record(entry);
        } else {
            records.lost = true;
        }
    }
    fn event(&self, event: &Event<'_>) {
        let mut records = self.records();
        let mut entry = Entry {
            name: event.metadata().name().to_owned(),
            parent: event
                .parent()
                .map(Id::into_u64)
                .or_else(|| records.stack.last().copied()),
            ..Entry::default()
        };
        event.record(&mut entry);
        if records.events.len() >= 256 {
            records.lost = true;
        } else {
            records.events.push(entry);
        }
    }
    fn record_follows_from(&self, _id: &Id, _follows: &Id) {}
    fn enter(&self, id: &Id) {
        let mut records = self.records();
        if let Some(entry) = records
            .spans
            .get_mut(usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX))
        {
            if let Some(work) = entry.work {
                entry.work = Some([work[1]; 2]);
            }
            records.stack.push(id.into_u64());
        } else {
            records.lost = true;
        }
    }
    fn exit(&self, id: &Id) {
        let mut records = self.records();
        if records.stack.pop() != Some(id.into_u64()) {
            records.lost = true;
        }
        if records
            .spans
            .get(usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX))
            .is_none()
        {
            records.lost = true;
        }
    }
}
/// Run the unchanged production path under one scoped current dispatcher.
pub(super) fn measured<T>(run: impl FnOnce() -> T) -> (T, Arc<Mutex<Records>>) {
    let _guard = DISPATCHERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let records = Arc::new(Mutex::new(Records::default()));
    let observer = Observer {
        records: Arc::clone(&records),
    };
    let result = crate::observer_dispatch::with_observer(observer, run);
    (result, records)
}
/// Run the same production path with observation disabled.
pub(super) fn disabled<T>(run: impl FnOnce() -> T) -> T {
    let _guard = DISPATCHERS
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), run)
}
impl Records {
    pub(super) fn assert_complete(&self) {
        assert!(!self.lost);
        assert_eq!(self.stack, [] as [u64; 0]);
    }
}
