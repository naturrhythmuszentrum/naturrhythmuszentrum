// SPDX-License-Identifier: AGPL-3.0-only
//! A field-visiting subscriber records attempted retained phases and exact Work events.

use std::{
    collections::BTreeMap,
    sync::{
        Arc, Mutex,
        atomic::{AtomicU64, Ordering},
    },
};

/// Shared local subscriber state for one selected observation control.
#[derive(Clone, Default)]
pub(in crate::loan) struct OwnerObserver {
    /// Next span identity.
    next: Arc<AtomicU64>,
    /// Assigned span names.
    names: Arc<Mutex<BTreeMap<u64, String>>>,
    /// Causal parent assigned when each span opens.
    parents: Arc<Mutex<BTreeMap<u64, Option<u64>>>>,
    /// Entered spans for contextual parentage.
    active: Arc<Mutex<Vec<u64>>>,
    /// All visited field records.
    fields: Arc<Mutex<Vec<(u64, String, String)>>>,
    /// Count of exact Work events under this subscriber.
    work: Arc<AtomicU64>,
}

/// One field visitor writes into the observer's shared buffer.
struct OwnerFields {
    /// Span whose fields are being visited.
    id: u64,
    /// Shared record buffer.
    fields: Arc<Mutex<Vec<(u64, String, String)>>>,
}

impl tracing::field::Visit for OwnerFields {
    /// Retain the exact debug representation of each recorded field.
    /// # Panics
    /// Panics only if this local test's field lock is poisoned.
    fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
        self.fields.lock().expect("observer field lock").push((
            self.id,
            field.name().to_owned(),
            format!("{value:?}"),
        ));
    }
}

impl tracing::Subscriber for OwnerObserver {
    /// Recheck interest for each span while other scoped subscribers run in parallel.
    fn register_callsite(
        &self,
        _: &'static tracing::Metadata<'static>,
    ) -> tracing::subscriber::Interest {
        tracing::subscriber::Interest::sometimes()
    }

    /// Enable all local phases and exact Work events.
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        true
    }

    /// Assign one identity and visit each span's initial fields.
    /// # Panics
    /// Panics only if this local test's stack, parent, name or field lock is poisoned.
    fn new_span(&self, span: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        let id = self.next.fetch_add(1, Ordering::Relaxed) + 1;
        let parent = span.parent().map(tracing::span::Id::into_u64).or_else(|| {
            span.is_contextual()
                .then(|| {
                    self.active
                        .lock()
                        .expect("observer stack lock")
                        .last()
                        .copied()
                })
                .flatten()
        });
        self.parents
            .lock()
            .expect("observer parent lock")
            .insert(id, parent);
        self.names
            .lock()
            .expect("observer name lock")
            .insert(id, span.metadata().name().to_owned());
        span.record(&mut OwnerFields {
            id,
            fields: self.fields.clone(),
        });
        tracing::span::Id::from_u64(id)
    }

    /// Visit all later span result and receipt updates.
    fn record(&self, span: &tracing::span::Id, values: &tracing::span::Record<'_>) {
        values.record(&mut OwnerFields {
            id: span.into_u64(),
            fields: self.fields.clone(),
        });
    }

    /// Causal links are outside this local phase control.
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}

    /// Count only exact Work events.
    fn event(&self, event: &tracing::Event<'_>) {
        if event.metadata().target() == "nrz::work" {
            self.work.fetch_add(1, Ordering::Relaxed);
        }
    }

    /// Retain the contextual stack for child parentage.
    /// # Panics
    /// Panics only if this local test's stack lock is poisoned.
    fn enter(&self, span: &tracing::span::Id) {
        self.active
            .lock()
            .expect("observer stack lock")
            .push(span.into_u64());
    }

    /// Close the last contextual span.
    /// # Panics
    /// Panics only if this local test's stack lock is poisoned or spans close out of order.
    fn exit(&self, span: &tracing::span::Id) {
        let popped = self.active.lock().expect("observer stack lock").pop();
        assert_eq!(popped, Some(span.into_u64()));
    }
}

impl OwnerObserver {
    /// Identify the retained-owner preparation spans by their existing receipt field.
    pub(in crate::loan) fn owner_spans(&self) -> Vec<u64> {
        self.spans("nrz.prepare")
            .into_iter()
            .filter(|id| self.field(*id, "bindings_work").is_some())
            .collect()
    }

    /// Return the causal parent of one span.
    /// # Panics
    /// Panics only if this local test's parent lock is poisoned.
    pub(in crate::loan) fn parent(&self, id: u64) -> Option<u64> {
        self.parents
            .lock()
            .expect("observer parent lock")
            .get(&id)
            .copied()
            .flatten()
    }

    /// Check causal ancestry across finer spans inside an observed phase.
    pub(in crate::loan) fn has_ancestor(&self, mut id: u64, ancestor: u64) -> bool {
        while let Some(parent) = self.parent(id) {
            if parent == ancestor {
                return true;
            }
            id = parent;
        }
        false
    }

    /// Count exact Work events observed so far.
    pub(super) fn work_events(&self) -> u64 {
        self.work.load(Ordering::Relaxed)
    }

    /// Return all span identifiers with the requested phase name.
    /// # Panics
    /// Panics only if this local test's name lock is poisoned.
    pub(in crate::loan) fn spans(&self, name: &str) -> Vec<u64> {
        self.names
            .lock()
            .expect("observer name lock")
            .iter()
            .filter(|(_, observed)| observed.as_str() == name)
            .map(|(id, _)| *id)
            .collect()
    }

    /// Return the last visited value of one named field on one span.
    /// # Panics
    /// Panics only if this local test's field lock is poisoned.
    pub(in crate::loan) fn field(&self, id: u64, name: &str) -> Option<String> {
        self.fields
            .lock()
            .expect("observer field lock")
            .iter()
            .rev()
            .find(|(span, key, _)| *span == id && key == name)
            .map(|(_, _, value)| value.clone())
    }

    /// Return all snapshots of a field in recording order.
    /// # Panics
    /// Panics only if this local test's field lock is poisoned.
    pub(in crate::loan) fn field_values(&self, id: u64, name: &str) -> Vec<String> {
        self.fields
            .lock()
            .expect("observer field lock")
            .iter()
            .filter(|(span, key, _)| *span == id && key == name)
            .map(|(_, _, value)| value.clone())
            .collect()
    }
}
