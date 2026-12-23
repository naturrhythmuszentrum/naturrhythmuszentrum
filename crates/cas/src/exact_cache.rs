// SPDX-License-Identifier: AGPL-3.0-only
//! Caller-held exact references to graph-owned LC judgments.

use std::sync::Arc;

use crate::budget::{Budget, BudgetKind};
use crate::error::FaultKind;
use crate::graph::{Cas, Handle, size};
use crate::wire_build::OriginalMeasure;
use crate::{Fault, InvalidCode, Location};

/// Immutable request measure shared by discovery and reached retentions.
#[derive(Clone, Copy, Debug)]
pub(crate) struct CacheMeasure {
    /// Distinct original records and ordered uses.
    originals: OriginalMeasure,
    /// Authenticated root transcript extent for substitution.
    proof_bytes: u64,
}

impl CacheMeasure {
    /// Remainder after the separately paid entry unit.
    pub(crate) fn remainder(self) -> Result<u64, Fault> {
        self.originals.remainder(self.proof_bytes)
    }

    /// Pay one separate retention before planning or backing inspection.
    pub(crate) fn retain(self, operation: &'static str, budget: &mut Budget) -> Result<(), Fault> {
        let entry = budget.work(1, AT);
        let result = entry.and_then(|()| budget.work(self.remainder()?, AT));
        tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
            family = "exact-cache", operation, tariff_revision = 1_u8, phase = "retention",
            action = "admission", count = u64::from(result.is_ok()), unit = "steps",
            attempt = 1_u64, outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = result.is_ok(), loss = false);
        result
    }
}

/// Pay discovery entry before acquiring any variable original or index backing.
pub(crate) fn discover(
    operation: &'static str,
    budget: &mut Budget,
    acquire: impl FnOnce(&mut Budget) -> Result<(OriginalMeasure, u64), Fault>,
) -> Result<CacheMeasure, Fault> {
    let entry = budget.work(1, AT);
    tracing::event!(name: "nrz.cache.discovery", target: "nrz::work", tracing::Level::TRACE,
        family = "exact-cache", operation, tariff_revision = 1_u8, phase = "entry",
        action = "entry", count = u64::from(entry.is_ok()), unit = "steps",
        attempt = 1_u64, outcome = if entry.is_ok() { "completed" } else { "refused" },
        complete = entry.is_ok(), loss = false);
    entry?;
    let measured = acquire(budget);
    tracing::event!(name: "nrz.cache.discovery", target: "nrz::work", tracing::Level::TRACE,
        family = "exact-cache", operation, tariff_revision = 1_u8, phase = "measure",
        action = "typed-closure", count = measured.as_ref().map_or(0, |(value, _)| value.vertices),
        unit = "vertices", attempt = 1_u64,
        outcome = if measured.is_ok() { "completed" } else { "refused" },
        complete = measured.is_ok(), loss = measured.is_err());
    let (originals, proof_bytes) = measured?;
    let query = CacheMeasure {
        originals,
        proof_bytes,
    };
    let debit = query
        .remainder()
        .and_then(|remainder| budget.work(remainder, AT));
    tracing::event!(name: "nrz.cache.discovery", target: "nrz::work", tracing::Level::TRACE,
        family = "exact-cache", operation, tariff_revision = 1_u8, phase = "discovery",
        action = "tariff", count = u64::from(debit.is_ok()), unit = "steps",
        attempt = 1_u64, outcome = if debit.is_ok() { "completed" } else { "refused" },
        complete = debit.is_ok(), loss = false);
    debit?;
    Ok(query)
}

/// Mirror bounded reservation activity after the owner has attempted it.
fn emit_reservation(
    tier: &'static str,
    action: &'static str,
    count: u64,
    unit: &'static str,
    complete: bool,
) {
    tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
        family = "exact-cache", operation = tier, tariff_revision = 1_u8, phase = "reservation",
        action, count, unit, attempt = 1_u64,
        outcome = if complete { "completed" } else { "refused" },
        complete, loss = !complete || count == u64::MAX);
}

/// Location reported for local index failures.
const AT: Location = Location::new("exact LC judgment index");

/// The two currently admitted checked graph kinds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    /// Checked LC root judgment.
    Root,
    /// Checked LC source substitution judgment.
    Substitution,
}

/// One complete local judgment and proof reference; result payload stays in the graph.
#[derive(Clone, Debug)]
struct Entry {
    /// Registered certificate kind.
    kind: Kind,
    /// Complete original statement key.
    statement: Vec<u8>,
    /// Graph-owned proof transcript reference.
    proof: Arc<[u8]>,
    /// Particular root proof dependency, if any.
    root: Option<Handle>,
    /// Authenticated graph judgment.
    judgment: Handle,
    /// Stable admission serial.
    serial: u64,
}

/// Speculative new entry, discarded automatically if graph publication refuses.
#[derive(Debug)]
pub(crate) struct Proposal {
    /// Complete statement copied for admission.
    statement: Vec<u8>,
    /// Accounted new local entry bytes.
    bytes: u64,
}

/// One fixed-view probe result, retaining the earliest active-limit refusal for a later tier.
#[derive(Debug)]
pub(crate) struct LookupOutcome {
    /// First eligible complete match in the captured index order.
    pub(crate) selected: Option<Handle>,
    /// Earliest active-ceiling refusal if this index has no eligible match.
    pub(crate) first_refusal: Option<Fault>,
    /// Ordered entries examined in this fixed index view, including mismatches.
    pub(crate) probes: Vec<ProbeRecord>,
}

/// Why one retained entry did or did not satisfy this lookup.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProbeReason {
    /// Another certificate kind.
    Kind,
    /// Different complete statement bytes.
    Statement,
    /// Different requested particular proof bytes.
    Proof,
    /// Different required root proof.
    Root,
    /// Complete keys matched but the checked claim did not.
    Claim,
    /// A graph or active resource check rejected the candidate.
    Refused(FaultKind),
    /// First eligible complete match.
    Selected,
}

/// One bounded, ordered probe identifying the admitted candidate and its disposition.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProbeRecord {
    /// Recorded admission order within this index owner.
    pub serial: u64,
    /// Certificate class used by the retained entry.
    pub kind: Kind,
    /// Store-owned judgment identity, without cloning proof payload.
    pub judgment_serial: u64,
    /// First reason in the prescribed comparison and eligibility order.
    pub reason: ProbeReason,
}

/// Ordered evidence for both reached indexes in one preparation.
#[derive(Debug, Default)]
pub struct ProbeReceipt {
    /// Warm candidates precede session candidates.
    pub(crate) warm: Option<Vec<ProbeRecord>>,
    /// Session candidates follow an admissible warm miss.
    pub(crate) session: Option<Vec<ProbeRecord>>,
}

impl ProbeReceipt {
    /// Visit every examined candidate in lookup order.
    pub fn iter(&self) -> impl Iterator<Item = &ProbeRecord> {
        self.warm
            .iter()
            .flat_map(|records| records.iter())
            .chain(self.session.iter().flat_map(|records| records.iter()))
    }

    /// Retained vector backing and receipt header, excluding shared graph proofs.
    #[must_use]
    pub fn allocated_bytes(&self) -> u64 {
        (size_of::<Self>() as u64)
            .saturating_add(
                self.warm
                    .as_ref()
                    .map_or(0, |records| records.capacity() as u64)
                    .saturating_mul(size_of::<ProbeRecord>() as u64),
            )
            .saturating_add(
                self.session
                    .as_ref()
                    .map_or(0, |records| records.capacity() as u64)
                    .saturating_mul(size_of::<ProbeRecord>() as u64),
            )
    }
}

/// Reserve the whole fixed-view trace before examining an entry.
fn probe_records(count: usize, retained: u64, budget: &Budget) -> Result<Vec<ProbeRecord>, Fault> {
    let bytes = size(count, AT)?
        .checked_mul(size_of::<ProbeRecord>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let peak = retained
        .checked_add(bytes)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, peak, AT)?;
    let mut probes = Vec::new();
    probes
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    Ok(probes)
}

/// Backing that must coexist with the old vector during one exact-capacity growth.
fn growth_backing<T>(len: usize, capacity: usize, added: usize) -> Result<(u64, u64), Fault> {
    let needed = len
        .checked_add(added)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    if needed <= capacity {
        return Ok((0, 0));
    }
    let new_backing = size(needed, AT)?
        .checked_mul(size_of::<T>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let old_backing = size(capacity, AT)?
        .checked_mul(size_of::<T>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    Ok((new_backing, new_backing - old_backing))
}

/// Graph payload absent from this ledger's already registered owner reservation.
pub(crate) fn unregistered_graph_bytes(cas: &Cas, budget: &Budget) -> u64 {
    let registered = budget
        .checked_records
        .snapshot(&cas.memo_owner)
        .unwrap_or(0);
    cas.counts().payload_bytes.saturating_sub(registered)
}

/// Compose independent live backing without wrapping a caller's finite ceiling.
pub(crate) fn storage_sum(parts: &[u64]) -> Result<u64, Fault> {
    parts.iter().try_fold(0_u64, |sum, part| {
        sum.checked_add(*part)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
    })
}

impl Proposal {
    /// New statement and entry slot only.
    pub(crate) const fn retained_bytes(&self) -> u64 {
        self.bytes
    }

    /// Allocated key backing held before session publication.
    pub(crate) const fn key_capacity(&self) -> u64 {
        self.statement.capacity() as u64
    }
}

/// One evicted reference's serial and recovered byte count. History never grants authority.
#[derive(Debug)]
struct WarmHistory {
    /// Admission serial of the evicted reference.
    serial: u64,
    /// Logical bytes removed from the live inventory; vector slots may remain allocated.
    recovered_bytes: u64,
}

/// A warm entry can be protected while a caller needs its local reference.
#[derive(Debug)]
struct WarmEntry {
    /// Complete checked graph reference.
    reference: Entry,
    /// Protection against eviction while the caller needs this reference.
    pinned: bool,
}

/// Preflighted warm admission. Mutation is deferred until graph publication succeeds.
#[derive(Debug)]
pub(crate) struct WarmProposal<'a> {
    /// Exclusive index borrow keeps the planned victim set unchanged until admission.
    index: &'a mut ExactWarmIndex,
    /// Prepaid complete canonical key.
    statement: Vec<u8>,
    /// Prepaid warm entry and key bytes.
    bytes: u64,
    /// Number of oldest eligible references to evict after publication.
    evict_count: usize,
}

impl WarmProposal<'_> {
    /// New retained bytes before any planned eviction.
    pub(crate) const fn retained_bytes(&self) -> u64 {
        self.bytes
    }

    /// New reference staged through publication in focused admission controls.
    #[cfg(test)]
    pub(crate) const fn staged_bytes(&self) -> u64 {
        self.bytes
    }

    /// Allocated key backing held before warm publication.
    pub(crate) const fn key_capacity(&self) -> u64 {
        self.statement.capacity() as u64
    }

    /// Reserved warm index backing after the fallible growth plan.
    pub(crate) fn index_allocated_bytes(&self) -> u64 {
        self.index.allocated_bytes()
    }

    /// Publish the reserved entry after graph publication succeeds.
    pub(crate) fn admit(
        self,
        kind: Kind,
        proof: Arc<[u8]>,
        root: Option<Handle>,
        judgment: Handle,
    ) {
        let Self {
            index,
            statement,
            bytes,
            evict_count,
        } = self;
        for _ in 0..evict_count {
            let position = index
                .entries
                .iter()
                .position(|entry| !entry.pinned)
                .expect("reserved eligible warm victim");
            let entry = index.entries.remove(position);
            let recovered = (size_of::<WarmEntry>() as u64)
                .saturating_add(entry.reference.statement.len() as u64);
            index.bytes = index.bytes.saturating_sub(recovered);
            index.history.push(WarmHistory {
                serial: entry.reference.serial,
                recovered_bytes: recovered,
            });
            index.bytes = index.bytes.saturating_add(size_of::<WarmHistory>() as u64);
        }
        index.entries.push(WarmEntry {
            reference: Entry {
                kind,
                statement,
                proof,
                root,
                judgment,
                serial: index.next_serial,
            },
            pinned: false,
        });
        index.next_serial += 1;
        index.bytes = index.bytes.saturating_add(bytes);
        tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
            family = "exact-cache", operation = "warm", tariff_revision = 1_u8,
            phase = "publication", action = "committed-victims", count = evict_count as u64,
            unit = "records", attempt = 1_u64, outcome = "completed", complete = true, loss = false);
    }
}

/// Optional bounded references to checked judgments in one retained store.
///
/// Entries are ordered by admission serial. Neither a hit nor an unrelated entry
/// changes the logical Work tariff; full comparisons are still performed.
#[derive(Debug)]
pub struct ExactWarmIndex {
    /// Strong identity of the retained graph owner.
    owner: Option<Arc<()>>,
    /// Rollback namespace of the current references.
    epoch: u64,
    /// Nonwrapping per-owner admission counter.
    next_serial: u64,
    /// Ordered live references.
    entries: Vec<WarmEntry>,
    /// Bounded eviction records with no proof authority.
    history: Vec<WarmHistory>,
    /// Retained live-reference and history bytes.
    bytes: u64,
    /// Byte ceiling for this optional index.
    max_bytes: u64,
    /// Maximum count of retained eviction records.
    max_history: usize,
}

impl ExactWarmIndex {
    /// Bound both live references and eviction history without changing store limits.
    #[must_use]
    pub const fn with_limits(max_bytes: u64, max_history: usize) -> Self {
        Self {
            owner: None,
            epoch: 0,
            next_serial: 0,
            entries: Vec::new(),
            history: Vec::new(),
            bytes: 0,
            max_bytes,
            max_history,
        }
    }

    /// Construct with a one-megabyte reference allowance and 1024 history records.
    #[must_use]
    pub const fn new() -> Self {
        Self::with_limits(1_048_576, 1024)
    }

    /// Number of live references.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.entries.len()
    }

    /// Whether the warm index has no live references.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Accounted live reference and history bytes.
    #[must_use]
    pub const fn retained_bytes(&self) -> u64 {
        self.bytes
    }

    /// Physical index header, reserved slots, copied key backing and history backing.
    /// Shared graph-owned proof payload is accounted by its graph owner.
    #[must_use]
    pub fn allocated_bytes(&self) -> u64 {
        (size_of::<Self>() as u64)
            .saturating_add(
                (self.entries.capacity() as u64).saturating_mul(size_of::<WarmEntry>() as u64),
            )
            .saturating_add(
                (self.history.capacity() as u64).saturating_mul(size_of::<WarmHistory>() as u64),
            )
            .saturating_add(
                self.entries
                    .iter()
                    .map(|entry| entry.reference.statement.capacity() as u64)
                    .fold(0_u64, u64::saturating_add),
            )
    }

    /// Number of historical evictions, bounded by the configured ceiling.
    #[must_use]
    pub const fn history_len(&self) -> usize {
        self.history.len()
    }

    /// Cumulative logical bytes removed from live references by eviction.
    /// Physical slot capacity can remain until the index is released.
    #[must_use]
    pub fn recovered_bytes(&self) -> u64 {
        self.history.iter().map(|event| event.recovered_bytes).sum()
    }

    /// Most recent evicted admission serial.
    #[must_use]
    pub fn last_evicted_serial(&self) -> Option<u64> {
        self.history.last().map(|event| event.serial)
    }

    /// Last admitted serial, which a hit never refreshes.
    #[must_use]
    pub fn last_serial(&self) -> Option<u64> {
        self.entries.last().map(|entry| entry.reference.serial)
    }

    /// Protect a live serial from eviction until it is explicitly unpinned.
    /// Caller-local search has no budget parameter and charges no logical Work.
    pub fn pin(&mut self, serial: u64) -> bool {
        if let Some(entry) = self
            .entries
            .iter_mut()
            .find(|entry| entry.reference.serial == serial)
        {
            entry.pinned = true;
            true
        } else {
            false
        }
    }

    /// Make a live serial eligible for oldest-first eviction.
    /// Caller-local search has no budget parameter and charges no logical Work.
    pub fn unpin(&mut self, serial: u64) -> bool {
        if let Some(entry) = self
            .entries
            .iter_mut()
            .find(|entry| entry.reference.serial == serial)
        {
            entry.pinned = false;
            true
        } else {
            false
        }
    }

    /// Bulk-drop this owner's index without map maintenance or logical Work.
    /// Graph judgments remain store-owned.
    pub fn release(&mut self) {
        let released = self.entries.len() as u64;
        self.entries = Vec::new();
        self.history = Vec::new();
        self.bytes = 0;
        tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
            family = "exact-cache", operation = "warm", tariff_revision = 1_u8,
            phase = "release", action = "released-references", count = released,
            unit = "records", attempt = 1_u64, outcome = "completed",
            complete = true, loss = false);
    }

    /// Bind one store and invalidate old rollback generations.
    pub(crate) fn prepare(&mut self, cas: &Cas) -> Result<(), Fault> {
        self.bind_owner(cas)?;
        if self.epoch != cas.memo_epoch || cas.memo_epoch == u64::MAX {
            self.release();
            self.epoch = cas.memo_epoch;
            tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
                family = "exact-cache", operation = "warm", tariff_revision = 1_u8,
                phase = "prepare", action = "epoch-reset", count = 1_u64,
                unit = "steps", attempt = 1_u64, outcome = "completed",
                complete = true, loss = false);
        }
        Ok(())
    }

    /// Authenticate a supplied index before key construction without traversing it.
    pub(crate) fn bind_owner(&mut self, cas: &Cas) -> Result<(), Fault> {
        if let Some(owner) = &self.owner {
            if !Arc::ptr_eq(owner, &cas.memo_owner) {
                return Err(Fault::invalid(InvalidCode::ForeignHandle, AT));
            }
        } else {
            self.owner = Some(Arc::clone(&cas.memo_owner));
        }
        Ok(())
    }

    /// Probe after one request-derived discovery tariff.
    pub(crate) fn lookup_prepaid(
        &self,
        kind: Kind,
        statement: &[u8],
        proof: Option<&[u8]>,
        root: Option<&Handle>,
        budget: &mut Budget,
        eligible: impl FnMut(&Handle, &mut Budget) -> Result<bool, Fault>,
    ) -> Result<LookupOutcome, Fault> {
        lookup_entries(
            self.entries.iter().map(|entry| &entry.reference),
            self.entries.len(),
            self.allocated_bytes(),
            kind,
            statement,
            proof,
            root,
            budget,
            eligible,
            "warm",
        )
    }

    /// Reserve after paying one query-derived retention tariff.
    pub(crate) fn reserve_prepaid(
        &mut self,
        statement: &[u8],
        budget: &Budget,
        staged_other: u64,
        payload_other: u64,
    ) -> Result<WarmProposal<'_>, Fault> {
        let before = self.allocated_bytes();
        let result = self.reserve_inner(statement, budget, staged_other, payload_other);
        let complete = result.is_ok();
        let copied = result
            .as_ref()
            .map_or(0, |proposal| proposal.statement.len() as u64);
        let planned = result
            .as_ref()
            .map_or(0, |proposal| proposal.evict_count as u64);
        let backing = result.as_ref().map_or(0, |proposal| {
            proposal.index.allocated_bytes().saturating_sub(before)
        });
        emit_reservation("warm", "key-copy", copied, "bytes", complete);
        emit_reservation("warm", "planned-victims", planned, "records", complete);
        emit_reservation("warm", "backing-growth", backing, "bytes", complete);
        result
    }

    /// Perform warm capacity checks and allocation after the caller's Work decision.
    fn reserve_inner(
        &mut self,
        statement: &[u8],
        budget: &Budget,
        staged_other: u64,
        payload_other: u64,
    ) -> Result<WarmProposal<'_>, Fault> {
        if self.next_serial == u64::MAX {
            return Err(Fault::capacity(BudgetKind::Work, AT));
        }
        let bytes = (size_of::<WarmEntry>() as u64).saturating_add(statement.len() as u64);
        let history_bytes = size_of::<WarmHistory>() as u64;
        if bytes > self.max_bytes {
            return Err(Fault::capacity(BudgetKind::PayloadBytes, AT));
        }
        let mut recovered = 0_u64;
        let mut evict_count = 0_usize;
        while self
            .bytes
            .saturating_sub(recovered)
            .saturating_add(bytes)
            .saturating_add((evict_count as u64).saturating_mul(history_bytes))
            > self.max_bytes
        {
            let Some(entry) = self
                .entries
                .iter()
                .filter(|entry| !entry.pinned)
                .nth(evict_count)
            else {
                return Err(Fault::capacity(BudgetKind::PayloadBytes, AT));
            };
            let entry = &entry.reference;
            recovered = recovered.saturating_add(
                (size_of::<WarmEntry>() as u64).saturating_add(entry.statement.len() as u64),
            );
            evict_count += 1;
        }
        if self.history.len().saturating_add(evict_count) > self.max_history {
            return Err(Fault::capacity(BudgetKind::PayloadBytes, AT));
        }
        let next = self
            .bytes
            .saturating_sub(recovered)
            .saturating_add(bytes)
            .saturating_add((evict_count as u64).saturating_mul(history_bytes));
        if next > self.max_bytes {
            return Err(Fault::capacity(BudgetKind::PayloadBytes, AT));
        }
        budget.check(BudgetKind::PayloadBytes, next, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        let held = self
            .allocated_bytes()
            .checked_add(statement.len() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let (entry_backing, entry_growth) =
            growth_backing::<WarmEntry>(self.entries.len(), self.entries.capacity(), 1)?;
        let (history_backing, history_growth) = growth_backing::<WarmHistory>(
            self.history.len(),
            self.history.capacity(),
            evict_count,
        )?;
        let entry_peak = held
            .checked_add(entry_backing)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let history_peak = held
            .checked_add(entry_growth)
            .and_then(|bytes| bytes.checked_add(history_backing))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let after = held
            .checked_add(entry_growth)
            .and_then(|bytes| bytes.checked_add(history_growth))
            .ok_or_else(|| Fault::capacity(BudgetKind::PayloadBytes, AT))?;
        let staged_peak = storage_sum(&[entry_peak.max(history_peak), staged_other])?;
        let payload = storage_sum(&[after, payload_other])?;
        budget.check(BudgetKind::StagedPayloadBytes, staged_peak, AT)?;
        budget.check(BudgetKind::PayloadBytes, payload, AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(statement.len())
            .map_err(|_| Fault::allocation(AT))?;
        key.extend_from_slice(statement);
        self.entries
            .try_reserve_exact(1)
            .map_err(|_| Fault::allocation(AT))?;
        self.history
            .try_reserve_exact(evict_count)
            .map_err(|_| Fault::allocation(AT))?;
        Ok(WarmProposal {
            index: self,
            statement: key,
            bytes,
            evict_count,
        })
    }

    #[cfg(test)]
    pub(crate) fn seed_unrelated(
        &mut self,
        cas: &Cas,
        judgment: &Handle,
        count: u8,
    ) -> Result<(), Fault> {
        self.prepare(cas)?;
        self.entries
            .try_reserve_exact(count as usize)
            .map_err(|_| Fault::allocation(AT))?;
        for index in 0..count {
            let statement = vec![index; (index as usize % 3) + 1];
            self.bytes = self
                .bytes
                .saturating_add(size_of::<WarmEntry>() as u64 + statement.len() as u64);
            self.entries.push(WarmEntry {
                reference: Entry {
                    kind: if index % 2 == 0 {
                        Kind::Root
                    } else {
                        Kind::Substitution
                    },
                    statement,
                    proof: Arc::from([0_u8, 0_u8]),
                    root: None,
                    judgment: judgment.clone(),
                    serial: self.next_serial,
                },
                pinned: false,
            });
            self.next_serial += 1;
        }
        Ok(())
    }

    /// Replace the first warm reference with a different graph identity for a control.
    /// # Panics
    /// Panics only if the focused fixture has no warm reference.
    #[cfg(test)]
    pub(crate) fn replace_first_judgment_for_test(&mut self, judgment: Handle) {
        self.entries[0].reference.judgment = judgment;
    }

    /// Place an invalid same-key reference before the admitted warm proof.
    /// # Panics
    /// Panics only if the focused fixture has no previously admitted warm entry.
    #[cfg(test)]
    pub(crate) fn prepend_candidate_for_test(&mut self, judgment: Handle) {
        let mut candidate = self
            .entries
            .first()
            .expect("admitted warm entry")
            .reference
            .clone();
        candidate.judgment = judgment;
        candidate.serial = 0;
        for entry in &mut self.entries {
            entry.reference.serial += 1;
        }
        self.bytes = self
            .bytes
            .saturating_add(size_of::<WarmEntry>() as u64 + candidate.statement.len() as u64);
        self.entries.insert(
            0,
            WarmEntry {
                reference: candidate,
                pinned: false,
            },
        );
        self.next_serial += 1;
    }

    #[cfg(test)]
    pub(crate) const fn saturate_serial_for_test(&mut self) {
        self.next_serial = u64::MAX;
    }

    #[cfg(test)]
    pub(crate) fn pinned_for_test(&self, serial: u64) -> bool {
        self.entries
            .iter()
            .any(|entry| entry.reference.serial == serial && entry.pinned)
    }
}

impl Default for ExactWarmIndex {
    fn default() -> Self {
        Self::new()
    }
}

/// Optional ordered index for one live mutable CAS and rollback generation.
#[derive(Debug, Default)]
pub struct ExactCacheSession {
    /// Store identity bound at first use.
    owner: Option<Arc<()>>,
    /// Rollback generation for these references.
    epoch: u64,
    /// Next stable admission serial.
    next_serial: u64,
    /// Lazily allocated ordered references.
    entries: Option<Vec<Entry>>,
    /// Accounted local reference and key bytes.
    bytes: u64,
}

impl ExactCacheSession {
    /// Construct an empty caller-held index without changing the CAS store.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of live, ordered local references.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.as_ref().map_or(0, Vec::len)
    }

    /// Whether the index contains no references.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Accounted local reference and complete-key residence.
    #[must_use]
    pub const fn retained_bytes(&self) -> u64 {
        self.bytes
    }

    /// Physical index header, reserved slots and copied complete-key backing.
    /// Shared graph-owned proof payload is accounted by its graph owner.
    #[must_use]
    pub fn allocated_bytes(&self) -> u64 {
        (size_of::<Self>() as u64)
            .saturating_add(self.entries.as_ref().map_or(0, |entries| {
                (entries.capacity() as u64).saturating_mul(size_of::<Entry>() as u64)
            }))
            .saturating_add(
                self.entries
                    .iter()
                    .flat_map(|entries| entries.iter())
                    .map(|entry| entry.statement.capacity() as u64)
                    .fold(0_u64, u64::saturating_add),
            )
    }

    /// Refuse a foreign owner and clear references after a rollback namespace change.
    pub(crate) fn prepare(&mut self, cas: &Cas) -> Result<(), Fault> {
        self.bind_owner(cas)?;
        if self.epoch != cas.memo_epoch || cas.memo_epoch == u64::MAX {
            self.entries = None;
            self.bytes = 0;
            self.epoch = cas.memo_epoch;
            tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
                family = "exact-cache", operation = "session", tariff_revision = 1_u8,
                phase = "prepare", action = "epoch-reset", count = 1_u64,
                unit = "steps", attempt = 1_u64, outcome = "completed",
                complete = true, loss = false);
        }
        Ok(())
    }

    /// Authenticate a supplied index before key construction without traversing it.
    pub(crate) fn bind_owner(&mut self, cas: &Cas) -> Result<(), Fault> {
        if let Some(owner) = &self.owner {
            if !Arc::ptr_eq(owner, &cas.memo_owner) {
                return Err(Fault::invalid(InvalidCode::ForeignHandle, AT));
            }
        } else {
            self.owner = Some(Arc::clone(&cas.memo_owner));
        }
        Ok(())
    }

    /// Probe after one request-derived discovery tariff.
    pub(crate) fn lookup_prepaid(
        &self,
        kind: Kind,
        statement: &[u8],
        proof: Option<&[u8]>,
        root: Option<&Handle>,
        budget: &mut Budget,
        eligible: impl FnMut(&Handle, &mut Budget) -> Result<bool, Fault>,
    ) -> Result<LookupOutcome, Fault> {
        lookup_entries(
            self.entries.iter().flat_map(|entries| entries.iter()),
            self.len(),
            self.allocated_bytes(),
            kind,
            statement,
            proof,
            root,
            budget,
            eligible,
            "session",
        )
    }

    /// Share the graph-owned proof reference for a previously authenticated session hit.
    pub(crate) fn proof_for(&self, judgment: &Handle) -> Option<Arc<[u8]>> {
        self.entries
            .as_ref()?
            .iter()
            .find(|entry| &entry.judgment == judgment)
            .map(|entry| Arc::clone(&entry.proof))
    }

    /// Reserve after paying one query-derived retention tariff.
    pub(crate) fn reserve_prepaid(
        &mut self,
        statement: &[u8],
        budget: &Budget,
        staged_other: u64,
        payload_other: u64,
    ) -> Result<Proposal, Fault> {
        let before = self.allocated_bytes();
        let result = self.reserve_inner(statement, budget, staged_other, payload_other);
        let complete = result.is_ok();
        let copied = result
            .as_ref()
            .map_or(0, |proposal| proposal.statement.len() as u64);
        let backing = self.allocated_bytes().saturating_sub(before);
        emit_reservation("session", "key-copy", copied, "bytes", complete);
        emit_reservation("session", "backing-growth", backing, "bytes", complete);
        result
    }

    /// Perform session capacity checks and allocation after the caller's Work decision.
    fn reserve_inner(
        &mut self,
        statement: &[u8],
        budget: &Budget,
        staged_other: u64,
        payload_other: u64,
    ) -> Result<Proposal, Fault> {
        if self.next_serial == u64::MAX {
            return Err(Fault::capacity(BudgetKind::Work, AT));
        }
        let added = size_of::<Entry>() as u64 + statement.len() as u64;
        let next = self.bytes.saturating_add(added);
        budget.check(BudgetKind::PayloadBytes, next, AT)?;
        budget.check(BudgetKind::OutputBytes, added, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, added, AT)?;
        let (entry_len, entry_capacity) = self
            .entries
            .as_ref()
            .map_or((0, 0), |entries| (entries.len(), entries.capacity()));
        let (new_backing, growth) = growth_backing::<Entry>(entry_len, entry_capacity, 1)?;
        let held = self
            .allocated_bytes()
            .checked_add(statement.len() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let peak = held
            .checked_add(new_backing)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let after = held
            .checked_add(growth)
            .ok_or_else(|| Fault::capacity(BudgetKind::PayloadBytes, AT))?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            storage_sum(&[peak, staged_other])?,
            AT,
        )?;
        budget.check(
            BudgetKind::PayloadBytes,
            storage_sum(&[after, payload_other])?,
            AT,
        )?;
        let mut key = Vec::new();
        key.try_reserve_exact(statement.len())
            .map_err(|_| Fault::allocation(AT))?;
        key.extend_from_slice(statement);
        self.entries
            .get_or_insert_with(Vec::new)
            .try_reserve_exact(1)
            .map_err(|_| Fault::allocation(AT))?;
        Ok(Proposal {
            statement: key,
            bytes: added,
        })
    }

    /// Insert a pre-reserved reference after successful graph publication.
    pub(crate) fn admit(
        &mut self,
        kind: Kind,
        proposal: Proposal,
        proof: Arc<[u8]>,
        root: Option<Handle>,
        judgment: Handle,
    ) {
        self.entries.get_or_insert_with(Vec::new).push(Entry {
            kind,
            statement: proposal.statement,
            proof,
            root,
            judgment,
            serial: self.next_serial,
        });
        self.next_serial += 1;
        self.bytes = self.bytes.saturating_add(proposal.bytes);
        tracing::event!(name: "nrz.cache.retention", target: "nrz::work", tracing::Level::TRACE,
            family = "exact-cache", operation = "session", tariff_revision = 1_u8,
            phase = "publication", action = "admitted-reference", count = 1_u64,
            unit = "records", attempt = 1_u64, outcome = "completed", complete = true, loss = false);
    }

    /// Admission order is stable and never refreshed by a hit.
    #[must_use]
    pub fn last_serial(&self) -> Option<u64> {
        self.entries
            .as_ref()
            .and_then(|entries| entries.last())
            .map(|entry| entry.serial)
    }

    /// Add unrelated entries for the lookup and admission locality control.
    #[cfg(test)]
    pub(crate) fn seed_unrelated(
        &mut self,
        cas: &Cas,
        judgment: &Handle,
        count: u8,
    ) -> Result<(), Fault> {
        self.prepare(cas)?;
        let entries = self.entries.get_or_insert_with(Vec::new);
        entries
            .try_reserve_exact(count as usize)
            .map_err(|_| Fault::allocation(AT))?;
        for index in 0..count {
            let substitution = index % 2 != 0;
            let statement = vec![index; if substitution { 256 } else { 1 }];
            let bytes = size_of::<Entry>() as u64 + statement.len() as u64;
            entries.push(Entry {
                kind: if substitution {
                    Kind::Substitution
                } else {
                    Kind::Root
                },
                statement,
                proof: Arc::from([0_u8, 0_u8]),
                root: None,
                judgment: judgment.clone(),
                serial: self.next_serial,
            });
            self.next_serial += 1;
            self.bytes = self.bytes.saturating_add(bytes);
        }
        Ok(())
    }

    /// Place an independently ordered invalid candidate before one admitted proof.
    /// # Panics
    /// Panics only if the focused fixture has no previously admitted entry.
    #[cfg(test)]
    pub(crate) fn prepend_candidate_for_test(&mut self, judgment: Handle) {
        let entries = self.entries.as_mut().expect("admitted cache entry");
        let mut candidate = entries[0].clone();
        candidate.judgment = judgment;
        candidate.serial = 0;
        for entry in entries.iter_mut() {
            entry.serial += 1;
        }
        entries.insert(0, candidate);
        self.next_serial += 1;
        self.bytes = self
            .bytes
            .saturating_add(size_of::<Entry>() as u64 + entries[0].statement.len() as u64);
    }
}

/// Candidate-only queries may reject a retained proof without spending caller Work.
/// A Work refusal is the caller's refusal and cannot be hidden by another candidate.
enum CandidateEligibility {
    /// The candidate's checked claim and active limits permit selection.
    Eligible,
    /// The candidate is skipped, retaining an active-limit refusal when present.
    Ineligible(ProbeReason, Option<Fault>),
}

/// Count one lookup's visits and dispositions.
#[derive(Default)]
struct LookupCounts {
    /// Ordered entries inspected before selection or refusal.
    probes: u64,
    /// Statement bytes submitted to complete comparison.
    statement_bytes: u64,
    /// Proof bytes submitted to complete comparison.
    proof_bytes: u64,
    /// Candidate semantic authentication attempts.
    eligibility: u64,
    /// Selected references.
    selected: u64,
    /// Ordered counts for the seven semantic probe dispositions.
    dispositions: [u64; 7],
}

/// Compare a complete key while counting bytes actually inspected.
fn same_bytes(left: &[u8], right: &[u8], compared: &mut u64) -> bool {
    if left.len() != right.len() {
        return false;
    }
    for (a, b) in left.iter().zip(right) {
        *compared = compared.saturating_add(1);
        if a != b {
            return false;
        }
    }
    true
}

/// Emit one bounded summary per lookup category, including refused prefixes.
fn emit_lookup(tier: &'static str, kind: Kind, counts: &LookupCounts, complete: bool) {
    for (action, count, unit) in [
        ("candidate-probes", counts.probes, "records"),
        ("statement-comparison", counts.statement_bytes, "bytes"),
        ("proof-comparison", counts.proof_bytes, "bytes"),
        ("eligibility", counts.eligibility, "handles"),
        ("selected", counts.selected, "handles"),
    ] {
        tracing::event!(name: "nrz.cache.lookup", target: "nrz::work", tracing::Level::TRACE,
            family = "exact-cache", operation = tier, kind = ?kind,
            tariff_revision = 1_u8, phase = "lookup",
            action, count, unit, attempt = 1_u64,
            outcome = if complete { "completed" } else { "refused" },
            complete, loss = count == u64::MAX);
    }
    for (action, count) in [
        ("reason-kind", counts.dispositions[0]),
        ("reason-statement", counts.dispositions[1]),
        ("reason-proof", counts.dispositions[2]),
        ("reason-root", counts.dispositions[3]),
        ("reason-claim", counts.dispositions[4]),
        ("reason-refused", counts.dispositions[5]),
        ("reason-selected", counts.dispositions[6]),
    ] {
        tracing::event!(name: "nrz.cache.lookup", target: "nrz::work", tracing::Level::TRACE,
            family = "exact-cache", operation = tier, kind = ?kind,
            tariff_revision = 1_u8, phase = "disposition",
            action, count, unit = "records", attempt = 1_u64,
            outcome = if complete { "completed" } else { "refused" },
            complete, loss = count == u64::MAX);
    }
}

/// Scan one immutable index view after one request-derived discovery debit.
#[expect(
    clippy::too_many_arguments,
    reason = "the lookup inputs have distinct owners and meanings"
)]
fn lookup_entries<'a>(
    entries: impl Iterator<Item = &'a Entry>,
    count: usize,
    retained: u64,
    kind: Kind,
    statement: &[u8],
    proof: Option<&[u8]>,
    root: Option<&Handle>,
    budget: &mut Budget,
    mut eligible: impl FnMut(&Handle, &mut Budget) -> Result<bool, Fault>,
    tier: &'static str,
) -> Result<LookupOutcome, Fault> {
    let mut counts = LookupCounts::default();
    let result = (|| {
        let mut probes = probe_records(count, retained, budget)?;
        let mut first_refusal = None;
        for entry in entries {
            counts.probes = counts.probes.saturating_add(1);
            let reason = if entry.kind == kind {
                if !same_bytes(&entry.statement, statement, &mut counts.statement_bytes) {
                    ProbeReason::Statement
                } else if proof.is_some_and(|bytes| {
                    entry
                        .proof
                        .get(2..)
                        .is_none_or(|stored| !same_bytes(stored, bytes, &mut counts.proof_bytes))
                }) {
                    ProbeReason::Proof
                } else if entry.root.as_ref() != root {
                    ProbeReason::Root
                } else {
                    counts.eligibility = counts.eligibility.saturating_add(1);
                    match candidate_eligible(&entry.judgment, budget, &mut eligible)? {
                        CandidateEligibility::Eligible => ProbeReason::Selected,
                        CandidateEligibility::Ineligible(reason, refusal) => {
                            if first_refusal.is_none() {
                                first_refusal = refusal;
                            }
                            reason
                        }
                    }
                }
            } else {
                ProbeReason::Kind
            };
            probes.push(ProbeRecord {
                serial: entry.serial,
                kind: entry.kind,
                judgment_serial: entry.judgment.logical_id().serial,
                reason,
            });
            let reason_index = match reason {
                ProbeReason::Kind => 0,
                ProbeReason::Statement => 1,
                ProbeReason::Proof => 2,
                ProbeReason::Root => 3,
                ProbeReason::Claim => 4,
                ProbeReason::Refused(_) => 5,
                ProbeReason::Selected => 6,
            };
            counts.dispositions[reason_index] = counts.dispositions[reason_index].saturating_add(1);
            if reason == ProbeReason::Selected {
                counts.selected = counts.selected.saturating_add(1);
                return Ok(LookupOutcome {
                    selected: Some(entry.judgment.clone()),
                    first_refusal,
                    probes,
                });
            }
        }
        Ok(LookupOutcome {
            selected: None,
            first_refusal,
            probes,
        })
    })();
    emit_lookup(tier, kind, &counts, result.is_ok());
    result
}

/// Interpret one bounded candidate query without treating a Work refusal as ineligibility.
fn candidate_eligible(
    judgment: &Handle,
    budget: &mut Budget,
    eligible: &mut impl FnMut(&Handle, &mut Budget) -> Result<bool, Fault>,
) -> Result<CandidateEligibility, Fault> {
    let query =
        budget.with_prepaid_work_at_limit(0, u64::MAX, AT, |budget| eligible(judgment, budget));
    match query {
        Ok(true) => Ok(CandidateEligibility::Eligible),
        Ok(false) => Ok(CandidateEligibility::Ineligible(ProbeReason::Claim, None)),
        Err(fault) => match fault.kind {
            FaultKind::Invalid(_) => Ok(CandidateEligibility::Ineligible(
                ProbeReason::Refused(fault.kind),
                None,
            )),
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            } => Err(fault),
            FaultKind::Exhausted { .. } => Ok(CandidateEligibility::Ineligible(
                ProbeReason::Refused(fault.kind),
                Some(fault),
            )),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::graph::{LogicalId, VertexKind};

    /// Discovery and each retention pay one entry before their checked remainder.
    #[test]
    fn measured_cache_tariff_boundaries() -> Result<(), Fault> {
        let originals = OriginalMeasure {
            vertices: 24,
            incidences: 72,
            rational_bits: 5,
        };
        let expected = 1 + 24 + 72 + 5;
        let mut exact = Budget::new(Limits {
            work: expected,
            ..Limits::default()
        })?;
        let query = discover("root", &mut exact, |_| Ok((originals, 0)))?;
        assert_eq!(exact.usage().work, expected);
        let mut short = Budget::new(Limits {
            work: expected - 1,
            ..Limits::default()
        })?;
        assert!(discover("root", &mut short, |_| Ok((originals, 0))).is_err());
        assert_eq!(short.usage().work, 1);
        let mut retained = Budget::new(Limits {
            work: expected,
            ..Limits::default()
        })?;
        query.retain("session", &mut retained)?;
        assert_eq!(retained.usage().work, expected);
        let mut refusal = Budget::new(Limits {
            work: expected - 1,
            ..Limits::default()
        })?;
        assert!(query.retain("warm", &mut refusal).is_err());
        assert_eq!(refusal.usage().work, 1);
        let mut prior = Budget::new(Limits {
            work: expected + 7,
            ..Limits::default()
        })?;
        prior.work(7, AT)?;
        query.retain("warm", &mut prior)?;
        assert_eq!(prior.usage().work, expected + 7);
        let overflow = CacheMeasure {
            originals: OriginalMeasure {
                vertices: u64::MAX,
                ..OriginalMeasure::default()
            },
            proof_bytes: 1,
        };
        assert!(overflow.remainder().is_err());
        Ok(())
    }

    /// ´test:unit:exact-cache-candidate-query-work-locality´
    #[test]
    fn candidate_query_work_locality() -> Result<(), Fault> {
        let cas = Cas::new(Limits::default())?;
        let entry = |serial| Entry {
            kind: Kind::Root,
            statement: vec![7],
            proof: Arc::from([0_u8, 0_u8]),
            root: None,
            judgment: cas.handle(LogicalId {
                kind: VertexKind::AnonymousLemma,
                serial,
            }),
            serial,
        };
        let query = |judgment: &Handle, budget: &mut Budget| {
            budget.work(1, AT)?;
            Ok(judgment.logical_id().serial == 3)
        };

        let clean_session = ExactCacheSession {
            entries: Some(vec![entry(3)]),
            ..ExactCacheSession::new()
        };
        let stale_session = ExactCacheSession {
            entries: Some((0..4).map(&entry).collect()),
            ..ExactCacheSession::new()
        };
        let mut clean = Budget::new(Limits::default())?;
        let hit = clean_session.lookup_prepaid(Kind::Root, &[7], None, None, &mut clean, query)?;
        assert!(hit.selected.is_some());
        let mut stale = Budget::new(Limits::default())?;
        let hit = stale_session.lookup_prepaid(Kind::Root, &[7], None, None, &mut stale, query)?;
        assert!(hit.selected.is_some());
        assert_eq!(stale.usage().work, clean.usage().work);
        assert_eq!(hit.probes.len(), 4);
        assert!(
            hit.probes[..3]
                .iter()
                .all(|probe| probe.reason == ProbeReason::Claim)
        );
        assert_eq!(hit.probes[3].reason, ProbeReason::Selected);

        let clean_warm = ExactWarmIndex {
            entries: vec![WarmEntry {
                reference: entry(3),
                pinned: false,
            }],
            ..ExactWarmIndex::new()
        };
        let stale_warm = ExactWarmIndex {
            entries: (0..4)
                .map(|serial| WarmEntry {
                    reference: entry(serial),
                    pinned: false,
                })
                .collect(),
            ..ExactWarmIndex::new()
        };
        let mut clean = Budget::new(Limits::default())?;
        let hit = clean_warm.lookup_prepaid(Kind::Root, &[7], None, None, &mut clean, query)?;
        assert!(hit.selected.is_some());
        let mut stale = Budget::new(Limits::default())?;
        let hit = stale_warm.lookup_prepaid(Kind::Root, &[7], None, None, &mut stale, query)?;
        assert!(hit.selected.is_some());
        assert_eq!(stale.usage().work, clean.usage().work);
        assert_eq!(hit.probes.len(), 4);
        assert!(
            hit.probes[..3]
                .iter()
                .all(|probe| probe.reason == ProbeReason::Claim)
        );
        assert_eq!(hit.probes[3].reason, ProbeReason::Selected);
        Ok(())
    }

    /// Entry and key backing must fit together before either index allocates.
    /// ´test:unit:exact-cache-index-physical-admission-peaks´
    /// # Panics
    /// Panics only if the focused allocation boundary unexpectedly succeeds.
    #[test]
    fn index_physical_admission_peaks() -> Result<(), Fault> {
        assert_eq!(size_of::<ExactWarmIndex>(), 96);
        assert_eq!(size_of::<WarmEntry>(), 112);
        assert_eq!(size_of::<WarmHistory>(), 16);
        let statement = [7_u8; 7];
        let mut session = ExactCacheSession::new();
        let session_peak =
            session.allocated_bytes() + statement.len() as u64 + size_of::<Entry>() as u64;
        let short = Budget::new(Limits {
            staged_payload_bytes: session_peak - 1,
            ..Limits::default()
        })?;
        let fault = session
            .reserve_prepaid(&statement, &short, 0, 0)
            .expect_err("one below session allocation peak");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        assert_eq!(short.usage().work, 0);
        assert!(session.is_empty());
        let exact = Budget::new(Limits {
            staged_payload_bytes: session_peak,
            ..Limits::default()
        })?;
        session.reserve_prepaid(&statement, &exact, 0, 0)?;

        let mut session = ExactCacheSession::new();
        let short_payload = Budget::new(Limits {
            payload_bytes: session_peak - 1,
            ..Limits::default()
        })?;
        let fault = session
            .reserve_prepaid(&statement, &short_payload, 0, 0)
            .expect_err("one below session physical residence");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::PayloadBytes,
                ..
            }
        ));
        assert!(session.is_empty());
        let exact_payload = Budget::new(Limits {
            payload_bytes: session_peak,
            ..Limits::default()
        })?;
        session.reserve_prepaid(&statement, &exact_payload, 0, 0)?;

        let mut warm = ExactWarmIndex::with_limits(1_000, 1);
        let warm_peak =
            warm.allocated_bytes() + statement.len() as u64 + size_of::<WarmEntry>() as u64;
        let short = Budget::new(Limits {
            staged_payload_bytes: warm_peak - 1,
            ..Limits::default()
        })?;
        let fault = warm
            .reserve_prepaid(&statement, &short, 0, 0)
            .expect_err("one below warm allocation peak");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        assert_eq!(short.usage().work, 0);
        assert!(warm.is_empty());
        let exact = Budget::new(Limits {
            staged_payload_bytes: warm_peak,
            ..Limits::default()
        })?;
        warm.reserve_prepaid(&statement, &exact, 0, 0)?;
        Ok(())
    }

    /// An active output ceiling rejects the first proof without changing discovery Work.
    /// ´test:unit:exact-cache-first-eligible-under-caller-ceiling´
    /// # Panics
    /// Panics only if the focused fixture lacks its entries or expected refusal.
    #[expect(
        clippy::too_many_lines,
        reason = "the successful and refusing views share one fixture"
    )]
    #[test]
    fn first_eligible_under_caller_ceiling() -> Result<(), Fault> {
        let cas = Cas::new(Limits::default())?;
        let entries: Vec<_> = (0..2)
            .map(|serial| Entry {
                kind: Kind::Root,
                statement: vec![7],
                proof: Arc::from([0_u8, 0_u8]),
                root: None,
                judgment: cas.handle(LogicalId {
                    kind: VertexKind::AnonymousLemma,
                    serial,
                }),
                serial,
            })
            .collect();
        let mut session = ExactCacheSession {
            entries: Some(entries),
            ..ExactCacheSession::new()
        };
        let mut budget = Budget::new(Limits {
            output_bytes: 7,
            ..Limits::default()
        })?;
        let selected = session.lookup_prepaid(
            Kind::Root,
            &[7],
            None,
            None,
            &mut budget,
            |judgment, budget| {
                let needed = if judgment.logical_id().serial == 0 {
                    8
                } else {
                    7
                };
                budget.check(BudgetKind::OutputBytes, needed, AT)?;
                Ok(true)
            },
        )?;
        assert_eq!(
            selected.selected.map(|handle| handle.logical_id().serial),
            Some(1)
        );
        assert!(matches!(
            selected.first_refusal.map(|fault| fault.kind),
            Some(FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes,
                ..
            })
        ));
        assert_eq!(budget.usage().work, 0);
        assert_eq!(selected.probes.len(), 2);
        assert_eq!(selected.probes[0].serial, 0);
        assert_eq!(selected.probes[0].judgment_serial, 0);
        assert!(matches!(
            selected.probes[0].reason,
            ProbeReason::Refused(FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes,
                ..
            })
        ));
        assert_eq!(selected.probes[1].reason, ProbeReason::Selected);

        let probe_peak =
            session.allocated_bytes() + (session.len() * size_of::<ProbeRecord>()) as u64;
        let mut short_probe = Budget::new(Limits {
            staged_payload_bytes: probe_peak - 1,
            ..Limits::default()
        })?;
        let fault = session
            .lookup_prepaid(Kind::Root, &[7], None, None, &mut short_probe, |_, _| {
                panic!("probe capacity must refuse before candidate inspection")
            })
            .expect_err("one below the probe peak");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        assert_eq!(short_probe.usage().work, 0);

        session.entries.as_mut().expect("fixture entries").pop();
        let mut refused = Budget::new(Limits {
            output_bytes: 7,
            ..Limits::default()
        })?;
        refused.work(3, AT)?;
        let outcome =
            session.lookup_prepaid(Kind::Root, &[7], None, None, &mut refused, |_, budget| {
                budget.check(BudgetKind::OutputBytes, 8, AT)?;
                Ok(true)
            })?;
        assert!(outcome.selected.is_none());
        let fault = outcome
            .first_refusal
            .expect("the sole proof exceeds the caller ceiling");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes,
                ..
            }
        ));
        assert_eq!(refused.usage().work, 3);
        Ok(())
    }
}
