// SPDX-License-Identifier: AGPL-3.0-only
//! Every citing ledger reserves store-owned records beside its later scratch.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::AT;
use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, Location};
use crate::graph::{Cas, size};

/// Declared logical metadata allowance per registration; physical `BTreeMap` backing
/// is bounded separately by the configured finite registration count.
const REGISTRATION_BYTES: u64 = 128;

/// The stored owner keeps its identity alive while this reservation is present.
#[derive(Debug)]
struct Registration {
    /// Strong identity keeps the owner address distinct while registered.
    owner: Arc<()>,
    /// Complete retained judgment payload for this owner.
    bytes: u64,
}

/// Conservative reservations survive later operations on the same cumulative ledger.
#[derive(Debug, Default)]
pub(crate) struct Accounting {
    /// The owner address selects one candidate; strong identity authenticates it.
    entries: BTreeMap<usize, Registration>,
    /// Complete retained judgments and their ledger registration metadata.
    pub(crate) bytes: u64,
}

impl Accounting {
    /// Use an owner address only to select a candidate for full authentication.
    fn key(owner: &Arc<()>) -> usize {
        Arc::as_ptr(owner) as usize
    }

    /// Authenticate the selected strong owner in this ledger's table.
    fn registration(&self, owner: &Arc<()>) -> Option<(usize, u64)> {
        let key = Self::key(owner);
        let entry = self.entries.get(&key)?;
        if !Arc::ptr_eq(&entry.owner, owner) {
            return None;
        }
        Some((key, entry.bytes))
    }

    /// Remember the earlier reservation before an atomic receipt attempt.
    pub(crate) fn snapshot(&self, owner: &Arc<()>) -> Option<u64> {
        self.registration(owner).map(|(_, bytes)| bytes)
    }

    /// Restore only this store's earlier reservation without revising spent Work.
    pub(crate) fn restore(&mut self, owner: &Arc<()>, bytes: Option<u64>) {
        self.forget(owner);
        if let Some(bytes) = bytes {
            self.insert(owner, bytes);
        }
    }

    /// Install the strong owner identity and complete logical reservation.
    fn insert(&mut self, owner: &Arc<()>, bytes: u64) {
        self.entries.insert(
            Self::key(owner),
            Registration {
                owner: Arc::clone(owner),
                bytes,
            },
        );
        self.bytes = self
            .bytes
            .saturating_add(bytes)
            .saturating_add(REGISTRATION_BYTES);
    }

    /// Rollback releases storage reservations without refunding any consumed Work.
    pub(crate) fn forget(&mut self, owner: &Arc<()>) {
        if let Some((key, bytes)) = self.registration(owner) {
            self.entries.remove(&key);
            self.bytes -= bytes.saturating_add(REGISTRATION_BYTES);
        }
    }
}

impl Budget {
    /// One bounded registration or refresh visit, including absent and empty owners.
    pub(crate) fn refresh_judgment_reservation(
        &mut self,
        owner: &Arc<()>,
        bytes: u64,
        at: Location,
    ) -> Result<(), Fault> {
        self.work(1, at)?;
        self.refresh_judgment_reservation_prepaid(owner, bytes, at)
    }

    /// The owning overlap scope has already paid for this visit.
    pub(crate) fn refresh_judgment_reservation_prepaid(
        &mut self,
        owner: &Arc<()>,
        bytes: u64,
        at: Location,
    ) -> Result<(), Fault> {
        if let Some((key, old)) = self.checked_records.registration(owner) {
            self.check(
                BudgetKind::StagedPayloadBytes,
                bytes.saturating_sub(old),
                at,
            )?;
            self.checked_records
                .entries
                .get_mut(&key)
                .expect("authenticated registration")
                .bytes = bytes;
            self.checked_records.bytes = self
                .checked_records
                .bytes
                .saturating_sub(old)
                .saturating_add(bytes);
            return Ok(());
        }
        self.check(
            BudgetKind::StagedPayloadBytes,
            bytes.saturating_add(REGISTRATION_BYTES),
            at,
        )?;
        self.check(
            BudgetKind::Vertices,
            size(self.checked_records.entries.len().saturating_add(1), at)?,
            at,
        )?;
        self.checked_records.insert(owner, bytes);
        Ok(())
    }
}

/// Reserve the complete current store retention, including all previous citing stores.
pub(super) fn retain(cas: &Cas, bytes: u64, budget: &mut Budget) -> Result<(), Fault> {
    budget.refresh_judgment_reservation(&cas.memo_owner, bytes, AT)
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use super::{Accounting, REGISTRATION_BYTES};
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::error::{FaultKind, Location};

    /// Separate ledgers and owners have separate tables; restore distinguishes empty from absent.
    #[test]
    fn owner_identity_and_restore_states() {
        let owner = Arc::new(());
        let other = Arc::new(());
        let mut ledger = Accounting::default();
        let mut separate = Accounting::default();
        ledger.insert(&owner, 8);
        let key = Accounting::key(&owner);
        separate.insert(&owner, 4);
        ledger.insert(&other, 6);
        assert_eq!(ledger.registration(&owner), Some((key, 8)));
        assert_eq!(separate.registration(&owner), Some((key, 4)));
        assert_eq!(ledger.snapshot(&other), Some(6));
        ledger.restore(&owner, Some(0));
        assert_eq!(ledger.snapshot(&owner), Some(0));
        assert_eq!(ledger.snapshot(&other), Some(6));
        assert_eq!(separate.snapshot(&owner), Some(4));
        ledger.forget(&owner);
        assert_eq!(ledger.snapshot(&owner), None);
        ledger.restore(&owner, None);
        assert_eq!(ledger.snapshot(&owner), None);
        ledger.insert(&owner, 5);
        assert_eq!(ledger.snapshot(&owner), Some(5));
        assert_eq!(separate.snapshot(&owner), Some(4));
    }

    /// Other owners do not change this owner's register or refresh Work.
    #[test]
    fn owner_visits_are_local_and_empty_is_registered() {
        let at = Location::new("owner registration control");
        for unrelated in [0, 12] {
            let mut budget = Budget::new(Limits::default()).expect("ledger");
            let owners: Vec<_> = (0..unrelated).map(|_| Arc::new(())).collect();
            for owner in &owners {
                budget
                    .refresh_judgment_reservation(owner, 7, at)
                    .expect("unrelated owner");
            }
            let owner = Arc::new(());
            let before = budget.usage().work;
            budget
                .refresh_judgment_reservation(&owner, 0, at)
                .expect("empty registration");
            assert_eq!(budget.usage().work - before, 1);
            assert_eq!(budget.checked_records.snapshot(&owner), Some(0));
            assert_eq!(
                budget.checked_records.bytes,
                unrelated * (7 + REGISTRATION_BYTES) + REGISTRATION_BYTES
            );
            let before = budget.usage().work;
            budget
                .refresh_judgment_reservation(&owner, 11, at)
                .expect("owner refresh");
            assert_eq!(budget.usage().work - before, 1);
            assert_eq!(
                budget.checked_records.bytes,
                unrelated * (7 + REGISTRATION_BYTES) + 11 + REGISTRATION_BYTES
            );
            budget.checked_records.forget(&owner);
            assert_eq!(
                budget.checked_records.bytes,
                unrelated * (7 + REGISTRATION_BYTES)
            );
        }
    }

    /// A late storage refusal spends the visit and preserves all prior reservations.
    #[test]
    fn late_refusal_preserves_owners_and_work() {
        let at = Location::new("owner registration control");
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: 260,
            ..Limits::default()
        })
        .expect("ledger");
        let first = Arc::new(());
        let second = Arc::new(());
        budget
            .refresh_judgment_reservation(&first, 7, at)
            .expect("first owner");
        let fault = budget
            .refresh_judgment_reservation(&second, 7, at)
            .expect_err("two owners exceed the ledger limit");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        assert_eq!(budget.usage().work, 2);
        assert_eq!(budget.checked_records.bytes, 7 + REGISTRATION_BYTES);
        assert_eq!(budget.checked_records.snapshot(&first), Some(7));
        assert_eq!(budget.checked_records.snapshot(&second), None);
    }
}
