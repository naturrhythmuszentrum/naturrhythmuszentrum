// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded serialized scans preserve conservative debits and local delivery obligations.

use super::{
    ExecutionAccount, LoanError, charge,
    registry::{
        AbsenceReason, CancellationReceipt, GeneralHeaderDebit, GeneralLoanTicket,
        GeneralProducerOutcome, GeneralState, GeneralTerminal, LoanTicket, ProducerOutcome, State,
    },
};
use crate::Heap;
use std::rc::Rc;

/// Borrow-free cursor; stale revisions restart at the next prepaid pass.
#[derive(Clone, Copy, Debug)]
pub struct ScanCursor {
    /// Exact heap scope.
    scope: u64,
    /// Registry revision after the last completed step.
    revision: u64,
    /// Reconciliation precedes root reclamation.
    reclaim: bool,
    /// Next unvisited combined slot.
    next: usize,
    /// Stable endpoint of this pass.
    end: usize,
    /// Root removal or a deferred expired LC header requires another pass.
    changed: bool,
}
/// Bounded traversal distinguishes completion from stopped or pending work.
#[derive(Debug)]
pub enum ScanOutcome {
    /// This pass is complete at one unchanged revision.
    Complete,
    /// More slots or a further reclaim pass remain.
    Pending(ScanCursor),
    /// Work stopped before the cursor's next slot was inspected.
    WorkExhausted(ScanCursor),
    /// Authentication or nonwrapping revision admission refused.
    Refused(LoanError),
}
/// Occupied owner residence is separate from reusable empty table capacity.
#[derive(Debug)]
pub enum Residence {
    /// Complete scans proved that no numerical owner remains.
    Empty {
        /// Retained empty table capacity and immutable execution-history metadata.
        retained_bytes: usize,
    },
    /// A borrower, pin, terminal delivery or unfinished traversal prevents completion.
    Pending {
        /// Managed and legacy scalar elements, absent when inventory Work was unavailable.
        elements: Option<[usize; 2]>,
        /// Complete allocation bytes, absent when inventory Work was unavailable.
        bytes: Option<usize>,
    },
}
impl Heap {
    /// Reconcile expired detached witnesses and weak pin records without upgrading them.
    pub fn reconcile_detached(
        &mut self,
        account: &mut ExecutionAccount,
        slot_allowance: usize,
        cursor: Option<ScanCursor>,
    ) -> ScanOutcome {
        self.scan(account, slot_allowance, cursor, false)
    }
    /// Reclaim registry-only bundles after every reader and evidence obligation releases.
    pub fn reclaim(
        &mut self,
        account: &mut ExecutionAccount,
        slot_allowance: usize,
        cursor: Option<ScanCursor>,
    ) -> ScanOutcome {
        self.scan(account, slot_allowance, cursor, true)
    }
    /// Deliver one reserved terminal outcome without allocating a growing replay log.
    /// # Errors
    /// Refuses foreign, stale or wrong accounts and charges the original record access.
    pub fn take_producer_outcome(
        &mut self,
        ticket: LoanTicket,
        account: &mut ExecutionAccount,
    ) -> Result<ProducerOutcome, LoanError> {
        if ticket.identity.scope != self.scope {
            return Err(LoanError::ForeignOwner);
        }
        account.authenticate(ticket.identity.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "producer delivery", |budget| {
                charge(budget, 1)
            })?;
        let group = self.loans.group(ticket.identity)?;
        if group.delivered {
            return Ok(ProducerOutcome::AlreadyDelivered);
        }
        let outcome = group.outcome;
        if matches!(outcome, ProducerOutcome::Pending) {
            return Ok(outcome);
        }
        let revision = self.loans.next_revision()?;
        if let Some(group) = self
            .loans
            .groups
            .get_mut(ticket.identity.root.slot)
            .and_then(Option::as_mut)
            .and_then(super::registry::GroupEntry::fixed_mut)
        {
            group.delivered = true;
        }
        self.loans.revision = revision;
        Ok(outcome)
    }
    /// Deliver one general terminal outcome from its exact root occupation.
    /// # Errors
    /// Refuses foreign, stale or wrong accounts and charges the original record access.
    pub fn take_general_producer_outcome(
        &mut self,
        ticket: GeneralLoanTicket,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralProducerOutcome, LoanError> {
        if ticket.identity.scope != self.scope {
            return Err(LoanError::ForeignOwner);
        }
        account.authenticate(ticket.identity.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "general producer delivery", |budget| {
                charge(budget, 1)
            })?;
        let group = self.loans.general_group(ticket.identity)?;
        if group.delivered {
            return Ok(GeneralProducerOutcome::AlreadyDelivered);
        }
        let terminal = group.outcome;
        if matches!(terminal, GeneralTerminal::Pending) {
            return Ok(GeneralProducerOutcome::Pending);
        }
        let revision = self.loans.next_revision()?;
        if let Some(group) = self
            .loans
            .groups
            .get_mut(ticket.identity.root.slot)
            .and_then(Option::as_mut)
            .and_then(super::registry::GroupEntry::general_mut)
        {
            group.delivered = true;
        }
        self.loans.revision = revision;
        Ok(match terminal {
            GeneralTerminal::Pending => GeneralProducerOutcome::Pending,
            GeneralTerminal::Published => GeneralProducerOutcome::Published(ticket),
            GeneralTerminal::Absent(reason) => GeneralProducerOutcome::Absent(ticket, reason),
        })
    }
    /// Reconciliation and reclamation must finish before zero managed residence is reported.
    /// # Errors
    /// Refuses byte overflow or a scan identity failure; Work-stopped scans remain pending.
    pub fn residence(
        &mut self,
        account: &mut ExecutionAccount,
        slot_allowance: usize,
    ) -> Result<Residence, LoanError> {
        self.residence_status(account, slot_allowance)
            .map(|(residence, _)| residence)
    }
    /// Preserve an actual original Work stop beside the existing soft pending residence report.
    pub(in crate::loan) fn residence_status(
        &mut self,
        account: &mut ExecutionAccount,
        slot_allowance: usize,
    ) -> Result<(Residence, bool), LoanError> {
        let reconciled = self.reconcile_detached(account, slot_allowance, None);
        let reclaimed = if matches!(reconciled, ScanOutcome::Complete) {
            self.reclaim(account, slot_allowance, None)
        } else {
            ScanOutcome::Pending(self.cursor(false))
        };
        let complete = matches!(reconciled, ScanOutcome::Complete)
            && matches!(reclaimed, ScanOutcome::Complete);
        if let ScanOutcome::Refused(error) = reconciled {
            return Err(error);
        }
        if let ScanOutcome::Refused(error) = reclaimed {
            return Err(error);
        }
        if !complete {
            let stopped = matches!(reconciled, ScanOutcome::WorkExhausted(_))
                || matches!(reclaimed, ScanOutcome::WorkExhausted(_));
            return Ok((
                Residence::Pending {
                    elements: None,
                    bytes: None,
                },
                stopped,
            ));
        }
        self.resident_inventory(account)
    }
    /// Inventory traversals begin after one bounded phase event is paid.
    fn resident_inventory(
        &self,
        account: &mut ExecutionAccount,
    ) -> Result<(Residence, bool), LoanError> {
        if account
            .ledger
            .with_work_phase(super::FAMILY, "residence inventory", |budget| {
                charge(budget, 1)
            })
            .is_err()
        {
            return Ok((
                Residence::Pending {
                    elements: None,
                    bytes: None,
                },
                true,
            ));
        }
        let occupied = self
            .loans
            .groups
            .iter()
            .fold(false, |found, group| group.is_some() | found)
            | self
                .loans
                .pins
                .iter()
                .fold(false, |found, pin| pin.is_some() | found)
            | self
                .loans
                .debits
                .iter()
                .fold(false, |found, debit| debit.is_some() | found)
            | self.storage.has_owners()
            | self.executions.has_payload()
            | (self.masks.layouts.iter().count() != 0)
            | (self.masks.masks.iter().count() != 0);
        let managed = self.loans.elements()?;
        let legacy = self.storage.elements();
        let elements = [
            crate::heap::resources::add(managed[0], legacy[0])?,
            crate::heap::resources::add(managed[1], legacy[1])?,
        ];
        let bytes = self.resource_bytes()?;
        if occupied {
            Ok((
                Residence::Pending {
                    elements: Some(elements),
                    bytes: Some(bytes),
                },
                false,
            ))
        } else {
            Ok((
                Residence::Empty {
                    retained_bytes: bytes,
                },
                false,
            ))
        }
    }
    /// Authenticate every moved allocation entitlement before the root can be destroyed.
    pub(super) fn validate_published_bundle(
        &self,
        bundle: &super::registry::Bundle,
    ) -> Result<(), LoanError> {
        if let Some(law) = &bundle.retained_law {
            law.validate_current(self)?;
        }
        let receipt_matches = bundle.cleanup.identity == bundle.identity.receipt;
        if !receipt_matches {
            return Err(LoanError::WrongLoan);
        }
        for token in bundle.retained.iter().chain(
            bundle
                .channels
                .iter()
                .flatten()
                .map(|channel| &channel.token)
                .chain(
                    bundle
                        .endpoints
                        .iter()
                        .flatten()
                        .map(|channel| &channel.token),
                ),
        ) {
            if !self.loans.authentic_token(token, bundle.identity) {
                return Err(LoanError::WrongLoan);
            }
        }
        if let Some(evidence) = &bundle.origin.evidence {
            for token in std::iter::once(&evidence.token)
                .chain(evidence.endpoint_tokens.binary().map(|side| &side.token))
            {
                if !self.loans.authentic_token(token, bundle.identity) {
                    return Err(LoanError::WrongLoan);
                }
            }
        }
        let layout = self
            .masks
            .layouts
            .get(bundle.identity.layout.key)?
            .owner()?;
        let mask = self.masks.masks.get(bundle.identity.mask.key)?.owner()?;
        if !Rc::ptr_eq(layout, &bundle.layout) || !Rc::ptr_eq(mask, &bundle.mask) {
            return Err(LoanError::LayoutMismatch);
        }
        Ok(())
    }
    /// Capture a pass endpoint without retaining any owner or heap borrow.
    const fn cursor(&self, reclaim: bool) -> ScanCursor {
        ScanCursor {
            scope: self.scope,
            revision: self.loans.revision,
            reclaim,
            next: 0,
            end: self.loans.groups.len()
                + if reclaim {
                    0
                } else {
                    self.loans.pins.len() + self.loans.debits.len()
                },
            changed: false,
        }
    }
    /// Fund the bounded pass at entry, preserving the stopped cursor on refusal.
    fn scan(
        &mut self,
        account: &mut ExecutionAccount,
        allowance: usize,
        cursor: Option<ScanCursor>,
        reclaim: bool,
    ) -> ScanOutcome {
        let mut cursor = cursor
            .filter(|cursor| {
                cursor.scope == self.scope
                    && cursor.revision == self.loans.revision
                    && cursor.reclaim == reclaim
            })
            .unwrap_or_else(|| self.cursor(reclaim));
        let result = account.ledger.with_work_phase(
            super::FAMILY,
            if reclaim {
                "registry reclaim"
            } else {
                "detached reconciliation"
            },
            |budget| {
                charge(budget, 1)?;
                for _ in 0..allowance {
                    if cursor.next == cursor.end {
                        if cursor.changed {
                            cursor = self.cursor(reclaim);
                        } else {
                            return Ok(true);
                        }
                    }
                    if reclaim {
                        self.reclaim_slot(cursor.next, &mut cursor.changed)?;
                    } else {
                        self.reconcile_slot(cursor.next, &mut cursor.changed)?;
                    }
                    cursor.next += 1;
                    cursor.revision = self.loans.revision;
                }
                Ok(cursor.next == cursor.end && !cursor.changed)
            },
        );
        match result {
            Ok(true) => ScanOutcome::Complete,
            Ok(false) => ScanOutcome::Pending(cursor),
            Err(LoanError::Budget(_)) => ScanOutcome::WorkExhausted(cursor),
            Err(error) => ScanOutcome::Refused(error),
        }
    }
    /// Expired detached payloads are already destroyed, but remain charged until this transition.
    fn reconcile_slot(&mut self, slot: usize, changed: &mut bool) -> Result<(), LoanError> {
        let prepared_start = self.loans.groups.len() + self.loans.pins.len();
        if slot >= prepared_start {
            return self.reconcile_prepared(slot - prepared_start, changed);
        }
        if slot >= self.loans.groups.len() {
            let index = slot - self.loans.groups.len();
            if let Some(pin) = self.loans.pins.get(index).and_then(Option::as_ref)
                && pin
                    .witness
                    .as_ref()
                    .is_some_and(|witness| witness.strong_count() == 0)
            {
                let revision = self.loans.next_revision()?;
                if pin.identity != pin.debit.1 {
                    return Err(LoanError::WrongLoan);
                }
                let key = pin.debit;
                self.loans.pins[index] = None;
                self.loans.release(key.0, key.1);
                self.loans.revision = revision;
            }
            return Ok(());
        }
        let Some(entry) = self.loans.groups.get(slot).and_then(Option::as_ref) else {
            return Ok(());
        };
        let Some(group) = entry.fixed() else {
            return self.reconcile_general_slot(slot);
        };
        if matches!(group.state, State::LcOut(_)) {
            return super::lc_origin::pending::reclaim::abandoned(self, slot);
        }
        let State::Out(witness) = &group.state else {
            return Ok(());
        };
        if witness.strong_count() != 0 {
            return Ok(());
        }
        let identity = group.identity;
        self.authenticate_identity(identity)?;
        let revision = self.loans.terminal_revision()?;
        if let Some(group) = self.loans.groups[slot]
            .as_mut()
            .and_then(super::registry::GroupEntry::fixed_mut)
        {
            group.state = State::Retiring;
            group.outcome = ProducerOutcome::Absent(CancellationReceipt {
                ticket: LoanTicket { identity },
                reason: AbsenceReason::Abandoned,
            });
        }
        self.release_owner_debits(identity);
        self.retire_native_reservations(identity);
        self.loans.revision = revision;
        self.loans.pending -= 1;
        Ok(())
    }
    /// Authenticate the exact general root and ordered channel occupations.
    pub(in crate::loan) fn authenticate_general_reservations(
        &self,
        identity: super::registry::GeneralIdentity,
    ) -> Result<(), LoanError> {
        if identity.scope != self.scope {
            return Err(LoanError::ForeignOwner);
        }
        let group = self.loans.general_group(identity)?;
        let root = self
            .descriptors
            .slots
            .get(identity.root)
            .map_err(|_| LoanError::StaleOccupation)?;
        if !matches!(root, crate::heap::descriptors::DescriptorRecord::GeneralRoot(record) if record.identity == identity)
        {
            return Err(LoanError::WrongLoan);
        }
        for (ordinal, occupation) in group.channels.iter().enumerate() {
            let record = self
                .descriptors
                .slots
                .get(occupation.channel)
                .map_err(|_| LoanError::StaleOccupation)?;
            let valid = matches!(record,
                crate::heap::descriptors::DescriptorRecord::GeneralChannel(record)
                if record.identity.group == identity
                    && record.identity.ordinal == ordinal
                    && record.identity.channel == occupation.channel);
            if !valid {
                return Err(LoanError::WrongLoan);
            }
        }
        Ok(())
    }
    /// Validate every variable locator before any general debit can be removed.
    pub(in crate::loan) fn authenticate_general_debits(
        &self,
        identity: super::registry::GeneralIdentity,
        retiring: bool,
    ) -> Result<(), LoanError> {
        let group = self.loans.general_group(identity)?;
        let protected = [group.group_debit, group.locator_debit];
        if protected[0] == protected[1]
            || !protected.iter().all(|key| group.debits.contains(key))
            || !group.debits.windows(2).all(|pair| pair[0] < pair[1])
        {
            return Err(LoanError::WrongLoan);
        }
        for (index, &(slot, key)) in group.debits.iter().enumerate() {
            let record = self.loans.debits.get(slot).and_then(Option::as_ref);
            let expired_payload = retiring && !protected.contains(&(slot, key));
            let published_release = matches!(group.state, GeneralState::Published(_))
                && GeneralHeaderDebit::released_after_publication(index, group.channels.len());
            if (expired_payload || published_release)
                && record.is_none_or(|record| record.key != key)
            {
                continue;
            }
            let valid = record.is_some_and(|record| {
                record.key == key
                    && matches!(record.owner,
                        super::registry::DebitOwner::General { identity: owner, .. }
                        if owner == identity)
            });
            if !valid {
                return Err(LoanError::WrongLoan);
            }
        }
        Ok(())
    }
    /// Expired general writable owners release their payload debits, retaining terminal headers.
    fn reconcile_general_slot(&mut self, slot: usize) -> Result<(), LoanError> {
        let group = self
            .loans
            .groups
            .get(slot)
            .and_then(Option::as_ref)
            .and_then(super::registry::GroupEntry::general)
            .ok_or(LoanError::WrongLoan)?;
        let GeneralState::Out(witness) = &group.state else {
            return Ok(());
        };
        if witness.strong_count() != 0 {
            return Ok(());
        }
        let identity = group.identity;
        self.authenticate_general_reservations(identity)?;
        self.authenticate_general_debits(identity, false)?;
        let revision = self.loans.terminal_revision()?;
        self.finish_general_retirement(identity, revision, AbsenceReason::Abandoned, false);
        Ok(())
    }

    /// Finish an already authenticated general terminal transition after the owner has died.
    /// # Panics
    /// Panics only if the authenticated group disappears during this exclusive heap operation.
    pub(in crate::loan) fn finish_general_retirement(
        &mut self,
        identity: super::registry::GeneralIdentity,
        revision: u64,
        reason: AbsenceReason,
        delivered: bool,
    ) {
        let slot = identity.root.slot;
        let group = self.loans.groups[slot]
            .as_mut()
            .and_then(super::registry::GroupEntry::general_mut)
            .expect("authenticated general group remains installed");
        group.state = GeneralState::Retiring;
        group.outcome = GeneralTerminal::Absent(reason);
        group.delivered = delivered;
        let group = self.loans.groups[slot]
            .as_ref()
            .and_then(super::registry::GroupEntry::general)
            .expect("authenticated general group remains installed");
        for channel in &group.channels {
            drop(self.masks.layouts.remove(channel.layout.key));
            drop(self.masks.masks.remove(channel.mask.key));
        }
        let count = group.debits.len();
        for index in 0..count {
            let group = self.loans.groups[slot]
                .as_ref()
                .and_then(super::registry::GroupEntry::general)
                .expect("authenticated general group remains installed");
            let locator = group.debits[index];
            if locator != group.group_debit && locator != group.locator_debit {
                self.loans.release(locator.0, locator.1);
            }
        }
        self.loans.revision = revision;
        self.loans.pending -= 1;
    }
    /// A rows witness keeps the header allocation alive regardless of scan order.
    fn lc_rows_remain(&self, identity: super::lc_origin::LcJoinIdentity) -> bool {
        use super::registry::{AllocationKind, DebitOwner};
        for debit in self.loans.debits.iter().flatten() {
            let matching_rows = debit.owner == DebitOwner::LcJoin(identity)
                && matches!(debit.kind, AllocationKind::LcRows(_));
            if matching_rows {
                return true;
            }
        }
        false
    }
    /// An expired general use releases only its own compact weak debit header.
    fn reconcile_general_use(
        &mut self,
        slot: usize,
        owner: super::registry::DebitOwner,
        key: u64,
        elements: usize,
        expired: bool,
    ) -> Result<(), LoanError> {
        let super::registry::DebitOwner::General {
            identity,
            format: None,
        } = owner
        else {
            return Err(LoanError::WrongLoan);
        };
        if identity.scope != self.scope || identity.account == 0 || key == 0 || elements != 0 {
            return Err(LoanError::WrongLoan);
        }
        if expired {
            let revision = self.loans.next_revision()?;
            self.loans.release(slot, key);
            self.loans.revision = revision;
        }
        Ok(())
    }
    /// A law owner and each expired use are distinct authenticated removal events.
    #[expect(
        clippy::too_many_lines,
        reason = "the closed debit-kind dispatch preserves each specialized owner check"
    )]
    fn reconcile_prepared(&mut self, slot: usize, changed: &mut bool) -> Result<(), LoanError> {
        use super::registry::{AllocationKind, DebitOwner};
        let Some(debit) = self.loans.debits.get(slot).and_then(Option::as_ref) else {
            return Ok(());
        };
        if matches!(debit.kind, AllocationKind::LcPending { .. }) {
            return super::lc_origin::pending::reclaim::debit(self, slot, changed);
        }
        let expired = match &debit.kind {
            AllocationKind::GeneralUse(witness) => {
                return self.reconcile_general_use(
                    slot,
                    debit.owner,
                    debit.key,
                    debit.elements,
                    witness.strong_count() == 0,
                );
            }
            AllocationKind::LcPending { .. } => return Err(LoanError::WrongLoan),
            AllocationKind::LcBundle(_) | AllocationKind::LcUse { .. } => {
                return super::lc_origin::pending::publication::reclaim::debit(self, slot, changed);
            }
            AllocationKind::PreparedOwner { witness, .. } => witness.strong_count() == 0,
            AllocationKind::PreparedUse(witness) => witness.strong_count() == 0,
            AllocationKind::LcClosure(witness) | AllocationKind::LcRows(witness) => {
                let DebitOwner::LcJoin(identity) = debit.owner else {
                    return Err(LoanError::WrongLoan);
                };
                if identity.scope != self.scope
                    || identity.account == 0
                    || identity.join == 0
                    || debit.key == 0
                    || debit.elements != 0
                {
                    return Err(LoanError::WrongLoan);
                }
                if witness.strong_count() == 0 {
                    let header = matches!(debit.kind, AllocationKind::LcClosure(_));
                    if header && self.lc_rows_remain(identity) {
                        *changed = true;
                        return Ok(());
                    }
                    let revision = self.loans.next_revision()?;
                    let key = debit.key;
                    self.loans.release(slot, key);
                    self.loans.revision = revision;
                }
                return Ok(());
            }
            AllocationKind::DyadicOwner { witness, .. } => witness.strong_count() == 0,
            AllocationKind::DyadicUse(witness) => witness.strong_count() == 0,
            AllocationKind::SincosOwner { witness, .. } => witness.strong_count() == 0,
            AllocationKind::SincosUse(witness) => witness.strong_count() == 0,
            AllocationKind::Constant(witness) => {
                if debit.owner != DebitOwner::Constant(self.scope)
                    || debit.key == 0
                    || debit.elements != 0
                {
                    return Err(LoanError::WrongLoan);
                }
                if witness.strong_count() == 0 {
                    let revision = self.loans.next_revision()?;
                    let key = debit.key;
                    self.loans.release(slot, key);
                    self.loans.revision = revision;
                }
                return Ok(());
            }
            AllocationKind::Numerical
            | AllocationKind::Tracking
            | AllocationKind::Owner
            | AllocationKind::Pin
            | AllocationKind::Filled => return Ok(()),
        };
        #[expect(
            clippy::manual_let_else,
            reason = "explicit kind-owner family pairing is the admission rule"
        )]
        let identity = match (&debit.kind, debit.owner) {
            (
                AllocationKind::PreparedOwner { .. } | AllocationKind::PreparedUse(_),
                DebitOwner::Prepared(identity),
            )
            | (
                AllocationKind::DyadicOwner { .. } | AllocationKind::DyadicUse(_),
                DebitOwner::Dyadic(identity),
            )
            | (
                AllocationKind::SincosOwner { .. } | AllocationKind::SincosUse(_),
                DebitOwner::Sincos(identity),
            ) => identity,
            _ => return Err(LoanError::WrongLoan),
        };
        if identity.scope != self.scope || identity.owner == 0 || identity.account == 0 {
            return Err(LoanError::WrongLoan);
        }
        if matches!(
            debit.kind,
            AllocationKind::PreparedOwner { .. }
                | AllocationKind::DyadicOwner { .. }
                | AllocationKind::SincosOwner { .. }
        ) && debit.key != identity.owner
        {
            return Err(LoanError::WrongLoan);
        }
        if expired {
            let revision = self.loans.next_revision()?;
            let key = debit.key;
            self.loans.release(slot, key);
            self.loans.revision = revision;
        }
        Ok(())
    }
    /// Prepay outgoing/index traversal before removing a protected root or any related record.
    fn reclaim_slot(&mut self, slot: usize, changed: &mut bool) -> Result<(), LoanError> {
        let Some(entry) = self.loans.groups.get(slot).and_then(Option::as_ref) else {
            return Ok(());
        };
        let Some(group) = entry.fixed() else {
            return self.reclaim_general_slot(slot, changed);
        };
        if !group.delivered {
            return Ok(());
        }
        let eligible = match &group.state {
            State::Retiring => true,
            State::Published(owner) => Rc::strong_count(owner) == 1,
            State::LcPublished(owner) => Rc::strong_count(owner) == 1,
            State::Out(_) | State::LcOut(_) | State::Reserved => false,
        };
        if !eligible {
            return Ok(());
        }
        let identity = group.identity;
        let (key, descriptor) = self
            .descriptors
            .slots
            .at(slot)
            .ok_or(LoanError::StaleOccupation)?;
        let correct_root = key == identity.root && descriptor.is_some();
        if !correct_root {
            return Err(LoanError::StaleOccupation);
        }
        if let State::Published(owner) = &group.state {
            let bundle = owner.payload.as_ref().ok_or(LoanError::WrongLoan)?;
            self.validate_published_bundle(bundle)?;
        }
        if let State::LcPublished(owner) = &group.state {
            super::lc_origin::pending::publication::validate::current(self, owner)?;
        }
        let revision = self.loans.next_revision()?;
        let debits = group.debits;
        self.loans.groups[slot] = None;
        self.retire_native_reservations(identity);
        if !matches!(debits, super::registry::DebitInventory::LcApplication(_)) {
            for (position, key) in debits.entries().iter().copied().flatten() {
                self.loans.release(position, key);
            }
        }
        for key in identity.channels.into_iter().flatten() {
            drop(self.descriptors.slots.remove(key));
        }
        self.loans.revision = revision;
        *changed = true;
        Ok(())
    }
    /// General roots retain their box and locator backing until the final removal event.
    fn reclaim_general_slot(&mut self, slot: usize, changed: &mut bool) -> Result<(), LoanError> {
        let group = self.loans.groups[slot]
            .as_ref()
            .and_then(super::registry::GroupEntry::general)
            .ok_or(LoanError::WrongLoan)?;
        if !group.delivered {
            return Ok(());
        }
        let eligible = match &group.state {
            GeneralState::Retiring => true,
            GeneralState::Published(owner) => Rc::strong_count(owner) == 1,
            GeneralState::Out(_) | GeneralState::Reserved => false,
        };
        if !eligible {
            return Ok(());
        }
        let identity = group.identity;
        self.authenticate_general_reservations(identity)?;
        self.authenticate_general_debits(identity, matches!(group.state, GeneralState::Retiring))?;
        if let GeneralState::Published(owner) = &group.state {
            let bundle = owner.payload.get().ok_or(LoanError::WrongLoan)?;
            let channels_match = bundle.channels.len() == group.channels.len()
                && bundle
                    .channels
                    .iter()
                    .zip(&group.channels)
                    .all(|(published, reserved)| published.occupation == *reserved);
            if bundle.identity != identity || !channels_match {
                return Err(LoanError::WrongLoan);
            }
            for (ordinal, channel) in bundle.channels.iter().enumerate() {
                let symbol = bundle.declaration.inventory().channels()[ordinal].symbol();
                self.symbols.authenticate_general_cover(
                    identity.declaration,
                    ordinal,
                    symbol,
                    channel.occupation.channel,
                )?;
            }
        }
        let published = matches!(group.state, GeneralState::Published(_));
        let revision = self.loans.next_revision()?;
        let entry = self.loans.groups[slot].take().ok_or(LoanError::WrongLoan)?;
        let super::registry::GroupEntry::General(mut group) = entry else {
            return Err(LoanError::WrongLoan);
        };
        let debits = std::mem::take(&mut group.debits);
        let channels = std::mem::take(&mut group.channels);
        let group_debit = group.group_debit;
        let locator_debit = group.locator_debit;
        drop(group);
        if published {
            for channel in &channels {
                self.symbols.release_general_cover(channel.channel);
            }
        }
        for channel in &channels {
            drop(self.masks.layouts.remove(channel.layout.key));
            drop(self.masks.masks.remove(channel.mask.key));
            drop(self.descriptors.slots.remove(channel.channel));
        }
        drop(channels);
        drop(self.descriptors.slots.remove(identity.root));
        for locator in debits.iter().copied() {
            if locator != group_debit && locator != locator_debit {
                self.loans.release(locator.0, locator.1);
            }
        }
        drop(debits);
        self.loans.release(locator_debit.0, locator_debit.1);
        self.loans.release(group_debit.0, group_debit.1);
        self.loans.revision = revision;
        *changed = true;
        Ok(())
    }
}
