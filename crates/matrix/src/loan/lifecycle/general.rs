// SPDX-License-Identifier: AGPL-3.0-only
//! Detached general channels keep one writable owner and independently typed native slabs.

use super::publication::closure::{ExternalPinSelection, ForwardIncidence};
use crate::{
    CellAxis, Extent, Heap,
    loan::{
        ExecutionAccount, GeneralTileDeclaration, LoanError, charge,
        payload::{LoanChannel, set},
        registry::{
            CleanupReceipt, GeneralBundleOwner, GeneralChannelOccupation, GeneralExternalUse,
            GeneralIdentity, GeneralLiveness, GeneralLoanTicket, GeneralPublishedChannel,
            GeneralQualifiedMaskVersion, GeneralUseRecord, Token,
        },
    },
    mask::storage::{LayoutRecord, MaskRecord},
    storage::Format,
};
use nrz_scalar::Scalar;
use std::rc::Rc;

/// General admission returns the sole writable owner or the intact request with a typed refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "refusal returns the original request without a new allocation or debit"
)]
pub enum GeneralLoanRequest {
    /// All native occupations and cleanup have been prepaid.
    Granted(OwnedGeneralLoan),
    /// No native channel became observable; the caller can repair and retry this request.
    Refused(LoanError, crate::loan::GeneralNativeRequest),
}
/// General handback either publishes the original bundle or returns its repairable owner.
#[derive(Debug)]
pub enum GeneralHandbackOutcome {
    /// One immutable bundle and its already funded initial qualified use.
    Published(crate::loan::GeneralPublishedTile),
    /// The caller retains the same writable owner for repair or cancellation.
    Repair(LoanError, OwnedGeneralLoan),
}
/// General cancellation consumes the original writable owner or returns it unchanged.
#[derive(Debug)]
pub enum GeneralCancelOutcome {
    /// The exact request reached its terminal cancelled state.
    Cancelled(GeneralLoanTicket),
    /// Authentication failed and the same owner remains repairable.
    Rejected(LoanError, OwnedGeneralLoan),
}
/// One detached general bundle; copyable tickets cannot reconstruct this owner.
#[derive(Debug)]
pub struct OwnedGeneralLoan {
    /// Detached demand and readiness words of a masked sine/cosine member.
    pub(super) sincos: Option<crate::loan::retained_sincos::payload::Detached>,
    /// Every consuming lifecycle operation moves this core unchanged.
    pub(super) core: Box<GeneralCore>,
}
/// One original channel's separate mutable slab, flags, layout and prospective mask.
#[derive(Debug)]
pub(super) struct GeneralLoanChannel {
    /// Exact descriptor, layout and mask occupations.
    pub(super) occupation: GeneralChannelOccupation,
    /// Original heap-scoped cell identity.
    pub(super) axis: CellAxis,
    /// Its own logical rows and components.
    pub(super) extent: Extent,
    /// Exact scalar partition of this slab.
    pub(super) format: Format,
    /// Immutable component addressing retained across table movement.
    pub(super) layout: Rc<LayoutRecord>,
    /// Private word owner becomes filled only after checked publication.
    pub(super) mask: Rc<MaskRecord>,
    /// Sole writable numerical and initialization owners.
    pub(super) payload: LoanChannel,
}
/// Destruction drops numerical and external use owners before the final liveness witness.
#[derive(Debug)]
pub(super) struct GeneralCore {
    /// Exact compact request and adopted declaration identity.
    pub(super) identity: GeneralIdentity,
    /// Original semantic membership moves into publication unchanged.
    pub(super) declaration: GeneralTileDeclaration,
    /// Binding-store covers prepared against the exact channel occupations before lending.
    pub(super) covers: Vec<crate::binding::symbols::RegionCover>,
    /// Independently shaped and formatted channels in declaration order.
    pub(super) channels: Box<[GeneralLoanChannel]>,
    /// Contiguous local and external dependency rows with reusable closure scratch.
    pub(super) incidence: ForwardIncidence,
    /// Original requested local roots in channel-cell prefix order.
    pub(super) roots: Vec<bool>,
    /// Exact pinned external target coverage, computed once during admission.
    pub(super) external_coverage: Vec<bool>,
    /// Ordered published ancestors retained until publication or cancellation.
    pub(super) external: Vec<GeneralExternalUse>,
    /// Ordered exact target-use/channel correspondence retained through publication.
    pub(super) selections: Vec<ExternalPinSelection>,
    /// Fully reserved publication destination for moved channel owners.
    pub(super) published: Vec<GeneralPublishedChannel>,
    /// Fully reserved one-per-channel qualified attachment destination.
    pub(super) qualified: Vec<Option<GeneralQualifiedMaskVersion>>,
    /// Private immutable bundle destination.
    pub(super) bundle: Rc<GeneralBundleOwner>,
    /// Private initial use, prepared before the owner escapes.
    pub(super) initial: Rc<GeneralUseRecord>,
    /// Original prepaid destruction entitlement.
    pub(super) cleanup: CleanupReceipt,
    /// Detached core and witness debit identities.
    pub(super) headers: [Token; 2],
    /// Backings destroyed by publication after its no-fail ownership move.
    pub(super) discarded: [Token; 4],
    /// Sole liveness witness is destroyed last.
    pub(super) witness: Rc<GeneralLiveness>,
}
impl OwnedGeneralLoan {
    /// Inspect the common Bundle debit rather than maintaining a member inventory.
    #[cfg(test)]
    pub(in crate::loan) fn sincos_debit(
        &self,
        heap: &Heap,
    ) -> Result<(usize, Option<Format>, usize, usize), LoanError> {
        use crate::loan::registry::{DebitOwner, GeneralHeaderDebit};

        let group = heap.loans.general_group(self.core.identity)?;
        let index = GeneralHeaderDebit::Bundle.index(self.core.channels.len())?;
        let (slot, key) = *group.debits.get(index).ok_or(LoanError::WrongLoan)?;
        let debit = heap
            .loans
            .debits
            .get(slot)
            .and_then(Option::as_ref)
            .filter(|debit| debit.key == key)
            .ok_or(LoanError::WrongLoan)?;
        let DebitOwner::General { format, .. } = debit.owner else {
            return Err(LoanError::WrongLoan);
        };
        Ok((group.debits.len(), format, debit.elements, debit.bytes))
    }

    /// Borrow the detached words and immutable retained member without exposing mutation.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "masked traversal follows this admitted owner")
    )]
    pub(in crate::loan) fn sincos_payload(
        &self,
    ) -> Option<(
        &crate::loan::retained_sincos::payload::Detached,
        &crate::loan::retained_sincos::payload::RetainedPayload,
    )> {
        Some((
            self.sincos.as_ref()?,
            self.core.bundle.sincos.get()?.as_ref(),
        ))
    }

    /// Diagnostic locator cannot publish, cancel or regain writable ownership.
    #[must_use]
    pub const fn ticket(&self) -> GeneralLoanTicket {
        GeneralLoanTicket {
            identity: self.core.identity,
        }
    }

    /// Number of independently typed channels in this admitted bundle.
    #[must_use]
    pub const fn channels(&self) -> usize {
        self.core.channels.len()
    }

    /// Read one requested first-channel root from this owner's reserved root backing.
    /// # Errors
    /// Refuses a cell outside the first channel's original extent.
    pub(crate) fn root_selected(&self, cell: usize) -> Result<bool, LoanError> {
        let rows = self
            .core
            .channels
            .first()
            .ok_or(LoanError::LayoutMismatch)?
            .extent
            .rows();
        if cell >= rows {
            return Err(LoanError::LayoutMismatch);
        }
        self.core
            .roots
            .get(cell)
            .copied()
            .ok_or(LoanError::LayoutMismatch)
    }

    /// Store one binary32 component after its exact channel, bounds and Work checks.
    /// # Errors
    /// Refuses a foreign account, wrong format, out-of-range component or exhausted Work.
    pub fn write_f32(
        &mut self,
        ordinal: usize,
        cell: usize,
        component: usize,
        value: f32,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        self.write(ordinal, cell, component, value, account)
    }

    /// Store one binary64 component after its exact channel, bounds and Work checks.
    /// # Errors
    /// Refuses a foreign account, wrong format, out-of-range component or exhausted Work.
    pub fn write_f64(
        &mut self,
        ordinal: usize,
        cell: usize,
        component: usize,
        value: f64,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        self.write(ordinal, cell, component, value, account)
    }

    /// Share one checked selected-component setter across the two native formats.
    fn write<P: Scalar + 'static>(
        &mut self,
        ordinal: usize,
        cell: usize,
        component: usize,
        value: P,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.core.identity.account)?;
        let channel = self
            .core
            .channels
            .get_mut(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        if channel.format != Format::of::<P>()
            || cell >= channel.extent.rows()
            || component >= channel.extent.columns()
        {
            return Err(LoanError::LayoutMismatch);
        }
        let address = channel.layout.components.index(cell, component)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general write component", |budget| {
                charge(budget, 1)?;
                channel.payload.matrix.write(address, value)?;
                set(
                    &mut channel.payload.components,
                    cell + channel.extent.rows() * component,
                    true,
                );
                Ok(())
            })
    }

    /// Omit a cell without loading or erasing its numerical bytes.
    /// # Errors
    /// Refuses a foreign account, out-of-range cell or exhausted Work before changing flags.
    pub fn clear_cell(
        &mut self,
        ordinal: usize,
        cell: usize,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.core.identity.account)?;
        let channel = self
            .core
            .channels
            .get_mut(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        if cell >= channel.extent.rows() {
            return Err(LoanError::LayoutMismatch);
        }
        let rows = channel.extent.rows();
        let components = channel.extent.columns();
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general clear cell", |budget| {
                charge(
                    budget,
                    components.checked_add(1).ok_or(LoanError::CountOverflow)?,
                )?;
                for component in 0..components {
                    set(
                        &mut channel.payload.components,
                        cell + rows * component,
                        false,
                    );
                }
                set(&mut channel.payload.complete, cell, false);
                Ok(())
            })
    }
}

impl Heap {
    /// Reserve a general managed loan with independent channels and original pinned targets.
    /// A refusal returns the original request, including its funded external uses.
    pub fn request_general_loan(
        &mut self,
        request: crate::loan::GeneralNativeRequest,
        account: &mut ExecutionAccount,
    ) -> GeneralLoanRequest {
        match super::admission::general::request(self, request, account) {
            Ok(loan) => GeneralLoanRequest::Granted(loan),
            Err((error, request)) => GeneralLoanRequest::Refused(error, request),
        }
    }

    /// Check the selected general subset and publish all channels in one transaction.
    pub fn handback_general_loan(
        &mut self,
        loan: OwnedGeneralLoan,
        account: &mut ExecutionAccount,
    ) -> GeneralHandbackOutcome {
        super::publication::general::handback(self, loan, account)
    }

    /// Cancel one authenticated general loan using its prepaid cleanup receipt.
    pub fn cancel_general_loan(
        &mut self,
        loan: OwnedGeneralLoan,
        account: &mut ExecutionAccount,
    ) -> GeneralCancelOutcome {
        let identity = loan.core.identity;
        let authentication = account
            .authenticate(identity.account)
            .and_then(|()| self.loans.general_group(identity).map(|_| ()))
            .and_then(|()| self.authenticate_general_reservations(identity))
            .and_then(|()| self.authenticate_general_debits(identity, false));
        if let Err(error) = authentication {
            return GeneralCancelOutcome::Rejected(error, loan);
        }
        let revision = match self.loans.terminal_revision() {
            Ok(revision) => revision,
            Err(error) => return GeneralCancelOutcome::Rejected(error, loan),
        };
        let current = self.loans.general_group(identity).is_ok_and(|group| {
            matches!(&group.state, crate::loan::registry::GeneralState::Out(witness)
                if witness.ptr_eq(&Rc::downgrade(&loan.core.witness)))
        });
        if !current {
            return GeneralCancelOutcome::Rejected(LoanError::WrongLoan, loan);
        }
        let ticket = loan.ticket();
        drop(loan);
        self.finish_general_retirement(
            identity,
            revision,
            crate::loan::AbsenceReason::Cancelled,
            true,
        );
        GeneralCancelOutcome::Cancelled(ticket)
    }
}

/// Private core width is counted in the native owner reservation.
/// ´test:unit:loan-general-core-layout´
#[test]
fn loan_general_core_layout() {
    assert_eq!(size_of::<GeneralCore>(), 616);
}
