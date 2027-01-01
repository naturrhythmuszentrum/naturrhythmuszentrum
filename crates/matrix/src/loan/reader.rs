// SPDX-License-Identifier: AGPL-3.0-only
//! Explicit non-cloneable pins retain complete immutable numerical bundles.

use super::{
    ExecutionAccount, HostChannel, LoanError, charge,
    payload::bit,
    rc_bytes,
    registry::{
        AllocationKind, Bundle, Debit, DebitOwner, GeneralBundleOwner, GeneralExternalUse,
        GeneralLoanTicket, GeneralState, GeneralUseRecord, LoanTicket, PinIndex, PinPayload,
        PinRecord, State, Token,
    },
};
use crate::{
    Heap,
    heap::resources::{ResourcePlan, ResourcePolicy},
};
use nrz_bindings::{ManagedSymbol, NamedPointSupport};
use nrz_scalar::Scalar;
use std::{marker::PhantomData, rc::Rc};

/// One charged use of a complete immutable bundle; ordinary drop spends its prepaid release.
pub struct BundlePin<P: Scalar> {
    /// Public code cannot clone or upgrade this private record.
    pub(super) record: Rc<PinRecord>,
    /// Sealed format authenticated at acquisition.
    pub(super) marker: PhantomData<P>,
}
/// A successful publication owns the initially reserved pin, rather than merely a locator.
pub struct PublishedTile<P: Scalar> {
    /// Initial complete-bundle use edge.
    pub(super) pin: BundlePin<P>,
}
/// Borrowed selected access never exposes a dense rectangle or a mutable numerical view.
pub struct TileReader<'a, P: Scalar> {
    /// Complete immutable bundle borrowed from an authenticated pin.
    pub(super) bundle: &'a Bundle,
    /// Pin's original continuation account.
    pub(super) account: u64,
    /// Sealed scalar type.
    marker: PhantomData<P>,
}
/// One funded general use retains its complete published bundle and original account.
#[derive(Debug)]
pub struct GeneralBundlePin {
    /// Only admission and explicit retained-use acquisition construct this edge.
    pub(super) record: Rc<GeneralUseRecord>,
}
/// One original published ancestor moved into a general admission request.
#[derive(Debug)]
pub enum GeneralInputUse {
    /// A fixed binary32 published pin.
    Fixed32(BundlePin<f32>),
    /// A fixed binary64 published pin.
    Fixed64(BundlePin<f64>),
    /// A previously published general use.
    General(GeneralBundlePin),
}
impl GeneralInputUse {
    /// Two funded uses may differ while retaining one immutable published bundle.
    pub(crate) fn same_publication(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Fixed32(left), Self::Fixed32(right)) => left
                .record
                .payload
                .as_ref()
                .zip(right.record.payload.as_ref())
                .is_some_and(|(left, right)| Rc::ptr_eq(&left.bundle, &right.bundle)),
            (Self::Fixed64(left), Self::Fixed64(right)) => left
                .record
                .payload
                .as_ref()
                .zip(right.record.payload.as_ref())
                .is_some_and(|(left, right)| Rc::ptr_eq(&left.bundle, &right.bundle)),
            (Self::General(left), Self::General(right)) => {
                Rc::ptr_eq(&left.record.bundle, &right.record.bundle)
            }
            _ => false,
        }
    }

    /// Original account of the request-owned historical use, without acquiring another edge.
    pub(crate) fn original_account(&self) -> Result<u64, LoanError> {
        match self {
            Self::Fixed32(pin) => pin.record.payload.as_ref().map(|record| record.account),
            Self::Fixed64(pin) => pin.record.payload.as_ref().map(|record| record.account),
            Self::General(pin) => Some(pin.record.account),
        }
        .ok_or(LoanError::WrongLoan)
    }

    /// Authenticate the scalar format of one selected published channel.
    pub(crate) fn selected_format(
        &self,
        selected: super::registry::GeneralTargetChannel,
    ) -> Result<crate::storage::Format, LoanError> {
        match (self, selected) {
            (Self::Fixed32(pin), super::registry::GeneralTargetChannel::Fixed(_)) => pin
                .record
                .payload
                .as_ref()
                .map(|_| crate::storage::Format::Binary32),
            (Self::Fixed64(pin), super::registry::GeneralTargetChannel::Fixed(_)) => pin
                .record
                .payload
                .as_ref()
                .map(|_| crate::storage::Format::Binary64),
            (Self::General(pin), super::registry::GeneralTargetChannel::General(channel)) => pin
                .record
                .bundle
                .payload
                .get()
                .and_then(|bundle| bundle.channels.get(channel).map(|item| item.format)),
            _ => return Err(LoanError::TargetMismatch),
        }
        .ok_or(LoanError::WrongLoan)
    }

    /// Authenticate a borrowed original pin without acquiring another use edge.
    pub(crate) fn qualified_external(
        &self,
        selected: super::registry::GeneralTargetChannel,
        symbol: &nrz_bindings::ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        match (self, selected) {
            (Self::Fixed32(pin), super::registry::GeneralTargetChannel::Fixed(channel)) => {
                qualified_record_external(&pin.record, channel, symbol, entry)
            }
            (Self::Fixed64(pin), super::registry::GeneralTargetChannel::Fixed(channel)) => {
                qualified_record_external(&pin.record, channel, symbol, entry)
            }
            (Self::General(pin), super::registry::GeneralTargetChannel::General(channel)) => {
                pin.record.qualified_external(channel, symbol, entry)
            }
            _ => Err(LoanError::TargetMismatch),
        }
    }
    /// Erase only the fixed scalar marker while retaining the funded historical use.
    pub(super) fn into_record(self) -> GeneralExternalUse {
        match self {
            Self::Fixed32(pin) => GeneralExternalUse::Fixed(RecordPin::from_typed(pin)),
            Self::Fixed64(pin) => GeneralExternalUse::Fixed(RecordPin::from_typed(pin)),
            Self::General(pin) => GeneralExternalUse::General(pin.record),
        }
    }
}
/// General publication transfers its prepared initial use without acquiring a second edge.
#[derive(Debug)]
pub struct GeneralPublishedTile {
    /// One immutable qualified general use.
    pub(super) pin: GeneralBundlePin,
}
/// Borrowed selected access authenticates each channel's own immutable attachment.
#[derive(Debug)]
pub struct GeneralTileReader<'a> {
    /// One authenticated use retains both the immutable bundle and phase owner.
    record: &'a GeneralUseRecord,
    /// Original execution account; unrelated accounts cannot spend its reader Work.
    account: u64,
}
/// Spend one edge before consulting either the retained token or the live root.
fn enqueue_current(
    record: &GeneralUseRecord,
    account: u64,
    scratch: &mut [Option<GeneralLoanTicket>],
    count: &mut usize,
    remaining: &mut usize,
    child: Option<u64>,
) -> Result<(), LoanError> {
    *remaining = remaining.checked_sub(1).ok_or(LoanError::CountOverflow)?;
    let identity = record.group;
    if record.account != account || identity.account != account {
        return Err(LoanError::ForeignAccount);
    }
    if record.identity == 0
        || record.token.key != record.identity
        || record.token.receipt != identity.receipt
        || child.is_some_and(|request| identity.request >= request)
        || record
            .bundle
            .payload
            .get()
            .is_none_or(|bundle| bundle.identity != identity)
    {
        return Err(LoanError::WrongLoan);
    }
    let ticket = GeneralLoanTicket { identity };
    if !scratch[..*count].contains(&Some(ticket)) {
        *scratch.get_mut(*count).ok_or(LoanError::CountOverflow)? = Some(ticket);
        *count += 1;
    }
    Ok(())
}

impl GeneralBundlePin {
    /// Check whether these ordered general inputs and all their general ancestors
    /// still name their original live publications for a new contraction.
    ///
    /// Provide one scratch slot per distinct reachable general occupation. The
    /// returned prefix is in discovery order and preserves qualified identities
    /// across repeated edges. Each parent limit counts nodes (including the root)
    /// and edges in that parent's retained graph. Underestimates refuse before
    /// visiting an unfunded item. Historical access uses its independent pin.
    ///
    /// # Errors
    /// Refuses stale or foreign publications, fixed edges outside this profile,
    /// insufficient scratch and exhausted Work.
    pub fn check_contraction_ancestry(
        heap: &Heap,
        parents: &[(&Self, usize, usize)],
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        Self::walk_contraction_ancestry(
            heap,
            parents
                .iter()
                .map(|(pin, nodes, edges)| Ok((pin.record.as_ref(), *nodes, *edges))),
            scratch,
            account,
        )
    }

    /// Check the moved input records directly, without acquiring replacement pins.
    pub(in crate::loan) fn walk_contraction_ancestry<'a>(
        heap: &Heap,
        parents: impl Iterator<Item = Result<(&'a GeneralUseRecord, usize, usize), LoanError>> + Clone,
        scratch: &mut [Option<GeneralLoanTicket>],
        account: &mut ExecutionAccount,
    ) -> Result<usize, LoanError> {
        account
            .ledger
            .with_work_phase(super::FAMILY, "contraction ancestry", |budget| {
                charge(budget, 1)?;
                let allowance = parents.clone().try_fold(0_usize, |sum, parent| {
                    charge(budget, 1)?;
                    let (_, nodes, edges) = parent?;
                    sum.checked_add(1)
                        .and_then(|v| v.checked_add(nodes))
                        .and_then(|v| v.checked_add(edges))
                        .ok_or(LoanError::CountOverflow)
                })?;
                let mut remaining = allowance;
                let mut count = 0;
                for parent in parents {
                    let (record, nodes, edges) = parent?;
                    charge(
                        budget,
                        nodes.checked_add(edges).ok_or(LoanError::CountOverflow)?,
                    )?;
                    enqueue_current(
                        record,
                        account.identity,
                        scratch,
                        &mut count,
                        &mut remaining,
                        None,
                    )?;
                }
                let mut cursor = 0;
                while cursor < count {
                    remaining = remaining.checked_sub(1).ok_or(LoanError::CountOverflow)?;
                    let ticket = scratch[cursor].ok_or(LoanError::WrongLoan)?;
                    let group = heap.loans.general_group(ticket.identity)?;
                    let GeneralState::Published(owner) = &group.state else {
                        return Err(LoanError::StaleOccupation);
                    };
                    let bundle = owner.payload.get().ok_or(LoanError::WrongLoan)?;
                    if bundle.identity != ticket.identity {
                        return Err(LoanError::WrongLoan);
                    }
                    for source in &bundle.external {
                        let GeneralExternalUse::General(parent) = source else {
                            return Err(LoanError::UnsupportedContract);
                        };
                        enqueue_current(
                            parent,
                            account.identity,
                            scratch,
                            &mut count,
                            &mut remaining,
                            Some(bundle.identity.request),
                        )?;
                    }
                    cursor += 1;
                }
                Ok(count)
            })
    }

    /// Historical selected access survives root retirement and heap destruction.
    /// # Errors
    /// Refuses a foreign account, incomplete shell or substituted compact use identity.
    pub fn historical_reader(
        &self,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralTileReader<'_>, LoanError> {
        account.authenticate(self.record.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "general historical reader", |budget| {
                charge(budget, 3)?;
                self.checked_reader()
            })
    }

    /// Check the immutable use before borrowing its qualified channels.
    fn checked_reader(&self) -> Result<GeneralTileReader<'_>, LoanError> {
        let bundle = self
            .record
            .bundle
            .payload
            .get()
            .ok_or(LoanError::WrongLoan)?;
        let correct_use = self.record.group == bundle.identity
            && self.record.account != 0
            && self.record.identity != 0
            && self.record.token.key == self.record.identity
            && self.record.token.receipt == bundle.identity.receipt;
        if !correct_use {
            return Err(LoanError::WrongLoan);
        }
        Ok(GeneralTileReader {
            record: &self.record,
            account: self.record.account,
        })
    }

    /// Diagnostic locator carries no ownership or numerical use edge.
    /// # Errors
    /// Refuses an incomplete private publication shell.
    pub fn ticket(&self) -> Result<GeneralLoanTicket, LoanError> {
        self.checked_reader()?;
        Ok(GeneralLoanTicket {
            identity: self.record.group,
        })
    }
}
impl GeneralPublishedTile {
    /// Authenticate current publication while borrowing the initial qualified use.
    /// # Errors
    /// Refuses foreign, retired or substituted root authority.
    pub fn reader<'a>(
        &'a self,
        heap: &'a Heap,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralTileReader<'a>, LoanError> {
        account.authenticate(self.pin.record.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "general current reader", |budget| {
                charge(budget, 3)?;
                let group = heap.loans.general_group(self.pin.record.group)?;
                let GeneralState::Published(bundle) = &group.state else {
                    return Err(LoanError::StaleOccupation);
                };
                if !Rc::ptr_eq(bundle, &self.pin.record.bundle) {
                    return Err(LoanError::WrongLoan);
                }
                self.pin.checked_reader()
            })
    }

    /// Move the already funded initial use into a historical reader capability.
    #[must_use]
    pub fn into_pin(self) -> GeneralBundlePin {
        self.pin
    }

    /// Borrow the initial use for explicit later acquisition.
    #[must_use]
    pub const fn pin(&self) -> &GeneralBundlePin {
        &self.pin
    }
}
impl GeneralTileReader<'_> {
    /// Borrow the qualified original phase alternatives of this general bundle.
    /// # Errors
    /// Refuses a non-phase member or incomplete publication shell.
    pub fn phase_alternatives(
        &self,
    ) -> Result<super::retained_phase::PhaseAlternativeReader<'_>, LoanError> {
        let owner = &self.record.bundle;
        let bundle = owner.payload.get().ok_or(LoanError::WrongLoan)?;
        super::retained_phase::PhaseAlternativeReader::new(owner, bundle, self.account)
    }

    /// Borrow the checked conditional support attached to a published channel.
    /// This metadata read consumes no additional Work or ownership edge.
    #[must_use]
    pub fn named_point_support(&self, ordinal: usize) -> Option<&NamedPointSupport> {
        let bundle = self.record.bundle.payload.get()?;
        let ManagedSymbol::Quantity(symbol) = bundle.declaration.original().get(ordinal)? else {
            return None;
        };
        Some(symbol.named_point_target()?.support())
    }

    /// Authenticate one channel's exact filled attachment and cell coverage.
    /// # Errors
    /// Refuses a foreign account, changed attachment, out-of-range cell or exhausted Work.
    pub fn contains(
        &self,
        ordinal: usize,
        cell: usize,
        account: &mut ExecutionAccount,
    ) -> Result<bool, LoanError> {
        account.authenticate(self.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "general selected coverage", |budget| {
                charge(budget, 1)?;
                self.record
                    .bundle
                    .payload
                    .get()
                    .ok_or(LoanError::WrongLoan)?
                    .qualified_contains(ordinal, cell)
            })
    }

    /// Load one binary32 component only after its channel's qualified coverage check.
    /// # Errors
    /// Refuses a foreign account, hole, wrong format, changed attachment or exhausted Work.
    pub fn read_f32(
        &self,
        ordinal: usize,
        cell: usize,
        component: usize,
        account: &mut ExecutionAccount,
    ) -> Result<f32, LoanError> {
        self.read_component(ordinal, cell, component, account)
    }

    /// Load one binary64 component only after its channel's qualified coverage check.
    /// # Errors
    /// Refuses a foreign account, hole, wrong format, changed attachment or exhausted Work.
    pub fn read_f64(
        &self,
        ordinal: usize,
        cell: usize,
        component: usize,
        account: &mut ExecutionAccount,
    ) -> Result<f64, LoanError> {
        self.read_component(ordinal, cell, component, account)
    }

    /// Load one qualified component after the format-specific public boundary checks.
    pub(in crate::loan) fn read_component<P: Scalar + 'static>(
        &self,
        ordinal: usize,
        cell: usize,
        component: usize,
        account: &mut ExecutionAccount,
    ) -> Result<P, LoanError> {
        account.authenticate(self.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "general selected load", |budget| {
                charge(budget, 1)?;
                self.record
                    .bundle
                    .payload
                    .get()
                    .ok_or(LoanError::WrongLoan)?
                    .read_component::<P>(ordinal, cell, component)
            })
    }
}
impl<P: Scalar> std::fmt::Debug for BundlePin<P> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("BundlePin")
            .field(
                "identity",
                &self.record.payload.as_ref().map(|pin| pin.identity),
            )
            .finish_non_exhaustive()
    }
}
impl<P: Scalar> std::fmt::Debug for PublishedTile<P> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("PublishedTile")
            .field("pin", &self.pin)
            .finish()
    }
}
impl<P: Scalar> std::fmt::Debug for TileReader<'_, P> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TileReader")
            .field("identity", &self.bundle.identity)
            .field("extent", &self.bundle.declaration.extent)
            .finish_non_exhaustive()
    }
}
/// One format-erased right use edge; typed reading rechecks the captured native format.
#[derive(Debug)]
pub(crate) struct RecordPin {
    /// The same prepaid pin record, moved without cloning or acquiring another edge.
    pub(super) record: Rc<PinRecord>,
}
impl RecordPin {
    /// Erase only the zero-sized marker after complete request admission.
    pub(super) fn from_typed<P: Scalar>(pin: BundlePin<P>) -> Self {
        Self { record: pin.record }
    }
    /// Retained right reads require the requested native scalar format.
    pub(super) fn checked_reader<P: Scalar + 'static>(
        &self,
    ) -> Result<TileReader<'_, P>, LoanError> {
        checked_record_reader(&self.record)
    }
    /// Borrow one already prepaid selected scalar from this immutable fixed pin.
    pub(super) fn read_named_point<P: Scalar + 'static>(
        &self,
        channel: HostChannel,
        cell: usize,
    ) -> Result<P, LoanError> {
        let reader = self.checked_reader::<P>()?;
        reader
            .selected_owner(channel, cell, 0)?
            .matrix
            .read(reader.bundle.layout.components.index(cell, 0)?)
    }
    /// Original occupation remains independently authenticated after type erasure.
    pub(super) fn ticket(&self) -> Result<LoanTicket, LoanError> {
        record_ticket(&self.record)
    }
    /// Authenticate one original fixed target and its immutable filled coverage without a load.
    pub(super) fn qualified_external(
        &self,
        channel: HostChannel,
        symbol: &nrz_bindings::ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        qualified_record_external(&self.record, channel, symbol, entry)
    }
}
/// Authenticate one borrowed fixed pin without changing the use count.
fn qualified_record_external(
    record: &Rc<PinRecord>,
    channel: HostChannel,
    symbol: &nrz_bindings::ManagedSymbol,
    entry: usize,
) -> Result<bool, LoanError> {
    let pin = record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
    let bundle = pin.bundle.payload.as_ref().ok_or(LoanError::WrongLoan)?;
    if let Some(law) = &bundle.retained_law {
        law.validate()?;
    }
    match bundle.identity.format {
        crate::storage::Format::Binary32 => {
            checked_record_reader::<f32>(record)?;
        }
        crate::storage::Format::Binary64 => {
            checked_record_reader::<f64>(record)?;
        }
    }
    let original = match channel {
        HostChannel::Center => Some(bundle.declaration.symbols.value()),
        HostChannel::Total => bundle.declaration.symbols.bound(),
        HostChannel::Error => bundle.declaration.symbols.error(),
    }
    .ok_or(LoanError::TargetMismatch)?;
    let nrz_bindings::ManagedSymbol::Quantity(selected) = symbol else {
        return Err(LoanError::TargetMismatch);
    };
    if selected.node() != original.node() {
        return Err(LoanError::TargetMismatch);
    }
    let [rows, columns] = original.shape();
    let rows = usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?;
    let columns = usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?;
    if entry >= rows.checked_mul(columns).ok_or(LoanError::CountOverflow)? {
        return Err(LoanError::TargetMismatch);
    }
    let qualified = bundle.qualified[channel.index()].ok_or(LoanError::TargetMismatch)?;
    if qualified.identity != bundle.identity || qualified.channel != channel {
        return Err(LoanError::WrongLoan);
    }
    Ok(bit(&bundle.mask.words, entry % rows))
}
/// Typed and erased pins derive the same locator from their retained bundle.
fn record_ticket(record: &PinRecord) -> Result<LoanTicket, LoanError> {
    Ok(LoanTicket {
        identity: record
            .payload
            .as_ref()
            .and_then(|pin| pin.bundle.payload.as_ref())
            .ok_or(LoanError::WrongLoan)?
            .identity,
    })
}
/// Check the immutable origin before borrowing its native component map.
pub(in crate::loan) fn checked_record_reader<P: Scalar + 'static>(
    record: &Rc<PinRecord>,
) -> Result<TileReader<'_, P>, LoanError> {
    let pin = record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
    let bundle = pin.bundle.payload.as_ref().ok_or(LoanError::WrongLoan)?;
    if bundle.origin.evidence.is_some() || bundle.endpoints.is_some() {
        bundle.origin.validate_current(bundle)?;
    }
    layout_record_reader(record)
}
/// Current occupation authentication already checked the immutable origin in its own visit.
fn layout_record_reader<P: Scalar + 'static>(
    record: &Rc<PinRecord>,
) -> Result<TileReader<'_, P>, LoanError> {
    let pin = record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
    let bundle = pin.bundle.payload.as_ref().ok_or(LoanError::WrongLoan)?;
    let layout_matches = bundle.layout.axis == bundle.declaration.axis
        && bundle.layout.components.extent() == bundle.declaration.extent;
    if !layout_matches || bundle.mask.layout != bundle.identity.layout {
        return Err(LoanError::LayoutMismatch);
    }
    if bundle.identity.format != crate::storage::Format::of::<P>() {
        return Err(LoanError::LayoutMismatch);
    }
    Ok(TileReader {
        bundle,
        account: pin.account,
        marker: PhantomData,
    })
}
impl<P: Scalar + 'static> BundlePin<P> {
    /// Exact historical selected access, independent of current semantic availability.
    /// # Errors
    /// Refuses incomplete private shells or a mismatched scalar format.
    pub fn historical_reader(
        &self,
        account: &mut ExecutionAccount,
    ) -> Result<TileReader<'_, P>, LoanError> {
        let pin = self.record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
        account.authenticate(pin.account)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "historical reader", |budget| {
                let has_law = pin
                    .bundle
                    .payload
                    .as_ref()
                    .is_some_and(|bundle| bundle.retained_law.is_some());
                let prepared = pin.bundle.payload.as_ref().is_some_and(|bundle| {
                    bundle.endpoints.is_some()
                        || bundle
                            .origin
                            .evidence
                            .as_ref()
                            .is_some_and(|evidence| evidence.prepared.is_some())
                });
                let binary = pin
                    .bundle
                    .payload
                    .as_ref()
                    .and_then(|bundle| bundle.origin.evidence.as_ref())
                    .is_some_and(|evidence| evidence.endpoint_tokens.binary().is_some());
                charge(
                    budget,
                    3 + usize::from(has_law) + 3 * usize::from(prepared) + usize::from(binary),
                )?;
                let bundle = pin.bundle.payload.as_ref().ok_or(LoanError::WrongLoan)?;
                if let Some(law) = &bundle.retained_law {
                    law.validate()?;
                }
                self.checked_reader()
            })
    }
    /// Private layout checks borrow the complete owner after its charged law authentication.
    pub(super) fn checked_reader(&self) -> Result<TileReader<'_, P>, LoanError> {
        checked_record_reader(&self.record)
    }
    /// Current occupation authentication already checked this immutable owner.
    fn layout_reader(&self) -> Result<TileReader<'_, P>, LoanError> {
        layout_record_reader(&self.record)
    }
    /// Diagnostic locator carries no additional numerical use edge.
    /// # Errors
    /// Refuses an incomplete internal publication shell.
    pub fn ticket(&self) -> Result<LoanTicket, LoanError> {
        record_ticket(&self.record)
    }
}
impl<P: Scalar + 'static> PublishedTile<P> {
    /// Authenticate current exact occupations while borrowing both heap and initial pin.
    /// # Errors
    /// Refuses foreign, retired, replaced or otherwise stale current authority.
    pub fn reader<'a>(
        &'a self,
        heap: &'a Heap,
        account: &mut ExecutionAccount,
    ) -> Result<TileReader<'a, P>, LoanError> {
        self.reader_on(heap, account.identity, &mut account.ledger)
    }
    /// Internal callers retain their original ledger while reserving sibling owners.
    pub(in crate::loan) fn reader_on<'a>(
        &'a self,
        heap: &'a Heap,
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<TileReader<'a, P>, LoanError> {
        let pin = self
            .pin
            .record
            .payload
            .as_ref()
            .ok_or(LoanError::WrongLoan)?;
        if account != pin.account {
            return Err(LoanError::ForeignAccount);
        }
        budget.with_work_phase(super::FAMILY, "current reader", |budget| {
            heap.current_bundle(&self.pin, budget)?;
            charge(budget, 3)?;
            self.pin.layout_reader()
        })
    }
    /// Move the initial use edge into another owning facade without creating a new edge.
    #[must_use]
    pub fn into_pin(self) -> BundlePin<P> {
        self.pin
    }
    /// Borrow the initial pin for explicit charged duplication.
    #[must_use]
    pub const fn pin(&self) -> &BundlePin<P> {
        &self.pin
    }
}
impl<P: Scalar + 'static> TileReader<'_, P> {
    /// Reborrow the immutable bundle without adding a pin or extending its lifetime.
    pub(super) const fn reborrow(&self) -> TileReader<'_, P> {
        TileReader {
            bundle: self.bundle,
            account: self.account,
            marker: PhantomData,
        }
    }
    /// Declared capacity includes holes, which remain forbidden numerical reads.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.bundle.declaration.extent.rows()
    }
    /// Original explicit coverage assumption; successful storage does not upgrade it.
    #[must_use]
    pub const fn coverage(&self) -> crate::Coverage {
        self.bundle.declaration.coverage
    }
    /// Checked filled membership charges the authenticated original account.
    /// # Errors
    /// Refuses another account, out-of-capacity cells or exhausted Work.
    pub fn contains(&self, cell: usize, account: &mut ExecutionAccount) -> Result<bool, LoanError> {
        account.authenticate(self.account)?;
        if cell >= self.capacity() {
            return Err(LoanError::LayoutMismatch);
        }
        account
            .ledger
            .with_work_phase(super::FAMILY, "selected coverage", |budget| {
                charge(budget, 1)?;
                Ok(bit(&self.bundle.mask.words, cell))
            })
    }
    /// Load exactly one selected initialized component on the pin's original ledger.
    /// # Errors
    /// Refuses holes before touching numerical storage, absent channels, bounds and Work.
    pub fn read_component(
        &self,
        channel: HostChannel,
        cell: usize,
        component: usize,
        account: &mut ExecutionAccount,
    ) -> Result<P, LoanError> {
        account.authenticate(self.account)?;
        let owner = self.selected_owner(channel, cell, component)?;
        account
            .ledger
            .with_work_phase(super::FAMILY, "selected load", |budget| {
                charge(budget, 1)?;
                owner
                    .matrix
                    .read(self.bundle.layout.components.index(cell, component)?)
            })
    }
    /// Report the immutable publication boundary of this tile's numerical error channel.
    ///
    /// A copy reports the scope of the arithmetic that last produced its companion,
    /// or `HostInput` for a host companion. The metadata survives input retirement.
    #[must_use]
    pub fn numerical_error_scope(&self) -> super::NumericalErrorScope {
        self.bundle
            .origin
            .evidence
            .as_ref()
            .map_or(super::NumericalErrorScope::HostInput, |evidence| {
                evidence.error_scope
            })
    }
    /// The prepaid application reader shares every address and attachment check.
    pub(super) fn read_prepaid(
        &self,
        channel: HostChannel,
        cell: usize,
        component: usize,
        _permit: &super::application::evaluation::Traversal,
    ) -> Result<P, LoanError> {
        self.selected_owner(channel, cell, component)?
            .matrix
            .read(self.bundle.layout.components.index(cell, component)?)
    }
    /// Refuse holes and invalid attachment authority before touching numerical storage.
    pub(super) fn selected_owner(
        &self,
        channel: HostChannel,
        cell: usize,
        component: usize,
    ) -> Result<&super::payload::PublishedChannel, LoanError> {
        if cell >= self.capacity() || component >= self.bundle.declaration.extent.columns() {
            return Err(LoanError::LayoutMismatch);
        }
        if !bit(&self.bundle.mask.words, cell) {
            return Err(LoanError::CoverageMismatch);
        }
        if self.bundle.origin.evidence.as_ref().is_some()
            && !matches!(
                self.bundle.origin.outcome(cell)?,
                super::application::CellOutcome::Completed
            )
        {
            return Err(LoanError::CoverageMismatch);
        }
        let qualified =
            self.bundle.qualified[channel.index()].ok_or(LoanError::CoverageMismatch)?;
        if qualified.identity != self.bundle.identity || qualified.channel != channel {
            return Err(LoanError::CoverageMismatch);
        }
        self.bundle.channels[channel.index()]
            .as_ref()
            .ok_or(LoanError::UnsupportedContract)
    }
    /// Inspect one immutable result outcome on this pin's original account.
    /// # Errors
    /// Refuses host origins, out-of-capacity cells, foreign accounts and exhausted Work.
    pub fn application_outcome(
        &self,
        cell: usize,
        account: &mut ExecutionAccount,
    ) -> Result<&super::application::CellOutcome, LoanError> {
        account.authenticate(self.account)?;
        account
            .ledger
            .with_work_phase(super::application::FAMILY, "result outcome", |budget| {
                charge(budget, 1)?;
                self.bundle.origin.outcome(cell)
            })
    }
}
impl Heap {
    /// Retain a current general publication through a separately funded use.
    /// # Errors
    /// Refuses a foreign or retired root, substituted use, exhausted Work or byte capacity.
    pub fn retain_general_pin(
        &mut self,
        pin: &GeneralBundlePin,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralBundlePin, LoanError> {
        let account_identity = account.identity;
        let bundle = account.ledger.with_work_phase(
            super::FAMILY,
            "general retained-use authentication",
            |budget| {
                charge(budget, 1)?;
                if pin.record.group.scope != self.scope || pin.record.account != account_identity {
                    return Err(LoanError::ForeignOwner);
                }
                pin.checked_reader()?;
                let group = self.loans.general_group(pin.record.group)?;
                let GeneralState::Published(bundle) = &group.state else {
                    return Err(LoanError::StaleOccupation);
                };
                if !Rc::ptr_eq(bundle, &pin.record.bundle) {
                    return Err(LoanError::WrongLoan);
                }
                Ok(Rc::clone(bundle))
            },
        )?;
        self.make_general_use(bundle, account)
    }

    /// Prepare one header, possible debit-table replacement and retaining edge.
    fn make_general_use(
        &mut self,
        bundle: Rc<GeneralBundleOwner>,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralBundlePin, LoanError> {
        account.ledger.with_work_phase(
            super::FAMILY,
            "general retained-use acquisition",
            |budget| {
                // One debit record, two possible allocations and one bundle edge,
                // each with its prepaid acquisition and cleanup entitlement.
                charge(budget, 8)?;
                let revision = self.loans.next_revision()?;
                let debit_slot = self.loans.vacant_debits(1)?[0];
                let debits = debit_slot
                    .checked_add(1)
                    .ok_or(LoanError::CountOverflow)?
                    .max(self.loans.debits.capacity());
                self.limits.check_inventory_records(debits)?;
                let (growth, old) =
                    super::lifecycle::admission::growth(&self.loans.debits, debits)?;
                let bytes = rc_bytes::<GeneralUseRecord>();
                charge(budget, self.resource_work()?)?;
                self.preflight_resources_scoped(
                    ResourcePlan {
                        retained: bytes.checked_add(growth).ok_or(LoanError::ByteOverflow)?,
                        scratch: old.checked_mul(2).ok_or(LoanError::ByteOverflow)?,
                        ..ResourcePlan::default()
                    },
                    ResourcePolicy::from_budget(budget),
                    Some(old),
                )?;
                let identity = bundle.payload.get().ok_or(LoanError::WrongLoan)?.identity;
                let mut guard =
                    super::preparation::Preparation::new(super::registry::CleanupReceipt {
                        identity: identity.receipt,
                        allocations: 2,
                        records: 1,
                        edges: 1,
                    });
                super::lifecycle::admission::grow_tracked(
                    &mut self.loans.debits,
                    debits,
                    &mut guard,
                )?;
                let key = crate::heap::identity::identity()?;
                #[cfg(test)]
                super::fault::before()?;
                let record = Rc::new(GeneralUseRecord {
                    identity: key,
                    account: account.identity,
                    group: identity,
                    bundle,
                    token: Token {
                        slot: debit_slot,
                        key,
                        receipt: identity.receipt,
                    },
                });
                guard.acquired(false)?;
                let receipt = guard.finish()?;
                if receipt.identity != identity.receipt {
                    return Err(LoanError::WrongLoan);
                }
                self.loans.install(
                    debit_slot,
                    Debit {
                        kind: AllocationKind::GeneralUse(Rc::downgrade(&record)),
                        owner: DebitOwner::General {
                            identity,
                            format: None,
                        },
                        key,
                        elements: 0,
                        bytes,
                    },
                );
                self.loans.revision = revision;
                Ok(GeneralBundlePin { record })
            },
        )
    }

    /// Current access pairs the supplied pin with the exact live registry root.
    pub(super) fn current_bundle<P: Scalar + 'static>(
        &self,
        pin: &BundlePin<P>,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        self.current_record(&pin.record, budget)
    }
    /// Current pin checks retain their original event-by-event charging boundary.
    pub(super) fn current_record(
        &self,
        record: &Rc<PinRecord>,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        self.current_record_visits(record, &mut |visits| charge(budget, visits))
    }
    /// Current bundle checks retain their original event-by-event charging boundary.
    pub(in crate::loan) fn current_owner(
        &self,
        bundle: &Bundle,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        self.current_owner_visits(bundle, &mut |visits| charge(budget, visits))
    }
    /// Closed LC admission prepays the complete host and mapped visit inventory together.
    pub(in crate::loan) fn current_lc_pair_prepaid(
        &self,
        original: &Bundle,
        mapped: &Rc<PinRecord>,
    ) -> Result<(), LoanError> {
        self.current_owner_visits(original, &mut |visits| {
            #[cfg(test)]
            super::fault::lc_pair_visit(visits);
            let _ = visits;
            Ok(())
        })?;
        self.current_record_visits(mapped, &mut |visits| {
            #[cfg(test)]
            super::fault::lc_pair_visit(visits);
            let _ = visits;
            Ok(())
        })
    }
    /// Typed and erased pins share the exact current-occupation and registry-index checks.
    fn current_record_visits(
        &self,
        record: &Rc<PinRecord>,
        visit: &mut impl FnMut(usize) -> Result<(), LoanError>,
    ) -> Result<(), LoanError> {
        visit(1)?;
        let ticket = record_ticket(record)?;
        if ticket.identity.scope != self.scope {
            return Err(LoanError::ForeignOwner);
        }
        visit(1)?;
        let group = self.loans.group(ticket.identity)?;
        let State::Published(owner) = &group.state else {
            return Err(LoanError::StaleDependency);
        };
        let payload = record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
        if !Rc::ptr_eq(owner, &payload.bundle) {
            return Err(LoanError::StaleDependency);
        }
        visit(1)?;
        let indexed = self
            .loans
            .pins
            .get(payload.index)
            .and_then(Option::as_ref)
            .is_some_and(|entry| {
                entry.identity == payload.identity
                    && entry
                        .witness
                        .as_ref()
                        .is_some_and(|witness| witness.ptr_eq(&Rc::downgrade(record)))
            });
        if !indexed || payload.identity != payload.token.key {
            return Err(LoanError::WrongLoan);
        }
        let bundle = owner.payload.as_ref().ok_or(LoanError::WrongLoan)?;
        self.current_owner_visits(bundle, visit)
    }
    /// Bare tickets and retained pins share the same declaration, attachment and native checks.
    fn current_owner_visits(
        &self,
        bundle: &Bundle,
        visit: &mut impl FnMut(usize) -> Result<(), LoanError>,
    ) -> Result<(), LoanError> {
        let channels = bundle.channels.iter().flatten().count();
        visit(
            channels
                + 2 * usize::from(bundle.endpoints.is_some())
                + 5
                + usize::from(bundle.origin.evidence.is_some())
                + usize::from(
                    bundle
                        .origin
                        .evidence
                        .as_ref()
                        .is_some_and(|evidence| evidence.endpoint_tokens.binary().is_some()),
                )
                + bundle
                    .retained_law
                    .as_ref()
                    .map_or(0, |law| law.validation_work()),
        )?;
        self.validate_published_bundle(bundle)?;
        visit(channels + 1 + 3 * usize::from(bundle.endpoints.is_some()))?;
        bundle.origin.validate_current(bundle)?;
        if bundle.layout.axis != bundle.declaration.axis
            || bundle.layout.components.extent() != bundle.declaration.extent
        {
            return Err(LoanError::LayoutMismatch);
        }
        for key in bundle.identity.channels.into_iter().flatten() {
            visit(1)?;
            let crate::heap::descriptors::DescriptorRecord::Managed(record) =
                self.descriptors.slots.get(key)?
            else {
                return Err(LoanError::StaleDependency);
            };
            if record.identity != bundle.identity
                || record.filled != bundle.qualified[record.channel.index()].is_some()
            {
                return Err(LoanError::StaleDependency);
            }
        }
        visit(3)?;
        self.mask(bundle.identity.mask, bundle.identity.layout)?;
        Ok(())
    }
    /// Acquire a distinct charged use from a current bare locator.
    /// # Errors
    /// Refuses pending, foreign or stale occupations and exhausted original resources.
    pub fn acquire_pin<P: Scalar + 'static>(
        &mut self,
        ticket: LoanTicket,
        account: &mut ExecutionAccount,
    ) -> Result<BundlePin<P>, LoanError> {
        let bundle = account.ledger.with_work_phase(
            super::FAMILY,
            "ticket-to-pin authentication",
            |budget| {
                charge(budget, 2)?;
                if ticket.identity.scope != self.scope {
                    return Err(LoanError::ForeignOwner);
                }
                if ticket.identity.format != crate::storage::Format::of::<P>() {
                    return Err(LoanError::LayoutMismatch);
                }
                let group = self.loans.group(ticket.identity)?;
                let State::Published(bundle) = &group.state else {
                    return Err(crate::HeapError::OwnershipPending.into());
                };
                self.current_owner(bundle.payload.as_ref().ok_or(LoanError::WrongLoan)?, budget)?;
                Ok(Rc::clone(bundle))
            },
        )?;
        self.make_pin(bundle, account)
    }
    /// Duplicate a retained pin with a separately charged independent lifetime.
    /// # Errors
    /// Refuses a foreign owner, invalid shell or insufficient metadata/Work capacity.
    pub fn retain_pin<P: Scalar + 'static>(
        &mut self,
        pin: &BundlePin<P>,
        account: &mut ExecutionAccount,
    ) -> Result<BundlePin<P>, LoanError> {
        account
            .ledger
            .with_work_phase(super::FAMILY, "retained pin authentication", |budget| {
                self.current_bundle(pin, budget)
            })?;
        let payload = pin.record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
        self.make_pin(Rc::clone(&payload.bundle), account)
    }
    /// End exactly one prepaid use edge and observe the zero-new-Work release phase.
    /// # Errors
    /// Returns the same pin for a foreign heap/account or an incomplete private shell.
    pub fn release_pin<P: Scalar + 'static>(
        &mut self,
        pin: BundlePin<P>,
        account: &mut ExecutionAccount,
    ) -> Result<(), (LoanError, BundlePin<P>)> {
        let checked = pin.ticket().and_then(|ticket| {
            if ticket.identity.scope != self.scope {
                return Err(LoanError::ForeignOwner);
            }
            let payload = pin.record.payload.as_ref().ok_or(LoanError::WrongLoan)?;
            account.authenticate(payload.account)
        });
        if let Err(error) = checked {
            return Err((error, pin));
        }
        let result = account
            .ledger
            .with_work_phase(super::FAMILY, "prepaid pin release", |_| {
                drop(pin);
                Ok::<(), std::convert::Infallible>(())
            });
        match result {
            Ok(()) => Ok(()),
            Err(never) => match never {},
        }
    }
    /// Reserve header and weak index before the new public edge can escape.
    fn make_pin<P: Scalar + 'static>(
        &mut self,
        bundle: Rc<super::registry::BundleOwner>,
        account: &mut ExecutionAccount,
    ) -> Result<BundlePin<P>, LoanError> {
        account
            .ledger
            .with_work_phase(super::FAMILY, "pin acquisition", |budget| {
                let identity = bundle
                    .payload
                    .as_ref()
                    .ok_or(LoanError::WrongLoan)?
                    .identity;
                let PinPlan {
                    revision,
                    pin_slot,
                    pins,
                    debit_slot,
                    debits,
                    allocations,
                } = pin_plan(self, budget)?;
                let bytes = rc_bytes::<PinRecord>();
                charge(budget, 10)?;
                let mut guard =
                    super::preparation::Preparation::new(super::registry::CleanupReceipt {
                        identity: identity.receipt,
                        allocations,
                        records: 2,
                        edges: 0,
                    });
                super::lifecycle::admission::grow_tracked(&mut self.loans.pins, pins, &mut guard)?;
                super::lifecycle::admission::grow_tracked(
                    &mut self.loans.debits,
                    debits,
                    &mut guard,
                )?;
                let key = crate::heap::identity::identity()?;
                let pin = key;
                #[cfg(test)]
                super::fault::before()?;
                let record = Rc::new(PinRecord {
                    payload: Some(PinPayload {
                        identity: pin,
                        account: account.identity,
                        index: pin_slot,
                        bundle,
                        token: Token {
                            slot: debit_slot,
                            key,
                            receipt: identity.receipt,
                        },
                    }),
                });
                guard.acquired(false)?;
                let receipt = guard.finish()?;
                if receipt.identity != identity.receipt {
                    return Err(LoanError::WrongLoan);
                }
                self.loans.install(
                    debit_slot,
                    Debit {
                        kind: super::registry::AllocationKind::Pin,
                        owner: crate::loan::registry::DebitOwner::Bundle(identity),
                        key,
                        elements: 0,
                        bytes,
                    },
                );
                self.loans.install_pin(
                    pin_slot,
                    PinIndex {
                        identity: pin,
                        witness: Some(Rc::downgrade(&record)),
                        debit: (debit_slot, key),
                    },
                );
                self.loans.revision = revision;
                Ok(BundlePin {
                    record,
                    marker: PhantomData,
                })
            })
    }
}

/// Prepared weak/debit positions and exact replacement capacities for one independent pin.
struct PinPlan {
    /// Mutation revision preserving every pending producer's terminal successor.
    revision: u64,
    /// Exact weak-index row.
    pin_slot: usize,
    /// Complete prepared weak-index capacity.
    pins: usize,
    /// Exact unique header-debit row.
    debit_slot: usize,
    /// Complete prepared debit capacity.
    debits: usize,
    /// Newly allocated pin header and replacement buffers.
    allocations: usize,
}
/// Plan all table scans and simultaneous bytes before constructing any new pin allocation.
fn pin_plan(heap: &Heap, budget: &mut nrz_bindings::Budget) -> Result<PinPlan, LoanError> {
    let revision = heap.loans.next_revision()?;
    charge(budget, 1)?;
    let pin_slot = heap.loans.vacant_pin();
    let pins = pin_slot
        .checked_add(1)
        .ok_or(LoanError::CountOverflow)?
        .max(heap.loans.pins.capacity());
    charge(budget, 1)?;
    let debit_slot = heap.loans.vacant_debits(1)?[0];
    let debits = debit_slot
        .checked_add(1)
        .ok_or(LoanError::CountOverflow)?
        .max(heap.loans.debits.capacity());
    heap.limits.check_inventory_records(pins)?;
    heap.limits.check_inventory_records(debits)?;
    let (pin_growth, old_pins) = super::lifecycle::admission::growth(&heap.loans.pins, pins)?;
    let (debit_growth, old_debits) =
        super::lifecycle::admission::growth(&heap.loans.debits, debits)?;
    let tables = pin_growth
        .checked_add(debit_growth)
        .ok_or(LoanError::ByteOverflow)?;
    let old_tables = old_pins
        .checked_add(old_debits)
        .ok_or(LoanError::ByteOverflow)?;
    let bytes = rc_bytes::<PinRecord>();
    charge(budget, heap.resource_work()?)?;
    heap.preflight_resources_scoped(
        ResourcePlan {
            retained: bytes.checked_add(tables).ok_or(LoanError::ByteOverflow)?,
            scratch: old_tables.checked_mul(2).ok_or(LoanError::ByteOverflow)?,
            ..ResourcePlan::default()
        },
        ResourcePolicy::from_budget(budget),
        Some(old_tables),
    )?;
    // Authentication, creation, two prepared records, destruction and one pin drop.
    let allocations = 1 + usize::from(pin_growth != 0) + usize::from(debit_growth != 0);
    Ok(PinPlan {
        revision,
        pin_slot,
        pins,
        debit_slot,
        debits,
        allocations,
    })
}

impl GeneralBundlePin {
    /// Immutable publication and descriptor/mask occupations in original order.
    /// # Errors
    /// Refuses a foreign use or missing channel.
    pub fn channel_identity(&self, channel: usize) -> Result<[u64; 5], LoanError> {
        self.checked_reader()?;
        self.record.channel_identity(channel)
    }

    /// Original filled mask generation, scoped by the full channel identity.
    /// # Errors
    /// Refuses a substituted pin or missing channel.
    pub fn channel_version(&self, channel: usize) -> Result<u64, LoanError> {
        Ok(self.channel_identity(channel)?[4])
    }
}

impl super::registry::GeneralUseRecord {
    /// Identify the original occupation even after retirement.
    pub(super) fn channel_identity(&self, channel: usize) -> Result<[u64; 5], LoanError> {
        let bundle = self.bundle.payload.get().ok_or(LoanError::WrongLoan)?;
        let occupation = bundle
            .channels
            .get(channel)
            .ok_or(LoanError::TargetMismatch)?
            .occupation;
        Ok([
            self.group.nonce,
            u64::try_from(occupation.channel.slot).map_err(|_| LoanError::CountOverflow)?,
            occupation.channel.generation,
            u64::try_from(occupation.mask.key.slot).map_err(|_| LoanError::CountOverflow)?,
            occupation.mask.key.generation,
        ])
    }
}

impl GeneralPublishedTile {
    /// Return the immutable source occupation for an original channel.
    /// # Errors
    /// Refuses a missing channel or invalid publication.
    pub fn channel_identity(&self, channel: usize) -> Result<[u64; 5], LoanError> {
        self.pin.channel_identity(channel)
    }

    /// Return the original mask generation.
    /// # Errors
    /// Refuses a missing channel or invalid publication.
    pub fn channel_version(&self, channel: usize) -> Result<u64, LoanError> {
        self.pin.channel_version(channel)
    }
}
impl GeneralTileReader<'_> {
    /// Borrow original exact associations from this qualified use.
    /// # Errors
    /// Refuses another publication family.
    pub fn isolation(&self) -> Result<super::IsolationReader<'_>, LoanError> {
        super::IsolationReader::new(&self.record.bundle, self.account)
    }
}
