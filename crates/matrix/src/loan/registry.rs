// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed producer outcomes and per-occupation debits outlive detached capabilities.

use super::{HostChannel, LoanError, payload::PublishedChannel};
use crate::{
    CellAxis, CellLayoutVersion, Extent, MaskVersion, heap::identity::Key, storage::Format,
};
use std::rc::{Rc, Weak};

/// Copyable diagnostic locator; it conveys no ownership or numerical retention.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LoanTicket {
    /// Exact sealed identity, including grouped occupations.
    pub(super) identity: Identity,
}
/// General diagnostic locator carries the complete compact request authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct GeneralLoanTicket {
    /// Sealed root identity, including the adopted declaration membership.
    pub(super) identity: GeneralIdentity,
}
/// Complete authority authenticated before inspecting a returned payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Identity {
    /// Owning heap scope.
    pub(super) scope: u64,
    /// Original ledger identity.
    pub(super) account: u64,
    /// Root occupation shared by the group record.
    pub(super) root: Key,
    /// Every present channel's occupied descriptor.
    pub(super) channels: [Option<Key>; 3],
    /// Exact prospective native layout.
    pub(super) layout: CellLayoutVersion,
    /// Exact prospective native filled mask.
    pub(super) mask: MaskVersion,
    /// Nonwrapping request identity.
    pub(super) request: u64,
    /// Nonwrapping nonce.
    pub(super) nonce: u64,
    /// Original declaration and absence scope.
    pub(super) declaration: u64,
    /// Unique prepaid cleanup receipt.
    pub(super) receipt: u64,
    /// Sealed precision.
    pub(super) format: Format,
}
/// General root authority omits fixed channel, layout, mask and format arrays.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct GeneralIdentity {
    /// Owning heap scope.
    pub(super) scope: u64,
    /// Original execution account.
    pub(super) account: u64,
    /// Exact separately reserved root occupation.
    pub(super) root: Key,
    /// Nonwrapping request identity.
    pub(super) request: u64,
    /// Nonwrapping loan nonce.
    pub(super) nonce: u64,
    /// Adopted fresh symbol membership identity.
    pub(super) declaration: u64,
    /// Unique prepaid cleanup receipt.
    pub(super) receipt: u64,
}
/// A checked ordinal and exact channel occupation extend one general root identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct GeneralChannelIdentity {
    /// Complete general root identity.
    pub(super) group: GeneralIdentity,
    /// Position in the checked ordered declaration.
    pub(super) ordinal: usize,
    /// Nonreused descriptor occupation of this channel.
    pub(super) channel: Key,
}
/// Native reservations retained until general root reclamation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct GeneralChannelOccupation {
    /// Exact separately reserved descriptor slot.
    pub(super) channel: Key,
    /// This channel's own component layout version.
    pub(super) layout: CellLayoutVersion,
    /// This channel's own filled-mask version.
    pub(super) mask: MaskVersion,
}
/// Nonnumerical general root in the existing descriptor table.
#[derive(Debug)]
pub(crate) struct GeneralRootDescriptor {
    /// Compact root authority.
    pub(super) identity: GeneralIdentity,
}
/// One general channel in the existing descriptor table.
#[derive(Debug)]
pub(crate) struct GeneralChannelDescriptor {
    /// Compact group, ordinal and exact occupation.
    pub(super) identity: GeneralChannelIdentity,
    /// Filled attachment exists only after complete publication.
    pub(super) filled: bool,
}

/// General tags retain the established 248-byte record and 256-byte slot stride.
/// ´test:unit:loan-general-descriptor-row-layout´
#[test]
fn loan_general_descriptor_row_layout() {
    use std::mem::size_of;

    assert_eq!(size_of::<GeneralIdentity>(), 64);
    assert_eq!(size_of::<GeneralChannelIdentity>(), 88);
    assert_eq!(size_of::<GeneralRootDescriptor>(), 64);
    assert_eq!(size_of::<GeneralChannelDescriptor>(), 96);
    assert_eq!(size_of::<GeneralGroup>(), 152);
    assert_eq!(size_of::<Option<GroupEntry>>(), 1032);
    assert_eq!(size_of::<crate::heap::descriptors::DescriptorRecord>(), 248);
    assert_eq!(
        size_of::<(u64, Option<crate::heap::descriptors::DescriptorRecord>)>(),
        256
    );
}
/// Native general owners retain measured independent headers and fixed shared strides.
/// ´test:unit:loan-general-native-owner-layout´
#[test]
fn loan_general_native_owner_layout() {
    use std::mem::size_of;

    assert_eq!(
        [
            size_of::<GeneralBundle>(),
            size_of::<GeneralBundleOwner>(),
            size_of::<GeneralPublishedChannel>(),
            size_of::<GeneralQualifiedMaskVersion>(),
            size_of::<GeneralUseRecord>(),
            size_of::<GeneralExternalUse>(),
            size_of::<Option<Debit>>(),
            size_of::<super::reader::GeneralBundlePin>(),
            size_of::<super::reader::GeneralPublishedTile>(),
            size_of::<super::reader::GeneralTileReader<'_>>(),
        ],
        [344, 352, 248, 160, 112, 16, 264, 8, 8, 16]
    );
}
/// A general qualified reader checks original target, version and hole before any load.
#[cfg(test)]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs one complete original and numerical owner chain"
)]
fn general_qualified_reader<P: nrz_scalar::Scalar + From<f32> + PartialEq + 'static>()
-> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{
        BindingSymbols, Budget, Descriptor, Limits, ManagedChannel, ManagedInventory, ManagedRole,
        ManagedSymbol,
    };

    let heap = crate::Heap::new(crate::HeapLimits::default())?;
    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [false, false], &mut budget)?;
    let original = ManagedSymbol::Quantity(symbols.value().clone());
    let inventory = ManagedInventory::check(
        vec![ManagedChannel::new(
            original.clone(),
            ManagedRole::Value,
            vec![vec![], vec![]],
        )],
        &mut budget,
    )?;
    let mut account = super::ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let membership = match heap.prepare_managed_membership(
        super::ManagedMembershipRequest::new(vec![original.clone()], inventory),
        &mut account,
    ) {
        super::ManagedMembershipOutcome::Prepared(membership) => membership,
        super::ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let declaration = super::GeneralTileDeclaration::from_membership(membership);
    let axis = heap.create_cell_axis(2, &mut budget)?;
    let identity = GeneralIdentity {
        scope: heap.scope,
        account: account.identity,
        root: Key {
            slot: 0,
            generation: 1,
        },
        request: 2,
        nonce: 3,
        declaration: declaration.identity(),
        receipt: 4,
    };
    let layout_version = CellLayoutVersion {
        scope: heap.scope,
        key: Key {
            slot: 0,
            generation: 5,
        },
    };
    let mask_version = MaskVersion {
        scope: heap.scope,
        key: Key {
            slot: 0,
            generation: 6,
        },
        layout: layout_version,
    };
    let occupation = GeneralChannelOccupation {
        channel: Key {
            slot: 1,
            generation: 7,
        },
        layout: layout_version,
        mask: mask_version,
    };
    let mut matrix = super::payload::Numerical::zeroed::<P>(2)?;
    matrix.write(0, P::from(3.0_f32))?;
    let extent = Extent::new(2, 1)?;
    let layout = Rc::new(crate::mask::storage::LayoutRecord {
        axis,
        components: crate::Layout::contiguous(extent)?,
        gather: None,
    });
    let mask = Rc::new(crate::mask::storage::MaskRecord {
        layout: layout_version,
        words: vec![1],
    });
    let (incidence, _) = super::lifecycle::publication::closure::ForwardIncidence::from_inventory(
        declaration.inventory(),
        &mut budget,
    )?;
    let mut bundle = GeneralBundle {
        identity,
        declaration,
        channels: vec![GeneralPublishedChannel {
            occupation,
            axis,
            extent,
            format: Format::of::<P>(),
            layout,
            mask,
            payload: PublishedChannel {
                matrix,
                token: Token {
                    slot: 0,
                    key: 8,
                    receipt: identity.receipt,
                },
            },
        }]
        .into_boxed_slice(),
        qualified: vec![Some(GeneralQualifiedMaskVersion {
            identity: GeneralChannelIdentity {
                group: identity,
                ordinal: 0,
                channel: occupation.channel,
            },
            layout: layout_version,
            mask: mask_version,
        })]
        .into_boxed_slice(),
        incidence,
        external: Vec::new(),
        selections: Vec::new(),
        cleanup: CleanupReceipt::empty(identity.receipt),
    };
    assert!(bundle.qualified_external(0, &original, 0)?);
    assert!(!bundle.qualified_external(0, &original, 1)?);
    assert_eq!(bundle.read_component::<P>(0, 0, 0)?, P::from(3.0_f32));
    assert!(matches!(
        bundle.read_component::<P>(0, 1, 0),
        Err(LoanError::CoverageMismatch)
    ));
    assert!(matches!(
        bundle.qualified_external(0, &original, 2),
        Err(LoanError::TargetMismatch)
    ));
    bundle.qualified[0]
        .as_mut()
        .ok_or(LoanError::WrongLoan)?
        .mask
        .key
        .generation += 1;
    assert!(matches!(
        bundle.read_component::<P>(0, 0, 0),
        Err(LoanError::WrongLoan)
    ));
    bundle.qualified[0]
        .as_mut()
        .ok_or(LoanError::WrongLoan)?
        .mask
        .key
        .generation -= 1;
    let owner = Rc::new(GeneralBundleOwner {
        payload: std::cell::OnceCell::from(bundle),
        sincos: std::cell::OnceCell::new(),
    });
    let use_record = Rc::new(GeneralUseRecord {
        identity: 9,
        account: account.identity,
        group: identity,
        bundle: owner,
        token: Token {
            slot: 1,
            key: 9,
            receipt: identity.receipt,
        },
    });
    let pin = super::reader::GeneralBundlePin {
        record: Rc::clone(&use_record),
    };
    let reader = pin.historical_reader(&mut account)?;
    assert!(reader.contains(0, 0, &mut account)?);
    assert!(!reader.contains(0, 1, &mut account)?);
    match Format::of::<P>() {
        Format::Binary32 => {
            assert_eq!(reader.read_f32(0, 0, 0, &mut account)?, 3.0_f32);
            assert!(matches!(
                reader.read_f64(0, 0, 0, &mut account),
                Err(LoanError::LayoutMismatch)
            ));
        }
        Format::Binary64 => {
            assert_eq!(reader.read_f64(0, 0, 0, &mut account)?, 3.0_f64);
            assert!(matches!(
                reader.read_f32(0, 0, 0, &mut account),
                Err(LoanError::LayoutMismatch)
            ));
        }
    }
    assert!(matches!(
        reader.read_f32(0, 1, 0, &mut account),
        Err(LoanError::CoverageMismatch)
    ));
    assert_eq!(pin.ticket()?.identity, identity);
    let substituted = super::reader::GeneralBundlePin {
        record: Rc::new(GeneralUseRecord {
            identity: 10,
            account: account.identity,
            group: identity,
            bundle: Rc::clone(&use_record.bundle),
            token: Token {
                slot: 1,
                key: 9,
                receipt: identity.receipt,
            },
        }),
    };
    assert!(matches!(
        substituted.historical_reader(&mut account),
        Err(LoanError::WrongLoan)
    ));
    let external = GeneralExternalUse::General(use_record);
    assert!(external.qualified_external(GeneralTargetChannel::General(0), &original, 0)?);
    assert!(!external.qualified_external(GeneralTargetChannel::General(0), &original, 1)?);
    assert!(matches!(
        external.qualified_external(
            GeneralTargetChannel::Fixed(HostChannel::Center),
            &original,
            0
        ),
        Err(LoanError::TargetMismatch)
    ));
    Ok(())
}

/// ´test:unit:loan-general-qualified-reader-both-formats´
#[test]
fn loan_general_qualified_reader_both_formats() -> Result<(), Box<dyn std::error::Error>> {
    general_qualified_reader::<f32>()?;
    general_qualified_reader::<f64>()
}
/// A general root cannot be read as a fixed producer by the shared table accessor.
/// ´test:unit:loan-general-group-alternative-is-closed´
#[test]
fn loan_general_group_alternative_is_closed() -> Result<(), LoanError> {
    let identity = GeneralIdentity {
        scope: 1,
        account: 2,
        root: Key {
            slot: 0,
            generation: 3,
        },
        request: 4,
        nonce: 5,
        declaration: 6,
        receipt: 7,
    };
    let entry = GroupEntry::General(Box::new(GeneralGroup {
        identity,
        channels: Vec::new().into_boxed_slice(),
        debits: Vec::new().into_boxed_slice(),
        group_debit: (usize::MAX, 0),
        locator_debit: (usize::MAX, 0),
        state: GeneralState::Reserved,
        outcome: GeneralTerminal::Pending,
        delivered: false,
    }));
    assert!(entry.fixed().is_none());
    let mut registry = Registry::new(1);
    registry.groups.push(Some(entry));
    let group = registry.general_group(identity)?;
    assert_eq!(group.identity, identity);
    assert!(group.debits.is_empty());
    assert!(!group.delivered);
    let mut substitute = identity;
    substitute.declaration += 1;
    assert!(matches!(
        registry.general_group(substitute),
        Err(LoanError::WrongLoan)
    ));
    let mut stale = identity;
    stale.root.generation += 1;
    assert!(matches!(
        registry.general_group(stale),
        Err(LoanError::StaleOccupation)
    ));
    Ok(())
}
/// A general root participates in the shared scan without fixed-record authentication.
/// ´test:unit:loan-general-reserved-scan-dispatch´
#[test]
fn loan_general_reserved_scan_dispatch() -> Result<(), Box<dyn std::error::Error>> {
    let mut heap = crate::Heap::new(crate::HeapLimits::default())?;
    let mut account =
        super::ExecutionAccount::new(nrz_bindings::Budget::new(nrz_bindings::Limits::default())?)?;
    let identity = GeneralIdentity {
        scope: heap.scope,
        account: account.identity,
        root: Key {
            slot: 0,
            generation: 1,
        },
        request: 2,
        nonce: 3,
        declaration: 4,
        receipt: 5,
    };
    heap.loans
        .groups
        .push(Some(GroupEntry::General(Box::new(GeneralGroup {
            identity,
            channels: Vec::new().into_boxed_slice(),
            debits: Vec::new().into_boxed_slice(),
            group_debit: (usize::MAX, 0),
            locator_debit: (usize::MAX, 0),
            state: GeneralState::Reserved,
            outcome: GeneralTerminal::Pending,
            delivered: false,
        }))));
    assert!(matches!(
        heap.reconcile_detached(&mut account, 1, None),
        super::ScanOutcome::Complete
    ));
    assert!(matches!(
        heap.take_general_producer_outcome(GeneralLoanTicket { identity }, &mut account)?,
        GeneralProducerOutcome::Pending
    ));
    Ok(())
}
/// General debit planning preserves ascending vacancy and append order.
/// ´test:unit:loan-general-debit-locator-order´
#[test]
fn loan_general_debit_locator_order() -> Result<(), LoanError> {
    let mut registry = Registry::new(8);
    registry.debits.resize_with(3, || None);
    registry.debits[1] = Some(Debit {
        kind: AllocationKind::Numerical,
        owner: DebitOwner::Constant(1),
        key: 7,
        elements: 0,
        bytes: 0,
    });
    let mut positions = [usize::MAX; 4];
    assert_eq!(registry.vacant_inventory_into(&mut positions)?, (3, 2));
    assert_eq!(positions, [0, 2, 3, 4]);
    assert_eq!(registry.vacant_inventory_into(&mut [])?, (3, 2));
    assert_eq!(GeneralHeaderDebit::total(0)?, GeneralHeaderDebit::COUNT);
    assert_eq!(
        GeneralHeaderDebit::total(4)?,
        4 * 6 + GeneralHeaderDebit::COUNT
    );
    assert_eq!(GeneralHeaderDebit::Use.index(4)?, 4 * 5 + 2);
    assert!(GeneralHeaderDebit::released_after_publication(1, 4));
    assert!(GeneralHeaderDebit::released_after_publication(
        4 * 5 + 16,
        4
    ));
    assert!(!GeneralHeaderDebit::released_after_publication(
        4 * 5 + 1,
        4
    ));
    assert_eq!(
        GeneralHeaderDebit::publication_release_allocations(0, false, false)?,
        0
    );
    assert_eq!(
        GeneralHeaderDebit::publication_release_allocations(0, true, false)?,
        2
    );
    assert_eq!(
        GeneralHeaderDebit::publication_release_allocations(1, true, false)?,
        3
    );
    assert_eq!(
        GeneralHeaderDebit::publication_release_allocations(2, true, false)?,
        4
    );
    assert_eq!(
        GeneralHeaderDebit::publication_release_allocations(2, true, true)?,
        5
    );
    Ok(())
}
/// General slab debits partition scalar counts by their own formats.
/// ´test:unit:loan-general-debit-format-partition´
#[test]
fn loan_general_debit_format_partition() -> Result<(), crate::HeapError> {
    let identity = GeneralIdentity {
        scope: 1,
        account: 2,
        root: Key {
            slot: 0,
            generation: 3,
        },
        request: 4,
        nonce: 5,
        declaration: 6,
        receipt: 7,
    };
    let mut registry = Registry::new(3);
    for (key, kind, format, elements, bytes) in [
        (11, AllocationKind::Numerical, Some(Format::Binary32), 3, 64),
        (12, AllocationKind::Numerical, Some(Format::Binary64), 5, 80),
        (13, AllocationKind::Owner, None, 0, 16),
    ] {
        registry.debits.push(Some(Debit {
            kind,
            owner: DebitOwner::General { identity, format },
            key,
            elements,
            bytes,
        }));
    }
    assert_eq!(registry.elements()?, [3, 5]);
    assert_eq!(registry.graph_partition()?, ([3, 5], 144, 0));
    let token = Token {
        slot: 0,
        key: 11,
        receipt: identity.receipt,
    };
    assert!(registry.authentic_general_token(&token, identity, Some(Format::Binary32)));
    assert!(!registry.authentic_general_token(&token, identity, Some(Format::Binary64)));
    assert!(!registry.authentic_general_token(
        &Token { key: 12, ..token },
        identity,
        Some(Format::Binary32)
    ));
    assert_eq!(size_of::<Option<Debit>>(), 264);
    Ok(())
}
/// A selected filled role is constructed only by complete authenticated publication.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct QualifiedMaskVersion {
    /// Exact complete owner identities and target group.
    pub(super) identity: Identity,
    /// Channel whose initialized coverage this attachment authenticates.
    pub(super) channel: HostChannel,
}
impl QualifiedMaskVersion {
    /// Ordinary native selection metadata; this locator grants no numerical read.
    #[must_use]
    pub const fn native(self) -> MaskVersion {
        self.identity.mask
    }
    /// Channel whose identity is qualified by this filled role.
    #[must_use]
    pub const fn channel(self) -> HostChannel {
        self.channel
    }
}
/// Fixed terminal absence reason, independent of floating payload validation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AbsenceReason {
    /// The rightful owner explicitly cancelled its contribution.
    Cancelled,
    /// The sole detached witness expired without a handback.
    Abandoned,
}
/// Publication evidence contains only locators and no numerical pin.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PublicationReceipt {
    /// Completed producer.
    pub(super) ticket: LoanTicket,
    /// Exact initialized filled role for every present channel.
    pub(super) present: [bool; 3],
}
impl PublicationReceipt {
    /// Completed producer locator, which cannot reconstruct the owning capability.
    #[must_use]
    pub const fn ticket(self) -> LoanTicket {
        self.ticket
    }
    /// Filled attachment for a declared channel.
    #[must_use]
    pub const fn filled(self, channel: HostChannel) -> Option<QualifiedMaskVersion> {
        if self.present[channel.index()] {
            Some(QualifiedMaskVersion {
                identity: self.ticket.identity,
                channel,
            })
        } else {
            None
        }
    }
}
/// Explicit local absence evidence has no numerical retaining edge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CancellationReceipt {
    /// Terminal producer.
    pub(super) ticket: LoanTicket,
    /// Deliberate cancellation or observed abandonment.
    pub(super) reason: AbsenceReason,
}
impl CancellationReceipt {
    /// Terminal producer identity.
    #[must_use]
    pub const fn ticket(self) -> LoanTicket {
        self.ticket
    }
    /// Why this contribution is absent.
    #[must_use]
    pub const fn reason(self) -> AbsenceReason {
        self.reason
    }
}
/// Local producer delivery never claims a graph-level flush.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProducerOutcome {
    /// Ownership is still pending.
    Pending,
    /// Complete publication and explicit absence outside its filled mask.
    Published(PublicationReceipt),
    /// Entire declared contribution is absent.
    Absent(CancellationReceipt),
    /// The fixed terminal receipt has already been delivered once.
    AlreadyDelivered,
}
/// One general terminal result uses its own compact ticket.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneralProducerOutcome {
    /// The detached general owner has not reached a terminal transition.
    Pending,
    /// All selected general channels were sealed together.
    Published(GeneralLoanTicket),
    /// The original general owner was cancelled or abandoned.
    Absent(GeneralLoanTicket, AbsenceReason),
    /// A terminal result was already taken from this root.
    AlreadyDelivered,
}
/// Root-local terminal state avoids storing its compact identity twice.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum GeneralTerminal {
    /// Detached owner remains active.
    Pending,
    /// Complete publication is installed.
    Published,
    /// Original owner ended without publication.
    Absent(AbsenceReason),
}
/// One occupied channel is unavailable to every legacy dense/view route.
#[derive(Debug)]
pub(crate) struct ManagedDescriptor {
    /// Complete group authority.
    pub(super) identity: Identity,
    /// Channel and exact companion target are fixed by this group.
    pub(super) channel: HostChannel,
    /// Filled attachment exists only after no-fail publication.
    pub(super) filled: bool,
}
/// Unique reservation authority follows the allocation through its ownership moves.
#[derive(Debug)]
pub(super) struct Token {
    /// Stable position in the bounded debit index.
    pub(super) slot: usize,
    /// Debit record identity.
    pub(super) key: u64,
    /// Original allocation cleanup entitlement.
    pub(super) receipt: u64,
}
/// Allocation classes keep residence observations separate from inline owner headers.
#[derive(Debug)]
pub(super) enum AllocationKind {
    /// Rounded numerical slab, including unused admitted capacity.
    Numerical,
    /// Component and complete-cell initialization words.
    Tracking,
    /// Detached core and immutable shared owner headers.
    Owner,
    /// Each independently admitted public pin header.
    Pin,
    /// Independent general use header with a compact weak expiration witness.
    GeneralUse(Weak<GeneralUseRecord>),
    /// One shared filled-word owner and its aligned shell.
    Filled,
    /// Unique frozen law allocation and its returned exact-evidence allowance.
    PreparedOwner {
        /// Expiration only; the registry never upgrades this witness.
        witness: Weak<super::retained_expm1::PreparedExpm1Owner>,
        /// Separately reported logical evidence allowance.
        evidence: usize,
    },
    /// Each charged law-use header has its own expiration witness.
    PreparedUse(Weak<super::retained_expm1::PreparedExpm1UseRecord>),
    /// Unique frozen dyadic-power owner with one combined allowance locator.
    DyadicOwner {
        /// Expiration only; no registry path upgrades this witness.
        witness: Weak<super::retained_dyadic_power::PreparedDyadicPowerOwner>,
        /// Checked-result allowance plus retained proof and key capacities.
        allowance: usize,
    },
    /// One independently funded dyadic-power use header.
    DyadicUse(Weak<super::retained_dyadic_power::PreparedDyadicPowerUseRecord>),
    /// Unique frozen sine/cosine owner with its direct checked-evidence allowance.
    SincosOwner {
        /// Expiration only; the registry never upgrades this witness.
        witness: Weak<super::retained_sincos::PreparedSincosOwner>,
        /// Direct support and checkpoint heap allowance.
        allowance: usize,
    },
    /// One independently funded sine/cosine use header.
    SincosUse(Weak<super::retained_sincos::PreparedSincosUseRecord>),
    /// Shared source-free numerical constant, observed only for expiration and pointer identity.
    Constant(Weak<dyn std::any::Any>),
    /// Pending LC allocations share the final liveness witness.
    LcPending {
        /// Expiration only; never upgraded by reconciliation.
        witness: Weak<super::lc_origin::LcLiveness>,
        /// This debit retains the shared liveness header charge until last.
        header: bool,
    },
    /// Expiration witness for the shared LC closure header.
    LcClosure(Weak<super::lc_origin::LcClosure>),
    /// Separate allocation role for the exact positional row backing.
    LcRows(Weak<super::lc_origin::LcClosure>),
    /// Completed LC bundle shell expiration, without ordinary pin authority.
    LcBundle(Weak<super::lc_origin::pending::Bundle>),
    /// Each separately funded specialized LC use shell.
    LcUse {
        /// Expiration witness, never upgraded by reconciliation.
        witness: Weak<super::lc_origin::pending::Use>,
        /// Issued-use fixed receipt; initial use inherits the application's admission receipt.
        receipt: Option<std::num::NonZeroU64>,
    },
}
/// Closed authority classes prevent a bundle occupation authenticating a law debit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum DebitOwner {
    /// Numerical group occupation.
    Bundle(Identity),
    /// General allocation: only numerical slabs carry a scalar format.
    General {
        /// Exact request and root authority.
        identity: GeneralIdentity,
        /// Numerical slab format, absent for metadata allocations.
        format: Option<Format>,
    },
    /// Checked LC application occupation, separate from ordinary bundle authority.
    LcApplication(LcDebitIdentity),
    /// Heap/account/owner identity, without fictitious numerical occupations.
    Prepared(super::retained_expm1::LawIdentity),
    /// Heap/account/owner identity of a retained dyadic power.
    Dyadic(super::retained_expm1::LawIdentity),
    /// Heap/account/owner identity of a retained sine/cosine law.
    Sincos(super::retained_expm1::LawIdentity),
    /// Heap scope for an adopted immutable numerical constant, without bundle authority.
    Constant(u64),
    /// A funded LC join without a fictitious numerical occupation.
    LcJoin(super::lc_origin::LcJoinIdentity),
}
/// Compact LC accounting locator; the globally unique request retains exact occupation identity.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub(super) struct LcDebitIdentity {
    /// Original heap scope.
    pub(super) scope: u64,
    /// Original account.
    pub(super) account: u64,
    /// Root generation used only to find a possibly remaining group witness.
    pub(super) root: Key,
    /// Globally unique nonwrapping application request.
    pub(super) request: u64,
    /// Original occupation nonce.
    nonce: u64,
    /// Original cleanup receipt.
    receipt: u64,
    /// Precision whose scalar elements remain charged.
    format: Format,
}
impl LcDebitIdentity {
    /// Project the accounting identity without copying channel, layout or mask locators.
    pub(super) const fn of(identity: Identity) -> Self {
        Self {
            scope: identity.scope,
            account: identity.account,
            root: identity.root,
            request: identity.request,
            nonce: identity.nonce,
            receipt: identity.receipt,
            format: identity.format,
        }
    }
}
/// The accounting record owns no payload and never duplicates its charge.
#[derive(Debug)]
pub(super) struct Debit {
    /// Fixed allocation role, independent of whether its owner is detached or published.
    pub(super) kind: AllocationKind,
    /// Exact occupation funded by this record.
    pub(super) owner: DebitOwner,
    /// Allocation identity.
    pub(super) key: u64,
    /// Addressable scalar count; padding belongs only to bytes.
    pub(super) elements: usize,
    /// Full observable allocation capacity.
    pub(super) bytes: usize,
}
/// Fixed prepaid cleanup counts; no mutable secondary Work budget exists.
#[derive(Debug)]
pub(super) struct CleanupReceipt {
    /// Original nonwrapping receipt identity.
    pub(super) identity: u64,
    /// Allocation destruction entitlements.
    pub(super) allocations: usize,
    /// Index and producer closure entitlements.
    pub(super) records: usize,
    /// Retaining-edge destruction entitlements.
    pub(super) edges: usize,
}
impl CleanupReceipt {
    /// Identity-preserving placeholder owns no entitlements while the original receipt moves.
    pub(super) const fn empty(identity: u64) -> Self {
        Self {
            identity,
            allocations: 0,
            records: 0,
            edges: 0,
        }
    }
}

/// Expiration is observed only after all preceding core fields have been destroyed.
#[derive(Debug)]
pub(super) struct Liveness {
    /// Sealed group identity.
    pub(super) identity: Identity,
    /// Same receipt identity through every move and repair.
    pub(super) receipt: u64,
}
/// The sole detached general owner keeps one weak expiration witness in the root.
#[derive(Debug)]
#[expect(
    dead_code,
    reason = "general admission will create the detached witness"
)]
pub(super) struct GeneralLiveness {
    /// Original compact request authority.
    pub(super) identity: GeneralIdentity,
    /// Same receipt through repair and cancellation.
    pub(super) receipt: u64,
}
/// General publication shell is filled before any external use can retain it.
#[derive(Debug)]
pub(super) struct GeneralBundleOwner {
    /// Immutable payload, absent only in the private preparation shell.
    pub(super) payload: std::cell::OnceCell<GeneralBundle>,
    /// Optional retained masked member, grouped with this Bundle debit.
    pub(super) sincos: std::cell::OnceCell<Box<super::retained_sincos::payload::RetainedPayload>>,
}
/// One original channel's published numerical and qualified native owners.
#[derive(Debug)]
pub(super) struct GeneralPublishedChannel {
    /// Exact separately reserved descriptor and native versions.
    pub(super) occupation: GeneralChannelOccupation,
    /// Original ordered cell identity and logical rectangle.
    pub(super) axis: CellAxis,
    /// Original logical shape, independent of physical slab stride.
    pub(super) extent: Extent,
    /// Exact per-slab scalar partition.
    pub(super) format: Format,
    /// Immutable component map retained after heap table movement.
    pub(super) layout: Rc<crate::mask::storage::LayoutRecord>,
    /// Immutable filled words retained for historical qualified reads.
    pub(super) mask: Rc<crate::mask::storage::MaskRecord>,
    /// Sole moved numerical allocation.
    pub(super) payload: PublishedChannel,
}
/// One general channel's filled version binds its original target correspondence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct GeneralQualifiedMaskVersion {
    /// Exact root, ordered channel position and descriptor occupation.
    pub(super) identity: GeneralChannelIdentity,
    /// This channel's own immutable layout version.
    pub(super) layout: CellLayoutVersion,
    /// This channel's own filled-word version.
    pub(super) mask: MaskVersion,
}
/// Every external use keeps its own published numerical ancestor alive.
#[derive(Debug)]
pub(crate) enum GeneralExternalUse {
    /// Existing fixed published use.
    Fixed(super::reader::RecordPin),
    /// General published use with its compact witness.
    General(Rc<GeneralUseRecord>),
}
/// A retained use selects one of its exact published channel kinds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneralTargetChannel {
    /// Existing fixed route channel.
    Fixed(HostChannel),
    /// Ordered channel of a previously published general bundle.
    General(usize),
}
impl GeneralExternalUse {
    /// Two separately funded uses may share one immutable published bundle.
    pub(crate) fn same_publication(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Fixed(left), Self::Fixed(right)) => left
                .record
                .payload
                .as_ref()
                .zip(right.record.payload.as_ref())
                .is_some_and(|(left, right)| Rc::ptr_eq(&left.bundle, &right.bundle)),
            (Self::General(left), Self::General(right)) => Rc::ptr_eq(&left.bundle, &right.bundle),
            _ => false,
        }
    }

    /// Original funded account retained beside this historical source use.
    pub(crate) fn original_account(&self) -> Result<u64, LoanError> {
        match self {
            Self::Fixed(pin) => pin.record.payload.as_ref().map(|payload| payload.account),
            Self::General(record) => Some(record.account),
        }
        .ok_or(LoanError::WrongLoan)
    }

    /// Authenticate a selected historical scalar format without a new use edge.
    pub(crate) fn selected_format(
        &self,
        selected: GeneralTargetChannel,
    ) -> Result<crate::storage::Format, LoanError> {
        match (self, selected) {
            (Self::Fixed(pin), GeneralTargetChannel::Fixed(_)) => {
                pin.record.payload.as_ref().and_then(|payload| {
                    payload
                        .bundle
                        .payload
                        .as_ref()
                        .map(|bundle| bundle.identity.format)
                })
            }
            (Self::General(record), GeneralTargetChannel::General(channel)) => record
                .bundle
                .payload
                .get()
                .and_then(|bundle| bundle.channels.get(channel).map(|item| item.format)),
            _ => return Err(LoanError::TargetMismatch),
        }
        .ok_or(LoanError::WrongLoan)
    }

    /// Load one already prepaid component after source preflight and readiness.
    pub(super) fn read_named_point<P: nrz_scalar::Scalar + 'static>(
        &self,
        selected: GeneralTargetChannel,
        entry: usize,
    ) -> Result<P, LoanError> {
        match (self, selected) {
            (Self::Fixed(pin), GeneralTargetChannel::Fixed(channel)) => {
                pin.read_named_point::<P>(channel, entry)
            }
            (Self::General(record), GeneralTargetChannel::General(channel)) => record
                .bundle
                .payload
                .get()
                .ok_or(LoanError::WrongLoan)?
                .read_component::<P>(channel, entry, 0),
            _ => Err(LoanError::TargetMismatch),
        }
    }

    /// Authenticate original target and qualified historical coverage through the retained use.
    pub(crate) fn qualified_external(
        &self,
        selected: GeneralTargetChannel,
        symbol: &nrz_bindings::ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        match (self, selected) {
            (Self::Fixed(pin), GeneralTargetChannel::Fixed(channel)) => {
                pin.qualified_external(channel, symbol, entry)
            }
            (Self::General(use_record), GeneralTargetChannel::General(channel)) => {
                use_record.qualified_external(channel, symbol, entry)
            }
            _ => Err(LoanError::TargetMismatch),
        }
    }
}
/// An independent general use has its own debit witness, not a fixed pin-index row.
#[derive(Debug)]
pub(crate) struct GeneralUseRecord {
    /// Nonreused use-header identity.
    pub(super) identity: u64,
    /// Original continuation account.
    pub(super) account: u64,
    /// Exact published root authority.
    pub(super) group: GeneralIdentity,
    /// One strong edge to the complete immutable bundle.
    pub(super) bundle: Rc<GeneralBundleOwner>,
    /// Unique conservative header debit.
    pub(super) token: Token,
}
impl GeneralUseRecord {
    /// Authenticate this original general use and its selected qualified target.
    pub(super) fn qualified_external(
        &self,
        channel: usize,
        symbol: &nrz_bindings::ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        let bundle = self.bundle.payload.get().ok_or(LoanError::WrongLoan)?;
        let correct_use = self.group == bundle.identity
            && self.account != 0
            && self.identity != 0
            && self.token.key == self.identity
            && self.token.receipt == bundle.identity.receipt;
        if !correct_use {
            return Err(LoanError::WrongLoan);
        }
        bundle.qualified_external(channel, symbol, entry)
    }
}
/// Immutable general bundle retains its declaration, channels and external ancestors.
#[derive(Debug)]
pub(super) struct GeneralBundle {
    /// Exact root identity of the published group.
    pub(super) identity: GeneralIdentity,
    /// Original sealed membership and checked semantic target inventory.
    pub(super) declaration: super::GeneralTileDeclaration,
    /// Every separately shaped and formatted channel in declaration order.
    pub(super) channels: Box<[GeneralPublishedChannel]>,
    /// One contiguous qualified attachment position per declared channel.
    pub(super) qualified: Box<[Option<GeneralQualifiedMaskVersion>]>,
    /// Contiguous local/external incidence and retained closure scratch.
    #[expect(
        dead_code,
        reason = "general publication and readers will inspect incidence"
    )]
    pub(super) incidence: super::lifecycle::publication::closure::ForwardIncidence,
    /// Ordered published uses retain exact historical external versions.
    pub(super) external: Vec<GeneralExternalUse>,
    /// Ordered use/channel selections authenticate each original external incidence.
    #[expect(
        dead_code,
        reason = "general readers inspect retained target selections"
    )]
    pub(super) selections: Vec<super::lifecycle::publication::closure::ExternalPinSelection>,
    /// Same prepaid destruction identity through core-to-bundle transfer.
    #[expect(dead_code, reason = "general reclaim will inspect the cleanup receipt")]
    pub(super) cleanup: CleanupReceipt,
}
impl GeneralBundle {
    /// Authenticate this channel's separate qualified attachment before reading coverage.
    pub(super) fn qualified_contains(
        &self,
        ordinal: usize,
        cell: usize,
    ) -> Result<bool, LoanError> {
        if self.declaration.identity() != self.identity.declaration
            || self.channels.len() != self.declaration.inventory().channels().len()
            || self.qualified.len() != self.channels.len()
        {
            return Err(LoanError::WrongLoan);
        }
        let channel = self
            .channels
            .get(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        let [rows, columns] = self.declaration.inventory().channels()[ordinal]
            .symbol()
            .shape();
        if channel.extent.rows() != usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?
            || channel.extent.columns()
                != usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?
        {
            return Err(LoanError::TargetMismatch);
        }
        let attachment = self
            .qualified
            .get(ordinal)
            .and_then(Option::as_ref)
            .ok_or(LoanError::TargetMismatch)?;
        let correct_identity = attachment.identity.group == self.identity
            && attachment.identity.ordinal == ordinal
            && attachment.identity.channel == channel.occupation.channel;
        let correct_native = attachment.layout == channel.occupation.layout
            && attachment.mask == channel.occupation.mask
            && attachment.mask.layout == attachment.layout
            && attachment.layout.scope == self.identity.scope
            && attachment.mask.scope == self.identity.scope
            && channel.axis.scope == self.identity.scope
            && channel.layout.axis == channel.axis
            && channel.layout.components.extent() == channel.extent
            && channel
                .payload
                .matrix
                .matches(channel.format, channel.layout.components.region_entries())
            && channel.mask.layout == attachment.layout;
        if !correct_identity || !correct_native {
            return Err(LoanError::WrongLoan);
        }
        if cell >= channel.extent.rows() {
            return Err(LoanError::TargetMismatch);
        }
        let words = channel.extent.rows().div_ceil(64);
        if channel.mask.words.len() < words {
            return Err(LoanError::LayoutMismatch);
        }
        Ok(super::payload::bit(&channel.mask.words, cell))
    }
    /// Check original graph-backed target identity before a general external edge is satisfied.
    pub(super) fn qualified_external(
        &self,
        ordinal: usize,
        symbol: &nrz_bindings::ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        let original = self
            .declaration
            .inventory()
            .channels()
            .get(ordinal)
            .ok_or(LoanError::TargetMismatch)?
            .symbol();
        let same_kind = std::mem::discriminant(original) == std::mem::discriminant(symbol);
        if !same_kind || original.node() != symbol.node() {
            return Err(LoanError::TargetMismatch);
        }
        let [rows, columns] = original.shape();
        let rows = usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?;
        let columns = usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?;
        if entry >= rows.checked_mul(columns).ok_or(LoanError::CountOverflow)? {
            return Err(LoanError::TargetMismatch);
        }
        self.qualified_contains(ordinal, entry % rows)
    }
    /// Load one selected component only after full qualified-mask authentication.
    pub(super) fn read_component<P: nrz_scalar::Scalar + 'static>(
        &self,
        ordinal: usize,
        cell: usize,
        component: usize,
    ) -> Result<P, LoanError> {
        if !self.qualified_contains(ordinal, cell)? {
            return Err(LoanError::CoverageMismatch);
        }
        let channel = self
            .channels
            .get(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        if channel.format != Format::of::<P>() || component >= channel.extent.columns() {
            return Err(LoanError::LayoutMismatch);
        }
        let address = channel.layout.components.index(cell, component)?;
        channel.payload.matrix.read(address)
    }
}
#[cfg(test)]
impl Drop for Liveness {
    fn drop(&mut self) {
        super::fault::witness_expiring(self.receipt);
    }
}
/// Complete immutable bundle retained by its one registry root and explicit pins.
#[derive(Debug)]
pub(super) struct BundleOwner {
    /// Empty shell becomes complete before any edge or weak reference escapes.
    pub(super) payload: Option<Bundle>,
}
/// The entire mutually dependent channel group has no strong backedges.
#[derive(Debug)]
pub(super) struct Bundle {
    /// One transferred charged law edge; this is ownership, not completion evidence.
    pub(super) retained_law: Option<Box<super::retained_law::RetainedLawAttachment>>,
    /// Producer origin and sealed completion evidence, without a source retaining edge.
    pub(super) origin: super::application::Origin,
    /// Exact original declaration.
    pub(super) declaration: Declaration,
    /// Exact occupations and request.
    pub(super) identity: Identity,
    /// Prepared result endpoints in immutable Lower/Upper role order.
    pub(super) endpoints: Option<[PublishedChannel; 2]>,
    /// Moved separately allocated native channels.
    pub(super) channels: [Option<PublishedChannel>; 3],
    /// One native shared identity layout.
    pub(super) layout: Rc<crate::mask::storage::LayoutRecord>,
    /// One native shared filled-word allocation.
    pub(super) mask: Rc<crate::mask::storage::MaskRecord>,
    /// Distinct qualified attachments share the same immutable words.
    pub(super) qualified: [Option<QualifiedMaskVersion>; 3],
    /// Original cleanup record follows the owners.
    pub(super) cleanup: CleanupReceipt,
    /// Moved native-layout, bundle-header and mask allocation entitlements.
    pub(super) retained: [Token; 3],
}
/// Precision-neutral retained declaration; its public constructor remains sealed and typed.
#[derive(Debug)]
pub(super) struct Declaration {
    /// Original complete independent binding witnesses.
    pub(super) symbols: nrz_bindings::BindingSymbols,
    /// Exact original cell association.
    pub(super) axis: crate::CellAxis,
    /// Literal cells by components.
    pub(super) extent: crate::Extent,
    /// Explicit physical or represented assumption.
    pub(super) coverage: crate::Coverage,
}
/// Each public pin owns exactly one private record with prepaid constant-time drop.
#[derive(Debug)]
pub(super) struct PinRecord {
    /// Empty publication shell is filled before exposure.
    pub(super) payload: Option<PinPayload>,
}
/// Complete pin identity and its single numerical use edge.
#[derive(Debug)]
pub(super) struct PinPayload {
    /// Nonwrapping pin identity.
    pub(super) identity: u64,
    /// This pin's continuation account.
    pub(super) account: u64,
    /// Exact separately reserved weak-index position.
    pub(super) index: usize,
    /// Complete immutable bundle use edge.
    pub(super) bundle: Rc<BundleOwner>,
    /// Unique conservative header debit.
    pub(super) token: Token,
}
/// The index owns no numerical edge and never upgrades a weak reference.
#[derive(Debug)]
pub(super) struct PinIndex {
    /// Exact pin identity.
    pub(super) identity: u64,
    /// Expiration witness.
    pub(super) witness: Option<Weak<PinRecord>>,
    /// Header remains charged until this weak reference is removed.
    pub(super) debit: (usize, u64),
}
/// Fixed producer and terminal entitlement stay in the root descriptor's parallel row.
#[derive(Debug)]
pub(super) struct Group {
    /// Full authority, checked again before abandonment.
    pub(super) identity: Identity,
    /// Current ownership transition.
    pub(super) state: State,
    /// Fixed outcome; no growing replay history.
    pub(super) outcome: ProducerOutcome,
    /// Terminal evidence has been delivered.
    pub(super) delivered: bool,
    /// Initial pin-index occupation reserved before the detached core escapes.
    pub(super) pin: usize,
    /// Fixed cancellation inventory; each locator authenticates its exact allocation identity.
    pub(super) debits: DebitInventory,
}
/// A general root keeps its variable cancellation locators beside one compact identity.
#[derive(Debug)]
pub(super) struct GeneralGroup {
    /// Original heap, account, request and declaration authority.
    pub(super) identity: GeneralIdentity,
    /// Exact per-channel descriptor and native reservation identities.
    pub(super) channels: Box<[GeneralChannelOccupation]>,
    /// Exact debit positions and nonreused allocation identities.
    pub(super) debits: Box<[(usize, u64)]>,
    /// Box charge remains until this root's terminal record is removed.
    pub(super) group_debit: (usize, u64),
    /// Locator backing stays charged until its final release pass completes.
    pub(super) locator_debit: (usize, u64),
    /// Reserved, detached, published or retiring ownership transition.
    pub(super) state: GeneralState,
    /// One fixed terminal result; no replay log grows with publication.
    pub(super) outcome: GeneralTerminal,
    /// One terminal delivery, including empty declarations.
    pub(super) delivered: bool,
}
/// Ordered general debit headers follow five debits per channel and precede version debits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(usize)]
pub(super) enum GeneralHeaderDebit {
    /// Detached core box.
    Core,
    /// Published bundle shell.
    Bundle,
    /// Initial funded use.
    Use,
    /// Detached liveness witness.
    Witness,
    /// Root group box.
    Group,
    /// Group channel occupations.
    GroupChannels,
    /// Cancellation locators.
    Locators,
    /// Detached channel records.
    CoreChannels,
    /// Published channel records.
    Published,
    /// Qualified attachments.
    Qualified,
    /// Requested roots.
    Roots,
    /// External coverage scratch.
    Coverage,
    /// Retained external uses.
    External,
    /// Target selections.
    Selections,
    /// Contiguous incidence rows.
    Incidence,
    /// Sealed symbol membership.
    Membership,
    /// Prepared original symbol covers.
    Covers,
}
impl GeneralHeaderDebit {
    /// Every channel contributes slab, component, cell, layout and mask debits.
    const CHANNEL_STRIDE: usize = 5;
    /// Component tracking is released at publication.
    const CHANNEL_COMPONENTS: usize = 1;
    /// Complete-cell tracking is released at publication.
    const CHANNEL_COMPLETE: usize = 2;
    /// Fixed header extent before one variable version debit per channel.
    pub(super) const COUNT: usize = Self::Covers as usize + 1;
    /// One authoritative ordinal order, including headers retained at publication.
    const ORDER: [Self; Self::COUNT] = [
        Self::Core,
        Self::Bundle,
        Self::Use,
        Self::Witness,
        Self::Group,
        Self::GroupChannels,
        Self::Locators,
        Self::CoreChannels,
        Self::Published,
        Self::Qualified,
        Self::Roots,
        Self::Coverage,
        Self::External,
        Self::Selections,
        Self::Incidence,
        Self::Membership,
        Self::Covers,
    ];

    /// Locate one header after the complete channel prefix.
    pub(super) fn index(self, channels: usize) -> Result<usize, LoanError> {
        channels
            .checked_mul(Self::CHANNEL_STRIDE)
            .and_then(|prefix| prefix.checked_add(self as usize))
            .ok_or(LoanError::CountOverflow)
    }

    /// Count all channel, header and per-cover version debits.
    pub(super) fn total(channels: usize) -> Result<usize, LoanError> {
        channels
            .checked_mul(Self::CHANNEL_STRIDE + 1)
            .and_then(|prefix| prefix.checked_add(Self::COUNT))
            .ok_or(LoanError::CountOverflow)
    }

    /// Released original debit positions may be vacant after publication or use expiry.
    pub(super) fn released_after_publication(index: usize, channels: usize) -> bool {
        let Some(prefix) = channels.checked_mul(Self::CHANNEL_STRIDE) else {
            return false;
        };
        if index < prefix {
            let part = index % Self::CHANNEL_STRIDE;
            return part == Self::CHANNEL_COMPONENTS || part == Self::CHANNEL_COMPLETE;
        }
        let offset = index - prefix;
        matches!(
            Self::ORDER.get(offset).copied(),
            Some(
                Self::Core
                    | Self::Use
                    | Self::Witness
                    | Self::CoreChannels
                    | Self::Roots
                    | Self::Coverage
                    | Self::Covers
            )
        )
    }

    /// Count only guarded allocations discarded when publication moves the bundle.
    pub(super) fn publication_release_allocations(
        tracking: usize,
        channels_nonempty: bool,
        coverage_nonempty: bool,
    ) -> Result<usize, LoanError> {
        tracking
            .checked_add(2 * usize::from(channels_nonempty))
            .and_then(|count| count.checked_add(usize::from(coverage_nonempty)))
            .ok_or(LoanError::CountOverflow)
    }
}
/// General roots use a typed owner instead of reusing the fixed three-channel payload.
#[derive(Debug)]
pub(super) enum GeneralState {
    /// Private occupation before the detached owner escapes.
    Reserved,
    /// Sole writable owner lives outside the heap.
    Out(Weak<GeneralLiveness>),
    /// Exactly one immutable owner is retained by the registry root.
    Published(Rc<GeneralBundleOwner>),
    /// Payload is gone while terminal delivery remains due.
    Retiring,
}
/// One root-indexed table owns either the unchanged fixed record or a boxed general record.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "the fixed payload stays inline while only the general alternative is boxed"
)]
pub(super) enum GroupEntry {
    /// Existing fixed routes keep their inline group representation.
    Fixed(Group),
    /// General routes own one variable record without widening fixed payloads.
    General(Box<GeneralGroup>),
}
impl GroupEntry {
    /// Fixed routes authenticate their complete legacy identity before field access.
    pub(super) const fn fixed(&self) -> Option<&Group> {
        match self {
            Self::Fixed(group) => Some(group),
            Self::General(_) => None,
        }
    }
    /// Mutable fixed access uses the same closed alternative check.
    pub(super) const fn fixed_mut(&mut self) -> Option<&mut Group> {
        match self {
            Self::Fixed(group) => Some(group),
            Self::General(_) => None,
        }
    }
    /// General roots retain their compact authority without exposing fixed fields.
    pub(super) const fn general(&self) -> Option<&GeneralGroup> {
        match self {
            Self::Fixed(_) => None,
            Self::General(group) => Some(group),
        }
    }
    /// Mutable general access keeps fixed-group fields inaccessible.
    pub(super) const fn general_mut(&mut self) -> Option<&mut GeneralGroup> {
        match self {
            Self::Fixed(_) => None,
            Self::General(group) => Some(group),
        }
    }
}
#[cfg(test)]
impl std::ops::Deref for GroupEntry {
    type Target = Group;

    fn deref(&self) -> &Self::Target {
        self.fixed().expect("fixed-route test fixture")
    }
}
#[cfg(test)]
impl std::ops::DerefMut for GroupEntry {
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.fixed_mut().expect("fixed-route test fixture")
    }
}
/// Bounded cancellation inventories preserve the host's fifteen-entry representation.
#[derive(Clone, Copy, Debug)]
pub(super) enum DebitInventory {
    /// Host admission and its later filled owner.
    Host([Option<(usize, u64)>; 15]),
    /// Application admission includes its filled words, outcomes and per-cell extent.
    Application([Option<(usize, u64)>; 17]),
    /// Five-role prepared application, including both endpoint tracking inventories.
    PreparedApplication([Option<(usize, u64)>; 23]),
    /// Closed LC storage adopts two closure tokens and adds seventeen allocations.
    LcApplication([Option<(usize, u64)>; 19]),
    /// Two-input applications add one side-owner debit without widening the largest variant.
    BinaryApplication([Option<(usize, u64)>; 18]),
}
impl DebitInventory {
    /// Exact active variant, without inventing extra host debit positions.
    pub(super) const fn entries(&self) -> &[Option<(usize, u64)>] {
        match self {
            Self::LcApplication(entries) => entries,
            Self::Host(entries) => entries,
            Self::Application(entries) => entries,
            Self::PreparedApplication(entries) => entries,
            Self::BinaryApplication(entries) => entries,
        }
    }
    /// Mutate only the fixed inventory selected at admission.
    pub(super) const fn entries_mut(&mut self) -> &mut [Option<(usize, u64)>] {
        match self {
            Self::LcApplication(entries) => entries,
            Self::Host(entries) => entries,
            Self::Application(entries) => entries,
            Self::PreparedApplication(entries) => entries,
            Self::BinaryApplication(entries) => entries,
        }
    }
}
/// Managed allocation states are independent of legacy arena occupations.
#[derive(Debug)]
pub(super) enum State {
    /// Privately installed before ownership can escape.
    Reserved,
    /// Sole writable owner is outside the heap.
    Out(Weak<Liveness>),
    /// Detached LC storage has no ordinary pin-index occupation.
    LcOut(Weak<super::lc_origin::LcLiveness>),
    /// Immutable sealed LC output; ordinary bundle dispatch must refuse it.
    LcPublished(Rc<super::lc_origin::pending::Bundle>),
    /// Exactly one immutable bundle registry root.
    Published(Rc<BundleOwner>),
    /// Payload is destroyed; fixed local evidence can still require delivery.
    Retiring,
}
/// Bounded per-occupation ownership, debit and weak-pin indexes.
#[derive(Debug)]
pub(crate) struct Registry {
    /// Installed physical backing ceiling for debit and pin indexes.
    inventory_records: usize,
    /// Parallel group slots indexed by the root descriptor position.
    pub(super) groups: Vec<Option<GroupEntry>>,
    /// Non-owning conservative per-allocation capacity records.
    pub(super) debits: Vec<Option<Debit>>,
    /// Non-owning pin expiration records.
    pub(super) pins: Vec<Option<PinIndex>>,
    /// Any visible ownership mutation invalidates outstanding scan cursors.
    pub(super) revision: u64,
    /// Reserved terminal successors; ordinary mutations cannot spend this headroom.
    pub(super) pending: u64,
}
impl Registry {
    /// Empty managed tables own no payload allocations.
    pub(crate) const fn new(inventory_records: usize) -> Self {
        Self {
            inventory_records,
            groups: Vec::new(),
            debits: Vec::new(),
            pins: Vec::new(),
            revision: 1,
            pending: 0,
        }
    }
    /// Every out debit counts in unrelated legacy admission.
    pub(crate) fn elements(&self) -> Result<[usize; 2], crate::HeapError> {
        let mut elements = [0_usize; 2];
        for debit in self.debits.iter().flatten() {
            let format = match debit.owner {
                DebitOwner::Bundle(identity) => identity.format,
                DebitOwner::General {
                    format: Some(format),
                    ..
                } => format,
                DebitOwner::LcApplication(identity) => identity.format,
                _ => {
                    if debit.elements != 0 {
                        return Err(crate::HeapError::Capacity);
                    }
                    continue;
                }
            };
            let index = format.index();
            elements[index] = elements[index]
                .checked_add(debit.elements)
                .ok_or(crate::HeapError::Capacity)?;
        }
        Ok(elements)
    }
    /// Actual complete table capacities and conservatively retained allocation debits.
    pub(crate) fn owned_bytes(&self) -> Result<usize, crate::HeapError> {
        let add = crate::heap::resources::add;
        let mut bytes = add(
            self.groups
                .capacity()
                .checked_mul(size_of::<Option<GroupEntry>>())
                .ok_or(crate::HeapError::Capacity)?,
            self.debits
                .capacity()
                .checked_mul(size_of::<Option<Debit>>())
                .ok_or(crate::HeapError::Capacity)?,
        )?;
        bytes = add(
            bytes,
            self.pins
                .capacity()
                .checked_mul(size_of::<Option<PinIndex>>())
                .ok_or(crate::HeapError::Capacity)?,
        )?;
        for debit in self.debits.iter().flatten() {
            bytes = add(bytes, debit.bytes)?;
        }
        Ok(bytes)
    }
    /// Separate scalar slabs from metadata and source-free constant owners without guessing capacity.
    /// The caller funds one debit-slot visit; conservative dead debits remain until reconciliation.
    pub(in crate::loan) fn graph_partition(
        &self,
    ) -> Result<([usize; 2], usize, usize), crate::HeapError> {
        let mut elements = [0_usize; 2];
        let mut numerical = 0_usize;
        let mut constants = 0_usize;
        for debit in self.debits.iter().flatten() {
            if matches!(debit.kind, AllocationKind::Constant(_)) {
                constants = crate::heap::resources::add(constants, debit.bytes)?;
            }
            let format = match debit.owner {
                DebitOwner::Bundle(identity) => identity.format,
                DebitOwner::General {
                    format: Some(format),
                    ..
                } => format,
                DebitOwner::LcApplication(identity) => identity.format,
                _ => {
                    if debit.elements != 0 {
                        return Err(crate::HeapError::Capacity);
                    }
                    continue;
                }
            };
            elements[format.index()] =
                crate::heap::resources::add(elements[format.index()], debit.elements)?;
            if debit.elements != 0 || matches!(debit.kind, AllocationKind::Numerical) {
                numerical = crate::heap::resources::add(numerical, debit.bytes)?;
            }
        }
        Ok((elements, numerical, constants))
    }

    /// Exact live root identity; stale tickets cannot inspect a reused occupant.
    pub(super) fn group(&self, identity: Identity) -> Result<&Group, LoanError> {
        let entry = self
            .groups
            .get(identity.root.slot)
            .and_then(Option::as_ref)
            .ok_or(LoanError::StaleOccupation)?;
        let group = entry.fixed().ok_or(LoanError::WrongLoan)?;
        if group.identity.root != identity.root {
            return Err(LoanError::StaleOccupation);
        }
        if group.identity != identity {
            return Err(LoanError::WrongLoan);
        }
        Ok(group)
    }
    /// Exact general root identity rejects substituted declarations and reused occupations.
    pub(super) fn general_group(
        &self,
        identity: GeneralIdentity,
    ) -> Result<&GeneralGroup, LoanError> {
        let entry = self
            .groups
            .get(identity.root.slot)
            .and_then(Option::as_ref)
            .ok_or(LoanError::StaleOccupation)?;
        let group = entry.general().ok_or(LoanError::WrongLoan)?;
        if group.identity.root != identity.root {
            return Err(LoanError::StaleOccupation);
        }
        if group.identity != identity {
            return Err(LoanError::WrongLoan);
        }
        Ok(group)
    }
    /// Precompute a nonwrapping registry revision before any mutation.
    pub(super) fn next_revision(&self) -> Result<u64, LoanError> {
        self.revision
            .checked_add(self.pending)
            .and_then(|revision| revision.checked_add(1))
            .ok_or(LoanError::RevisionCapacity)?;
        self.revision
            .checked_add(1)
            .ok_or(LoanError::RevisionCapacity)
    }
    /// Admission also reserves the new producer's eventual terminal successor.
    pub(super) fn admission_revision(&self) -> Result<u64, LoanError> {
        self.revision
            .checked_add(self.pending)
            .and_then(|revision| revision.checked_add(2))
            .ok_or(LoanError::RevisionCapacity)?;
        self.next_revision()
    }
    /// The resumable reconciliation algorithm reserves one successor per pending producer.
    /// Ordinary mutations cannot spend that headroom; a terminal transition consumes it once.
    pub(super) fn terminal_revision(&self) -> Result<u64, LoanError> {
        self.revision
            .checked_add(1)
            .ok_or(LoanError::RevisionCapacity)
    }
    /// Select a vacant weak-pin row without retaining or upgrading any owner.
    pub(super) fn vacant_pin(&self) -> usize {
        self.pins
            .iter()
            .enumerate()
            .fold(self.pins.len(), |first, (index, entry)| {
                if entry.is_none() {
                    first.min(index)
                } else {
                    first
                }
            })
    }
    /// Install one preallocated weak-pin row, including an occupied private reservation.
    pub(super) fn install_pin(&mut self, index: usize, pin: PinIndex) {
        debug_assert!(
            index < self.inventory_records && self.pins.capacity() <= self.inventory_records
        );
        while self.pins.len() <= index {
            self.pins.push(None);
        }
        self.pins[index] = Some(pin);
    }
    /// Plan fixed per-occupation debit positions, reusing vacant entries before growing.
    pub(super) fn vacant_debits(&self, count: usize) -> Result<[usize; 15], LoanError> {
        self.vacant_inventory(count)
    }
    /// Application admission selects a separately bounded seventeen-row inventory.
    pub(super) fn vacant_inventory<const N: usize>(
        &self,
        count: usize,
    ) -> Result<[usize; N], LoanError> {
        if count > N {
            return Err(LoanError::CountOverflow);
        }
        let mut slots = [0; N];
        let mut found = 0;
        for (slot, entry) in self.debits.iter().enumerate() {
            if entry.is_none() && found < count {
                slots[found] = slot;
                found += 1;
            }
        }
        let mut next = self.debits.len();
        while found < count {
            slots[found] = next;
            found += 1;
            next = next.checked_add(1).ok_or(LoanError::CountOverflow)?;
        }
        Ok(slots)
    }
    /// Fill a request-sized destination with vacant positions before appended positions.
    ///
    /// The caller reserves this destination and prepays the shared-table pass. No allocation or
    /// Work debit depends on the number of unrelated occupied rows.
    /// # Errors
    /// Refuses unrepresentable appended positions.
    pub(super) fn vacant_inventory_into(
        &self,
        positions: &mut [usize],
    ) -> Result<(usize, usize), LoanError> {
        let mut found = 0;
        let mut vacant = 0;
        for (slot, entry) in self.debits.iter().enumerate() {
            if entry.is_none() {
                vacant += 1;
                if found < positions.len() {
                    positions[found] = slot;
                    found += 1;
                }
            }
        }
        let mut next = self.debits.len();
        while found < positions.len() {
            positions[found] = next;
            found += 1;
            next = next.checked_add(1).ok_or(LoanError::CountOverflow)?;
        }
        Ok((self.debits.len(), vacant))
    }
    /// Install a preallocated exact debit row without searching another owner's records.
    pub(super) fn install(&mut self, slot: usize, debit: Debit) {
        debug_assert!(
            slot < self.inventory_records && self.debits.capacity() <= self.inventory_records
        );
        while self.debits.len() <= slot {
            self.debits.push(None);
        }
        self.debits[slot] = Some(debit);
    }
    /// Remove one authenticated allocation's debit after its actual destruction.
    pub(super) fn release(&mut self, slot: usize, key: u64) {
        if let Some(entry) = self.debits.get_mut(slot)
            && entry.as_ref().is_some_and(|debit| debit.key == key)
        {
            *entry = None;
        }
    }
    /// Validate the original receipt and exact allocation index without a global scan.
    pub(super) fn authentic_token(&self, token: &Token, identity: Identity) -> bool {
        token.receipt == identity.receipt
            && self
                .debits
                .get(token.slot)
                .and_then(Option::as_ref)
                .is_some_and(|debit| {
                    let same_allocation = debit.key == token.key;
                    let same_owner = debit.owner == DebitOwner::Bundle(identity);
                    same_allocation && same_owner
                })
    }
    /// Authenticate one compact general allocation without borrowing fixed channel identity.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "general handback checks each owned token")
    )]
    pub(super) fn authentic_general_token(
        &self,
        token: &Token,
        identity: GeneralIdentity,
        format: Option<Format>,
    ) -> bool {
        token.receipt == identity.receipt
            && self
                .debits
                .get(token.slot)
                .and_then(Option::as_ref)
                .is_some_and(|debit| {
                    debit.key == token.key
                        && debit.owner == DebitOwner::General { identity, format }
                })
    }
}
