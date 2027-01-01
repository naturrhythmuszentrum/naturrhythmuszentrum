// SPDX-License-Identifier: AGPL-3.0-only
//! The sealed independent declaration adapter admits only identity cell incidences.

use super::{
    ExecutionAccount, ExternalPinSelection, GeneralInputUse, LoanError, ManagedMembership, charge,
};
use crate::{CellAxis, Coverage, Extent, Heap, Layout, storage::Format};
use nrz_bindings::{BindingSymbols, ManagedInventory, ManagedSymbol};
use nrz_scalar::Scalar;
use std::marker::PhantomData;

/// One of the fixed center, total and overlapping numerical-error channels.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HostChannel {
    /// Finite represented center.
    Center,
    /// Finite nonnegative total radius.
    Total,
    /// Finite nonnegative numerical radius already covered by the total.
    Error,
}
impl HostChannel {
    /// Fixed declaration order.
    pub(super) const ALL: [Self; 3] = [Self::Center, Self::Total, Self::Error];
    /// Inline channel-array position.
    pub(super) const fn index(self) -> usize {
        match self {
            Self::Center => 0,
            Self::Total => 1,
            Self::Error => 2,
        }
    }
}

/// Checked independent host meaning and immutable identity component incidence.
#[derive(Debug)]
pub struct HostTileDeclaration<P: Scalar> {
    /// Exact original binding witnesses and source relations.
    pub(super) symbols: BindingSymbols,
    /// Original ordered cell association.
    pub(super) axis: CellAxis,
    /// Cells by components, in column order.
    pub(super) extent: Extent,
    /// Explicit represented or declared-bound assumption.
    pub(super) coverage: Coverage,
    /// Original ledger identity.
    pub(super) account: u64,
    /// Declaration and absence-scope identity.
    pub(super) identity: u64,
    /// Sealed precision.
    marker: PhantomData<P>,
}
impl<P: Scalar> HostTileDeclaration<P> {
    /// Check an existing independent witness before reserving any numerical owner.
    ///
    /// Only center, center/total and center/total/error identity representations
    /// are admitted; general reading adapters have no conversion into this type.
    /// # Errors
    /// Refuses derived symbols, unsupported companions, mismatched axes and exhausted Work.
    pub fn check(
        symbols: BindingSymbols,
        axis: CellAxis,
        coverage: Coverage,
        account: &mut ExecutionAccount,
    ) -> Result<Self, LoanError> {
        let extent =
            account
                .ledger
                .with_work_phase(super::FAMILY, "host declaration", |budget| {
                    charge(budget, 1)?;
                    symbols
                        .check_import()
                        .map_err(|_| LoanError::UnsupportedContract)?;
                    let [rows, columns] = symbols.value().shape();
                    let extent = Extent::new(
                        usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?,
                        usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?,
                    )?;
                    let unsupported = columns == 0
                        || extent.rows() != axis.capacity()
                        || (symbols.error().is_some() && symbols.bound().is_none())
                        || (symbols.bound().is_none() && coverage != Coverage::RepresentedInputs);
                    if unsupported {
                        return Err(LoanError::UnsupportedContract);
                    }
                    for symbol in [symbols.bound(), symbols.error()].into_iter().flatten() {
                        charge(budget, 1)?;
                        if symbol == symbols.value()
                            || symbol.target() != Some(symbols.value().node())
                            || symbol.shape() != symbols.value().shape()
                        {
                            return Err(LoanError::UnsupportedContract);
                        }
                    }
                    if symbols.bound().is_some() && symbols.bound() == symbols.error() {
                        return Err(LoanError::UnsupportedContract);
                    }
                    Ok(extent)
                })?;
        Ok(Self {
            symbols,
            axis,
            extent,
            coverage,
            account: account.identity,
            identity: crate::heap::identity::identity()?,
            marker: PhantomData,
        })
    }
    /// Declared logical cell capacity.
    #[must_use]
    pub const fn capacity(&self) -> usize {
        self.axis.capacity()
    }
    /// Components required in each present channel cell.
    #[must_use]
    pub const fn components(&self) -> usize {
        self.extent.columns()
    }
    /// Original exact binding witness, with no numerical retention edge.
    #[must_use]
    pub const fn symbols(&self) -> &BindingSymbols {
        &self.symbols
    }
    /// Caller-declared coverage assumption.
    #[must_use]
    pub const fn coverage(&self) -> Coverage {
        self.coverage
    }
    /// Channel presence is fixed by the admitted binding witness.
    pub(super) const fn present(&self) -> [bool; 3] {
        [
            true,
            self.symbols.bound().is_some(),
            self.symbols.error().is_some(),
        ]
    }
}

/// Fresh general declaration owns its exact prepared binding-store membership.
#[derive(Debug)]
pub struct GeneralTileDeclaration {
    /// The preparation's fresh identity is the declaration identity, without reminting.
    identity: u64,
    /// Ordered original graph owners and checked semantic inventory move together.
    membership: Box<ManagedMembership>,
}
/// One requested channel's independently checked native cell and component geometry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GeneralScalarFormat {
    /// Binary32 numerical slab.
    Binary32,
    /// Binary64 numerical slab.
    Binary64,
}
impl GeneralScalarFormat {
    /// Exact internal scalar partition for native allocation accounting.
    pub(crate) const fn native(self) -> Format {
        match self {
            Self::Binary32 => Format::Binary32,
            Self::Binary64 => Format::Binary64,
        }
    }
}

/// One requested channel's independently checked native cell and component geometry.
#[derive(Debug)]
pub struct GeneralChannelGeometry {
    /// Ordered cell identity belongs to the admitting heap.
    pub(crate) axis: CellAxis,
    /// Checked map into this channel's separate numerical slab.
    pub(crate) layout: Layout,
    /// This channel's own scalar format, also used by its slab debit.
    pub(crate) format: Format,
}

impl GeneralChannelGeometry {
    /// Keep a channel's original axis, injective component map and scalar format together.
    #[must_use]
    pub const fn new(axis: CellAxis, layout: Layout, format: GeneralScalarFormat) -> Self {
        Self {
            axis,
            layout,
            format: format.native(),
        }
    }
}

/// One owned native request keeps symbols, geometry, roots and pinned ancestors in original order.
#[derive(Debug)]
pub struct GeneralNativeRequest {
    /// The same sealed witness adopted by the resulting native bundle.
    pub(super) declaration: GeneralTileDeclaration,
    /// Exact ordered native selections compared against that witness before reservation.
    pub(super) selected: Vec<ManagedSymbol>,
    /// Independently shaped and formatted physical channels.
    pub(super) geometry: Vec<GeneralChannelGeometry>,
    /// Explicit requested local channel-cell roots in prefix order.
    pub(super) roots: Vec<bool>,
    /// Already published ancestors, retained by move.
    pub(super) external: Vec<GeneralInputUse>,
    /// One target-use/channel selection for every original external incidence.
    pub(super) selections: Vec<ExternalPinSelection>,
    /// Optional closed masked member, inventoried by the same general admission.
    pub(super) sincos: Option<super::retained_sincos::payload::MemberRequest>,
    /// Keep every supplied covering owner until exclusive admission succeeds.
    pub(super) isolation: Vec<super::sinusoid_isolation::SinusoidIsolationApplicationRequest>,
    /// Original phase requests remain owned until native admission returns or installs them.
    pub(super) phase: Vec<super::retained_phase::PhaseApplicationRequest>,
}
impl GeneralNativeRequest {
    /// The request takes all authority by move; native admission performs the checks.
    #[must_use]
    pub const fn new(
        declaration: GeneralTileDeclaration,
        selected: Vec<ManagedSymbol>,
        geometry: Vec<GeneralChannelGeometry>,
        roots: Vec<bool>,
        external: Vec<GeneralInputUse>,
        selections: Vec<ExternalPinSelection>,
    ) -> Self {
        Self {
            declaration,
            selected,
            geometry,
            roots,
            external,
            selections,
            sincos: None,
            phase: Vec::new(),
            isolation: Vec::new(),
        }
    }

    /// Attach the privately checked member before the one general preflight.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the masked admission entry point follows this storage route"
        )
    )]
    pub(in crate::loan) fn with_sincos(
        mut self,
        member: super::retained_sincos::payload::MemberRequest,
    ) -> Self {
        self.sincos = Some(member);
        self
    }

    /// Move an exact covering member into the request. Admission returns the
    /// entire request on mixed or duplicate membership.
    #[must_use]
    pub fn with_isolation(mut self, member: super::SinusoidIsolationApplicationRequest) -> Self {
        self.isolation.push(member);
        self
    }

    /// Retain the funded phase request for native preflight.
    ///
    /// Multiple attachments remain owned by the request and are refused by
    /// admission without discarding either noncloneable law use.
    /// # Errors
    /// The current builder has no fallible step; admission checks ownership.
    pub fn with_phase(
        mut self,
        member: super::retained_phase::PhaseApplicationRequest,
    ) -> Result<Self, LoanError> {
        self.phase.push(member);
        Ok(self)
    }
}

impl GeneralTileDeclaration {
    /// Adopt one sealed preparation by move without reserving numerical storage.
    #[must_use]
    pub fn from_membership(membership: Box<ManagedMembership>) -> Self {
        Self {
            identity: membership.identity(),
            membership,
        }
    }

    /// Return the original checked symbols when native admission returns its request.
    #[must_use]
    pub(crate) fn into_membership_parts(self) -> (Vec<ManagedSymbol>, ManagedInventory) {
        (*self.membership).into_parts()
    }

    /// Identity shared by the declaration and its owned preparation.
    #[must_use]
    pub const fn identity(&self) -> u64 {
        self.identity
    }

    /// Checked original semantic inventory, retained for later native planning.
    #[must_use]
    pub const fn inventory(&self) -> &ManagedInventory {
        self.membership.inventory()
    }

    /// Ordered original symbols of this checked membership.
    #[must_use]
    pub fn original(&self) -> &[ManagedSymbol] {
        self.membership.original()
    }

    /// Retained semantic backing transfers from preparation into the native debit inventory.
    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.membership.retained_bytes()
    }

    /// Authenticate heap, account, declaration and ordered native selections before reservation.
    /// # Errors
    /// Refuses a foreign preparation or a changed ordered declaration.
    pub(crate) fn authenticate(
        &self,
        heap: &Heap,
        account: &ExecutionAccount,
        selected: &[ManagedSymbol],
    ) -> Result<(), LoanError> {
        self.membership
            .authenticate(heap, account, self.identity, selected)
    }

    /// Authenticate original ordered symbols and independent native geometry before reservation.
    /// The caller's prepaid H metadata visits cover this positional traversal.
    /// # Errors
    /// Refuses foreign membership, shape, axis, noninjective writes or changed channel order.
    pub(crate) fn authenticate_geometry(
        &self,
        heap: &Heap,
        account: &ExecutionAccount,
        selected: &[ManagedSymbol],
        geometry: &[GeneralChannelGeometry],
    ) -> Result<(), LoanError> {
        self.authenticate(heap, account, selected)?;
        if geometry.len() != selected.len() {
            return Err(LoanError::LayoutMismatch);
        }
        let mut elements = [0_usize; 2];
        for (symbol, native) in selected.iter().zip(geometry) {
            let [rows, columns] = symbol.shape();
            let extent = Extent::new(
                usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?,
                usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?,
            )?;
            let valid = native.axis.scope == heap.scope
                && native.axis.capacity() == extent.rows()
                && native.layout.extent() == extent
                && native.layout.writable_affine()?;
            if !valid {
                return Err(LoanError::LayoutMismatch);
            }
            let partition = &mut elements[native.format.index()];
            *partition = partition
                .checked_add(native.layout.region_entries())
                .ok_or(LoanError::CountOverflow)?;
            if *partition > heap.limits.elements {
                return Err(crate::HeapError::Capacity.into());
            }
        }
        Ok(())
    }
}

/// The general declaration adds only one identity beside the witness pointer.
/// ´test:unit:loan-general-declaration-header-layout´
#[test]
fn loan_general_declaration_header_layout() {
    assert_eq!(std::mem::size_of::<GeneralTileDeclaration>(), 16);
}

/// Fresh membership checks independent native axes and maps before any occupation exists.
/// ´test:unit:loan-general-native-geometry-preflight´
#[test]
#[expect(
    clippy::assert_is_empty,
    reason = "the lane requires the direct emptiness assertion"
)]
fn loan_general_native_geometry_preflight() -> Result<(), Box<dyn std::error::Error>> {
    use super::{ManagedMembershipOutcome, ManagedMembershipRequest};
    use nrz_bindings::{Budget, Descriptor, Limits, ManagedChannel, ManagedRole};

    let heap = Heap::new(crate::HeapLimits::default())?;
    let other = Heap::new(crate::HeapLimits::default())?;
    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [false, false], &mut budget)?;
    let selected = vec![ManagedSymbol::Quantity(symbols.value().clone())];
    let inventory = ManagedInventory::check(
        vec![ManagedChannel::new(
            selected[0].clone(),
            ManagedRole::Value,
            vec![vec![], vec![]],
        )],
        &mut budget,
    )?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        &mut account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let declaration = GeneralTileDeclaration::from_membership(membership);
    let axis = heap.create_cell_axis(2, &mut budget)?;
    let extent = Extent::new(2, 1)?;
    let native = [GeneralChannelGeometry {
        axis,
        layout: Layout::contiguous(extent)?,
        format: Format::Binary32,
    }];
    declaration.authenticate_geometry(&heap, &account, &selected, &native)?;
    let before = account.usage().work;
    let checked = super::lifecycle::admission::general::check(
        &heap,
        &declaration,
        &selected,
        &native,
        &[],
        &[],
        &mut [],
        &mut account,
    )?;
    assert!(checked.sources.is_empty());
    assert_eq!(checked.rows.vertex(0, 1)?, 1);
    assert!(account.usage().work > before);
    assert!(matches!(
        declaration.authenticate_geometry(&other, &account, &selected, &native),
        Err(LoanError::ForeignOwner)
    ));
    assert!(matches!(
        declaration.authenticate_geometry(&heap, &account, &selected, &[]),
        Err(LoanError::LayoutMismatch)
    ));
    let wrong = [GeneralChannelGeometry {
        axis,
        layout: Layout::contiguous(Extent::new(1, 2)?)?,
        format: Format::Binary64,
    }];
    assert!(matches!(
        declaration.authenticate_geometry(&heap, &account, &selected, &wrong),
        Err(LoanError::LayoutMismatch)
    ));
    Ok(())
}

/// More than three independently shaped and formatted channels preflight without a native slot.
/// ´test:unit:loan-general-four-channel-native-preflight´
#[test]
#[expect(
    clippy::assert_is_empty,
    reason = "the lane requires the direct emptiness assertion"
)]
#[expect(
    clippy::too_many_lines,
    reason = "one control carries the four-channel lifecycle"
)]
fn loan_general_four_channel_native_preflight() -> Result<(), Box<dyn std::error::Error>> {
    use super::{ManagedMembershipOutcome, ManagedMembershipRequest};
    use nrz_bindings::{Budget, Descriptor, Limits, ManagedChannel, ManagedRole, ManagedTarget};

    let mut heap = Heap::new(crate::HeapLimits::default())?;
    let mut budget = Budget::new(Limits::default())?;
    let mut selected = Vec::new();
    let mut semantic = Vec::new();
    let mut geometry = Vec::new();
    let mut error_symbol = None;
    let mut ancestor_symbol = None;
    for rows in 1..=4 {
        let symbols = BindingSymbols::declare(
            &Descriptor::ratio(),
            [rows, 1],
            [rows == 1, rows == 1],
            &mut budget,
        )?;
        let symbol = ManagedSymbol::Quantity(symbols.value().clone());
        if rows == 1 {
            ancestor_symbol = Some(symbol.clone());
            error_symbol = symbols.error().cloned().map(ManagedSymbol::Quantity);
        }
        selected.push(symbol.clone());
        semantic.push(ManagedChannel::new(
            symbol,
            ManagedRole::Value,
            vec![vec![]; usize::try_from(rows)?],
        ));
        let extent = Extent::new(usize::try_from(rows)?, 1)?;
        geometry.push(GeneralChannelGeometry {
            axis: heap.create_cell_axis(extent.rows(), &mut budget)?,
            layout: Layout::contiguous(extent)?,
            format: if rows.is_multiple_of(2) {
                Format::Binary64
            } else {
                Format::Binary32
            },
        });
    }
    let inventory = ManagedInventory::check(semantic, &mut budget)?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        &mut account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let declaration = GeneralTileDeclaration::from_membership(membership);
    let checked = super::lifecycle::admission::general::check(
        &heap,
        &declaration,
        &selected,
        &geometry,
        &[],
        &[],
        &mut [],
        &mut account,
    )?;
    assert_eq!(checked.rows.vertex(3, 3)?, 9);
    assert!(checked.sources.is_empty());
    assert_eq!(heap.descriptors.slots.scan_work(), 0);
    assert!(heap.loans.groups.is_empty());
    assert!(heap.loans.debits.is_empty());
    let mut roots = vec![true; 10];
    roots[2] = false;
    let request = GeneralNativeRequest::new(
        declaration,
        selected,
        geometry,
        roots,
        Vec::new(),
        Vec::new(),
    );
    let mut loan = match heap.request_general_loan(request, &mut account) {
        super::GeneralLoanRequest::Granted(loan) => loan,
        super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    assert_eq!(loan.channels(), 4);
    loan.write_f32(0, 0, 0, 1.0, &mut account)?;
    loan.write_f64(1, 0, 0, 2.0, &mut account)?;
    loan.write_f64(1, 1, 0, f64::NAN, &mut account)?;
    loan.write_f32(2, 0, 0, 3.0, &mut account)?;
    loan.write_f64(3, 3, 0, 4.0, &mut account)?;
    assert!(matches!(
        loan.write_f64(0, 0, 0, 1.0, &mut account),
        Err(LoanError::LayoutMismatch)
    ));
    let published = match heap.handback_general_loan(loan, &mut account) {
        super::GeneralHandbackOutcome::Published(tile) => tile,
        super::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };
    let reader = published.reader(&heap, &mut account)?;
    assert!(reader.contains(0, 0, &mut account)?);
    assert!(!reader.contains(1, 1, &mut account)?);
    assert_eq!(reader.read_f32(0, 0, 0, &mut account)?, 1.0);
    assert_eq!(reader.read_f64(1, 0, 0, &mut account)?, 2.0);
    assert_eq!(reader.read_f32(2, 0, 0, &mut account)?, 3.0);
    assert_eq!(reader.read_f64(3, 3, 0, &mut account)?, 4.0);
    let historical = published.into_pin();
    let ticket = historical.ticket()?;
    let first_channel = heap.loans.general_group(ticket.identity)?.channels[0].channel;
    heap.symbols.authenticate_general_cover(
        ticket.identity.declaration,
        0,
        ancestor_symbol.as_ref().ok_or("missing ancestor")?,
        first_channel,
    )?;
    assert_eq!(
        historical
            .historical_reader(&mut account)?
            .read_f64(3, 3, 0, &mut account)?,
        4.0
    );
    heap.authenticate_general_reservations(ticket.identity)?;
    heap.authenticate_general_debits(ticket.identity, false)?;

    // A selected malformed component returns the same writable owner, whose
    // cancellation consumes the original prepaid receipt and terminal revision.
    let symbol = error_symbol.ok_or("missing error symbol")?;
    let ancestor = ancestor_symbol.ok_or("missing ancestor symbol")?;
    let inventory = ManagedInventory::check(
        vec![ManagedChannel::new(
            symbol.clone(),
            ManagedRole::NumericalError,
            vec![vec![ManagedTarget::External {
                symbol: ancestor,
                entry: 0,
            }]],
        )],
        &mut budget,
    )?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(vec![symbol.clone()], inventory),
        &mut account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let extent = Extent::new(1, 1)?;
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        vec![symbol],
        vec![GeneralChannelGeometry {
            axis: heap.create_cell_axis(1, &mut budget)?,
            layout: Layout::contiguous(extent)?,
            format: Format::Binary32,
        }],
        vec![true],
        vec![GeneralInputUse::General(historical)],
        vec![ExternalPinSelection::new(
            0,
            super::GeneralTargetChannel::General(0),
        )],
    );
    let mut loan = match heap.request_general_loan(request, &mut account) {
        super::GeneralLoanRequest::Granted(loan) => loan,
        super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.write_f32(0, 0, 0, f32::NAN, &mut account)?;
    let mut loan = match heap.handback_general_loan(loan, &mut account) {
        super::GeneralHandbackOutcome::Repair(
            LoanError::InvalidGeneralPayload {
                ordinal: 0,
                cell: 0,
                component: 0,
            },
            loan,
        ) => loan,
        other => return Err(format!("expected malformed repair: {other:?}").into()),
    };
    loan.write_f32(0, 0, 0, 5.0, &mut account)?;
    let repaired = match heap.handback_general_loan(loan, &mut account) {
        super::GeneralHandbackOutcome::Published(tile) => tile,
        other @ super::GeneralHandbackOutcome::Repair(..) => {
            return Err(format!("expected repaired publication: {other:?}").into());
        }
    };
    assert_eq!(
        repaired
            .reader(&heap, &mut account)?
            .read_f32(0, 0, 0, &mut account)?,
        5.0
    );
    let repaired_pin = repaired.into_pin();
    let repaired_ticket = repaired_pin.ticket()?;
    // Two ordered pins to one parent spend both inventories. The external
    // companion's value is visited once, even though both paths reach it.
    let parents = [(&repaired_pin, 2, 1); 2];
    let mut scratch = [None; 2];
    let before = account.usage().work;
    let distinct = super::GeneralBundlePin::check_contraction_ancestry(
        &heap,
        &parents,
        &mut scratch,
        &mut account,
    )?;
    assert_eq!(account.usage().work - before, 9);
    assert_eq!(distinct, 2);
    assert_eq!(scratch, [Some(repaired_ticket), Some(ticket)]);
    let before = account.usage().work;
    assert!(
        super::GeneralBundlePin::check_contraction_ancestry(
            &heap,
            &parents,
            &mut scratch[..1],
            &mut account,
        )
        .is_err()
    );
    assert_eq!(account.usage().work - before, 9);
    drop(repaired_pin);
    heap.residence(&mut account, 1024)?;
    assert!(heap.loans.general_group(repaired_ticket.identity).is_err());
    assert!(heap.loans.general_group(ticket.identity).is_err());
    assert!(heap.symbols.cover(first_channel).is_err());

    let empty = ManagedInventory::check(Vec::new(), &mut budget)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(Vec::new(), empty),
        &mut account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    let loan = match heap.request_general_loan(request, &mut account) {
        super::GeneralLoanRequest::Granted(loan) => loan,
        super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    let ticket = loan.ticket();
    assert!(matches!(
        heap.cancel_general_loan(loan, &mut account),
        super::GeneralCancelOutcome::Cancelled(actual) if actual == ticket
    ));
    heap.residence(&mut account, 1024)?;
    assert!(heap.loans.general_group(ticket.identity).is_err());
    Ok(())
}

/// Managed channels expand to ordered incidence rows with the required error edge.
/// ´test:unit:loan-general-filled-closure-managed-expansion´
#[test]
fn loan_general_filled_closure_managed_expansion() -> Result<(), Box<dyn std::error::Error>> {
    super::lifecycle::publication::closure::tests::managed_expansion()
}

/// Local value companions have exact expansion Work and byte neighbours.
/// ´test:unit:loan-general-value-companion-expansion-boundaries´
#[test]
fn loan_general_value_companion_expansion_boundaries() -> Result<(), Box<dyn std::error::Error>> {
    super::lifecycle::publication::closure::tests::value_companion_expansion()
}

/// A parameter and its error follow a nonlocal two-component source cell through publication.
/// ´test:unit:loan-general-nonlocal-parameter-closure-lifecycle´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one fixture exercises both formats and complete or missing source components"
)]
fn loan_general_nonlocal_parameter_closure_lifecycle() -> Result<(), Box<dyn std::error::Error>> {
    use super::{
        GeneralHandbackOutcome, GeneralLoanRequest, ManagedMembershipOutcome,
        ManagedMembershipRequest,
    };
    use nrz_bindings::{
        Budget, Descriptor, Limits, ManagedChannel, ManagedRole, ManagedTarget, ParameterEntry,
        ParameterSymbol, ParameterTarget,
    };

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for (missing_component, missing_error, value_root) in [
            (false, false, false),
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            for short in [false, true] {
                let mut heap = Heap::new(crate::HeapLimits::default())?;
                let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
                let mut semantic_budget = Budget::new(Limits::default())?;
                let value = BindingSymbols::declare(
                    &Descriptor::ratio(),
                    [2, 2],
                    [false, false],
                    &mut semantic_budget,
                )?;
                let parameter = ParameterSymbol::declare(
                    [1, 1],
                    vec![ParameterEntry::value(ParameterTarget::new(
                        value.value().clone(),
                        3,
                    )?)],
                    &mut semantic_budget,
                )?;
                let error = ParameterSymbol::declare(
                    [1, 1],
                    vec![ParameterEntry::evaluation(parameter.clone(), 0)?],
                    &mut semantic_budget,
                )?;
                let selected = vec![
                    ManagedSymbol::Quantity(value.value().clone()),
                    ManagedSymbol::Parameter(parameter),
                    ManagedSymbol::Parameter(error),
                ];
                let inventory = ManagedInventory::check(
                    vec![
                        ManagedChannel::new(
                            selected[0].clone(),
                            ManagedRole::Value,
                            vec![vec![]; 4],
                        ),
                        ManagedChannel::new(
                            selected[1].clone(),
                            ManagedRole::Parameter,
                            vec![vec![ManagedTarget::Local {
                                channel: 0,
                                entry: 3,
                            }]],
                        ),
                        ManagedChannel::new(
                            selected[2].clone(),
                            ManagedRole::ParameterError,
                            vec![vec![ManagedTarget::Local {
                                channel: 1,
                                entry: 0,
                            }]],
                        ),
                    ],
                    &mut semantic_budget,
                )?;
                let membership = match heap.prepare_managed_membership(
                    ManagedMembershipRequest::new(selected.clone(), inventory),
                    &mut account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
                };
                let geometry = vec![
                    GeneralChannelGeometry::new(
                        heap.create_cell_axis(2, &mut semantic_budget)?,
                        Layout::contiguous(Extent::new(2, 2)?)?,
                        format,
                    ),
                    GeneralChannelGeometry::new(
                        heap.create_cell_axis(1, &mut semantic_budget)?,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        format,
                    ),
                    GeneralChannelGeometry::new(
                        heap.create_cell_axis(1, &mut semantic_budget)?,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        format,
                    ),
                ];
                let request = GeneralNativeRequest::new(
                    GeneralTileDeclaration::from_membership(membership),
                    selected,
                    geometry,
                    if value_root {
                        vec![false, true, false, false]
                    } else {
                        vec![false, false, true, false]
                    },
                    Vec::new(),
                    Vec::new(),
                );
                if short {
                    let remaining = account.limits().work - account.usage().work;
                    account.ledger.work(remaining - 22, super::AT)?;
                    let before = account.usage().work;
                    let result = heap.request_general_loan(request, &mut account);
                    assert!(matches!(
                        result,
                        GeneralLoanRequest::Refused(LoanError::Budget(_), _)
                    ));
                    assert_eq!(account.usage().work - before, 1);
                    assert!(heap.loans.groups.iter().all(Option::is_none));
                    continue;
                }
                // H=3, M=6, V=4, E=3, P=0, C=6, U=0: T=23.
                let before_admission = account.usage().work;
                let mut loan = match heap.request_general_loan(request, &mut account) {
                    GeneralLoanRequest::Granted(loan) => loan,
                    GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
                };
                assert_eq!(account.usage().work - before_admission, 23);
                match format {
                    GeneralScalarFormat::Binary32 => {
                        loan.write_f32(0, 1, 0, 3.0, &mut account)?;
                        if !missing_component {
                            loan.write_f32(0, 1, 1, 5.0, &mut account)?;
                        }
                        if !value_root {
                            loan.write_f32(1, 0, 0, 7.0, &mut account)?;
                        }
                        if !missing_error && !value_root {
                            loan.write_f32(2, 0, 0, 0.125, &mut account)?;
                        }
                    }
                    GeneralScalarFormat::Binary64 => {
                        loan.write_f64(0, 1, 0, 3.0, &mut account)?;
                        if !missing_component {
                            loan.write_f64(0, 1, 1, 5.0, &mut account)?;
                        }
                        if !value_root {
                            loan.write_f64(1, 0, 0, 7.0, &mut account)?;
                        }
                        if !missing_error && !value_root {
                            loan.write_f64(2, 0, 0, 0.125, &mut account)?;
                        }
                    }
                }
                let before_publication = account.usage().work;
                let published = match heap.handback_general_loan(loan, &mut account) {
                    GeneralHandbackOutcome::Published(tile) => tile,
                    GeneralHandbackOutcome::Repair(cause, _) => return Err(cause.into()),
                };
                // H=3, V=4, C=6, E=3, P=0, R=4: preparation 14 plus closure 12.
                assert_eq!(account.usage().work - before_publication, 26);
                let reader = published.reader(&heap, &mut account)?;
                assert!(!reader.contains(0, 0, &mut account)?);
                if value_root {
                    assert!(reader.contains(0, 1, &mut account)?);
                    assert!(!reader.contains(1, 0, &mut account)?);
                    assert!(!reader.contains(2, 0, &mut account)?);
                    continue;
                }
                for (channel, cell) in [(0, 1), (1, 0), (2, 0)] {
                    assert_eq!(
                        reader.contains(channel, cell, &mut account)?,
                        !missing_component && !missing_error,
                        "channel {channel} cell {cell}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// A value root requires its local numerical-error companion in both formats.
/// ´test:unit:loan-general-value-error-closure-lifecycle´
#[test]
fn loan_general_value_error_closure_lifecycle() -> Result<(), Box<dyn std::error::Error>> {
    use super::{
        GeneralHandbackOutcome, GeneralLoanRequest, ManagedMembershipOutcome,
        ManagedMembershipRequest,
    };
    use nrz_bindings::{Budget, Descriptor, Limits, ManagedChannel, ManagedRole, ManagedTarget};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for missing_error in [true, false] {
            let mut heap = Heap::new(crate::HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
            let mut semantic_budget = Budget::new(Limits::default())?;
            let symbols = BindingSymbols::declare(
                &Descriptor::ratio(),
                [1, 1],
                [true, true],
                &mut semantic_budget,
            )?;
            let selected = vec![
                ManagedSymbol::Quantity(symbols.value().clone()),
                ManagedSymbol::Quantity(symbols.bound().ok_or("missing bound")?.clone()),
                ManagedSymbol::Quantity(symbols.error().ok_or("missing error")?.clone()),
            ];
            let inventory = ManagedInventory::check(
                vec![
                    ManagedChannel::new(selected[0].clone(), ManagedRole::Value, vec![vec![]]),
                    ManagedChannel::new(
                        selected[1].clone(),
                        ManagedRole::DeterministicBound,
                        vec![vec![ManagedTarget::Local {
                            channel: 0,
                            entry: 0,
                        }]],
                    ),
                    ManagedChannel::new(
                        selected[2].clone(),
                        ManagedRole::NumericalError,
                        vec![vec![ManagedTarget::Local {
                            channel: 0,
                            entry: 0,
                        }]],
                    ),
                ],
                &mut semantic_budget,
            )?;
            let membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected.clone(), inventory),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let geometry = (0..3)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        heap.create_cell_axis(1, &mut semantic_budget)?,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        format,
                    ))
                })
                .collect::<Result<Vec<_>, Box<dyn std::error::Error>>>()?;
            let request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership),
                selected,
                geometry,
                vec![true, false, false],
                Vec::new(),
                Vec::new(),
            );
            let mut loan = match heap.request_general_loan(request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
            };
            match format {
                GeneralScalarFormat::Binary32 => {
                    loan.write_f32(0, 0, 0, 3.0, &mut account)?;
                    loan.write_f32(1, 0, 0, 1.0, &mut account)?;
                    if !missing_error {
                        loan.write_f32(2, 0, 0, 0.125, &mut account)?;
                    }
                }
                GeneralScalarFormat::Binary64 => {
                    loan.write_f64(0, 0, 0, 3.0, &mut account)?;
                    loan.write_f64(1, 0, 0, 1.0, &mut account)?;
                    if !missing_error {
                        loan.write_f64(2, 0, 0, 0.125, &mut account)?;
                    }
                }
            }
            let published = match heap.handback_general_loan(loan, &mut account) {
                GeneralHandbackOutcome::Published(tile) => tile,
                GeneralHandbackOutcome::Repair(cause, _) => return Err(cause.into()),
            };
            let reader = published.reader(&heap, &mut account)?;
            assert_eq!(reader.contains(0, 0, &mut account)?, !missing_error);
            assert_eq!(reader.contains(1, 0, &mut account)?, !missing_error);
            assert_eq!(reader.contains(2, 0, &mut account)?, !missing_error);
        }
    }
    Ok(())
}

/// Prepare a fresh original symbol for one native occupation on the supplied heap.
#[cfg(test)]
pub(crate) fn one_general_channel(
    heap: &Heap,
    account: &mut ExecutionAccount,
    semantic_budget: &mut nrz_bindings::Budget,
    format: GeneralScalarFormat,
) -> Result<GeneralNativeRequest, Box<dyn std::error::Error>> {
    general_channel_rows(heap, account, semantic_budget, format, 1)
}

#[cfg(test)]
fn general_channel_rows(
    heap: &Heap,
    account: &mut ExecutionAccount,
    semantic_budget: &mut nrz_bindings::Budget,
    format: GeneralScalarFormat,
    rows: usize,
) -> Result<GeneralNativeRequest, Box<dyn std::error::Error>> {
    use super::{ManagedMembershipOutcome, ManagedMembershipRequest};
    use nrz_bindings::{Descriptor, ManagedChannel, ManagedRole};

    let symbols = BindingSymbols::declare(
        &Descriptor::ratio(),
        [u32::try_from(rows)?, 1],
        [false, false],
        semantic_budget,
    )?;
    let symbol = ManagedSymbol::Quantity(symbols.value().clone());
    let inventory = ManagedInventory::check(
        vec![ManagedChannel::new(
            symbol.clone(),
            ManagedRole::Value,
            vec![vec![]; rows],
        )],
        semantic_budget,
    )?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(vec![symbol.clone()], inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    Ok(GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        vec![symbol],
        vec![GeneralChannelGeometry::new(
            heap.create_cell_axis(rows, semantic_budget)?,
            Layout::contiguous(Extent::new(rows, 1)?)?,
            format,
        )],
        vec![true; rows],
        Vec::new(),
        Vec::new(),
    ))
}

/// Nonempty cancellation, abandonment and historical use release every cover and owner.
/// ´test:unit:loan-general-nonempty-retirement´
#[test]
fn loan_general_nonempty_retirement() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        let loan = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => {
                return Err(format!("cancel admission: {error:?}").into());
            }
        };
        let cancelled = loan.ticket();
        let cancelled_key = heap.loans.general_group(cancelled.identity)?.channels[0].channel;
        assert!(matches!(
            heap.cancel_general_loan(loan, &mut account),
            super::GeneralCancelOutcome::Cancelled(ticket) if ticket == cancelled
        ));
        assert!(heap.symbols.cover(cancelled_key).is_err());

        let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        let loan = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => {
                return Err(format!("abandon admission: {error:?}").into());
            }
        };
        let abandoned = loan.ticket();
        let abandoned_key = heap.loans.general_group(abandoned.identity)?.channels[0].channel;
        drop(loan);
        heap.authenticate_general_reservations(abandoned.identity)
            .map_err(|error| format!("abandon reservation: {error:?}"))?;
        heap.authenticate_general_debits(abandoned.identity, false)
            .map_err(|error| format!("abandon debits: {error:?}"))?;
        heap.residence(&mut account, 1024)
            .map_err(|error| format!("abandon residence: {error:?}"))?;
        assert!(matches!(
            heap.take_general_producer_outcome(abandoned, &mut account)?,
            super::GeneralProducerOutcome::Absent(ticket, super::AbsenceReason::Abandoned)
                if ticket == abandoned
        ));
        heap.residence(&mut account, 1024)?;
        assert!(heap.loans.general_group(abandoned.identity).is_err());
        assert!(heap.symbols.cover(abandoned_key).is_err());

        let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        let mut loan = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => {
                return Err(format!("publish admission: {error:?}").into());
            }
        };
        match format {
            GeneralScalarFormat::Binary32 => loan.write_f32(0, 0, 0, 7.0, &mut account)?,
            GeneralScalarFormat::Binary64 => loan.write_f64(0, 0, 0, 7.0, &mut account)?,
        }
        let published = match heap.handback_general_loan(loan, &mut account) {
            super::GeneralHandbackOutcome::Published(tile) => tile,
            super::GeneralHandbackOutcome::Repair(error, _) => {
                return Err(format!("publication: {error:?}").into());
            }
        };
        let pin = heap.retain_general_pin(published.pin(), &mut account)?;
        let initial = published.into_pin();
        let initial_weak = std::rc::Rc::downgrade(&initial.record);
        let weak = std::rc::Rc::downgrade(&pin.record);
        drop(initial);
        assert!(initial_weak.upgrade().is_none());
        let retained_ticket = pin.ticket()?;
        heap.residence(&mut account, 1024)?;
        assert!(heap.loans.general_group(retained_ticket.identity).is_ok());
        drop(heap);
        let reader = pin.historical_reader(&mut account)?;
        assert!(reader.contains(0, 0, &mut account)?);
        match format {
            GeneralScalarFormat::Binary32 => {
                assert_eq!(reader.read_f32(0, 0, 0, &mut account)?, 7.0);
            }
            GeneralScalarFormat::Binary64 => {
                assert_eq!(reader.read_f64(0, 0, 0, &mut account)?, 7.0);
            }
        }
        drop(pin);
        assert!(weak.upgrade().is_none());
    }
    Ok(())
}

/// A general request shares the fixed cover table's old backing through repair and cancellation.
/// ´test:unit:loan-general-binding-table-replacement-lifecycle´
#[test]
fn loan_general_binding_table_replacement_lifecycle() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Descriptor, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        for _ in 0..4 {
            heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[1.0_f64])?;
        }
        assert_eq!(heap.symbols.table_capacities().0, 4);
        let old = heap.symbols.residence()?.direct;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        let mut loan = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
        };
        assert_eq!(heap.symbols.table_capacities().0, 8);
        assert_eq!(heap.symbols.residence()?.direct, old + 448);
        match format {
            GeneralScalarFormat::Binary32 => {
                loan.write_f32(0, 0, 0, f32::NAN, &mut account)?;
            }
            GeneralScalarFormat::Binary64 => {
                loan.write_f64(0, 0, 0, f64::NAN, &mut account)?;
            }
        }
        let loan = match heap.handback_general_loan(loan, &mut account) {
            super::GeneralHandbackOutcome::Repair(
                LoanError::InvalidGeneralPayload { .. },
                loan,
            ) => loan,
            other => return Err(format!("expected repair: {other:?}").into()),
        };
        assert_eq!(heap.symbols.residence()?.direct, old + 448);
        assert!(matches!(
            heap.cancel_general_loan(loan, &mut account),
            super::GeneralCancelOutcome::Cancelled(_)
        ));
        assert_eq!(heap.symbols.residence()?.direct, old + 448);
    }
    Ok(())
}

/// A present zero-cell channel releases only guarded owners it acquired.
/// ´test:unit:loan-general-zero-cell-cleanup´
#[test]
fn loan_general_zero_cell_cleanup() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let request = general_channel_rows(&heap, &mut account, &mut semantic_budget, format, 0)?;
        let loan = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
        };
        let before = account.usage().work;
        let tile = match heap.handback_general_loan(loan, &mut account) {
            super::GeneralHandbackOutcome::Published(tile) => tile,
            super::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
        };
        // H=1, V=E=P=R=C=0: preparation 2 plus closure 1.
        assert_eq!(account.usage().work - before, 3);
        let ticket = tile.pin().ticket()?;
        drop(tile);
        heap.residence(&mut account, 1024)?;
        assert!(heap.loans.general_group(ticket.identity).is_err());
    }
    Ok(())
}

/// A later general use pays its own Work even when a vacant debit slot is ready.
/// ´test:unit:loan-general-later-use-work-boundary´
#[test]
fn loan_general_later_use_work_boundary() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for spare in [false, true] {
            for (remaining, success) in [(10_u64, true), (9, false)] {
                let mut heap = Heap::new(crate::HeapLimits::default())?;
                let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
                let mut semantic_budget = Budget::new(Limits::default())?;
                let request =
                    one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
                let loan = match heap.request_general_loan(request, &mut account) {
                    super::GeneralLoanRequest::Granted(loan) => loan,
                    super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
                };
                let tile = match heap.handback_general_loan(loan, &mut account) {
                    super::GeneralHandbackOutcome::Published(tile) => tile,
                    super::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
                };
                if spare {
                    heap.loans.debits.try_reserve_exact(1)?;
                }
                let spend = account.limits().work - account.usage().work - remaining;
                account.ledger.work(spend, super::AT)?;
                let before = account.usage().work;
                let result = heap.retain_general_pin(tile.pin(), &mut account);
                if success {
                    let pin = result?;
                    assert_eq!(account.usage().work - before, 10);
                    drop(tile);
                    assert!(pin.historical_reader(&mut account).is_err());
                    drop(pin);
                } else {
                    assert!(matches!(result, Err(LoanError::Budget(_))));
                    assert_eq!(account.usage().work - before, 9);
                    drop(tile);
                }
                let mut scanner = ExecutionAccount::new(Budget::new(Limits::default())?)?;
                heap.residence(&mut scanner, 1024)?;
            }
        }
    }
    Ok(())
}

/// Pin native retained and simultaneous staged bytes with adjacent one-below refusals.
/// ´test:unit:loan-general-byte-boundaries´
#[test]
fn loan_general_byte_boundaries() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for staged in [false, true] {
            let (required, one_below) = if staged {
                (19_483, 19_482)
            } else {
                (12_482, 12_481)
            };
            assert_eq!(required - one_below, 1);
            for short in [false, true] {
                let selected_limit = if short { one_below } else { required };
                let mut heap = Heap::new(crate::HeapLimits::default())?;
                let mut account = ExecutionAccount::new(Budget::new(Limits {
                    output_bytes: if staged { u64::MAX } else { selected_limit },
                    staged_payload_bytes: if staged { selected_limit } else { u64::MAX },
                    ..Limits::default()
                })?)?;
                let mut semantic_budget = Budget::new(Limits::default())?;
                let request =
                    one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
                match heap.request_general_loan(request, &mut account) {
                    super::GeneralLoanRequest::Granted(loan) if !short => {
                        assert!(matches!(
                            heap.cancel_general_loan(loan, &mut account),
                            super::GeneralCancelOutcome::Cancelled(_)
                        ));
                    }
                    super::GeneralLoanRequest::Refused(
                        LoanError::Heap(crate::HeapError::ResourceBytes {
                            staged: actual,
                            used,
                            limit,
                        }),
                        _,
                    ) if short => {
                        assert_eq!(actual, staged);
                        assert_eq!(used, required);
                        assert_eq!(limit, one_below);
                        assert!(heap.loans.groups.is_empty());
                    }
                    other => return Err(format!("unexpected byte boundary: {other:?}").into()),
                }
            }
        }
    }
    Ok(())
}

/// Refuse every observed general preparation acquisition while retaining no native owner.
#[cfg(test)]
fn general_prefix_attempt(
    format: GeneralScalarFormat,
    after: usize,
) -> Result<(usize, bool, bool, bool), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    let mut heap = Heap::new(crate::HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let mut semantic_budget = Budget::new(Limits::default())?;
    let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
    let injection = crate::loan::fault::Injection::after(after);
    let observer = GeneralNativeObserver::default();
    let outcome = crate::observer_dispatch::with_observer(observer.clone(), || {
        heap.request_general_loan(request, &mut account)
    });
    let attempts = crate::loan::fault::Injection::attempts();
    let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
    drop(injection);
    match outcome {
        super::GeneralLoanRequest::Granted(loan) => {
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                super::GeneralCancelOutcome::Cancelled(_)
            ));
            Ok((attempts, true, false, false))
        }
        super::GeneralLoanRequest::Refused(_, _) => {
            assert_eq!(attempts, after + 1);
            assert_eq!(acquired, retained + destroyed);
            let events = observer.events.lock().map_err(|_| "native observer lock")?;
            let refused_phase = |phase: &str| {
                events.iter().any(|(_, fields)| {
                    fields
                        .iter()
                        .any(|(key, value)| key == "phase" && value == &format!("\"{phase}\""))
                        && fields
                            .iter()
                            .any(|(key, value)| key == "outcome" && value == "\"refused\"")
                })
            };
            let refused_rows = refused_phase("rows");
            let refused_initialization = refused_phase("channel initialization");
            for action in ["acquired", "released"] {
                let event_count = events.iter().find_map(|(name, fields)| {
                    (name == "nrz.construct"
                        && fields
                            .iter()
                            .any(|(key, value)| key == "phase" && value == "\"preparation\"")
                        && fields.iter().any(|(key, value)| {
                            key == "action" && value == &format!("\"{action}\"")
                        })
                        && fields
                            .iter()
                            .any(|(key, value)| key == "outcome" && value == "\"refused\""))
                    .then(|| {
                        fields
                            .iter()
                            .find(|(key, _)| key == "count")
                            .and_then(|(_, value)| value.parse::<usize>().ok())
                    })
                    .flatten()
                });
                if let Some(event_count) = event_count {
                    assert_eq!(
                        event_count,
                        if action == "acquired" {
                            acquired
                        } else {
                            destroyed
                        }
                    );
                } else {
                    // Early injected refusals precede creation of the cleanup receipt.
                    assert_eq!((acquired, retained, destroyed), (0, 0, 0));
                }
            }
            drop(events);
            assert_eq!(heap.descriptors.slots.scan_work(), 0);
            assert!(heap.loans.groups.is_empty());
            assert!(heap.loans.debits.is_empty());
            Ok((attempts, false, refused_rows, refused_initialization))
        }
    }
}

/// Every allocation-prefix refusal includes the cover preparation and both formats.
/// ´test:unit:loan-general-acquisition-prefixes´
#[test]
fn loan_general_acquisition_prefixes() -> Result<(), Box<dyn std::error::Error>> {
    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let (boundaries, granted, _, _) = general_prefix_attempt(format, usize::MAX)?;
        assert!(granted);
        assert_eq!(boundaries, 30);
        let mut saw_rows = false;
        let mut saw_initialization = false;
        for after in 0..boundaries {
            let (attempts, granted, rows, initialization) = general_prefix_attempt(format, after)?;
            assert!(!granted, "prefix {after} unexpectedly granted");
            assert_eq!(attempts, after + 1);
            saw_rows |= rows;
            saw_initialization |= initialization;
        }
        assert!(saw_rows);
        assert!(saw_initialization);
    }
    Ok(())
}

/// A late preparation refusal returns the same membership for a fresh attempt.
/// ´test:unit:loan-general-refused-request-retry´
#[test]
fn loan_general_refused_request_retry() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        let membership = request.declaration.identity();
        let injection = crate::loan::fault::Injection::after(29);
        let returned = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(_) => return Err("late refusal granted".into()),
            super::GeneralLoanRequest::Refused(_, returned) => returned,
        };
        drop(injection);
        assert_eq!(returned.declaration.identity(), membership);
        let loan = match heap.request_general_loan(returned, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
        };
        assert!(matches!(
            heap.cancel_general_loan(loan, &mut account),
            super::GeneralCancelOutcome::Cancelled(_)
        ));
    }
    Ok(())
}

/// Empty general admission pins the full membership, plan and row Work boundary.
/// ´test:unit:loan-general-empty-admission-work-boundary´
#[test]
fn loan_general_empty_admission_work_boundary() -> Result<(), Box<dyn std::error::Error>> {
    use super::{ManagedMembershipOutcome, ManagedMembershipRequest};
    use nrz_bindings::{Budget, Limits};

    for (allowance, admitted) in [(4, true), (3, false)] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let inventory = ManagedInventory::check(Vec::new(), &mut semantic_budget)?;
        let mut account = ExecutionAccount::new(Budget::new(Limits {
            work: allowance,
            ..Limits::default()
        })?)?;
        let membership = match heap.prepare_managed_membership(
            ManagedMembershipRequest::new(Vec::new(), inventory),
            &mut account,
        ) {
            ManagedMembershipOutcome::Prepared(membership) => membership,
            ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
        };
        let request = GeneralNativeRequest::new(
            GeneralTileDeclaration::from_membership(membership),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        let observer = GeneralNativeObserver::default();
        let outcome = crate::observer_dispatch::with_observer(observer.clone(), || {
            heap.request_general_loan(request, &mut account)
        });
        match outcome {
            super::GeneralLoanRequest::Granted(loan) if admitted => {
                assert_eq!(loan.channels(), 0);
                assert_eq!(account.usage().work, 4);
                drop(loan);
            }
            super::GeneralLoanRequest::Refused(LoanError::Budget(_), _) if !admitted => {
                assert_eq!(account.usage().work, 3);
                assert!(heap.loans.groups.iter().all(Option::is_none));
                assert!(heap.loans.debits.iter().all(Option::is_none));
            }
            other => return Err(format!("unexpected empty admission: {other:?}").into()),
        }
        if admitted {
            let events = observer.events.lock().map_err(|_| "native observer lock")?;
            assert!(events.iter().any(|(name, fields)| {
                name == "nrz.construct"
                    && fields
                        .iter()
                        .any(|(key, value)| key == "phase" && value == "\"scratch lifecycle\"")
                    && fields
                        .iter()
                        .any(|(key, value)| key == "count" && value == "0")
            }));
            drop(events);
        }
    }
    Ok(())
}

/// A checked one-cell declaration pays the native revision-1 semantic measure once.
/// ´test:unit:loan-general-native-semantic-work-boundary´
#[test]
fn loan_general_native_semantic_work_boundary() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    // H=1, M=1, V=1, E=0, P=0, C=1, U=0: T=5.
    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for (remaining, admitted) in [(5_u64, true), (4, false)] {
            let mut heap = Heap::new(crate::HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
            let mut semantic_budget = Budget::new(Limits::default())?;
            let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
            let spent = account.usage().work;
            let leave = account.limits().work - spent - remaining;
            account.ledger.work(leave, super::AT)?;
            let before = account.usage().work;
            match heap.request_general_loan(request, &mut account) {
                super::GeneralLoanRequest::Granted(loan) if admitted => {
                    assert_eq!(account.usage().work - before, 5);
                    drop(loan);
                }
                super::GeneralLoanRequest::Refused(LoanError::Budget(_), _) if !admitted => {
                    assert_eq!(account.usage().work - before, 1);
                    assert!(heap.loans.groups.iter().all(Option::is_none));
                }
                other => return Err(format!("unexpected native work boundary: {other:?}").into()),
            }
        }
    }
    Ok(())
}

/// A physical map and retained vacancy history do not alter the original request's tariff.
/// ´test:unit:loan-general-native-layout-and-table-independence´
#[test]
fn loan_general_native_layout_and_table_independence() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for (spare, padded) in [(false, false), (true, false), (false, true), (true, true)] {
            let mut heap = Heap::new(crate::HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
            let mut semantic_budget = Budget::new(Limits::default())?;
            if spare {
                let prior = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
                let loan = match heap.request_general_loan(prior, &mut account) {
                    super::GeneralLoanRequest::Granted(loan) => loan,
                    super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
                };
                assert!(matches!(
                    heap.cancel_general_loan(loan, &mut account),
                    super::GeneralCancelOutcome::Cancelled(_)
                ));
            }
            let mut request =
                one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
            if padded {
                request.geometry[0].layout = Layout::strided(Extent::new(1, 1)?, 3, 1, 1, 1)?;
            }
            let before = account.usage().work;
            let loan = match heap.request_general_loan(request, &mut account) {
                super::GeneralLoanRequest::Granted(loan) => loan,
                super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
            };
            assert_eq!(loan.channels(), 1);
            assert_eq!(account.usage().work - before, 5);
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                super::GeneralCancelOutcome::Cancelled(_)
            ));
        }
    }
    Ok(())
}

/// A post-tariff geometry refusal returns the request and retains its full native spend.
/// ´test:unit:loan-general-native-authentication-spend-retention´
#[test]
fn loan_general_native_authentication_spend_retention() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let other = Heap::new(crate::HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let mut request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        request.geometry[0].axis = other.create_cell_axis(1, &mut semantic_budget)?;
        let before = account.usage().work;
        let observer = GeneralNativeObserver::default();
        let outcome = crate::observer_dispatch::with_observer(observer.clone(), || {
            heap.request_general_loan(request, &mut account)
        });
        let returned = match outcome {
            super::GeneralLoanRequest::Refused(LoanError::LayoutMismatch, returned) => returned,
            other => return Err(format!("unexpected authentication outcome: {other:?}").into()),
        };
        assert_eq!(returned.geometry.len(), 1);
        assert_eq!(account.usage().work - before, 5);
        let events = observer.events.lock().map_err(|_| "native observer lock")?;
        assert!(events.iter().any(|(name, fields)| {
            name == "nrz.layout"
                && fields
                    .iter()
                    .any(|(key, value)| key == "action" && value == "\"geometry-check\"")
                && fields
                    .iter()
                    .any(|(key, value)| key == "outcome" && value == "\"refused\"")
        }));
        drop(events);
        assert!(heap.loans.groups.iter().all(Option::is_none));
    }
    Ok(())
}

#[cfg(test)]
/// Test-local observation name and recorded field pairs.
pub(crate) type GeneralNativeEvent = (String, Vec<(String, String)>);

#[cfg(test)]
#[derive(Clone, Default)]
pub(crate) struct GeneralNativeObserver {
    next: std::sync::Arc<std::sync::atomic::AtomicU64>,
    pub(crate) events: std::sync::Arc<std::sync::Mutex<Vec<GeneralNativeEvent>>>,
}

#[cfg(test)]
struct GeneralNativeFields(Vec<(String, String)>);

#[cfg(test)]
impl tracing::field::Visit for GeneralNativeFields {
    fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
        self.0.push((field.name().to_owned(), format!("{value:?}")));
    }
}

#[cfg(test)]
impl tracing::Subscriber for GeneralNativeObserver {
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        true
    }
    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        use std::sync::atomic::Ordering;
        tracing::span::Id::from_u64(self.next.fetch_add(1, Ordering::Relaxed) + 1)
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    /// # Panics
    /// Panics only if this test-local observer's event lock is poisoned.
    fn event(&self, event: &tracing::Event<'_>) {
        if event.metadata().target() != "nrz::work" {
            return;
        }
        let mut fields = GeneralNativeFields(Vec::new());
        event.record(&mut fields);
        self.events
            .lock()
            .expect("native observer lock")
            .push((event.metadata().name().to_owned(), fields.0));
    }
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

/// Native realization events identify units and outcomes without changing admission Work.
/// ´test:unit:loan-general-native-observer-equivalence´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the observer control verifies success and refusal phase events in one fixture"
)]
fn loan_general_native_observer_equivalence() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut baseline = None;
        for enabled in [false, true] {
            let mut heap = Heap::new(crate::HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
            let mut semantic_budget = Budget::new(Limits::default())?;
            let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
            let before = account.usage().work;
            let observer = GeneralNativeObserver::default();
            let result = if enabled {
                crate::observer_dispatch::with_observer(observer.clone(), || {
                    heap.request_general_loan(request, &mut account)
                })
            } else {
                heap.request_general_loan(request, &mut account)
            };
            let loan = match result {
                super::GeneralLoanRequest::Granted(loan) => loan,
                super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
            };
            assert_eq!(loan.channels(), 1);
            drop(loan);
            let delta = account.usage().work - before;
            if let Some(expected) = baseline {
                assert_eq!(delta, expected);
                let events = observer.events.lock().map_err(|_| "native observer lock")?;
                for (event_name, phase, action) in [
                    ("nrz.layout", "authentication", "geometry-check"),
                    ("nrz.layout", "plan", "table-scan"),
                    ("nrz.layout", "rows", "incidence-expand"),
                    ("nrz.construct", "row lifecycle", "acquired"),
                    ("nrz.construct", "scratch lifecycle", "acquired"),
                    ("nrz.memory", "channel initialization", "initialize"),
                    ("nrz.mask", "channel initialization", "initialize"),
                    ("nrz.layout", "external coverage", "external-match"),
                    ("nrz.construct", "cover preparation", "acquired"),
                    ("nrz.construct", "installation", "installed"),
                ] {
                    assert!(
                        events.iter().any(|(name, fields)| {
                            name == event_name
                                && fields.iter().any(|(key, value)| {
                                    key == "phase" && value == &format!("\"{phase}\"")
                                })
                                && fields.iter().any(|(key, value)| {
                                    key == "action" && value == &format!("\"{action}\"")
                                })
                                && fields.iter().any(|(key, value)| {
                                    key == "outcome" && value == "\"completed\""
                                })
                        }),
                        "missing {phase} {action} observation"
                    );
                }
                assert!(events.iter().any(|(name, fields)| {
                    name == "nrz.layout"
                        && fields
                            .iter()
                            .any(|(key, value)| key == "unit" && value.contains("records"))
                }));
                assert!(events.iter().any(|(name, fields)| {
                    name == "nrz.construct"
                        && fields
                            .iter()
                            .any(|(key, value)| key == "outcome" && value.contains("completed"))
                }));
                assert!(events.iter().any(|(name, fields)| {
                    name == "nrz.construct"
                        && fields
                            .iter()
                            .any(|(key, value)| key == "phase" && value == "\"preparation\"")
                        && fields
                            .iter()
                            .any(|(key, value)| key == "kind" && value == "\"allocation\"")
                        && fields
                            .iter()
                            .any(|(key, value)| key == "action" && value.contains("acquired"))
                }));
                assert!(events.iter().any(|(name, fields)| {
                    name == "nrz.memory"
                        && fields
                            .iter()
                            .any(|(key, value)| key == "unit" && value.contains("bytes"))
                }));
                assert!(events.iter().any(|(name, fields)| {
                    name == "nrz.mask"
                        && fields
                            .iter()
                            .any(|(key, value)| key == "unit" && value.contains("words"))
                }));
                drop(events);
            } else {
                baseline = Some(delta);
            }
        }
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic_budget = Budget::new(Limits::default())?;
        let request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
        let remaining = account.limits().work - account.usage().work;
        account.ledger.work(remaining - 4, super::AT)?;
        let observer = GeneralNativeObserver::default();
        let result = crate::observer_dispatch::with_observer(observer.clone(), || {
            heap.request_general_loan(request, &mut account)
        });
        assert!(matches!(
            result,
            super::GeneralLoanRequest::Refused(LoanError::Budget(_), _)
        ));
        let events = observer.events.lock().map_err(|_| "native observer lock")?;
        assert!(events.iter().any(|(name, fields)| {
            name == "nrz.construct"
                && fields
                    .iter()
                    .any(|(key, value)| key == "outcome" && value.contains("refused"))
        }));
        assert!(events.iter().any(|(name, fields)| {
            name == "nrz.layout"
                && fields
                    .iter()
                    .any(|(key, value)| key == "phase" && value.contains("metadata"))
                && fields
                    .iter()
                    .any(|(key, value)| key == "outcome" && value == "\"refused\"")
        }));
        assert!(!events.iter().any(|(name, fields)| {
            name == "nrz.layout"
                && fields
                    .iter()
                    .any(|(key, value)| key == "phase" && value.contains("rows"))
        }));
        drop(events);
    }
    Ok(())
}

#[cfg(test)]
/// Keep an independent published owner live while another request is admitted.
fn unrelated_general_publication(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    semantic_budget: &mut nrz_bindings::Budget,
    format: GeneralScalarFormat,
) -> Result<super::GeneralPublishedTile, Box<dyn std::error::Error>> {
    let prior = one_general_channel(heap, account, semantic_budget, format)?;
    let loan = match heap.request_general_loan(prior, account) {
        super::GeneralLoanRequest::Granted(loan) => loan,
        super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    match heap.handback_general_loan(loan, account) {
        super::GeneralHandbackOutcome::Published(tile) => Ok(tile),
        super::GeneralHandbackOutcome::Repair(error, _) => Err(error.into()),
    }
}

#[cfg(test)]
/// Execute one selected, empty or invalid handback with an optional observer.
fn general_publication_case(
    format: GeneralScalarFormat,
    case: u8,
    populated: bool,
    padded: bool,
    with_subscriber: bool,
) -> Result<(u64, u8, Vec<GeneralNativeEvent>), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    let mut heap = Heap::new(crate::HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let mut semantic_budget = Budget::new(Limits::default())?;
    let _prior = if populated {
        Some(unrelated_general_publication(
            &mut heap,
            &mut account,
            &mut semantic_budget,
            format,
        )?)
    } else {
        None
    };
    let mut request = one_general_channel(&heap, &mut account, &mut semantic_budget, format)?;
    if padded {
        request.geometry[0].layout = Layout::strided(Extent::new(1, 1)?, 3, 1, 1, 1)?;
    }
    let mut loan = match heap.request_general_loan(request, &mut account) {
        super::GeneralLoanRequest::Granted(loan) => loan,
        super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    if case != 0 {
        match format {
            GeneralScalarFormat::Binary32 => loan.write_f32(
                0,
                0,
                0,
                if case == 2 { f32::NAN } else { 7.0 },
                &mut account,
            )?,
            GeneralScalarFormat::Binary64 => loan.write_f64(
                0,
                0,
                0,
                if case == 2 { f64::NAN } else { 7.0 },
                &mut account,
            )?,
        }
    }
    let before = account.usage().work;
    let observer = GeneralNativeObserver::default();
    let handback = if with_subscriber {
        crate::observer_dispatch::with_observer(observer.clone(), || {
            heap.handback_general_loan(loan, &mut account)
        })
    } else {
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), || {
            heap.handback_general_loan(loan, &mut account)
        })
    };
    let after = account.usage().work;
    let outcome = match handback {
        super::GeneralHandbackOutcome::Published(tile) => {
            let selected = tile
                .reader(&heap, &mut account)?
                .contains(0, 0, &mut account)?;
            assert_eq!(selected, case == 1);
            u8::from(selected)
        }
        super::GeneralHandbackOutcome::Repair(
            LoanError::InvalidGeneralPayload {
                ordinal: 0,
                cell: 0,
                component: 0,
            },
            loan,
        ) => {
            assert_eq!(case, 2);
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                super::GeneralCancelOutcome::Cancelled(_)
            ));
            2
        }
        other @ super::GeneralHandbackOutcome::Repair(..) => {
            return Err(format!("unexpected publication outcome: {other:?}").into());
        }
    };
    let delta = after - before;
    let events = observer
        .events
        .lock()
        .map_err(|_| "publication observer lock")?
        .clone();
    Ok((delta, outcome, events))
}

/// Find one named publication receipt without depending on its ordinal position.
#[cfg(test)]
fn publication_event<'a>(
    events: &'a [GeneralNativeEvent],
    operation: &str,
    phase: &str,
) -> Result<&'a [(String, String)], &'static str> {
    events
        .iter()
        .find(|(_, fields)| {
            fields
                .iter()
                .any(|(key, value)| key == "operation" && value == &format!("\"{operation}\""))
                && fields
                    .iter()
                    .any(|(key, value)| key == "phase" && value == &format!("\"{phase}\""))
        })
        .map(|(_, fields)| fields.as_slice())
        .ok_or("missing publication phase")
}

/// Read a diagnostic field from one observed receipt.
#[cfg(test)]
fn publication_field<'a>(
    fields: &'a [(String, String)],
    name: &str,
) -> Result<&'a str, &'static str> {
    fields
        .iter()
        .find(|(key, _)| key == name)
        .map(|(_, value)| value.as_str())
        .ok_or("missing publication field")
}

/// Admitted structure fixes the handback charge across selection and observation.
/// ´test:unit:loan-general-publication-symbolic-work´
#[test]
fn loan_general_publication_symbolic_work() -> Result<(), Box<dyn std::error::Error>> {
    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        for (populated, padded) in [(false, false), (true, false), (false, true), (true, true)] {
            for case in 0..3 {
                let (work, outcome, events) =
                    general_publication_case(format, case, populated, padded, true)?;
                let (disabled_work, disabled_outcome, _) =
                    general_publication_case(format, case, populated, padded, false)?;
                assert_eq!((work, outcome), (disabled_work, disabled_outcome));
                assert_eq!(work, 7);
                let parent =
                    publication_event(&events, "general handback preparation", "preparation")?;
                let child = publication_event(&events, "general filled closure", "closure")?;
                let parent_start = publication_field(parent, "interval_start")?.parse::<u64>()?;
                let parent_end = publication_field(parent, "interval_end")?.parse::<u64>()?;
                let child_start = publication_field(child, "interval_start")?.parse::<u64>()?;
                let child_end = publication_field(child, "interval_end")?.parse::<u64>()?;
                assert_eq!(child_start, parent_start + 4);
                assert_eq!(parent_end, child_end);
                assert_eq!(parent_end, parent_start + work);
                for operation in ["general handback preparation", "general filled closure"] {
                    assert!(
                        events
                            .iter()
                            .any(|(_, fields)| fields.iter().any(|(key, value)| {
                                key == "operation" && value == &format!("\"{operation}\"")
                            }))
                    );
                }
                for phase in [
                    "authentication",
                    "preflight",
                    "temporary lifecycle",
                    "component flags",
                    "selected payload",
                    "reset",
                    "deletion",
                    "root scan",
                    "reachability",
                    "closure",
                ] {
                    assert!(events.iter().any(|(_, fields)| {
                        fields
                            .iter()
                            .any(|(key, value)| key == "phase" && value == &format!("\"{phase}\""))
                    }));
                }
                let mirrored: Vec<_> = events
                    .iter()
                    .filter(|(_, fields)| {
                        fields.iter().any(|(key, value)| {
                            key == "operation"
                                && (value == "\"general handback preparation\""
                                    || value == "\"general filled closure\"")
                        })
                    })
                    .collect();
                assert_ne!(mirrored.len(), 0);
                assert!(mirrored.iter().all(|(_, fields)| {
                    fields
                        .iter()
                        .any(|(key, value)| key == "family" && value == "\"matrix.loan\"")
                        && fields
                            .iter()
                            .any(|(key, value)| key == "tariff_revision" && value == "1")
                        && fields.iter().any(|(key, value)| {
                            key == "unit"
                                && [
                                    "\"cells\"",
                                    "\"components\"",
                                    "\"incidences\"",
                                    "\"words\"",
                                    "\"objects\"",
                                    "\"checks\"",
                                    "\"passes\"",
                                ]
                                .contains(&value.as_str())
                        })
                        && fields
                            .iter()
                            .any(|(key, value)| key == "complete" && value == "true")
                        && fields
                            .iter()
                            .any(|(key, value)| key == "loss" && value == "false")
                }));
            }
        }
    }
    Ok(())
}

/// A rejected payload can be cleared and published on the same original loan.
#[test]
fn loan_general_clear_cell_retry_publication() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut heap = Heap::new(crate::HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let mut semantic = Budget::new(Limits::default())?;
        let request = one_general_channel(&heap, &mut account, &mut semantic, format)?;
        let mut loan = match heap.request_general_loan(request, &mut account) {
            super::GeneralLoanRequest::Granted(loan) => loan,
            super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
        };
        match format {
            GeneralScalarFormat::Binary32 => loan.write_f32(0, 0, 0, f32::NAN, &mut account)?,
            GeneralScalarFormat::Binary64 => loan.write_f64(0, 0, 0, f64::NAN, &mut account)?,
        }
        let before = account.usage().work;
        let mut loan = match heap.handback_general_loan(loan, &mut account) {
            super::GeneralHandbackOutcome::Repair(
                LoanError::InvalidGeneralPayload { .. },
                loan,
            ) => loan,
            other => return Err(format!("expected repair: {other:?}").into()),
        };
        assert_eq!(account.usage().work - before, 7);
        loan.clear_cell(0, 0, &mut account)?;
        match format {
            GeneralScalarFormat::Binary32 => loan.write_f32(0, 0, 0, 7.0, &mut account)?,
            GeneralScalarFormat::Binary64 => loan.write_f64(0, 0, 0, 7.0, &mut account)?,
        }
        let before_retry = account.usage().work;
        let tile = match heap.handback_general_loan(loan, &mut account) {
            super::GeneralHandbackOutcome::Published(tile) => tile,
            super::GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
        };
        assert_eq!(account.usage().work - before_retry, 7);
        assert!(
            tile.reader(&heap, &mut account)?
                .contains(0, 0, &mut account)?
        );
    }
    Ok(())
}

/// Prior ledger spend leaves a refused composed handback at its entered prefix.
#[test]
fn loan_general_publication_prior_spend_refusal() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, Limits};

    for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
        let mut baseline = None;
        for refused in [false, true] {
            let mut heap = Heap::new(crate::HeapLimits::default())?;
            let limit = baseline.map_or_else(|| Limits::default().work, |prior| prior + 6);
            let mut account = ExecutionAccount::new(Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?)?;
            let mut semantic = Budget::new(Limits::default())?;
            let request = one_general_channel(&heap, &mut account, &mut semantic, format)?;
            let loan = match heap.request_general_loan(request, &mut account) {
                super::GeneralLoanRequest::Granted(loan) => loan,
                super::GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
            };
            let before = account.usage().work;
            if refused {
                assert_eq!(Some(before), baseline);
                let loan = match heap.handback_general_loan(loan, &mut account) {
                    super::GeneralHandbackOutcome::Repair(LoanError::Budget(_), loan) => loan,
                    other => return Err(format!("expected budget repair: {other:?}").into()),
                };
                assert_eq!(account.usage().work - before, 5);
                assert!(matches!(
                    heap.cancel_general_loan(loan, &mut account),
                    super::GeneralCancelOutcome::Cancelled(_)
                ));
            } else {
                baseline = Some(before);
                assert!(matches!(
                    heap.handback_general_loan(loan, &mut account),
                    super::GeneralHandbackOutcome::Published(_)
                ));
                assert_eq!(account.usage().work - before, 7);
            }
        }
    }
    Ok(())
}
