// SPDX-License-Identifier: AGPL-3.0-only
//! The sealed independent declaration adapter admits only identity cell incidences.

use super::{ExecutionAccount, LoanError, ManagedMembership, charge};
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
#[derive(Debug)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "general admission consumes native geometry")
)]
pub(crate) struct GeneralChannelGeometry {
    /// Ordered cell identity belongs to the admitting heap.
    pub(crate) axis: CellAxis,
    /// Checked map into this channel's separate numerical slab.
    pub(crate) layout: Layout,
    /// This channel's own scalar format, also used by its slab debit.
    pub(crate) format: Format,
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

    /// Authenticate heap, account, declaration and ordered native selections before reservation.
    /// # Errors
    /// Refuses a foreign preparation or a changed ordered declaration.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "native general admission will call this check")
    )]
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
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "general admission calls this check")
    )]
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
fn loan_general_four_channel_native_preflight() -> Result<(), Box<dyn std::error::Error>> {
    use super::{ManagedMembershipOutcome, ManagedMembershipRequest};
    use nrz_bindings::{Budget, Descriptor, Limits, ManagedChannel, ManagedRole};

    let heap = Heap::new(crate::HeapLimits::default())?;
    let mut budget = Budget::new(Limits::default())?;
    let mut selected = Vec::new();
    let mut semantic = Vec::new();
    let mut geometry = Vec::new();
    for rows in 1..=4 {
        let symbols =
            BindingSymbols::declare(&Descriptor::ratio(), [rows, 1], [false, false], &mut budget)?;
        let symbol = ManagedSymbol::Quantity(symbols.value().clone());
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
    Ok(())
}
