// SPDX-License-Identifier: AGPL-3.0-only
//! Immutable cross-owner citations on fresh named-point role symbols.

use std::{cell::RefCell, mem::size_of, rc::Rc};

use super::graph::{Store, SymbolData};
use crate::{
    CheckedDeclarations, CheckedExpression, CheckedSincosInterval, CheckedSincosNamedPoint,
    CheckedTrigLowering, TrigBuiltin,
};
use nrz_cas::Rational;

/// Checked support meaning carried by every named trigonometric output.
#[derive(Clone, Debug)]
pub enum NamedPointSupport {
    /// An indexed table requires a logical entry before support can be read.
    Indexed(NamedPointEntryTable),
    /// The output belongs to the single named argument.
    Singleton,
    /// The output is conditional on the argument lying in this closed interval.
    DeclaredInterval {
        /// Exact coherent lower endpoint.
        lower: Rational,
        /// Exact coherent upper endpoint.
        upper: Rational,
        /// Whether the lower face belongs to the declared domain.
        lower_closed: bool,
        /// Whether the upper face belongs to the declared domain.
        upper_closed: bool,
    },
}

/// Opaque sealed entry meanings shared by all roles of one receiving tile.
#[derive(Clone, Debug)]
pub struct NamedPointEntryTable {
    /// Checked tile dimensions in cell and component order.
    shape: [u32; 2],
    /// One shared column-major allocation for all role symbols.
    entries: Rc<[NamedPointEntryData]>,
}

impl NamedPointEntryTable {
    /// Seal one checked entry allocation and its matching dimensions.
    pub(crate) const fn new(shape: [u32; 2], entries: Rc<[NamedPointEntryData]>) -> Self {
        Self { shape, entries }
    }
}

impl PartialEq for NamedPointSupport {
    fn eq(&self, other: &Self) -> bool {
        match (self, other) {
            (Self::Singleton, Self::Singleton) => true,
            (Self::Indexed(a), Self::Indexed(b)) => Rc::ptr_eq(&a.entries, &b.entries),
            (
                Self::DeclaredInterval {
                    lower: al,
                    upper: au,
                    lower_closed: alc,
                    upper_closed: auc,
                },
                Self::DeclaredInterval {
                    lower: bl,
                    upper: bu,
                    lower_closed: blc,
                    upper_closed: buc,
                },
            ) => al == bl && au == bu && alc == blc && auc == buc,
            _ => false,
        }
    }
}

impl Eq for NamedPointSupport {}

/// Closed meaning of one named-point reading channel.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NamedPointRole {
    /// Nominal reading of the exact named argument.
    Center,
    /// Total deterministic enclosure.
    Total,
    /// Numerical-only discrepancy.
    Error,
    /// Lower singleton endpoint.
    Lower,
    /// Upper singleton endpoint.
    Upper,
}

/// One shared, immutable checked origin for a tile's receiving symbols.
#[derive(Debug)]
pub(crate) struct NamedPointOrigin {
    /// Frozen original graph.
    pub(super) owner: Rc<CheckedDeclarations>,
    /// Exact named argument occurrence.
    pub(super) original: Rc<CheckedExpression>,
    /// Ordered original closed functions.
    pub(super) lowerings: Vec<Rc<CheckedTrigLowering>>,
    /// Conditional domain meaning shared by all roles.
    pub(super) support: NamedPointSupport,
    /// One graph shared by all fresh roles.
    pub(super) receiver: Rc<RefCell<Store>>,
}

/// One checked row attachment at one logical tile entry.
#[derive(Debug)]
pub(crate) struct NamedPointEntryData {
    /// Checked original argument for this entry.
    pub(crate) original: Rc<CheckedExpression>,
    /// Ordered requested functions of the original.
    pub(crate) lowerings: Rc<[Rc<CheckedTrigLowering>]>,
    /// Distinct authenticated source row selected by this entry.
    pub(crate) witness_row: usize,
    /// Conditional domain of this entry only.
    pub(crate) support: NamedPointSupport,
}

impl NamedPointOrigin {
    /// Frozen original graph.
    pub(crate) const fn owner(&self) -> &Rc<CheckedDeclarations> {
        &self.owner
    }
    /// Exact named argument occurrence.
    pub(crate) const fn original(&self) -> &Rc<CheckedExpression> {
        &self.original
    }
    /// Ordered original closed functions.
    pub(crate) fn lowerings(&self) -> &[Rc<CheckedTrigLowering>] {
        &self.lowerings
    }
    /// The shared conditional domain meaning.
    pub(crate) const fn support(&self) -> &NamedPointSupport {
        &self.support
    }
    /// Direct receiving allocations, excluding the CAS child's own backing.
    pub(crate) fn planned_backing_bytes(
        functions: usize,
        symbols: usize,
        entries: usize,
        sources: usize,
        names: usize,
    ) -> Option<usize> {
        let header = 2 * size_of::<usize>();
        size_of::<Self>()
            .checked_add(header)?
            .checked_add(size_of::<RefCell<Store>>().checked_add(header)?)?
            .checked_add(functions.checked_mul(size_of::<Rc<CheckedTrigLowering>>())?)?
            .checked_add(
                entries
                    .checked_mul(size_of::<(u32, u32)>())?
                    .checked_add(header)?,
            )?
            .checked_add(
                sources
                    .checked_mul(size_of::<usize>())?
                    .checked_add(header)?,
            )?
            .checked_add(symbols.checked_mul(size_of::<SymbolData>().checked_add(header)?)?)
            .and_then(|total| total.checked_add(names))
    }
}

/// Sealed semantic target attached to a symbol in the receiving store.
#[derive(Clone, Debug)]
pub struct NamedPointTarget {
    /// Shared checked original and receiving graph.
    pub(super) origin: Rc<NamedPointOrigin>,
    /// Semantic output role.
    pub(super) role: NamedPointRole,
    /// Selected function ordinal.
    pub(super) function: usize,
    /// Tile entries authorized by this declaration.
    pub(super) entries: Rc<[(u32, u32)]>,
    /// Ordered source-leaf positions of the checked original syntax witness.
    pub(super) source_leaves: Rc<[usize]>,
}

impl NamedPointTarget {
    /// Support of a single declaration, or an opaque marker for an indexed tile.
    #[must_use]
    pub fn support(&self) -> &NamedPointSupport {
        self.origin.support()
    }
    /// Conditional support meaning attached to this role. Center and Error
    /// remain nominal readings even when the interval condition is present.
    #[must_use]
    pub fn support_at(&self, cell: u32, component: u32) -> Option<&NamedPointSupport> {
        self.entry(cell, component)
            .map(|entry| &entry.support)
            .or_else(|| {
                self.singleton_entry(cell, component)
                    .then(|| self.origin.support())
            })
    }

    /// Checked original attached at one logical entry.
    #[must_use]
    pub fn original(&self, cell: u32, component: u32) -> Option<&Rc<CheckedExpression>> {
        if self.endpoint_literal(cell, component).is_some() {
            return None;
        }
        self.entry(cell, component)
            .map(|entry| &entry.original)
            .or_else(|| {
                self.singleton_entry(cell, component)
                    .then(|| self.origin.original())
            })
    }

    /// Checked lowering of this role's function at one logical entry.
    #[must_use]
    pub fn lowering(&self, cell: u32, component: u32) -> Option<&Rc<CheckedTrigLowering>> {
        if self.endpoint_literal(cell, component).is_some() {
            return None;
        }
        self.entry(cell, component)
            .and_then(|entry| entry.lowerings.get(self.function))
            .or_else(|| {
                self.singleton_entry(cell, component)
                    .then(|| self.origin.lowerings().get(self.function))
                    .flatten()
            })
    }

    /// Exact coherent-radian endpoint named by an interval Lower or Upper role.
    /// Its meaning remains conditional on this entry's declared support.
    #[must_use]
    pub fn endpoint_literal(&self, cell: u32, component: u32) -> Option<(&Rational, TrigBuiltin)> {
        let support = self.support_at(cell, component)?;
        let radians = match (self.role, support) {
            (NamedPointRole::Lower, NamedPointSupport::DeclaredInterval { lower, .. }) => lower,
            (NamedPointRole::Upper, NamedPointSupport::DeclaredInterval { upper, .. }) => upper,
            _ => return None,
        };
        let builtin = self
            .entry(cell, component)
            .and_then(|entry| entry.lowerings.get(self.function))
            .or_else(|| self.origin.lowerings().get(self.function))?
            .builtin();
        Some((radians, builtin))
    }

    /// Checked row ordinal at one logical entry.
    #[must_use]
    pub fn witness_row(&self, cell: u32, component: u32) -> Option<usize> {
        self.entry(cell, component).map(|entry| entry.witness_row)
    }

    /// Whether a single declaration attaches the requested logical entry.
    fn singleton_entry(&self, cell: u32, component: u32) -> bool {
        !matches!(self.origin.support(), NamedPointSupport::Indexed(_))
            && self.entries.contains(&(cell, component))
    }

    /// Look up a shared indexed role only when the entry belongs to its shape.
    fn entry(&self, cell: u32, component: u32) -> Option<&NamedPointEntryData> {
        let NamedPointSupport::Indexed(table) = self.origin.support() else {
            return None;
        };
        let cells = usize::try_from(table.shape[0]).ok()?;
        let components = usize::try_from(table.shape[1]).ok()?;
        let cell = usize::try_from(cell).ok()?;
        let component = usize::try_from(component).ok()?;
        if cell >= cells || component >= components {
            return None;
        }
        let index = component.checked_mul(cells)?.checked_add(cell)?;
        table.entries.get(index)
    }
    /// Semantic role of this fresh symbol.
    #[must_use]
    pub const fn role(&self) -> NamedPointRole {
        self.role
    }

    /// Ordinal of the checked original function.
    #[must_use]
    pub const fn function(&self) -> usize {
        self.function
    }

    /// Exact tile entries authorized by this symbol.
    #[must_use]
    pub fn entries(&self) -> &[(u32, u32)] {
        &self.entries
    }

    /// Ordered witness leaf definitions, independent of application incidence ordinals.
    #[must_use]
    pub fn source_leaves(&self) -> &[usize] {
        &self.source_leaves
    }

    /// Compare the retained original, lowering and receiver by shared identity.
    #[must_use]
    pub fn same_origin(&self, point: &CheckedSincosNamedPoint) -> bool {
        matches!(self.support_at(0, 0), Some(NamedPointSupport::Singleton))
            && Rc::ptr_eq(&self.origin, point.origin())
            && Rc::ptr_eq(&self.origin.receiver, &point.origin().receiver)
    }

    /// Compare a conditional interval receiver by its sealed origin identity.
    #[must_use]
    pub fn same_interval_origin(&self, interval: &CheckedSincosInterval) -> bool {
        matches!(
            self.support_at(0, 0),
            Some(NamedPointSupport::DeclaredInterval { .. })
        ) && Rc::ptr_eq(&self.origin, interval.point().origin())
            && Rc::ptr_eq(&self.origin.receiver, &interval.point().origin().receiver)
    }
}
