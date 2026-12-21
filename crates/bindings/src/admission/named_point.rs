// SPDX-License-Identifier: AGPL-3.0-only
//! Immutable cross-owner citations on fresh named-point role symbols.

use std::{cell::RefCell, mem::size_of, rc::Rc};

use super::graph::{Store, SymbolData};
use crate::{
    CheckedDeclarations, CheckedExpression, CheckedSincosInterval, CheckedSincosNamedPoint,
    CheckedTrigLowering,
};
use nrz_cas::Rational;

/// Checked support meaning carried by every named trigonometric output.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NamedPointSupport {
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
    /// Conditional support meaning attached to this role. Center and Error
    /// remain nominal readings even when the interval condition is present.
    #[must_use]
    pub fn support(&self) -> &NamedPointSupport {
        self.origin.support()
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
        matches!(self.support(), NamedPointSupport::Singleton)
            && Rc::ptr_eq(&self.origin, point.origin())
            && Rc::ptr_eq(&self.origin.receiver, &point.origin().receiver)
    }

    /// Compare a conditional interval receiver by its sealed origin identity.
    #[must_use]
    pub fn same_interval_origin(&self, interval: &CheckedSincosInterval) -> bool {
        matches!(self.support(), NamedPointSupport::DeclaredInterval { .. })
            && Rc::ptr_eq(&self.origin, interval.point().origin())
            && Rc::ptr_eq(&self.origin.receiver, &interval.point().origin().receiver)
    }
}
