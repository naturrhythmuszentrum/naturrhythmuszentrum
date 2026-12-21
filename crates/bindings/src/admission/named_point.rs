// SPDX-License-Identifier: AGPL-3.0-only
//! Immutable cross-owner citations on fresh named-point role symbols.

use std::{cell::RefCell, mem::size_of, rc::Rc};

use super::graph::{Store, SymbolData};
use crate::{CheckedDeclarations, CheckedExpression, CheckedSincosNamedPoint, CheckedTrigLowering};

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
        Rc::ptr_eq(&self.origin, point.origin())
            && Rc::ptr_eq(&self.origin.receiver, &point.origin().receiver)
    }
}
