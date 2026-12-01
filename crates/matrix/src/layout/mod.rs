// SPDX-License-Identifier: AGPL-3.0-only
//! Checked maps from logical column order into one owning region.
//!
//! # Selections, packing and disjoint outputs
//!
//! `Layout::strided` checks signed affine extents, products, sums and both extreme addresses against the owning region. `Layout::gather` validates each explicit index under its supplied work limit. Repeated indices and zero strides are valid read selections. Empty maps have no addressable entry. All maps use logical order `i + m*j`; a selection of a view addresses that view's logical entries, and `Layout::compose` checks and flattens the map into base-region offsets. General composition refuses if enumeration exceeds the work limit.
//!
//! `HeapLimits::with_layout_work` bounds gather validation, general composition and raw/packed copies (default 1,048,576 entries). Copy size is also bounded by the per-precision element capacity. `RegionView::pack` copies any admitted map through checked indices into a fresh contiguous faer slab in logical column order. `PackedRegion` is an owned raw snapshot with read-only access, independent of subsequent heap changes; it carries no publication or numerical evidence. The temporary raw copy and packed slab may coexist during packing. No backend mutable view escapes.
//!
//! `Heap::validate_outputs` checks injectivity within each destination and mutual disjointness across the whole destination list. Dense affine maps, including reversed and transposed contiguous maps, use exact sorted address ranges. Other maps enumerate and sort all destination addresses under one combined layout work limit. Duplicate addresses refuse; exhausting the limit refuses even when the destinations might be disjoint. An overlapping bounding box is never accepted as a proof. The number of output descriptors is separately bounded by descriptor capacity. Inputs remain read-only and may overlap; all numerical mutation stays in independent scratch.

mod affine;
mod outputs;
mod packing;

pub(crate) use outputs::validate_outputs;

pub use packing::PackedRegion;

use crate::{Extent, HeapError};
use affine::Affine;

/// Immutable checked entry selection, relative to its owning region's first element.
///
/// Repeated addresses are permitted for reads. Construction does not authorize writes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Layout {
    /// Logical output rectangle.
    extent: Extent,
    /// Exact length of the region into which this map was checked.
    region_entries: usize,
    /// Checked addressing rule; empty maps carry no address.
    map: Map,
}

/// Closed set of address maps, inaccessible to callers.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Map {
    /// No logical entry can be addressed.
    Empty,
    /// Signed two-axis affine addressing.
    Affine(Affine),
    /// Explicit offsets in logical column order.
    Gather(Vec<usize>),
}

impl Layout {
    /// Logical members traversed when this stored map is checked.
    pub(crate) fn logical_extent(&self) -> Result<u64, HeapError> {
        let members = match &self.map {
            Map::Empty => 1,
            Map::Affine(_) => 4,
            Map::Gather(indices) => indices.len().checked_add(1).ok_or(HeapError::Capacity)?,
        };
        u64::try_from(members)
            .map_err(|_| HeapError::Capacity)?
            .checked_add(4)
            .ok_or(HeapError::Capacity)
    }

    /// Actual separately owned selection storage, excluding the inline layout header.
    pub(crate) const fn owned_bytes(&self) -> usize {
        match &self.map {
            Map::Gather(indices) => indices.capacity() * size_of::<usize>(),
            Map::Empty | Map::Affine(_) => 0,
        }
    }

    /// Construct the full contiguous column-ordered map for an extent.
    ///
    /// # Errors
    /// Refuses extents or addresses that cannot be represented in signed arithmetic.
    pub fn contiguous(extent: Extent) -> Result<Self, HeapError> {
        let stride = isize::try_from(extent.rows()).map_err(|_| HeapError::ExtentOverflow)?;
        Self::strided(extent, extent.entries(), 0, 1, stride)
    }

    /// Check `offset + i*row_stride + j*column_stride` inside a region of the given length.
    ///
    /// Empty maps ignore the offset and strides and admit no addressable entry.
    ///
    /// # Errors
    /// Refuses signed conversion, product or sum overflow, or either extreme outside
    /// the owning region. Slab capacity never substitutes for the region length.
    pub fn strided(
        extent: Extent,
        region_entries: usize,
        offset: isize,
        row_stride: isize,
        column_stride: isize,
    ) -> Result<Self, HeapError> {
        let affine = Affine::check(extent, region_entries, offset, row_stride, column_stride)?;
        Ok(Self {
            extent,
            region_entries,
            map: affine.map_or(Map::Empty, Map::Affine),
        })
    }

    /// Validate and copy every explicit index, in logical column order.
    ///
    /// # Errors
    /// Refuses length mismatch, out-of-region indices, allocation failure or more
    /// than `work_limit` entries. Repeated indices are valid read selections.
    pub fn gather(
        extent: Extent,
        region_entries: usize,
        indices: &[usize],
        work_limit: usize,
    ) -> Result<Self, HeapError> {
        if indices.len() != extent.entries() {
            return Err(HeapError::LengthMismatch);
        }
        check_work(indices.len(), work_limit)?;
        let mut offsets = Vec::new();
        offsets
            .try_reserve_exact(indices.len())
            .map_err(|_| HeapError::Capacity)?;
        for &index in indices {
            if index >= region_entries {
                return Err(HeapError::InvalidLayout);
            }
            offsets.push(index);
        }
        Ok(Self {
            extent,
            region_entries,
            map: if offsets.is_empty() {
                Map::Empty
            } else {
                Map::Gather(offsets)
            },
        })
    }

    /// Logical extents of this selection.
    #[must_use]
    pub const fn extent(&self) -> Extent {
        self.extent
    }

    /// Exact owning-region length against which the map was checked.
    #[must_use]
    pub const fn region_entries(&self) -> usize {
        self.region_entries
    }

    /// Resolve one logical entry to its offset within the owning region.
    ///
    /// # Errors
    /// Refuses out-of-range logical indices or checked address arithmetic failure.
    pub fn index(&self, row: usize, column: usize) -> Result<usize, HeapError> {
        let logical = self.extent.index(row, column)?;
        // Keep checked coordinates for affine loads instead of flattening and dividing them back.
        let index = match &self.map {
            Map::Empty => return Err(HeapError::InvalidLayout),
            Map::Affine(affine) => affine.index(row, column)?,
            Map::Gather(indices) => *indices.get(logical).ok_or(HeapError::InvalidLayout)?,
        };
        if index >= self.region_entries {
            return Err(HeapError::InvalidLayout);
        }
        Ok(index)
    }

    /// Compose a selection of this view's logical entries, retaining base-region offsets.
    ///
    /// # Errors
    /// Refuses a mismatched intermediate extent, work exhaustion or allocation failure.
    /// General compositions enumerate at most `work_limit` output entries.
    pub fn compose(&self, selection: &Self, work_limit: usize) -> Result<Self, HeapError> {
        if selection.region_entries != self.extent.entries() {
            return Err(HeapError::InvalidLayout);
        }
        if self.is_identity() {
            return selection.copy_checked(self.region_entries, work_limit);
        }
        check_work(selection.extent.entries(), work_limit)?;
        let mut offsets = Vec::new();
        offsets
            .try_reserve_exact(selection.extent.entries())
            .map_err(|_| HeapError::Capacity)?;
        for logical in 0..selection.extent.entries() {
            offsets.push(self.flat_index(selection.flat_index(logical)?)?);
        }
        Ok(Self {
            extent: selection.extent,
            region_entries: self.region_entries,
            map: if offsets.is_empty() {
                Map::Empty
            } else {
                Map::Gather(offsets)
            },
        })
    }

    /// Revalidate the full map before resolving storage or preparing a relocation.
    pub(crate) fn validate(
        &self,
        region_entries: usize,
        work_limit: usize,
    ) -> Result<(), HeapError> {
        if self.region_entries != region_entries {
            return Err(HeapError::InvalidLayout);
        }
        match &self.map {
            Map::Empty if self.extent.entries() == 0 => Ok(()),
            Map::Empty => Err(HeapError::InvalidLayout),
            Map::Affine(affine) => affine.validate(self.extent, region_entries),
            Map::Gather(indices) => {
                check_work(indices.len(), work_limit)?;
                if indices.len() != self.extent.entries()
                    || indices.iter().any(|&index| index >= region_entries)
                {
                    return Err(HeapError::InvalidLayout);
                }
                Ok(())
            }
        }
    }

    /// Address one already column-vectorized logical entry, with checks retained.
    pub(crate) fn flat_index(&self, logical: usize) -> Result<usize, HeapError> {
        if logical >= self.extent.entries() {
            return Err(HeapError::InvalidLayout);
        }
        let index = match &self.map {
            Map::Empty => return Err(HeapError::InvalidLayout),
            Map::Affine(affine) => {
                affine.index(logical % self.extent.rows(), logical / self.extent.rows())?
            }
            Map::Gather(indices) => *indices.get(logical).ok_or(HeapError::InvalidLayout)?,
        };
        if index >= self.region_entries {
            return Err(HeapError::InvalidLayout);
        }
        Ok(index)
    }

    /// Number of entries needed to revalidate an explicit map during relocation.
    pub(crate) const fn validation_work(&self) -> usize {
        match &self.map {
            Map::Gather(indices) => indices.len(),
            Map::Empty | Map::Affine(_) => 0,
        }
    }

    /// A sufficient injectivity proof and its occupied range, without enumerating entries.
    pub(crate) fn dense_range(&self) -> Result<Option<(usize, usize)>, HeapError> {
        match &self.map {
            Map::Empty => Ok(Some((0, 0))),
            Map::Affine(affine) => affine.dense_range(self.extent),
            Map::Gather(_) => Ok(None),
        }
    }

    /// Prove writable affine incidence without allocating or enumerating logical entries.
    /// Explicit gathers require their separately bounded validation and are not admitted here.
    pub(crate) fn writable_affine(&self) -> Result<bool, HeapError> {
        if self.dense_range()?.is_some() {
            return Ok(true);
        }
        Ok(match &self.map {
            Map::Affine(affine) => affine.injective(self.extent),
            Map::Empty => true,
            Map::Gather(_) => false,
        })
    }

    /// Copy a checked selection fallibly, bounding explicit-map allocation and scanning.
    fn copy_checked(&self, region_entries: usize, work_limit: usize) -> Result<Self, HeapError> {
        self.validate(region_entries, work_limit)?;
        match &self.map {
            Map::Gather(indices) => Self::gather(self.extent, region_entries, indices, work_limit),
            Map::Empty | Map::Affine(_) => Ok(self.clone()),
        }
    }

    /// Whether logical and owning-region offsets agree without any permutation.
    fn is_identity(&self) -> bool {
        self.region_entries == self.extent.entries()
            && match &self.map {
                Map::Empty => true,
                Map::Affine(affine) => affine.is_identity(self.extent),
                Map::Gather(_) => false,
            }
    }
}

/// Refuse enumeration before reserving its scratch storage.
pub(crate) const fn check_work(entries: usize, limit: usize) -> Result<(), HeapError> {
    if entries > limit {
        Err(HeapError::WorkLimit)
    } else {
        Ok(())
    }
}

#[cfg(test)]
mod tests;
