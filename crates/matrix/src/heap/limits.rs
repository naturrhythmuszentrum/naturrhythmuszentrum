// SPDX-License-Identifier: AGPL-3.0-only
//! Explicit preflight capacities for the supported heap subset.

use super::HeapError;

/// Capacity policy, checked before backend allocation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HeapLimits {
    /// Maximum descriptor slots, including permanently exhausted slots.
    pub(crate) descriptors: usize,
    /// Maximum live scalar elements in each precision, including companions.
    pub(crate) elements: usize,
    /// Maximum entries inspected by one explicit map or packing operation.
    pub(crate) layout_work: usize,
    /// Maximum immutable schemas retained for this heap's lifetime.
    pub(crate) schemas: usize,
    /// Maximum physical debit, pin or execution-trace backing, independently.
    pub(crate) inventory_records: usize,
    /// Maximum logical extent of one retained live-reading group.
    pub(crate) group_extent: u64,
}

impl HeapLimits {
    /// Set descriptor, per-precision element and immutable-schema capacities.
    /// Zero capacities are permitted and refuse the corresponding publication.
    #[must_use]
    pub const fn new(descriptors: usize, elements_per_precision: usize, schemas: usize) -> Self {
        Self {
            descriptors,
            elements: elements_per_precision,
            schemas,
            layout_work: 1_048_576,
            inventory_records: 8_388_608,
            group_extent: 1_073_741_824,
        }
    }

    /// Set the entry enumeration and packing limit; zero still permits affine checks.
    #[must_use]
    pub const fn with_layout_work(mut self, entries: usize) -> Self {
        self.layout_work = entries;
        self
    }

    /// Set the physical capacity of each loan debit, pin and execution-trace table.
    #[must_use]
    pub const fn with_inventory_records(mut self, records: usize) -> Self {
        self.inventory_records = records;
        self
    }

    /// Set the maximum logical extent of one live-reading group.
    #[must_use]
    pub const fn with_group_extent(mut self, extent: u64) -> Self {
        self.group_extent = extent;
        self
    }

    /// Refuse a planned physical backing beyond this heap's installed limit.
    pub(crate) const fn check_inventory_records(self, capacity: usize) -> Result<(), HeapError> {
        if capacity > self.inventory_records {
            Err(HeapError::Capacity)
        } else {
            Ok(())
        }
    }
}

impl Default for HeapLimits {
    fn default() -> Self {
        Self::new(4096, 1_048_576, 4096)
    }
}
