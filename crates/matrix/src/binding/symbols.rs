// SPDX-License-Identifier: AGPL-3.0-only
//! Total numerical entry coverage matched to bindings-owned exact symbol relations.

mod membership;
pub use membership::{ManagedMembership, ManagedMembershipOutcome, ManagedMembershipRequest};

use crate::heap::identity::Key;
use crate::{Extent, Handle, Heap, HeapError, PublishedBundle, Value, ValueStamp};
use nrz_bindings::{BindingSymbols, Budget, Descriptor, Limits, QuantitySymbol};
use nrz_scalar::Scalar;
use std::rc::Rc;

use super::live::{Group, OwnerSpot};

/// Shared record allocation without descending into its separately reserved contents.
fn group_record_bytes() -> Result<usize, HeapError> {
    std::alloc::Layout::new::<[usize; 2]>()
        .extend(std::alloc::Layout::new::<Group>())
        .map(|(layout, _)| layout.pad_to_align().size())
        .map_err(|_| HeapError::Capacity)
}

/// A checked declaration covering every numerical entry of its allocation.
#[derive(Clone, Debug)]
pub(crate) enum Sponsor {
    /// Closed homogeneous recipe, covering the complete declared rectangle.
    Homogeneous(QuantitySymbol),
    /// Per-entry parameter meanings and their exact mathematical targets.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "caller-supplied parameter cover remains a tested route"
        )
    )]
    Parameter(nrz_bindings::ParameterSymbol),
    /// Contribution parameter allocated by this heap's cover preparation.
    OwnedParameter(nrz_bindings::ParameterSymbol),
    /// Full checked entry universe with any number of proved overlapping readers.
    Readings(std::rc::Rc<super::live::Group>),
    /// Exact graph-backed general channel retained with its adopted declaration identity.
    General {
        /// Original semantic symbol, never reconstructed from a descriptor.
        symbol: nrz_bindings::ManagedSymbol,
        /// One sealed membership/declaration identity.
        declaration: u64,
        /// Position in that declaration's ordered channel inventory.
        ordinal: usize,
    },
}

/// One allocation sponsor and the current version of each covered entry.
#[derive(Clone, Debug)]
pub(crate) struct RegionCover {
    /// Actual descriptor occupation, independent of addresses.
    pub(crate) key: Key,
    /// Allocation sponsor revision, advanced by coarse replacement.
    pub(crate) stamp: ValueStamp,
    /// Complete semantic cover and the designated allocation sponsor.
    pub(crate) sponsor: Sponsor,
    /// Monotonic versions of the actual covered entries.
    pub(crate) versions: Vec<std::cell::Cell<u64>>,
    /// Additional readers admitted together with this allocation sponsor.
    pub(crate) readers: Vec<std::rc::Rc<super::live::Group>>,
}

/// One coverage inventory for homogeneous recipes and general physical readings.
#[derive(Debug, Default)]
pub(crate) struct Inventory {
    /// Heap scope that holds transferred Group allocations.
    scope: u64,
    /// One full cover per occupied numerical allocation.
    entries: Vec<Option<RegionCover>>,
    /// Selected aliases retain the exact reading and all its structural dependencies.
    selections: Vec<Option<Selection>>,
    /// Exact no-storage declarations still participate in structural invalidation.
    observers: Vec<std::rc::Rc<super::live::Group>>,
}

/// Direct resident backing of the binding tables and transferred record allocations.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Residence {
    /// Actual capacity backing of the tables and installed cover vectors.
    pub(crate) direct: usize,
    /// Transferred record allocations held by this inventory under their reservations.
    pub(crate) owned: usize,
}

/// An alias retains the symbols constructed only for its selected companion inventory.
#[derive(Debug)]
struct Selection {
    /// Exact descriptor occupation.
    key: Key,
    /// Original reading and complete live dependency closure.
    reading: super::live::selected::SelectedReading,
    /// Selected value and radius identities, prepared before alias publication.
    symbols: BindingSymbols,
}

/// General cover layout is measured with its existing fixed-route row neighbors.
/// ´test:unit:general-symbol-cover-layout´
#[test]
fn general_symbol_cover_layout() {
    assert_eq!(std::mem::size_of::<Sponsor>(), 32);
    assert_eq!(std::mem::size_of::<RegionCover>(), 112);
    assert_eq!(std::mem::size_of::<Option<RegionCover>>(), 112);
}

/// Direct binding residence prices actual vacant and nested vector capacity.
/// ´test:unit:binding-direct-residence-capacities´
#[test]
fn binding_direct_residence_capacities() -> Result<(), Box<dyn std::error::Error>> {
    use std::{cell::Cell, mem::size_of, rc::Rc};

    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut budget)?;
    let mut inventory = Inventory::default();
    inventory.entries.try_reserve_exact(4)?;
    inventory.entries.resize_with(4, || None);
    inventory.selections.try_reserve_exact(2)?;
    inventory.observers.try_reserve_exact(3)?;
    let mut versions = Vec::with_capacity(5);
    versions.push(Cell::new(1));
    inventory.entries[1] = Some(RegionCover {
        key: Key {
            slot: 1,
            generation: 1,
        },
        stamp: ValueStamp {
            id: crate::ValueId(1),
            version: crate::ValueVersion(1),
        },
        sponsor: Sponsor::Homogeneous(symbols.value().clone()),
        versions,
        readers: Vec::with_capacity(3),
    });
    let cover = inventory.entries[1].as_ref().ok_or("missing cover")?;
    let nested = cover.versions.capacity() * size_of::<Cell<u64>>()
        + cover.readers.capacity() * size_of::<Rc<super::live::Group>>();
    let expected = inventory.entries.capacity() * size_of::<Option<RegionCover>>()
        + inventory.selections.capacity() * size_of::<Option<Selection>>()
        + inventory.observers.capacity() * size_of::<Rc<super::live::Group>>()
        + nested;
    assert_eq!(inventory.residence()?.direct, expected);
    assert_eq!(inventory.residence()?.owned, 0);
    inventory.entries[1] = None;
    assert_eq!(inventory.residence()?.direct, expected - nested);
    Ok(())
}

/// A heap-prepared contribution record adds one owned allocation, while an imported one does not.
/// ´test:unit:binding-contribution-record-residence´
#[test]
fn binding_contribution_record_residence() -> Result<(), Box<dyn std::error::Error>> {
    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut budget)?;
    let mut inventory = Inventory::default();
    let first = inventory.prepare_owned_parameter(
        Key {
            slot: 0,
            generation: 1,
        },
        super::parameters::radii(symbols.value())?,
        4,
    )?;
    inventory.publish(vec![first]);
    let allocation = nrz_bindings::ParameterSymbol::record_allocation_bytes()
        .ok_or("record allocation overflow")?;
    assert_eq!(allocation, 1_088);
    assert_eq!(inventory.residence()?.owned, allocation);
    let imported = super::parameters::radii(symbols.value())?;
    let second = inventory.prepare_parameter(
        Key {
            slot: 1,
            generation: 1,
        },
        imported,
        4,
    )?;
    inventory.publish(vec![second]);
    assert_eq!(inventory.residence()?.owned, allocation);
    Ok(())
}

impl Inventory {
    /// Install the heap scope without allocating a second owner table.
    pub(crate) fn new(scope: u64) -> Self {
        Self {
            scope,
            ..Self::default()
        }
    }

    /// Name the first remaining in-heap edge of a shared reading allocation.
    fn spot_for(&self, group: &Rc<Group>) -> Option<OwnerSpot> {
        for cover in self.entries.iter().flatten() {
            if let Sponsor::Readings(actual) = &cover.sponsor
                && Rc::ptr_eq(actual, group)
            {
                return Some(OwnerSpot::Sponsor(cover.key));
            }
            if let Some(index) = cover
                .readers
                .iter()
                .position(|actual| Rc::ptr_eq(actual, group))
            {
                return Some(OwnerSpot::Reader(cover.key, index));
            }
        }
        if let Some(index) = self
            .observers
            .iter()
            .position(|actual| Rc::ptr_eq(actual, group))
        {
            return Some(OwnerSpot::Observer(index));
        }
        self.selections
            .iter()
            .flatten()
            .find(|selected| Rc::ptr_eq(&selected.reading.group, group))
            .map(|selected| OwnerSpot::Selection(selected.key))
    }

    /// A displaced counting edge moves only within this binding owner.
    fn rehome(&self, group: &Rc<Group>, displaced: OwnerSpot) {
        if group.scope == self.scope && group.owner_spot.get() == Some(displaced) {
            group.owner_spot.set(self.spot_for(group));
        }
    }

    /// A live sponsor, observer or selection keeps this reading group resident.
    fn has_primary_edge(&self, group: &Rc<Group>) -> bool {
        self.entries.iter().flatten().any(|cover| {
            matches!(&cover.sponsor, Sponsor::Readings(actual) if Rc::ptr_eq(actual, group))
        }) || self.observers.iter().any(|actual| Rc::ptr_eq(actual, group))
            || self
                .selections
                .iter()
                .flatten()
                .any(|selection| Rc::ptr_eq(&selection.reading.group, group))
    }

    /// Remove borrowed reader edges only when the group's last owner edge retired.
    fn purge_orphan_readers(&mut self, group: &Rc<Group>) {
        if self.has_primary_edge(group) {
            return;
        }
        let mut removed = false;
        for remaining in self.entries.iter_mut().flatten() {
            let before = remaining.readers.len();
            remaining
                .readers
                .retain(|reader| !Rc::ptr_eq(reader, group));
            if remaining.readers.len() != before {
                removed = true;
                for (index, reader) in remaining.readers.iter().enumerate() {
                    if matches!(reader.owner_spot.get(), Some(OwnerSpot::Reader(key, _)) if key == remaining.key)
                    {
                        reader
                            .owner_spot
                            .set(Some(OwnerSpot::Reader(remaining.key, index)));
                    }
                }
            }
        }
        if removed {
            group.owner_spot.set(None);
        }
    }

    /// A newly installed edge takes a count only if no earlier heap edge holds it.
    fn claim(&self, group: &Rc<Group>, spot: OwnerSpot) {
        if group.scope == self.scope && group.owner_spot.get().is_none() {
            group.owner_spot.set(Some(spot));
        }
    }

    /// Price one transferred Group at its first live binding-owner edge.
    fn owned_group(&self, group: &Rc<Group>, spot: OwnerSpot) -> Result<usize, HeapError> {
        if group.scope == self.scope && group.owner_spot.get() == Some(spot) {
            group_record_bytes()
        } else {
            Ok(0)
        }
    }

    /// Inventory direct binding backing and transferred contribution records.
    pub(crate) fn residence(&self) -> Result<Residence, HeapError> {
        use std::{cell::Cell, mem::size_of, rc::Rc};

        let rows = self
            .entries
            .capacity()
            .checked_mul(size_of::<Option<RegionCover>>())
            .and_then(|bytes| {
                self.selections
                    .capacity()
                    .checked_mul(size_of::<Option<Selection>>())
                    .and_then(|selection| bytes.checked_add(selection))
            })
            .and_then(|bytes| {
                self.observers
                    .capacity()
                    .checked_mul(size_of::<Rc<super::live::Group>>())
                    .and_then(|observers| bytes.checked_add(observers))
            })
            .ok_or(HeapError::Capacity)?;
        let direct = self
            .entries
            .iter()
            .flatten()
            .try_fold(rows, |bytes, cover| {
                let versions = cover
                    .versions
                    .capacity()
                    .checked_mul(size_of::<Cell<u64>>())
                    .ok_or(HeapError::Capacity)?;
                let readers = cover
                    .readers
                    .capacity()
                    .checked_mul(size_of::<Rc<super::live::Group>>())
                    .ok_or(HeapError::Capacity)?;
                bytes
                    .checked_add(versions)
                    .and_then(|sum| sum.checked_add(readers))
                    .ok_or(HeapError::Capacity)
            })?;
        let owned =
            self.entries
                .iter()
                .flatten()
                .try_fold(0_usize, |bytes, cover| {
                    let sponsor_bytes = match &cover.sponsor {
                        Sponsor::OwnedParameter(_) => {
                            nrz_bindings::ParameterSymbol::record_allocation_bytes()
                                .ok_or(HeapError::Capacity)?
                        }
                        Sponsor::Readings(group) => {
                            self.owned_group(group, OwnerSpot::Sponsor(cover.key))?
                        }
                        _ => 0,
                    };
                    let reader_bytes = cover.readers.iter().enumerate().try_fold(
                        0_usize,
                        |sum, (index, group)| {
                            sum.checked_add(
                                self.owned_group(group, OwnerSpot::Reader(cover.key, index))?,
                            )
                            .ok_or(HeapError::Capacity)
                        },
                    )?;
                    bytes
                        .checked_add(sponsor_bytes)
                        .and_then(|sum| sum.checked_add(reader_bytes))
                        .ok_or(HeapError::Capacity)
                })?;
        let owned = self
            .observers
            .iter()
            .enumerate()
            .try_fold(owned, |sum, (index, group)| {
                sum.checked_add(self.owned_group(group, OwnerSpot::Observer(index))?)
                    .ok_or(HeapError::Capacity)
            })?;
        let owned = self
            .selections
            .iter()
            .flatten()
            .try_fold(owned, |sum, selected| {
                sum.checked_add(
                    self.owned_group(&selected.reading.group, OwnerSpot::Selection(selected.key))?,
                )
                .ok_or(HeapError::Capacity)
            })?;
        Ok(Residence { direct, owned })
    }
    /// Read table backing directly in capacity-refusal tests.
    #[cfg(test)]
    pub(crate) const fn table_capacities(&self) -> (usize, usize) {
        (self.entries.capacity(), self.selections.capacity())
    }

    /// Existing backing is part of every admitted cover-table end.
    pub(crate) const fn cover_capacity(&self) -> usize {
        self.entries.capacity()
    }

    /// Exact cover-table replacement bytes and the authenticated old backing.
    pub(crate) fn cover_table_growth(
        &self,
        end: usize,
        limit: usize,
    ) -> Result<(usize, usize), HeapError> {
        if end > limit {
            return Err(HeapError::Capacity);
        }
        let old_capacity = self.entries.capacity();
        if end <= old_capacity {
            return Ok((0, 0));
        }
        let new_capacity =
            crate::heap::slots::growth_capacity::<Option<RegionCover>>(old_capacity, end)?;
        let width = std::mem::size_of::<Option<RegionCover>>();
        let old = old_capacity.checked_mul(width).ok_or(HeapError::Capacity)?;
        let new = new_capacity.checked_mul(width).ok_or(HeapError::Capacity)?;
        Ok((new.checked_sub(old).ok_or(HeapError::Capacity)?, old))
    }

    /// Acquire the checked replacement before preparing any cover in this import.
    pub(crate) fn reserve_cover_table(
        &mut self,
        end: usize,
        limit: usize,
    ) -> Result<(), HeapError> {
        self.cover_table_growth(end, limit)?;
        if end > self.entries.capacity() {
            let capacity = crate::heap::slots::growth_capacity::<Option<RegionCover>>(
                self.entries.capacity(),
                end,
            )?;
            #[cfg(test)]
            crate::loan::fault::before().map_err(|_| HeapError::Capacity)?;
            let mut replacement = Vec::new();
            replacement
                .try_reserve_exact(capacity)
                .map_err(|_| HeapError::Capacity)?;
            if replacement.capacity() != capacity {
                return Err(HeapError::Capacity);
            }
            replacement.append(&mut self.entries);
            self.entries = replacement;
        }
        Ok(())
    }

    /// A selected reading belongs to this inventory and resolves through its allocation sponsor.
    pub(crate) fn selection(&self, key: Key) -> Option<&super::live::selected::SelectedReading> {
        self.selections
            .get(key.slot)
            .and_then(Option::as_ref)
            .filter(|selected| selected.key == key)
            .map(|selected| &selected.reading)
    }

    /// Resolve the exact selected companion inventory without rebuilding its declarations.
    pub(crate) fn selection_symbols(&self, key: Key) -> Option<&BindingSymbols> {
        self.selections
            .get(key.slot)
            .and_then(Option::as_ref)
            .filter(|selected| selected.key == key)
            .map(|selected| &selected.symbols)
    }

    /// Reserve immutable selected-alias metadata before publishing its descriptor.
    pub(crate) fn reserve_selection(&mut self, key: Key, limit: usize) -> Result<(), HeapError> {
        let end = key.slot.checked_add(1).ok_or(HeapError::Capacity)?;
        if end > limit {
            return Err(HeapError::Capacity);
        }
        if end > self.selections.len() {
            self.selections
                .try_reserve(end - self.selections.len())
                .map_err(|_| HeapError::Capacity)?;
            self.selections.resize_with(end, || None);
        }
        Ok(())
    }

    /// Install a prepared exact selection after its numerical alias is committed.
    pub(crate) fn publish_selection(
        &mut self,
        key: Key,
        selected: super::live::selected::SelectedReading,
        symbols: BindingSymbols,
    ) {
        let group = Rc::clone(&selected.group);
        if let Some(slot) = self.selections.get_mut(key.slot) {
            let old = slot.replace(Selection {
                key,
                reading: selected,
                symbols,
            });
            if let Some(old) = &old {
                self.rehome(&old.reading.group, OwnerSpot::Selection(old.key));
            }
            self.claim(&group, OwnerSpot::Selection(key));
        }
    }

    /// Resolve the allocation sponsor without inferring meaning from an address.
    pub(crate) fn cover(&self, key: Key) -> Result<&RegionCover, HeapError> {
        self.entries
            .get(key.slot)
            .and_then(Option::as_ref)
            .filter(|entry| entry.key == key)
            .ok_or(HeapError::MissingBinding)
    }

    /// Require the homogeneous recipe interpretation of the current region version.
    pub(crate) fn get(&self, key: Key, stamp: ValueStamp) -> Result<&QuantitySymbol, HeapError> {
        let entry = self.cover(key)?;
        match &entry.sponsor {
            Sponsor::Homogeneous(symbol) if entry.stamp == stamp => Ok(symbol),
            _ => Err(HeapError::MissingBinding),
        }
    }

    /// Reserve a complete homogeneous cover before any numerical allocation.
    pub(crate) fn prepare(
        &mut self,
        key: Key,
        stamp: ValueStamp,
        symbol: &QuantitySymbol,
        limit: usize,
    ) -> Result<RegionCover, HeapError> {
        let [rows, columns] = symbol.shape();
        let count = u64::from(rows) * u64::from(columns);
        self.reserve_cover(
            key,
            stamp,
            Sponsor::Homogeneous(symbol.clone()),
            usize::try_from(count).map_err(|_| HeapError::Capacity)?,
            limit,
        )
    }

    /// General readings have already checked total coverage and every actual intersection.
    pub(crate) fn prepare_readings(
        &mut self,
        key: Key,
        stamp: ValueStamp,
        group: &std::rc::Rc<super::live::Group>,
        count: usize,
        limit: usize,
    ) -> Result<RegionCover, HeapError> {
        self.reserve_cover(
            key,
            stamp,
            Sponsor::Readings(std::rc::Rc::clone(group)),
            count,
            limit,
        )
    }

    /// Prepare a complete caller-owned parameter allocation.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "caller-supplied parameter cover remains a tested route"
        )
    )]
    pub(crate) fn prepare_parameter(
        &mut self,
        key: Key,
        symbol: nrz_bindings::ParameterSymbol,
        limit: usize,
    ) -> Result<RegionCover, HeapError> {
        let count = symbol.entries().len();
        let stamp = ValueStamp {
            id: crate::ValueId(crate::heap::identity::identity()?),
            version: crate::ValueVersion(1),
        };
        self.reserve_cover(key, stamp, Sponsor::Parameter(symbol), count, limit)
    }

    /// Retain a parameter record created by this heap's preparation.
    pub(crate) fn prepare_owned_parameter(
        &mut self,
        key: Key,
        symbol: nrz_bindings::ParameterSymbol,
        limit: usize,
    ) -> Result<RegionCover, HeapError> {
        let count = symbol.entries().len();
        let stamp = ValueStamp {
            id: crate::ValueId(crate::heap::identity::identity()?),
            version: crate::ValueVersion(1),
        };
        self.reserve_cover(key, stamp, Sponsor::OwnedParameter(symbol), count, limit)
    }

    /// Reserve the single sponsor occupation and all entry versions without publishing it.
    fn reserve_cover(
        &mut self,
        key: Key,
        stamp: ValueStamp,
        sponsor: Sponsor,
        count: usize,
        limit: usize,
    ) -> Result<RegionCover, HeapError> {
        #[cfg(test)]
        let general = matches!(&sponsor, Sponsor::General { .. });
        if self.cover(key).is_ok_and(|entry| entry.stamp == stamp) {
            return Err(HeapError::IncompatibleOverlap);
        }
        let end = key.slot.checked_add(1).ok_or(HeapError::Capacity)?;
        if end > limit {
            return Err(HeapError::Capacity);
        }
        if end > self.entries.len() {
            #[cfg(test)]
            if general && end > self.entries.capacity() {
                crate::loan::fault::before().map_err(|_| HeapError::Capacity)?;
            }
            self.entries
                .try_reserve(end - self.entries.len())
                .map_err(|_| HeapError::Capacity)?;
            self.entries.resize_with(end, || None);
        }
        #[cfg(test)]
        if general && count != 0 {
            crate::loan::fault::before().map_err(|_| HeapError::Capacity)?;
        }
        let mut versions = super::buffer(count)?;
        versions.resize_with(count, || std::cell::Cell::new(1));
        Ok(RegionCover {
            key,
            stamp,
            sponsor,
            versions,
            readers: Vec::new(),
        })
    }

    /// Reserve an exact-only observer before publishing its no-storage declaration.
    pub(crate) fn reserve_observer(&mut self, limit: usize) -> Result<(), HeapError> {
        if self.observers.len() >= limit {
            return Err(HeapError::Capacity);
        }
        self.observers
            .try_reserve(1)
            .map_err(|_| HeapError::Capacity)
    }

    /// Exact-only declarations have no numerical sponsor slot but retain all proof obligations.
    pub(crate) fn publish_observer(&mut self, group: std::rc::Rc<super::live::Group>) {
        let index = self.observers.len();
        self.claim(&group, OwnerSpot::Observer(index));
        self.observers.push(group);
    }

    /// All groups are visited once when a write can invalidate their retained evidence.
    pub(crate) fn groups(&self) -> Vec<std::rc::Rc<super::live::Group>> {
        let mut groups = self.observers.clone();
        for cover in self.entries.iter().flatten() {
            if let Sponsor::Readings(group) = &cover.sponsor
                && !groups.iter().any(|old| std::rc::Rc::ptr_eq(old, group))
            {
                groups.push(std::rc::Rc::clone(group));
            }
            for group in &cover.readers {
                if !groups.iter().any(|old| std::rc::Rc::ptr_eq(old, group)) {
                    groups.push(std::rc::Rc::clone(group));
                }
            }
        }
        groups
    }

    /// Install already checked covers into already reserved metadata slots.
    pub(crate) fn publish(&mut self, prepared: Vec<RegionCover>) {
        for entry in prepared {
            if let Some(slot) = self.entries.get_mut(entry.key.slot) {
                let key = entry.key;
                let old = slot.replace(entry);
                if let Some(old) = &old {
                    if let Sponsor::Readings(group) = &old.sponsor {
                        self.rehome(group, OwnerSpot::Sponsor(old.key));
                    }
                    for (index, group) in old.readers.iter().enumerate() {
                        self.rehome(group, OwnerSpot::Reader(old.key, index));
                    }
                }
                if let Some(current) = self.entries.get(key.slot).and_then(Option::as_ref) {
                    if let Sponsor::Readings(group) = &current.sponsor {
                        self.claim(group, OwnerSpot::Sponsor(key));
                    }
                    for (index, group) in current.readers.iter().enumerate() {
                        self.claim(group, OwnerSpot::Reader(key, index));
                    }
                }
            }
        }
    }

    /// Remove retired numerical occupations and their transferred group edges.
    pub(crate) fn retire_keys(&mut self, keys: &[Key]) {
        for key in keys {
            if let Some(slot) = self.selections.get_mut(key.slot)
                && slot.as_ref().is_some_and(|selection| selection.key == *key)
                && let Some(selection) = slot.take()
            {
                self.rehome(&selection.reading.group, OwnerSpot::Selection(*key));
            }
            let removed = self
                .entries
                .get_mut(key.slot)
                .filter(|slot| slot.as_ref().is_some_and(|cover| cover.key == *key))
                .and_then(Option::take);
            if let Some(cover) = removed {
                if let Sponsor::Readings(group) = &cover.sponsor {
                    self.rehome(group, OwnerSpot::Sponsor(*key));
                    self.purge_orphan_readers(group);
                }
                for (index, group) in cover.readers.iter().enumerate() {
                    self.rehome(group, OwnerSpot::Reader(*key, index));
                }
            }
        }
    }
}

/// Preserve explicit exact-construction ceilings separately from numerical work.
pub(crate) fn budget() -> Result<Budget, HeapError> {
    Budget::new(Limits::default()).map_err(|cause| nrz_bindings::AdmissionError::from(cause).into())
}

/// Translate finite numerical extents into literal CAS sort extents.
pub(crate) fn shape(extent: Extent) -> Result<[u32; 2], HeapError> {
    Ok([
        u32::try_from(extent.rows()).map_err(|_| HeapError::ExtentOverflow)?,
        u32::try_from(extent.columns()).map_err(|_| HeapError::ExtentOverflow)?,
    ])
}

/// Prepare declarations before any numerical region is allocated.
pub(crate) fn declare(
    quantity: &Descriptor,
    extent: Extent,
    companions: [bool; 2],
    ledger: &mut Budget,
) -> Result<BindingSymbols, HeapError> {
    Ok(BindingSymbols::declare(
        quantity,
        shape(extent)?,
        companions,
        ledger,
    )?)
}

/// Resolve the entire future descriptor bundle before any floating slab is allocated.
pub(crate) fn planned_bundle<P: Scalar>(
    scope: u64,
    keys: &[Key],
    plan: &crate::heap::publication::SchemaPlan,
) -> Result<PublishedBundle<P>, HeapError> {
    let expected = 1
        + usize::from(plan.bound.is_some())
        + usize::from(plan.evaluation.is_some())
        + 3 * usize::from(plan.contributions.is_some());
    if keys.len() != expected {
        return Err(HeapError::LengthMismatch);
    }
    let get = |index| keys.get(index).copied().ok_or(HeapError::Capacity);
    let bound = plan
        .bound
        .map(|_| get(1).map(|key| Handle::new(scope, key)))
        .transpose()?;
    let evaluation = plan
        .evaluation
        .map(|_| get(2).map(|key| Handle::new(scope, key)))
        .transpose()?;
    let contributions = if plan.contributions.is_some() {
        Some([
            Handle::new(scope, get(3)?),
            Handle::new(scope, get(4)?),
            Handle::new(scope, get(5)?),
        ])
    } else {
        None
    };
    Ok(PublishedBundle {
        value: Handle::new(scope, get(0)?),
        bound,
        evaluation,
        contributions,
    })
}

/// Match every value and companion declaration and reserve complete covers before allocation.
pub(crate) fn prepare<P: Scalar>(
    heap: &mut Heap,
    symbols: &BindingSymbols,
    bundle: PublishedBundle<P>,
    stamp: ValueStamp,
) -> Result<Vec<RegionCover>, HeapError> {
    let _binding = nrz_bindings::SymbolBinding::check(
        symbols.clone(),
        [
            Some(bundle.value().key),
            bundle.bound().map(|handle| handle.key),
            bundle.evaluation().map(|handle| handle.key),
        ]
        .into_iter()
        .flatten()
        .collect(),
    )?;
    let bounds = symbols.bound().is_some() == bundle.bound().is_some();
    let errors = symbols.error().is_some() == bundle.evaluation().is_some();
    if !bounds || !errors {
        return Err(nrz_bindings::AdmissionError::CompanionMismatch.into());
    }
    let mut covers = super::buffer(3)?;
    covers.push(heap.symbols.prepare(
        bundle.value().key,
        stamp,
        symbols.value(),
        heap.limits.descriptors,
    )?);
    for (handle, symbol) in [
        (bundle.bound(), symbols.bound()),
        (bundle.evaluation(), symbols.error()),
    ] {
        if let (Some(handle), Some(symbol)) = (handle, symbol) {
            if handle.key == bundle.value().key
                || covers.iter().any(|owner| owner.key == handle.key)
            {
                return Err(HeapError::IncompatibleOverlap);
            }
            covers.push(heap.symbols.prepare(
                handle.key,
                stamp,
                symbol,
                heap.limits.descriptors,
            )?);
        }
    }
    if let Some(contributions) = bundle.contributions {
        for handle in contributions {
            let declaration = super::parameters::radii(symbols.value())?;
            covers.push(heap.symbols.prepare_owned_parameter(
                handle.key,
                declaration,
                heap.limits.descriptors,
            )?);
        }
    }
    Ok(covers)
}

/// Resolve actual numerical ownership and target agreement before semantic checking.
pub(crate) fn capture<P: Scalar + 'static>(
    heap: &Heap,
    handle: Handle<Value, P>,
) -> Result<BindingSymbols, HeapError> {
    if let Some(selected) = heap.symbols.selection(handle.key) {
        selected.validate(heap)?;
        let symbols = heap
            .symbols
            .selection_symbols(handle.key)
            .cloned()
            .ok_or(HeapError::MissingBinding)?;
        let reading = selected
            .group
            .coverage
            .readings()
            .get(selected.index)
            .ok_or(HeapError::MissingBinding)?
            .reading();
        for entry in reading.entries() {
            symbols.value().check_descriptor(entry.descriptor())?;
        }
        return Ok(symbols);
    }
    let base = heap.base_handle(handle)?;
    let view = heap.value(base)?;
    let stamp = view.stamp();
    let value = heap.symbols.get(base.key, stamp)?.clone();
    value.check_descriptor(heap.binding_quantity(base)?)?;
    if value.shape() != shape(view.region().extent())? {
        return Err(HeapError::LengthMismatch);
    }
    let mut companions = Vec::new();
    for locator in [view.bound(), view.evaluation()] {
        let symbol = locator
            .map(|locator| {
                let companion = heap.companion(locator)?;
                let symbol = heap.symbols.get(locator.key, stamp)?.clone();
                symbol.check_descriptor(heap.binding_quantity(locator)?)?;
                if companion.target() != base || companion.target_stamp() != stamp {
                    return Err(HeapError::StaleEvidence);
                }
                Ok::<_, HeapError>(symbol)
            })
            .transpose()?;
        companions.push(symbol);
    }
    let mut companions = companions.into_iter();
    Ok(BindingSymbols::check(
        value,
        companions.next().flatten(),
        companions.next().flatten(),
    )?)
}

/// Recheck the exact planned symbol inventory against every reserved numerical target.
pub(crate) fn validate<P: Scalar>(
    covers: &[RegionCover],
    symbols: &[BindingSymbols],
    bundles: &[PublishedBundle<P>],
    outputs: &[super::OutputReservation],
) -> Result<(), HeapError> {
    if symbols.len() != bundles.len() || symbols.len() != outputs.len() {
        return Err(HeapError::LengthMismatch);
    }
    let mut covers = covers
        .iter()
        .filter(|cover| matches!(cover.sponsor, Sponsor::Homogeneous(_)));
    for ((symbols, bundle), output) in symbols.iter().zip(bundles).zip(outputs) {
        let mut expected = vec![(bundle.value().key, symbols.value())];
        for (handle, symbol) in [
            (bundle.bound(), symbols.bound()),
            (bundle.evaluation(), symbols.error()),
        ] {
            match (handle, symbol) {
                (Some(handle), Some(symbol)) => expected.push((handle.key, symbol)),
                (None, None) => {}
                _ => return Err(nrz_bindings::AdmissionError::CompanionMismatch.into()),
            }
        }
        for (key, symbol) in expected {
            let owner = covers.next().ok_or(HeapError::MissingBinding)?;
            if owner.key != key
                || owner.stamp != output.stamp()
                || !matches!(&owner.sponsor, Sponsor::Homogeneous(actual) if actual == symbol)
            {
                return Err(HeapError::MissingBinding);
            }
        }
    }
    if covers.next().is_some() {
        return Err(HeapError::IncompatibleOverlap);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::binding_testing::{TestResult, operation};
    use crate::{Binding, ExecutionLimits, HeapLimits, OperationError};

    /// Reused retired occupations leave no cover, selection or group population.
    /// ´test:unit:binding-retirement-clears-inventory-population´
    #[test]
    fn retirement_clears_inventory_population() -> TestResult {
        fn run<P: Scalar + 'static>(value: P) -> TestResult {
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut warmed_bytes = None;
            for _ in 0..3 {
                let published =
                    heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[value])?;
                let binding = heap.symbol_binding(published.value())?;
                assert_eq!(heap.symbols.entries.iter().flatten().count(), 1);
                heap.retire_by_symbol(binding.symbol(), &binding)?;
                assert_eq!(heap.symbols.entries.iter().flatten().count(), 0);
                assert_eq!(heap.symbols.selections.iter().flatten().count(), 0);
                assert_eq!(heap.symbols.groups().len(), 0);
                let bytes = heap.resource_bytes()?;
                if let Some(warmed) = warmed_bytes {
                    assert_eq!(bytes, warmed);
                }
                warmed_bytes = Some(bytes);
            }
            Ok(())
        }
        run(1.0_f32)?;
        run(1.0_f64)
    }

    /// The cover table's old and new backing coexist at the checked fifth import.
    /// ´test:unit:binding-cover-table-replacement-both-formats´
    #[test]
    fn binding_cover_table_replacement_both_formats() -> TestResult {
        fn run<P: Scalar + 'static>(value: P) -> TestResult {
            let mut heap = Heap::new(HeapLimits::default())?;
            let extent = Extent::new(1, 1)?;
            for _ in 0..4 {
                heap.import_represented(extent, &Descriptor::ratio(), &[value])?;
            }
            assert_eq!(heap.symbols.table_capacities().0, 4);
            let end = heap.descriptors.slots.planned_cover_end(1)?;
            assert_eq!(end, 5);
            assert_eq!(
                heap.symbols
                    .cover_table_growth(end, heap.limits.descriptors)?,
                (448, 448)
            );
            assert_eq!(
                heap.symbols.cover_table_growth(usize::MAX, usize::MAX),
                Err(HeapError::Capacity)
            );
            let work = heap.resource_work()?;
            let injection = crate::loan::fault::Injection::after(1);
            let refused = heap.import_represented(extent, &Descriptor::ratio(), &[value]);
            assert!(matches!(refused, Err(HeapError::Capacity)), "{refused:?}");
            drop(injection);
            assert_eq!(heap.symbols.table_capacities().0, 8);
            assert_eq!(heap.symbols.entries.len(), 4);
            assert_eq!(heap.resource_work()?, work);
            heap.import_represented(extent, &Descriptor::ratio(), &[value])?;
            assert_eq!(heap.symbols.table_capacities().0, 8);
            assert_eq!(heap.symbols.entries.len(), 5);
            Ok(())
        }
        run(2.0_f32)?;
        run(2.0_f64)
    }

    /// A live value cannot enter copy without its complete current binding cover.
    /// ´test:unit:copy-refuses-missing-binding-cover´
    #[test]
    fn copy_refuses_missing_binding_cover() -> TestResult {
        for companion in [false, true] {
            let mut heap = Heap::new(HeapLimits::default())?;
            let source = heap.import_declared_bounds(
                Extent::new(1, 1)?,
                &Descriptor::ratio(),
                &[2.0_f64],
                &[0.5],
            )?;
            let key = if companion {
                source.bound().ok_or("bound")?.key
            } else {
                source.value().key
            };
            heap.symbols.entries[key.slot] = None;
            assert!(matches!(
                Binding::new(
                    operation(1, 1)?,
                    vec![source.value()],
                    ExecutionLimits::default()
                )
                .validate(&mut heap),
                Err(OperationError::Heap(HeapError::MissingBinding))
            ));
            assert_eq!(heap.descriptors.iter().count(), 2);
        }
        Ok(())
    }

    /// Equal units and bytes cannot authorize an unrelated overlapping declaration.
    /// ´test:unit:region-version-refuses-unrelated-overlap´
    #[test]
    fn region_version_refuses_unrelated_overlap() -> TestResult {
        let mut heap = Heap::new(HeapLimits::default())?;
        let source =
            heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[2.0_f64])?;
        let stamp = heap.value(source.value())?.stamp();
        let other = declare(
            &Descriptor::ratio(),
            Extent::new(1, 1)?,
            [false, false],
            &mut budget()?,
        )?;
        assert!(matches!(
            heap.symbols.prepare(
                source.value().key,
                stamp,
                other.value(),
                heap.limits.descriptors
            ),
            Err(HeapError::IncompatibleOverlap)
        ));
        assert_eq!(heap.value(source.value())?.region().get(0, 0)?, 2.0);
        Ok(())
    }

    /// A foreign companion symbol is refused even though the live numeric target agrees.
    /// ´test:unit:copy-refuses-wrong-companion-symbol´
    #[test]
    fn copy_refuses_wrong_companion_symbol() -> TestResult {
        let mut heap = Heap::new(HeapLimits::default())?;
        let source = heap.import_declared_bounds(
            Extent::new(1, 1)?,
            &Descriptor::ratio(),
            &[2.0_f64],
            &[0.5],
        )?;
        let other = declare(
            &Descriptor::ratio(),
            Extent::new(1, 1)?,
            [true, false],
            &mut budget()?,
        )?;
        let key = source.bound().ok_or("bound")?.key;
        heap.symbols.entries[key.slot]
            .as_mut()
            .ok_or("owner")?
            .sponsor = Sponsor::Homogeneous(other.bound().ok_or("symbol")?.clone());
        assert!(matches!(
            Binding::new(
                operation(1, 1)?,
                vec![source.value()],
                ExecutionLimits::default()
            )
            .validate(&mut heap),
            Err(OperationError::Heap(HeapError::Symbols(
                nrz_bindings::AdmissionError::CompanionMismatch
            )))
        ));
        Ok(())
    }

    /// Publication refuses a substituted planned result without exposing any output prefix.
    /// ´test:unit:copy-result-symbol-substitution-is-atomic´
    #[test]
    fn copy_result_symbol_substitution_is_atomic() -> TestResult {
        let mut heap = Heap::new(HeapLimits::default())?;
        let source =
            heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[2.0_f64])?;
        let recipe =
            crate::OperationDraft::copy(vec![operation(1, 1)?.inputs()[0].shape().clone(); 2])
                .check(ExecutionLimits::default())?;
        let mut bound = Binding::new(recipe, vec![source.value(); 2], ExecutionLimits::default())
            .validate(&mut heap)?;
        let candidate = bound.evaluate(bound.normalized_inputs()?)?;
        bound.reservations.symbols[1] = declare(
            &Descriptor::ratio(),
            Extent::new(1, 1)?,
            [false, false],
            &mut budget()?,
        )?;
        assert!(bound.publish(candidate).is_err());
        assert_eq!(heap.descriptors.iter().count(), 1);
        assert_eq!(heap.provenance_usage().records(), 0);
        Ok(())
    }
}
