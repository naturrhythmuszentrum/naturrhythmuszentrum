// SPDX-License-Identifier: AGPL-3.0-only
//! Fallible key-ordered scratch with request-key event charges.

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, Location};
use crate::graph::{LogicalId, size};
use std::borrow::Borrow;
use std::cmp::Ordering;

/// Request-derived key allowance for one logical map event.
pub(crate) trait Key: Ord {
    /// Fixed-width keys cost one comparison; textual queries also charge their bytes.
    fn comparison_work(&self) -> u64;
}

impl Key for u64 {
    fn comparison_work(&self) -> u64 {
        1
    }
}

impl Key for LogicalId {
    fn comparison_work(&self) -> u64 {
        // The kind and serial are two fixed-width fields.
        2
    }
}

impl Key for (LogicalId, bool) {
    fn comparison_work(&self) -> u64 {
        // The logical identity and polarity are three fixed-width fields.
        3
    }
}

impl Key for (LogicalId, LogicalId) {
    fn comparison_work(&self) -> u64 {
        4
    }
}

impl Key for (LogicalId, LogicalId, u64) {
    fn comparison_work(&self) -> u64 {
        5
    }
}

impl Key for (LogicalId, usize) {
    fn comparison_work(&self) -> u64 {
        3
    }
}

impl Key for (LogicalId, u64) {
    fn comparison_work(&self) -> u64 {
        3
    }
}

impl Key for petgraph::graph::NodeIndex<u32> {
    fn comparison_work(&self) -> u64 {
        1
    }
}

impl Key for str {
    fn comparison_work(&self) -> u64 {
        u64::try_from(self.len())
            .unwrap_or(u64::MAX)
            .saturating_add(1)
    }
}

impl Key for String {
    fn comparison_work(&self) -> u64 {
        self.as_str().comparison_work()
    }
}

impl<T: Key + ?Sized> Key for &T {
    fn comparison_work(&self) -> u64 {
        (*self).comparison_work()
    }
}

impl Key for (u64, String) {
    fn comparison_work(&self) -> u64 {
        self.1.comparison_work().saturating_add(1)
    }
}

/// Sorted unique entries; no allocation or key comparison is hidden in a tree API.
pub(crate) struct Map<K, V> {
    /// Strictly increasing keys, retaining values in the same slots.
    entries: Vec<(K, V)>,
    /// Explicit reservation target; allocator over-allocation never changes the tariff.
    reserved: usize,
}

impl<K: Key, V> Map<K, V> {
    /// Construct empty scratch without allocating.
    pub(crate) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            reserved: 0,
        }
    }

    /// Number of retained keys.
    pub(crate) const fn len(&self) -> usize {
        self.entries.len()
    }

    /// Full logical backing reserved for this scratch map.
    pub(crate) fn reserved_bytes(&self, at: Location) -> Result<u64, Fault> {
        size(self.reserved, at)?
            .checked_mul(size(std::mem::size_of::<(K, V)>(), at)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))
    }

    /// Logical entry capacity after a possible insertion, before allocating it.
    fn projected_capacity(&self, additional: usize, at: Location) -> Result<usize, Fault> {
        let count = self
            .entries
            .len()
            .checked_add(additional)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        Ok(if count > self.reserved {
            count
                .max(
                    self.reserved
                        .checked_mul(2)
                        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?,
                )
                .max(4)
        } else {
            self.reserved
        })
    }

    /// Logical backing after a possible insertion, before allocating it.
    pub(crate) fn projected_bytes(&self, additional: usize, at: Location) -> Result<u64, Fault> {
        size(self.projected_capacity(additional, at)?, at)?
            .checked_mul(size(std::mem::size_of::<(K, V)>(), at)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))
    }

    /// Visit retained entries in key order.
    pub(crate) fn iter(&self) -> impl Iterator<Item = &(K, V)> {
        self.entries.iter()
    }

    /// Visit values in key order.
    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|(_, value)| value)
    }

    /// Visit keys in increasing order.
    pub(crate) fn keys(&self) -> impl Iterator<Item = &K> {
        self.entries.iter().map(|(key, _)| key)
    }

    /// Check full logical backing before reserving fallibly.
    pub(crate) fn reserve(
        &mut self,
        additional: usize,
        budget: &Budget,
        at: Location,
    ) -> Result<(), Fault> {
        let target = self.projected_capacity(additional, at)?;
        let bytes = self.projected_bytes(additional, at)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, at)?;
        if target > self.reserved {
            self.entries
                .try_reserve_exact(target - self.entries.len())
                .map_err(|_| Fault::allocation(at))?;
            self.reserved = target;
        }
        Ok(())
    }

    /// Binary search within a caller-prepaid logical event.
    fn locate<Q: Key + ?Sized>(&self, key: &Q) -> Result<usize, usize>
    where
        K: Borrow<Q>,
    {
        let mut low = 0;
        let mut high = self.entries.len();
        while low < high {
            let middle = low + (high - low) / 2;
            match self.entries[middle].0.borrow().cmp(key) {
                Ordering::Less => low = middle + 1,
                Ordering::Equal => return Ok(middle),
                Ordering::Greater => high = middle,
            }
        }
        Err(low)
    }

    /// Look up a value without changing the collection.
    pub(crate) fn get<Q: Key + ?Sized>(
        &self,
        key: &Q,
        budget: &mut Budget,
        at: Location,
    ) -> Result<Option<&V>, Fault>
    where
        K: Borrow<Q>,
    {
        budget.work(key.comparison_work().saturating_add(1), at)?;
        Ok(self.get_prepaid(key))
    }

    /// Look up after the enclosing caller prepays this exact supplied event.
    pub(crate) fn get_prepaid<Q: Key + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
    {
        self.locate(key).ok().map(|index| &self.entries[index].1)
    }

    /// Look up a value for mutation without changing key order.
    pub(crate) fn get_mut<Q: Key + ?Sized>(
        &mut self,
        key: &Q,
        budget: &mut Budget,
        at: Location,
    ) -> Result<Option<&mut V>, Fault>
    where
        K: Borrow<Q>,
    {
        budget.work(key.comparison_work().saturating_add(1), at)?;
        Ok(self.get_mut_prepaid(key))
    }

    /// Mutably look up after the enclosing caller prepays this exact supplied event.
    pub(crate) fn get_mut_prepaid<Q: Key + ?Sized>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: Borrow<Q>,
    {
        self.locate(key)
            .ok()
            .map(|index| &mut self.entries[index].1)
    }

    /// Insert or replace after prepaying one logical event and reserving fallibly.
    pub(crate) fn insert(
        &mut self,
        key: K,
        value: V,
        budget: &mut Budget,
        at: Location,
    ) -> Result<Option<V>, Fault> {
        budget.work(key.comparison_work().saturating_add(1), at)?;
        self.insert_prepaid(key, value, budget, at)
    }

    /// Insert or update after the enclosing caller prepays this exact supplied event.
    pub(crate) fn insert_prepaid(
        &mut self,
        key: K,
        value: V,
        budget: &Budget,
        at: Location,
    ) -> Result<Option<V>, Fault> {
        match self.locate(&key) {
            Ok(index) => Ok(Some(std::mem::replace(&mut self.entries[index].1, value))),
            Err(index) => {
                self.reserve(1, budget, at)?;
                self.entries.insert(index, (key, value));
                Ok(None)
            }
        }
    }

    /// Remove after prepaying one logical event, including a miss.
    pub(crate) fn remove<Q: Key + ?Sized>(
        &mut self,
        key: &Q,
        budget: &mut Budget,
        at: Location,
    ) -> Result<Option<V>, Fault>
    where
        K: Borrow<Q>,
    {
        budget.work(key.comparison_work().saturating_add(1), at)?;
        Ok(self.remove_prepaid(key))
    }

    /// Remove after the enclosing caller prepays this exact supplied event.
    pub(crate) fn remove_prepaid<Q: Key + ?Sized>(&mut self, key: &Q) -> Option<V>
    where
        K: Borrow<Q>,
    {
        let Ok(index) = self.locate(key) else {
            return None;
        };
        Some(self.entries.remove(index).1)
    }
}

/// Request-local visited identities with one event per visit and combined scratch bounds.
/// Other live result or fact buffers must hold their own temporary Budget reservation
/// throughout the walk, including while this set and its pending stack grow.
pub(crate) struct Visited<K> {
    /// Retained first visits, including nodes whose children have not been expanded yet.
    keys: Map<K, ()>,
    /// Largest logical pending count successfully reserved, including the initial stack.
    pending_high_water: usize,
}

/// Seed a one-entry pending walk after its logical scratch check, without a Work debit.
pub(crate) fn seed_pending<T>(value: T, budget: &Budget, at: Location) -> Result<Vec<T>, Fault> {
    budget.check(
        BudgetKind::StagedPayloadBytes,
        size(std::mem::size_of::<T>(), at)?,
        at,
    )?;
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(1)
        .map_err(|_| Fault::allocation(at))?;
    pending.push(value);
    Ok(pending)
}

impl<K: Key> Visited<K> {
    /// Begin a walk with an already reserved initial pending stack.
    pub(crate) const fn new(initial_pending: usize) -> Self {
        Self {
            keys: Map::new(),
            pending_high_water: initial_pending,
        }
    }

    /// Logical backing still live while a nested consumer creates its own scratch.
    pub(crate) fn retained_bytes<T>(&self, at: Location) -> Result<u64, Fault> {
        let pending_bytes = size(self.pending_high_water, at)?
            .checked_mul(size(std::mem::size_of::<T>(), at)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        pending_bytes
            .checked_add(self.keys.reserved_bytes(at)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))
    }

    /// Bound both retained structures by their logical lengths before either grows.
    fn check_combined<T>(
        pending_len: usize,
        key_bytes: u64,
        budget: &Budget,
        at: Location,
    ) -> Result<(), Fault> {
        let pending_bytes = size(pending_len, at)?
            .checked_mul(size(std::mem::size_of::<T>(), at)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        let total = pending_bytes
            .checked_add(key_bytes)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        budget.check(BudgetKind::StagedPayloadBytes, total, at)
    }

    /// Mark a first visit before expansion; a repeat returns false after one key event.
    pub(crate) fn mark<T>(
        &mut self,
        key: K,
        pending: &[T],
        budget: &mut Budget,
        at: Location,
    ) -> Result<bool, Fault> {
        budget.work(key.comparison_work().saturating_add(1), at)?;
        if self.keys.get_prepaid(&key).is_some() {
            return Ok(false);
        }
        Self::check_combined::<T>(
            pending.len().max(self.pending_high_water),
            self.keys.projected_bytes(1, at)?,
            budget,
            at,
        )?;
        self.keys.insert_prepaid(key, (), budget, at)?;
        Ok(true)
    }

    /// Reserve pending entries while retaining the complete visited backing allowance.
    pub(crate) fn reserve_pending<T>(
        &mut self,
        pending: &mut Vec<T>,
        additional: usize,
        budget: &mut Budget,
        at: Location,
    ) -> Result<(), Fault> {
        let count = pending
            .len()
            .checked_add(additional)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        Self::check_combined::<T>(
            count.max(self.pending_high_water),
            self.keys.reserved_bytes(at)?,
            budget,
            at,
        )?;
        budget.work(size(additional, at)?, at)?;
        pending
            .try_reserve_exact(additional)
            .map_err(|_| Fault::allocation(at))?;
        self.pending_high_water = self.pending_high_water.max(count);
        Ok(())
    }
}

#[cfg(test)]
mod tests;
