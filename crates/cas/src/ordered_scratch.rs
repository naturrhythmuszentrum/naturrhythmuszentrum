// SPDX-License-Identifier: AGPL-3.0-only
//! Fallible key-ordered scratch with request-key event charges.

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, Location};
use crate::graph::size;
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
        let count = self
            .entries
            .len()
            .checked_add(additional)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        let target = if count > self.reserved {
            let doubled = self
                .reserved
                .checked_mul(2)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
            count.max(doubled).max(4)
        } else {
            self.reserved
        };
        let bytes = size(target, at)?
            .checked_mul(size(std::mem::size_of::<(K, V)>(), at)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, at))?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, at)?;
        if count > self.reserved {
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

#[cfg(test)]
mod tests;
