// SPDX-License-Identifier: AGPL-3.0-only
//! Map actual writes to declared families and query every retained reading and proof inventory.

use super::{Group, LiveBindingError, dependencies::ReadDependencies};
use crate::heap::identity::Key;
use crate::{Heap, HeapError};
use nrz_bindings::readings::algebra::limits::BudgetKind;
use nrz_bindings::{
    Budget,
    readings::algebra::{
        Cas, Handle,
        readings::{DependencyInventory, EntryIndex},
    },
};
use std::rc::Rc;

/// All validity changes remain private until numerical publication succeeds.
pub(crate) type Invalidations = Vec<(Rc<Group>, Vec<usize>)>;

/// A complete authenticated write on one exact mathematical base declaration.
struct GraphWrite {
    /// Graph authority shared by every potentially dependent reading.
    graph: Rc<Cas>,
    /// Exact original free-coordinate symbol.
    base: Handle,
    /// Injective changed coordinates in the declared rectangle.
    entries: Vec<EntryIndex>,
}

/// Unsupported storage-to-family maps grant no fine disjointness claim.
struct Writes {
    /// Every available complete numerical-to-symbolic write map.
    exact: Vec<GraphWrite>,
    /// Graphs whose changed represented family requires coarse invalidation.
    coarse: Vec<Rc<Cas>>,
}

/// A failed private query cannot establish disjointness for its group.
#[derive(Clone, Copy)]
enum QueryOutcome {
    /// Proof excludes the changed entries.
    Disjoint,
    /// Proof intersects the changed entries.
    Touched,
    /// Proof could not complete within its local limits.
    Unavailable,
}

/// Prepare every dependent reader and witness invalidation under the same exclusive lease.
pub(crate) fn prepare(
    heap: &Heap,
    writes: &[(Key, Vec<usize>)],
    budget: &mut Budget,
) -> Result<Invalidations, LiveBindingError> {
    let groups = heap.symbols.groups();
    let mapped = map_writes(&groups, writes, budget, true)?;
    let mut result = Vec::new();
    for group in groups {
        let affected = affected(&group, &mapped, budget)?;
        result.push((group, affected));
    }
    inherit(&mut result);
    Ok(result)
}

/// Coarse numerical replacement invalidates safely even if its exact query cannot be completed.
pub(crate) fn whole(heap: &Heap, key: Key) -> Invalidations {
    let query_policy = crate::binding::symbols::budget().expect("valid compatibility policy");
    whole_with_policy(heap, key, &query_policy)
}

/// A separate policy seam keeps every compatibility query independently bounded.
pub(super) fn whole_with_policy(heap: &Heap, key: Key, query_policy: &Budget) -> Invalidations {
    let Ok(cover) = heap.symbols.cover(key) else {
        return Vec::new();
    };
    let derived = match &cover.sponsor {
        crate::binding::symbols::Sponsor::Readings(group)
            if group.result_definition.is_some()
                && group
                    .tickets
                    .first()
                    .is_some_and(|ticket| ticket.key == key) =>
        {
            Some(Rc::clone(group))
        }
        _ => cover
            .readers
            .iter()
            .find(|group| {
                group.result_definition.is_some()
                    && group
                        .tickets
                        .first()
                        .is_some_and(|ticket| ticket.key == key)
            })
            .cloned(),
    };
    let writes = vec![(key, (0..cover.versions.len()).collect())];
    let groups = heap.symbols.groups();
    let mut mapped = Writes {
        exact: Vec::new(),
        coarse: Vec::new(),
    };
    let mut failed = Vec::new();
    for group in &groups {
        let mut mapping = compatibility_budget();
        match map_writes(std::slice::from_ref(group), &writes, &mut mapping, false) {
            Ok(next) => {
                for write in next.exact {
                    if let Some(existing) = mapped.exact.iter_mut().find(|existing| {
                        Rc::ptr_eq(&existing.graph, &write.graph) && existing.base == write.base
                    }) {
                        for entry in write.entries {
                            if !existing.entries.contains(&entry) {
                                existing.entries.push(entry);
                            }
                        }
                    } else {
                        mapped.exact.push(write);
                    }
                }
                for graph in next.coarse {
                    if !mapped
                        .coarse
                        .iter()
                        .any(|existing| Rc::ptr_eq(existing, &graph))
                    {
                        mapped.coarse.push(graph);
                    }
                }
            }
            Err(_) => failed.push(Rc::clone(group)),
        }
    }
    let mut result = groups
        .into_iter()
        .map(|group| {
            let source_of_derived = derived.as_ref().is_some_and(|derived| {
                derived
                    .antecedents
                    .iter()
                    .any(|source| Rc::ptr_eq(&source.group, &group))
            });
            let affected = if source_of_derived && !depends_on_key(&group, key) {
                Vec::new()
            } else if failed.iter().any(|item| Rc::ptr_eq(item, &group)) {
                (0..group.states.len()).collect()
            } else {
                affected(&group, &mapped, query_policy)
                    .unwrap_or_else(|_| (0..group.states.len()).collect())
            };
            (group, affected)
        })
        .collect::<Vec<_>>();
    inherit(&mut result);
    result
}

/// A derived result cannot be an ancestor of an original reading on its graph.
fn depends_on_key(group: &Group, key: Key) -> bool {
    group.tickets.iter().any(|ticket| ticket.key == key)
        || group
            .antecedents
            .iter()
            .any(|source| source.group.tickets.iter().any(|ticket| ticket.key == key))
}

/// Mapping is bounded by the installed heap extent; compatibility has no Work ceiling.
fn compatibility_budget() -> Budget {
    let limits = nrz_bindings::Limits {
        work: u64::MAX,
        ..nrz_bindings::Limits::default()
    };
    Budget::new(limits).expect("valid compatibility policy")
}

/// Map the whole declared rectangle, including coordinates read only by domain predicates.
fn map_writes(
    groups: &[Rc<Group>],
    writes: &[(Key, Vec<usize>)],
    budget: &mut Budget,
    charge_outputs: bool,
) -> Result<Writes, LiveBindingError> {
    let mut result = Writes {
        exact: Vec::new(),
        coarse: Vec::new(),
    };
    for group in groups {
        for adapter in group.coverage.readings() {
            for entry in adapter.entries() {
                let ticket = group
                    .tickets
                    .get(entry.region)
                    .ok_or(HeapError::InvalidLayout)?;
                let Some((_, changed)) = writes.iter().find(|(key, _)| *key == ticket.key) else {
                    continue;
                };
                let family = adapter.reading().family();
                if !direct(group, adapter, entry.region)? {
                    if !result
                        .coarse
                        .iter()
                        .any(|graph| Rc::ptr_eq(graph, &group.graph))
                    {
                        result.coarse.push(Rc::clone(&group.graph));
                    }
                    continue;
                }
                let entries = coordinates(changed, family.shape()[0], budget)?;
                if let Some(write) = result.exact.iter_mut().find(|write| {
                    Rc::ptr_eq(&write.graph, &group.graph) && write.base == *family.root()
                }) {
                    for entry in entries {
                        if !write.entries.contains(&entry) {
                            write.entries.push(entry);
                        }
                    }
                } else {
                    result.exact.push(GraphWrite {
                        graph: Rc::clone(&group.graph),
                        base: family.root().clone(),
                        entries,
                    });
                }
            }
        }
    }
    if charge_outputs {
        let outputs = result.exact.iter().try_fold(0_u64, |total, write| {
            total
                .checked_add(
                    u64::try_from(write.entries.len()).map_err(|_| HeapError::ExtentOverflow)?,
                )
                .ok_or(HeapError::ExtentOverflow)
        })?;
        budget.work(outputs, super::admission::AT)?;
    }
    Ok(result)
}

/// Fine survival requires a complete direct base map and every selected entry in its declared order.
fn direct(
    group: &Group,
    adapter: &crate::ReadingAdapter<usize>,
    region: usize,
) -> Result<bool, HeapError> {
    let family = adapter.reading().family();
    let ticket = group.tickets.get(region).ok_or(HeapError::InvalidLayout)?;
    if family.node() != family.root()
        || family.shape() != crate::binding::symbols::shape(ticket.layout.extent())?
    {
        return Ok(false);
    }
    Ok(adapter
        .entries()
        .iter()
        .zip(adapter.reading().selection().indices())
        .all(|(entry, selected)| {
            entry.region == region
                && entry.index
                    == u64::from(selected.column) * u64::from(family.shape()[0])
                        + u64::from(selected.row)
        }))
}

/// Budget each write map once; no reading or proof dependency extraction occurs here.
fn coordinates(
    changed: &[usize],
    rows: u32,
    budget: &Budget,
) -> Result<Vec<EntryIndex>, LiveBindingError> {
    resources::<EntryIndex>(changed.len(), budget)?;
    if rows == 0 && !changed.is_empty() {
        return Err(HeapError::InvalidLayout.into());
    }
    changed
        .iter()
        .map(|&index| {
            let index = u64::try_from(index).map_err(|_| HeapError::ExtentOverflow)?;
            Ok(EntryIndex {
                row: u32::try_from(index % u64::from(rows))
                    .map_err(|_| HeapError::ExtentOverflow)?,
                column: u32::try_from(index / u64::from(rows))
                    .map_err(|_| HeapError::ExtentOverflow)?,
            })
        })
        .collect()
}

/// Keep the existing output and staging ceilings without charging discovery scans.
fn resources<T>(count: usize, budget: &Budget) -> Result<(), LiveBindingError> {
    let count = u64::try_from(count).map_err(|_| HeapError::ExtentOverflow)?;
    let width = u64::try_from(std::mem::size_of::<T>()).map_err(|_| HeapError::ExtentOverflow)?;
    let bytes = count.checked_mul(width).ok_or(HeapError::ExtentOverflow)?;
    budget.check(BudgetKind::MatrixEntries, count, super::admission::AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, super::admission::AT)?;
    Ok(())
}

/// Every cached witness is queried independently, including its retained domain predicates.
fn affected(
    group: &Group,
    writes: &Writes,
    budget: &Budget,
) -> Result<Vec<usize>, LiveBindingError> {
    let coarse = writes
        .coarse
        .iter()
        .any(|graph| Rc::ptr_eq(graph, &group.graph));
    let exact = writes
        .exact
        .iter()
        .any(|write| Rc::ptr_eq(&write.graph, &group.graph));
    if !coarse && !exact {
        return Ok(Vec::new());
    }
    resources::<bool>(group.states.len(), budget)?;
    if coarse {
        if matches!(group.reads, ReadDependencies::Operands) {
            return Ok(Vec::new());
        }
        return Ok((0..group.states.len()).collect());
    }
    let mut touched = vec![false; group.states.len()];
    for write in writes
        .exact
        .iter()
        .filter(|write| Rc::ptr_eq(&write.graph, &group.graph))
    {
        let reads = match &group.reads {
            ReadDependencies::WholeBase => return Ok((0..group.states.len()).collect()),
            ReadDependencies::Entries(reads) => reads,
            ReadDependencies::Operands => continue,
        };
        for (index, inventory) in reads.iter().enumerate() {
            match intersects(group, inventory, write, budget) {
                QueryOutcome::Disjoint => {}
                QueryOutcome::Touched => touched[index] = true,
                QueryOutcome::Unavailable => return Ok((0..group.states.len()).collect()),
            }
        }
        for (companion, inventory) in group.companions.iter().zip(&group.companion_reads) {
            let outcome = intersects(group, inventory, write, budget);
            if matches!(outcome, QueryOutcome::Unavailable) {
                return Ok((0..group.states.len()).collect());
            }
            if matches!(outcome, QueryOutcome::Touched) {
                for (index, adapter) in group.coverage.readings().iter().enumerate() {
                    if companion
                        .targets()
                        .iter()
                        .any(|target| target.reading() == adapter.reading())
                    {
                        touched[index] = true;
                    }
                }
            }
        }
        for proof in &group.proofs {
            let outcome = intersects(group, &proof.inventory, write, budget);
            if matches!(outcome, QueryOutcome::Unavailable) {
                return Ok((0..group.states.len()).collect());
            }
            if matches!(outcome, QueryOutcome::Touched) {
                for &index in &proof.readers {
                    touched[index] = true;
                }
            }
        }
    }
    Ok(touched
        .into_iter()
        .enumerate()
        .filter_map(|(index, value)| value.then_some(index))
        .collect())
}

/// Each proof query owns a fresh policy allowance; any failure is local to this group.
fn intersects(
    group: &Group,
    inventory: &DependencyInventory,
    write: &GraphWrite,
    budget: &Budget,
) -> QueryOutcome {
    let mut limits = budget.limits().clone();
    limits.staged_payload_bytes = budget.staged_payload_headroom();
    let Ok(mut query) = Budget::new(limits) else {
        return QueryOutcome::Unavailable;
    };
    match group.graph.dependency_entry_intersection(
        inventory,
        &write.base,
        &write.entries,
        &mut query,
    ) {
        Ok(touched) if touched.is_empty() => QueryOutcome::Disjoint,
        Ok(_) => QueryOutcome::Touched,
        Err(_) => QueryOutcome::Unavailable,
    }
}

/// Apply a prepared invalidation closure after all numerical records are committed.
pub(crate) fn publish(prepared: Invalidations) {
    for (group, indices) in prepared {
        for index in indices {
            group.states[index].set(crate::SymbolState::Unavailable);
        }
    }
}

/// Pay once for each final group/state output after every invalidation source is combined.
pub(crate) fn charge_union(
    prepared: &Invalidations,
    budget: &mut Budget,
) -> Result<(), LiveBindingError> {
    let outputs = prepared.iter().try_fold(0_u64, |total, (_, indices)| {
        total
            .checked_add(u64::try_from(indices.len()).map_err(|_| HeapError::ExtentOverflow)?)
            .ok_or(HeapError::ExtentOverflow)
    })?;
    budget.work(outputs, super::admission::AT)?;
    Ok(())
}

/// Reuse each source's authenticated intersections, including companions and proof predicates.
/// Flattened antecedents make the union independent of heap group visitation order.
fn inherit(prepared: &mut [(Rc<Group>, Vec<usize>)]) {
    for position in 0..prepared.len() {
        let group = &prepared[position].0;
        let inherits = matches!(group.reads, ReadDependencies::Operands);
        let complete = prepared[position].1.len() == group.states.len();
        if inherits && !complete && source_touched(group, prepared) {
            prepared[position].1 = (0..group.states.len()).collect();
        }
    }
}

/// Missing source authority cannot establish disjointness; retained sources are never re-extracted.
fn source_touched(group: &Group, prepared: &[(Rc<Group>, Vec<usize>)]) -> bool {
    for source in &group.antecedents {
        let mut found = false;
        for (original, indices) in prepared {
            if Rc::ptr_eq(original, &source.group) {
                if indices.contains(&source.index) {
                    return true;
                }
                found = true;
                break;
            }
        }
        if !found {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests;
