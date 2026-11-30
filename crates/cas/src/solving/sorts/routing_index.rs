// SPDX-License-Identifier: AGPL-3.0-only
//! A prepaid header forest resolves each qualified declaration once.

use super::routing::invalid;
use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, Location};
use crate::graph::{Cas, Handle, LogicalId, size};
use crate::model::{AtomicSort, Field, Sort};
use crate::ordered_scratch::Map;
use petgraph::graph::NodeIndex;
use std::collections::BTreeSet;

/// Accounting site for original declaration indexing.
const AT: Location = Location::new("declared scalar support index");
/// A declaration retains its original introducing header.
type Support = Vec<(Handle, String)>;
/// A canonical header's distinct reached free uses.
type Uses<'a> = Map<NodeIndex<u32>, Map<&'a str, &'a Sort>>;
/// Current conservative ancestry, without copying inherited environments.
type Active<'a> = Map<&'a str, (LogicalId, &'a Sort)>;
/// Direct descendants of each reached conservative header.
type Children = Map<NodeIndex<u32>, Vec<NodeIndex<u32>>>;
/// Explicit header enter/exit events.
type Traversal = Vec<(NodeIndex<u32>, bool)>;

/// Resolve a whole header forest with linear scratch and charged canonical output sorting.
pub(super) fn resolve(
    cas: &Cas,
    headers: &Map<NodeIndex<u32>, LogicalId>,
    uses: &Uses<'_>,
    retained: usize,
    budget: &mut Budget,
) -> Result<(Support, Support), Fault> {
    prepay(cas, headers, uses, budget)?;
    scratch(cas, headers, uses, retained, budget)?;
    let (children, mut pending) = forest(cas, headers, budget)?;
    let mut active = Active::new();
    let mut seen = Map::new();
    let mut real = Vec::new();
    let mut complex = Vec::new();
    while let Some((index, exiting)) = pending.pop() {
        let id = *headers.get_prepaid(&index).ok_or_else(invalid)?;
        let header = cas.state.header(id, budget)?;
        if exiting {
            for declaration in header.declarations() {
                active.remove_prepaid(declaration.key.as_str());
            }
            continue;
        }
        insert(&mut active, id, header.declarations(), budget)?;
        if let Some(queries) = uses.get_prepaid(&index) {
            resolve_uses(
                cas,
                queries,
                &active,
                &mut seen,
                &mut real,
                &mut complex,
                budget,
            )?;
        }
        pending.push((index, true));
        if let Some(descendants) = children.get_prepaid(&index) {
            pending.extend(descendants.iter().map(|child| (*child, false)));
        }
    }
    canonical(&mut real, budget)?;
    canonical(&mut complex, budget)?;
    Ok((real, complex))
}

/// Pay the complete reached-header batch before serial order selects a visit prefix.
fn prepay(
    cas: &Cas,
    headers: &Map<NodeIndex<u32>, LogicalId>,
    uses: &Uses<'_>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let h = size(headers.len(), AT)?;
    // This unit of each header's prepaid batch bounds a failed size enumeration.
    budget.work(h, AT)?;
    let mut parents = BTreeSet::new();
    let mut nonroots = 0_u64;
    let mut work = h.saturating_mul(1024 + 255);
    for id in headers.values() {
        let header = cas.state.header(*id, budget)?;
        if let Some(parent) = header.parent {
            nonroots = nonroots.saturating_add(1);
            parents.insert(parent);
        }
        let declarations = header.declarations();
        // Each header is entered and exited; every declaration enters and leaves.
        work =
            work.saturating_add(size(declarations.len().saturating_add(1), AT)?.saturating_mul(2));
        for declaration in declarations {
            let bytes = size(declaration.key.len(), AT)?;
            work = work
                .saturating_add(bytes)
                .saturating_add(bytes.saturating_add(2).saturating_mul(2));
        }
    }
    // Two header lookups plus one use and one child lookup per header;
    // each nonroot has one forest lookup and update, each parent one insertion.
    work = work.saturating_add(
        h.saturating_mul(4)
            .saturating_add(nonroots.saturating_mul(2))
            .saturating_add(size(parents.len(), AT)?)
            .saturating_mul(2),
    );
    for queries in uses.values() {
        for key in queries.keys() {
            let bytes = size(key.len(), AT)?;
            // Scratch copy, use validation, active lookup and qualified insertion.
            work = work
                .saturating_add(bytes.saturating_add(1))
                .saturating_add(bytes.saturating_mul(3).saturating_add(1))
                .saturating_add(bytes.saturating_add(2))
                .saturating_add(bytes.saturating_add(3));
        }
    }
    budget.work(work, AT)
}

/// Preallocate the explicit forest and enter/exit stack before linking its edges.
fn forest(
    cas: &Cas,
    headers: &Map<NodeIndex<u32>, LogicalId>,
    budget: &mut Budget,
) -> Result<(Children, Traversal), Fault> {
    let count = size(headers.len(), AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count.saturating_mul(192),
        AT,
    )?;
    let mut children: Map<_, Vec<_>> = Map::new();
    let mut pending = Vec::new();
    children.reserve(headers.len(), budget, AT)?;
    pending
        .try_reserve(headers.len().saturating_mul(2))
        .map_err(|_| Fault::allocation(AT))?;
    for (index, id) in headers.iter() {
        if let Some(parent) = cas.state.header(*id, budget)?.parent {
            let parent = cas.state.index(parent, budget)?;
            if children.get_prepaid(&parent).is_none() {
                children.insert_prepaid(parent, Vec::new(), budget, AT)?;
            }
            let descendants = children.get_mut_prepaid(&parent).ok_or_else(invalid)?;
            descendants
                .try_reserve(1)
                .map_err(|_| Fault::allocation(AT))?;
            descendants.push(*index);
        } else {
            pending.push((*index, false));
        }
    }
    Ok((children, pending))
}

/// Fresh declarations cannot shadow an ancestor; the reached batch is prepaid.
fn insert<'a>(
    active: &mut Active<'a>,
    header: LogicalId,
    declarations: &'a [crate::model::Declaration],
    budget: &Budget,
) -> Result<(), Fault> {
    budget.check(
        BudgetKind::StagedPayloadBytes,
        size(active.len().saturating_add(declarations.len()), AT)?.saturating_mul(128),
        AT,
    )?;
    active.reserve(declarations.len(), budget, AT)?;
    for declaration in declarations {
        if active
            .insert_prepaid(
                declaration.key.as_str(),
                (header, &declaration.sort),
                budget,
                AT,
            )?
            .is_some()
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Only actually reached Free uses enter support; unused declarations supply no route flag.
fn resolve_uses(
    cas: &Cas,
    queries: &Map<&str, &Sort>,
    active: &Active<'_>,
    seen: &mut Map<(u64, String), ()>,
    real: &mut Support,
    complex: &mut Support,
    budget: &Budget,
) -> Result<(), Fault> {
    for (key, claimed) in queries.iter() {
        let (header, actual) = active.get_prepaid(*key).ok_or_else(invalid)?;
        if actual != claimed {
            return Err(invalid());
        }
        if seen
            .insert_prepaid((header.serial, (*key).to_owned()), (), budget, AT)?
            .is_some()
        {
            continue;
        }
        let destination = match actual {
            Sort::Value(AtomicSort::Scalar(Field::Real)) => &mut *real,
            Sort::Value(AtomicSort::Scalar(Field::Complex)) => &mut *complex,
            _ => continue,
        };
        destination
            .try_reserve(1)
            .map_err(|_| Fault::allocation(AT))?;
        destination.push((cas.handle(*header), (*key).to_owned()));
    }
    Ok(())
}

/// Sorting costs are prepaid from the actual retained key bytes.
fn canonical(values: &mut Support, budget: &mut Budget) -> Result<(), Fault> {
    let count = size(values.len(), AT)?.saturating_add(1);
    let depth = u64::from(count.ilog2()).saturating_add(1);
    let bytes = values.iter().try_fold(0_u64, |sum, (_, key)| {
        Ok::<_, Fault>(sum.saturating_add(size(key.len(), AT)?.saturating_add(16)))
    })?;
    budget.work(bytes.saturating_mul(depth).saturating_mul(2), AT)?;
    values.sort_by(|(left, key), (right, other)| {
        left.logical_id()
            .cmp(&right.logical_id())
            .then_with(|| key.cmp(other))
    });
    Ok(())
}

/// Bound combined live graph, header, declaration and owned-key scratch before building the index.
fn scratch(
    cas: &Cas,
    headers: &Map<NodeIndex<u32>, LogicalId>,
    uses: &Uses<'_>,
    retained: usize,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let mut bytes = size(retained, AT)?.saturating_mul(1024);
    for id in headers.values() {
        bytes = bytes.saturating_add(
            size(cas.state.header(*id, budget)?.declarations().len(), AT)?.saturating_mul(256),
        );
    }
    for queries in uses.values() {
        for key in queries.keys() {
            let length = size(key.len(), AT)?;
            bytes = bytes.saturating_add(length.saturating_mul(2));
        }
    }
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)
}

#[cfg(test)]
mod tests {
    use super::{AT, Map, Uses, resolve};
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::error::{FaultKind, Location};
    use crate::model::{AtomicSort, Branch, Declaration, Environment, Field, Sort};
    use crate::syntax::Draft;
    use crate::testing::common::TestResult;
    use crate::{Cas, domain::HeaderDraft};

    /// A whole reached batch pays the same Work when unlike query lengths exchange serial rank.
    /// ´test:unit:routing-index-serial-rank-batch´
    #[test]
    fn serial_rank_batch() -> TestResult {
        let mut costs = Vec::new();
        for order in [[0, 1], [1, 0]] {
            let mut cas = Cas::new(Limits::default())?;
            let keys = ["long-name", "b"];
            let sorts = [
                Sort::Value(AtomicSort::Scalar(Field::Real)),
                Sort::Value(AtomicSort::Scalar(Field::Real)),
            ];
            let mut handles = [None, None];
            for index in order {
                let key = keys[index];
                handles[index] = Some(crate::testing::sorts::admit(
                    &mut cas,
                    Draft::Header(HeaderDraft::Core(Environment {
                        field: Field::Complex,
                        branch: Branch::PrincipalComplex,
                        declarations: vec![Declaration {
                            key: key.into(),
                            display_name: key.into(),
                            sort: sorts[index].clone(),
                        }],
                    })),
                )?);
            }
            let ids = handles.map(|h| h.expect("admitted header").logical_id());
            assert_eq!(ids[0].serial < ids[1].serial, order == [0, 1]);
            let mut setup = Budget::new(Limits::default())?;
            let mut headers = Map::new();
            let mut uses: Uses<'_> = Map::new();
            for index in [0, 1] {
                let physical = cas.state.index(ids[index], &mut setup)?;
                headers.insert(physical, ids[index], &mut setup, AT)?;
                let mut queries = Map::new();
                queries.insert(keys[index], &sorts[index], &mut setup, AT)?;
                uses.insert(physical, queries, &mut setup, AT)?;
            }
            let mut budget = Budget::new(Limits::default())?;
            let (real, complex) = resolve(&cas, &headers, &uses, 2, &mut budget)?;
            assert_eq!(real.len(), 2);
            assert_eq!(complex, Vec::new());
            let required = budget.usage().work;
            // 2,696 prepaid header/query events plus 168 canonical output Work.
            assert_eq!(required, 2_864);
            let mut short = Budget::new(Limits {
                work: required - 1,
                ..Limits::default()
            })?;
            let before = cas.counts();
            let fault = resolve(&cas, &headers, &uses, 2, &mut short)
                .expect_err("one below the complete batch");
            assert!(
                matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed, .. } if needed == required)
            );
            assert_eq!(
                fault.location,
                Location::new("declared scalar support index")
            );
            assert_eq!(cas.counts(), before);
            costs.push(required);
        }
        assert_eq!(costs[0], costs[1]);
        Ok(())
    }
}
