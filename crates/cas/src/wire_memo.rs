// SPDX-License-Identifier: AGPL-3.0-only
//! Request-local immutable typed record sharing; graph edges retain the complete original content.

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, Location};
use crate::graph::{Cas, size};
use crate::wire_build::{Entity, Key, Record};
use crate::wire_read::invalid;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Record sharing is a storage optimization and never grants proof authority.
const AT: Location = Location::new("typed witness record memo");

/// One ledger owns all retained records and their simultaneous payload allowance.
#[derive(Debug, Default)]
pub(crate) struct Cache {
    /// Reading and dependency services opt into reuse; unrelated one-shot exports retain nothing.
    pub(crate) enabled: bool,
    /// A different store or test fork cannot interpret these canonical graph references.
    owner: Option<Arc<()>>,
    /// Any rollback invalidates memo eligibility; discarded graph identities stay absent.
    epoch: u64,
    /// Exact local canonical records; their graph edges include every original dependency.
    entries: BTreeMap<Key, Arc<Record>>,
    /// Conservative retained payload charged beside every temporary allocation.
    pub(crate) bytes: u64,
    /// Crate-test count of reused records.
    #[cfg(test)]
    pub(crate) hits: u64,
    /// Crate-test count of independently described records.
    #[cfg(test)]
    pub(crate) misses: u64,
}

/// Establish the immutable graph frame before consulting any retained record.
pub(crate) fn prepare(cas: &Cas, budget: &mut Budget) {
    let cache = &mut budget.witness_records;
    let same_owner = cache
        .owner
        .as_ref()
        .is_some_and(|owner| Arc::ptr_eq(owner, &cas.memo_owner));
    if !same_owner || cache.epoch != cas.memo_epoch {
        cache.entries.clear();
        cache.bytes = 0;
        cache.owner = Some(Arc::clone(&cas.memo_owner));
        cache.epoch = cas.memo_epoch;
    }
}

/// Retain exactly the record that ordinary canonical discovery describes, including evidence edges.
#[cfg(test)]
pub(crate) fn record(
    cas: &Cas,
    entity: &Entity,
    key: &Key,
    budget: &mut Budget,
) -> Result<Arc<Record>, Fault> {
    record_with_charge(cas, entity, key, budget, true)
}

/// Candidate discovery uses the same retained records and byte checks after its entry prepayment.
pub(crate) fn record_with_charge(
    cas: &Cas,
    entity: &Entity,
    key: &Key,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Arc<Record>, Fault> {
    if !budget.witness_records.enabled {
        return crate::work_observation::observe!(budget, Location::new("typed witness DAG"), {
            let value = Arc::new(crate::wire_records::describe_with_charge(
                cas,
                entity,
                budget,
                charge_work,
            )?);
            if charge_work {
                budget.work(footprint(&value)?, Location::new("typed witness DAG"))?;
            }
            Ok(value)
        });
    }
    if charge_work {
        budget.work(key_bytes(key)?.saturating_add(1), AT)?;
    }
    if let Some(value) = budget.witness_records.entries.get(key).map(Arc::clone) {
        if charge_work {
            budget.work(edge_copies(&value)?, AT)?;
        }
        #[cfg(test)]
        {
            budget.witness_records.hits += 1;
        }
        return Ok(value);
    }
    #[cfg(test)]
    {
        budget.witness_records.misses += 1;
    }
    let value = Arc::new(crate::wire_records::describe_with_charge(
        cas,
        entity,
        budget,
        charge_work,
    )?);
    let bytes = footprint(&value)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    if charge_work {
        budget.work(bytes, AT)?;
    }
    if cas.memo_epoch != u64::MAX {
        budget.witness_records.bytes = budget
            .witness_records
            .bytes
            .checked_add(bytes)
            .ok_or_else(invalid)?;
        budget
            .witness_records
            .entries
            .insert(key.clone(), Arc::clone(&value));
    }
    Ok(value)
}

/// The existing gathered-DAG allowance covers record buffers, typed edges, keys and shared owners.
pub(crate) fn footprint(record: &Record) -> Result<u64, Fault> {
    size(record.payload.len(), AT)?
        .checked_mul(16)
        .and_then(|bytes| {
            bytes.checked_add(size(record.references.len(), AT).ok()?.checked_mul(256)?)
        })
        .ok_or_else(invalid)
}

/// Fixed object references name canonical immutable graph nodes; synthetic keys contain all fields.
pub(crate) fn key_bytes(key: &Key) -> Result<u64, Fault> {
    match key {
        Key::Object(_)
        | Key::SeriesStatement(_)
        | Key::SeriesCertificate(_)
        | Key::Local(_)
        | Key::LocalStatement(_)
        | Key::LocalPredicate(_, _)
        | Key::LocalGuard(..)
        | Key::LocalConclusion(_) => Ok(16),
        Key::Guard(bytes)
        | Key::Statement(bytes)
        | Key::Conclusion(bytes)
        | Key::UnionRoot(bytes)
        | Key::UnionBridge(bytes) => size(bytes.len(), AT),
    }
}

/// A hit borrows payload bytes, but the traversal still copies each typed dependency into its worklist.
fn edge_copies(record: &Record) -> Result<u64, Fault> {
    let mut count = record
        .references
        .len()
        .checked_add(usize::from(record.space.is_some()))
        .ok_or_else(invalid)?;
    for (_, _, members) in &record.row_sets {
        count = count.checked_add(members.len()).ok_or_else(invalid)?;
    }
    size(count, AT)?.checked_mul(256).ok_or_else(invalid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FaultKind;
    use crate::budget::Limits;
    use crate::testing::common::{TestResult, default_budget as ledger};
    use crate::testing::native::Fixture;

    fn prepared(many: bool, selected: bool) -> TestResult<(Fixture, Budget, u64)> {
        let fixture = Fixture::new()?;
        let mut budget = ledger()?;
        budget.witness_records.enabled = true;
        prepare(&fixture.cas, &mut budget);
        if many {
            for handle in [
                &fixture.header,
                &fixture.context,
                &fixture.domain,
                &fixture.zero,
                &fixture.one,
                &fixture.cases,
            ] {
                let id = handle.logical_id();
                record(
                    &fixture.cas,
                    &Entity::Object(id),
                    &Key::Object(id),
                    &mut budget,
                )?;
            }
        }
        let copies = if selected {
            let id = fixture.x.logical_id();
            let value = record(
                &fixture.cas,
                &Entity::Object(id),
                &Key::Object(id),
                &mut budget,
            )?;
            edge_copies(&value)?
        } else {
            0
        };
        Ok((fixture, budget, copies))
    }

    /// The enabled key probe is 16+1 Work at empty, hit and large unrelated histories.
    /// ´test:unit:typed-witness-memo-local-discovery´
    #[test]
    fn typed_witness_memo_local_discovery() -> TestResult {
        let mut miss_cost = None;
        for many in [false, true] {
            let (fixture, mut budget, _) = prepared(many, false)?;
            let id = fixture.x.logical_id();
            let before = budget.usage().work;
            record(
                &fixture.cas,
                &Entity::Object(id),
                &Key::Object(id),
                &mut budget,
            )?;
            let actual = budget.usage().work - before;
            if let Some(expected) = miss_cost {
                assert_eq!(actual, expected);
            } else {
                miss_cost = Some(actual);
            }
        }
        for many in [false, true] {
            for accepted in [true, false] {
                let (fixture, mut populated, copies) = prepared(many, true)?;
                let required = 17 + 17 + copies;
                let mut budget = Budget::new(Limits {
                    work: required - u64::from(!accepted),
                    ..Limits::default()
                })?;
                budget.witness_records = std::mem::take(&mut populated.witness_records);
                budget.work(17, AT)?;
                let id = fixture.x.logical_id();
                let result = record(
                    &fixture.cas,
                    &Entity::Object(id),
                    &Key::Object(id),
                    &mut budget,
                );
                if accepted {
                    assert!(result.is_ok());
                    assert_eq!(budget.usage().work, required);
                } else {
                    assert!(matches!(
                        result,
                        Err(Fault {
                            kind: FaultKind::Exhausted {
                                budget: BudgetKind::Work,
                                ..
                            },
                            ..
                        })
                    ));
                    assert_eq!(budget.usage().work, 34);
                }
            }
        }
        let (fixture, mut measured, _) = prepared(false, false)?;
        let id = fixture.x.logical_id();
        let value = record(
            &fixture.cas,
            &Entity::Object(id),
            &Key::Object(id),
            &mut measured,
        )?;
        let bytes = footprint(&value)?;
        for accepted in [true, false] {
            let (fixture, mut budget, _) = prepared(false, false)?;
            budget.witness_records.enabled = true;
            let limit = bytes - u64::from(!accepted);
            let prior = budget.restrict_storage(&Limits {
                staged_payload_bytes: limit,
                ..Limits::default()
            });
            let id = fixture.x.logical_id();
            let result = record(
                &fixture.cas,
                &Entity::Object(id),
                &Key::Object(id),
                &mut budget,
            );
            if accepted {
                assert!(result.is_ok());
                assert_eq!(budget.witness_records.bytes, bytes);
            } else {
                assert!(matches!(
                    result,
                    Err(Fault {
                        kind: FaultKind::Exhausted {
                            budget: BudgetKind::StagedPayloadBytes,
                            ..
                        },
                        ..
                    })
                ));
                assert_eq!(budget.witness_records.bytes, 0);
            }
            budget.restore_limits(prior);
        }
        Ok(())
    }
}
