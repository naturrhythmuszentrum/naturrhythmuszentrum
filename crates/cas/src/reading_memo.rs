// SPDX-License-Identifier: AGPL-3.0-only
//! Exact request-local statement nodes cite their original checked proof and evidence closure.

use crate::budget::{Budget, BudgetKind, Limits};
use crate::encoding::Encoder;
use crate::error::{Fault, Location};
use crate::graph::{Cas, Handle, LogicalId, size};
use crate::proof_model::{ApplicationDraft, Judgment, VerifiedWitness};
use crate::rule::Primitive;
use crate::wire_read::invalid;
use std::collections::BTreeMap;
use std::sync::Arc;

/// Key comparisons and retained graph citations remain visible on the caller ledger.
const AT: Location = Location::new("reading proof memo");

/// Debit one memo phase and mirror its receipt.
fn charge_phase(budget: &mut Budget, units: u64, phase: &'static str) -> Result<(), Fault> {
    let start = budget.usage().work;
    let result = budget.work(units, AT);
    tracing::event!(name: "nrz.memo.policy", target: "nrz::work", tracing::Level::TRACE,
        family = "cas.reading", operation = "reading proof memo", tariff_revision = 1_u64,
        phase, interval_start = start, interval_end = budget.usage().work,
        count = units, unit = "work", outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = true, loss = false);
    result
}

/// Canonical local statement nodes are interpreted only in their immutable graph namespace.
#[derive(Debug, Default)]
pub(crate) struct Cache {
    /// Store identity is retained, so an allocator cannot recycle it into a false match.
    owner: Option<Arc<()>>,
    /// Rollbacks invalidate citation eligibility; discarded graph identities stay absent.
    epoch: u64,
    /// Complete statements cite the original checked proof, never a reconstructed weaker claim.
    entries: BTreeMap<Vec<u8>, Entry>,
    /// Actual keys plus conservative tree, policy and handle allocation allowance.
    pub(crate) bytes: u64,
}

/// Exact policy equality prevents reuse from bypassing a newly restricted structural ceiling.
#[derive(Debug)]
struct Entry {
    /// Original checked evidence remains reachable in the immutable source graph.
    proof: Handle,
    /// Resource frame under which the source theorem was checked.
    limits: Limits,
}

/// Expired graph namespaces cannot retain usable facts or consume stale cache allowance.
fn prepare(cas: &Cas, budget: &mut Budget) {
    let cache = &mut budget.reading_proofs;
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

/// The complete graph statement contains context, declarations, stratum and every explicit premise.
/// Immutable canonical graph references identify full subgraphs inside this owner/epoch only.
/// Representation and the sole producer rule revision qualify that graph identity explicitly.
pub(crate) fn key(
    judgment: &Judgment,
    premises: &[LogicalId],
    representation: &[u8],
    revision: u32,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::new(budget, AT);
    out.count(representation.len())?;
    out.raw(representation)?;
    out.name(Primitive::Jets.specification().key)?;
    out.unsigned(u64::from(revision))?;
    crate::statement::judgment(judgment, &mut out)?;
    out.count(premises.len())?;
    for premise in premises {
        crate::graph::encode_id(*premise, &mut out)?;
    }
    // This producer has no substitutions, auxiliary certificate or imported hypotheses.
    out.count(0)?;
    crate::statement::certificate(
        &crate::proof_model::Certificate::None,
        &mut out,
        crate::statement::handle,
    )?;
    out.count(0)?;
    Ok(out.finish())
}

/// Cite a complete statement under the same policy, or report whether its key has no prior entry.
/// A policy mismatch keeps the original citation without charging duplicate retained storage.
fn lookup(cas: &Cas, key: &[u8], budget: &mut Budget) -> Result<(Option<Handle>, bool), Fault> {
    let result = budget.with_work_phase("cas.reading", "reading memo lookup", |budget| {
        lookup_inner(cas, key, budget)
    });
    let outcome = match &result {
        Ok((Some(_), _)) => "hit",
        Ok((None, false)) => "mismatch",
        Ok((None, true)) => "miss",
        Err(_) => "refused",
    };
    tracing::event!(name: "nrz.memo.policy", target: "nrz::work", tracing::Level::TRACE,
        family = "cas.reading", operation = "reading memo lookup", tariff_revision = 1_u64,
        phase = "realization", count = key.len(), unit = "key bytes", outcome,
        interval_start = budget.usage().work, interval_end = budget.usage().work,
        complete = true, loss = false);
    result
}

/// Validate key storage and pay the uniform lookup remainder before searching.
fn lookup_inner(
    cas: &Cas,
    key: &[u8],
    budget: &mut Budget,
) -> Result<(Option<Handle>, bool), Fault> {
    let key_len = size(key.len(), AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, 0, AT)?;
    let remainder = key_len
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    charge_phase(budget, remainder, "lookup remainder")?;
    if budget.reading_proofs.entries.is_empty() {
        return Ok((None, true));
    }
    let Some(entry) = budget.reading_proofs.entries.get(key) else {
        return Ok((None, true));
    };
    let policy = entry.limits.clone();
    let proof = entry.proof.clone();
    if policy != *budget.limits() {
        return Ok((None, false));
    }
    cas.checked(&proof, budget)?;

    Ok((Some(proof), false))
}

/// Reserve the complete citation before checking, so successful graph publication has no fallible tail.
fn reserve(key: &[u8], capacity: usize, budget: &mut Budget) -> Result<(u64, u64), Fault> {
    budget.with_work_phase("cas.reading", "reading memo reservation", |budget| {
        reserve_inner(key, capacity, budget)
    })
}

/// Validate citation storage and pay the reservation remainder atomically.
fn reserve_inner(key: &[u8], capacity: usize, budget: &mut Budget) -> Result<(u64, u64), Fault> {
    charge_phase(budget, 1, "reservation entry")?;
    let key_len = size(key.len(), AT)?;
    let count = size(budget.reading_proofs.entries.len(), AT)?;
    let bytes = size(capacity, AT)?
        .checked_add(size(std::mem::size_of::<Entry>(), AT)?)
        .and_then(|total| total.checked_add(128))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let total = budget
        .reading_proofs
        .bytes
        .checked_add(bytes)
        .ok_or_else(invalid)?;
    budget.check(
        BudgetKind::Vertices,
        count.checked_add(1).ok_or_else(invalid)?,
        AT,
    )?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    charge_phase(budget, key_len, "reservation remainder")?;
    Ok((bytes, total))
}

/// Move a completely reserved citation into the memo after ordinary proof publication succeeds.
fn retain(
    key: Vec<u8>,
    witness: &VerifiedWitness,
    limits: Limits,
    total: u64,
    budget: &mut Budget,
) {
    budget.reading_proofs.entries.insert(
        key,
        Entry {
            proof: witness.proof().clone(),
            limits,
        },
    );
    budget.reading_proofs.bytes = total;
}

/// Successful ordered-reading checks retain their exact proof root; all misses use the ordinary checker.
pub(crate) fn prove(
    cas: &mut Cas,
    step: &ApplicationDraft,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    budget.with_witness_memo_mode(false, |budget| {
        cas.proof_limits(budget, |cas, budget| {
            charge_phase(budget, 1, "lookup entry")?;
            prepare(cas, budget);
            let expected = Judgment {
                context: step.context.clone(),
                layer: crate::statement::layer(&step.conclusion),
                space: crate::statement::space(&step.conclusion),
                statement: step.conclusion.clone(),
                residuals: Vec::new(),
            };
            let key = key(
                &expected,
                &[],
                crate::wire::MAGIC,
                Primitive::Jets.specification().version,
                budget,
            )?;
            budget.with_retained_payload(size(key.capacity(), AT)?, AT, |budget| {
                let (proof, vacant) = lookup(cas, &key, budget)?;
                if let Some(proof) = proof {
                    return cas.seal_scoped(&proof, budget);
                }
                if !vacant {
                    return cas.check_proof(&step.context, std::slice::from_ref(step), budget);
                }
                let limits = budget.limits().clone();
                let (bytes, total) = reserve(&key, key.capacity(), budget)?;
                let witness = budget.with_retained_payload(bytes, AT, |budget| {
                    cas.check_proof(&step.context, std::slice::from_ref(step), budget)
                })?;
                let exact = witness.judgment() == &expected;
                if exact && witness.is_unconditional() && cas.memo_epoch != u64::MAX {
                    retain(key, &witness, limits, total, budget);
                }
                Ok(witness)
            })
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::FaultKind;
    use crate::testing::common::TestResult;
    use crate::testing::native::Fixture;

    fn populated(fixture: &Fixture, count: u8, limits: Limits) -> TestResult<Budget> {
        let mut budget = Budget::new(limits)?;
        for index in 0..count {
            budget.reading_proofs.entries.insert(
                vec![index],
                Entry {
                    proof: fixture.x.clone(),
                    limits: Limits::default(),
                },
            );
        }
        Ok(budget)
    }

    /// Empty and populated proof memos pay the same key-sized lookup and reservation.
    /// ´test:unit:reading-memo-local-discovery´
    #[test]
    fn reading_memo_local_discovery() -> TestResult {
        let fixture = Fixture::new()?;
        let key = b"selected";
        let needed = 17 + 1 + u64::try_from(key.len())? + 1;
        for count in [0_u8, 8] {
            for work in [needed, needed - 1] {
                let mut budget = populated(
                    &fixture,
                    count,
                    Limits {
                        work,
                        ..Limits::default()
                    },
                )?;
                budget.work(17, AT)?;
                budget.work(1, AT)?;
                let before = budget.reading_proofs.entries.len();
                let result = lookup(&fixture.cas, key, &mut budget);
                if work == needed {
                    assert!(matches!(result?, (None, true)));
                    assert_eq!(budget.usage().work, needed);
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
                    assert_eq!(budget.usage().work, 18);
                }
                assert_eq!(budget.reading_proofs.entries.len(), before);

                let mut reserve_budget = populated(
                    &fixture,
                    count,
                    Limits {
                        work: work - 1,
                        ..Limits::default()
                    },
                )?;
                reserve_budget.work(17, AT)?;
                let result = reserve(key, key.len(), &mut reserve_budget);
                if work == needed {
                    assert!(result.is_ok());
                    assert_eq!(reserve_budget.usage().work, needed - 1);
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
                    assert_eq!(reserve_budget.usage().work, 18);
                }
                assert_eq!(reserve_budget.reading_proofs.entries.len(), before);
            }
            let entry_bytes = u64::try_from(std::mem::size_of::<Entry>())? + 129;
            let retained = u64::from(count) * entry_bytes;
            let candidate =
                u64::try_from(key.len())? + u64::try_from(std::mem::size_of::<Entry>())? + 128;
            for accepted in [true, false] {
                let limit = retained + candidate - u64::from(!accepted);
                let mut budget = populated(
                    &fixture,
                    count,
                    Limits {
                        staged_payload_bytes: limit,
                        ..Limits::default()
                    },
                )?;
                budget.reading_proofs.bytes = retained;
                let before = budget.reading_proofs.entries.len();
                let result = reserve(key, key.len(), &mut budget);
                if accepted {
                    assert!(result.is_ok());
                    assert_eq!(budget.usage().work, u64::try_from(key.len())? + 1);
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
                    assert_eq!(budget.usage().work, 1);
                }
                assert_eq!(budget.reading_proofs.bytes, retained);
                assert_eq!(budget.reading_proofs.entries.len(), before);
            }
        }
        Ok(())
    }

    /// A retained citation under another policy pays the same lookup as a miss.
    /// ´test:unit:reading-memo-mismatch-uniform-work´
    #[test]
    fn reading_memo_mismatch_uniform_work() -> TestResult {
        let fixture = Fixture::new()?;
        let key = b"selected";
        let mut budget = populated(&fixture, 0, Limits::default())?;
        budget.reading_proofs.entries.insert(
            key.to_vec(),
            Entry {
                proof: fixture.x.clone(),
                limits: Limits {
                    depth: 1,
                    ..Limits::default()
                },
            },
        );
        let before = budget.usage().work;
        assert!(matches!(
            lookup(&fixture.cas, key, &mut budget)?,
            (None, false)
        ));
        assert_eq!(budget.usage().work - before, u64::try_from(key.len())? + 1);
        let before = budget.usage().work;
        assert!(matches!(
            lookup(&fixture.cas, b"otherkey", &mut budget)?,
            (None, true)
        ));
        assert_eq!(budget.usage().work - before, u64::try_from(key.len())? + 1);
        Ok(())
    }

    /// Reservation enters before storage refusal and checked byte overflow.
    /// ´test:unit:reading-memo-reservation-entry-prefixes´
    #[test]
    fn reading_memo_reservation_entry_prefixes() -> TestResult {
        let fixture = Fixture::new()?;
        let key = b"selected";
        let mut no_entry = populated(
            &fixture,
            0,
            Limits {
                work: 0,
                vertices: 0,
                ..Limits::default()
            },
        )?;
        assert!(matches!(
            reserve(key, key.len(), &mut no_entry),
            Err(Fault {
                kind: FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                },
                ..
            })
        ));
        assert_eq!(no_entry.usage().work, 0);

        let mut vertices = populated(
            &fixture,
            0,
            Limits {
                vertices: 0,
                ..Limits::default()
            },
        )?;
        assert!(matches!(
            reserve(key, key.len(), &mut vertices),
            Err(Fault {
                kind: FaultKind::Exhausted {
                    budget: BudgetKind::Vertices,
                    ..
                },
                ..
            })
        ));
        assert_eq!(vertices.usage().work, 1);

        let mut overflow = populated(&fixture, 0, Limits::default())?;
        assert!(reserve(key, usize::MAX, &mut overflow).is_err());
        assert_eq!(overflow.usage().work, 1);
        Ok(())
    }

    /// Observation preserves the direct memo result and its caller ledger.
    /// ´test:unit:reading-memo-observed-disabled-equivalence´
    #[test]
    fn reading_memo_observed_disabled_equivalence() -> TestResult {
        let fixture = Fixture::new()?;
        let key = b"selected";
        let mut observed_budget = populated(&fixture, 0, Limits::default())?;
        let (observed, receipts) = crate::testing::work_trace::measured(|| {
            observed_budget.work(1, AT)?;
            lookup(&fixture.cas, key, &mut observed_budget)
        })?;
        assert_ne!(receipts.len(), 0);
        let mut disabled_budget = populated(&fixture, 0, Limits::default())?;
        let disabled = crate::testing::work_trace::without_observation(|| {
            disabled_budget.work(1, AT)?;
            lookup(&fixture.cas, key, &mut disabled_budget)
        });
        assert_eq!(observed?.1, disabled?.1);
        assert_eq!(observed_budget.usage().work, disabled_budget.usage().work);
        Ok(())
    }

    /// Cleanup, storage refusal, proof children and rollback keep the same ledger.
    /// ´test:unit:reading-memo-lifecycle-observed-disabled-equivalence´
    #[test]
    fn reading_memo_lifecycle_observed_disabled_equivalence() -> TestResult {
        /// Compare the same production fixture under both subscriber modes.
        fn paired<T: std::fmt::Debug + PartialEq>(
            phase: &str,
            run: impl Fn() -> TestResult<T>,
        ) -> TestResult {
            let (observed, report) = crate::testing::work_trace::measured_report(&run)?;
            assert!(report.complete);
            assert!(
                report
                    .receipts
                    .keys()
                    .any(|(_, _, _, operation)| operation == phase)
            );
            let disabled = crate::testing::work_trace::without_observation(run);
            assert_eq!(observed?, disabled?);
            Ok(())
        }

        paired("reading memo lookup", || {
            let mut fixture = Fixture::new()?;
            let selected = fixture.cas.define_reading(
                &fixture.x,
                &fixture.x,
                &crate::readings::AffineMap::identity(1, &mut Budget::new(Limits::default())?)?,
                &mut Budget::new(Limits::default())?,
            )?;
            let mut budget = populated(&fixture, 1, Limits::default())?;
            let witness = fixture.cas.prove_reading_equality(
                &fixture.context,
                &selected,
                &selected,
                &mut budget,
            )?;
            assert!(witness.is_unconditional());
            assert!(
                !budget
                    .reading_proofs
                    .entries
                    .contains_key([0_u8].as_slice())
            );
            Ok((budget.usage().work, budget.reading_proofs.entries.len()))
        })?;

        paired("reading memo reservation", || {
            let fixture = Fixture::new()?;
            let mut budget = populated(
                &fixture,
                0,
                Limits {
                    staged_payload_bytes: 0,
                    ..Limits::default()
                },
            )?;
            let refusal = reserve(b"selected", 8, &mut budget);
            assert!(matches!(
                refusal,
                Err(Fault {
                    kind: FaultKind::Exhausted {
                        budget: BudgetKind::StagedPayloadBytes,
                        ..
                    },
                    ..
                })
            ));
            Ok((budget.usage().work, budget.reading_proofs.entries.len()))
        })?;

        for rollback in [false, true] {
            paired("reading memo reservation", || {
                proof_transfer_or_rollback(rollback)
            })?;
        }
        Ok(())
    }

    /// Exercise a warm proof child or the one-below publication rollback.
    fn proof_transfer_or_rollback(rollback: bool) -> TestResult<(bool, u64, u64)> {
        let mut fixture = Fixture::new()?;
        let selected = fixture.cas.define_reading(
            &fixture.x,
            &fixture.x,
            &crate::readings::AffineMap::identity(1, &mut Budget::new(Limits::default())?)?,
            &mut Budget::new(Limits::default())?,
        )?;
        let mut budget = Budget::new(Limits {
            work: if rollback {
                291
            } else {
                Limits::default().work
            },
            ..Limits::default()
        })?;
        let before_graph = fixture.cas.counts();
        let first =
            fixture
                .cas
                .prove_reading_equality(&fixture.context, &selected, &selected, &mut budget);
        if rollback {
            assert!(matches!(
                first,
                Err(Fault {
                    kind: FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        ..
                    },
                    ..
                })
            ));
            assert_eq!(budget.reading_proofs.entries.len(), 0);
            assert_eq!(fixture.cas.counts(), before_graph);
            return Ok((false, budget.usage().work, budget.reading_proofs.bytes));
        }
        first?;
        let before = budget.usage().work;
        let second = fixture.cas.prove_reading_equality(
            &fixture.context,
            &selected,
            &selected,
            &mut budget,
        )?;
        assert!(second.is_unconditional());
        assert_eq!(budget.usage().work - before, 13_098);
        Ok((
            true,
            budget.usage().work - before,
            budget.reading_proofs.bytes,
        ))
    }
}
