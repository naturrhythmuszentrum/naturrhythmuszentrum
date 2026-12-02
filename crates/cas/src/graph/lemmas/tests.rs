// SPDX-License-Identifier: AGPL-3.0-only
//! Mixed retention measures each authority owner and its caller reservation separately.

mod fixture;
mod identity;
mod retained_graph;

use crate::budget::{BudgetKind, Limits};
use crate::decision_kernel::cache::retained;
use crate::graph::{Edge, Vertex};
use crate::lemma_cache::AnonymousLemmaCache;
use crate::testing::common::TestResult;
use crate::{Fault, FaultKind, Rational};
use fixture::{Fixture, ledger};

/// Prefix probes pay their requested bytes once on empty and populated graphs.
/// ´test:unit:retained-prefix-request-work´
#[test]
fn retained_prefix_request_work() -> TestResult {
    let empty = crate::Cas::new(Limits::default())?;
    let mut populated = Fixture::new()?;
    populated.retain_graph(&mut ledger()?)?;
    assert!(populated.cas.state.indices.len() > 1);
    let key = [0xff_u8, 0xfe, 0xfd];
    for cas in [&empty, &populated.cas] {
        for expm1 in [false, true] {
            let mut exact = crate::budget::Budget::new(Limits {
                work: key.len() as u64 + 1,
                ..Limits::default()
            })?;
            if expm1 {
                assert!(cas.retained_expm1(&key, &mut exact)?.is_none());
            } else {
                assert!(cas.retained_enclosure(&key, &mut exact)?.is_none());
            }
            assert_eq!(exact.usage().work, key.len() as u64 + 1);
            let mut short = crate::budget::Budget::new(Limits {
                work: key.len() as u64,
                ..Limits::default()
            })?;
            let failure = if expm1 {
                cas.retained_expm1(&key, &mut short).map(|_| ())
            } else {
                cas.retained_enclosure(&key, &mut short).map(|_| ())
            };
            assert!(matches!(
                failure,
                Err(Fault {
                    kind: FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        ..
                    },
                    ..
                })
            ));
            assert_eq!(short.usage().work, 0);
        }
    }
    Ok(())
}

/// A selected enclosure hit keeps its Work after unrelated graph vertices are admitted.
/// ´test:unit:retained-enclosure-hit-request-work´
#[test]
fn retained_enclosure_hit_request_work() -> TestResult {
    let mut fixture = Fixture::new()?;
    fixture.retain_graph(&mut ledger()?)?;
    let key = fixture
        .cas
        .state
        .graph
        .node_weights()
        .find_map(|vertex| {
            if let Vertex::AnonymousLemma(node) = vertex
                && let super::AnonymousLemma::Enclosure(node) = node.as_ref()
            {
                Some(node.inventory.key.clone())
            } else {
                None
            }
        })
        .ok_or("enclosure key")?;
    let mut small = ledger()?;
    assert!(fixture.cas.retained_enclosure(&key, &mut small)?.is_some());
    let needed = small.usage().work;
    assert_eq!(needed, 834);
    let header = fixture
        .cas
        .context_header(&fixture.context, &mut ledger()?)?;
    for numerator in 2..10 {
        crate::testing::native::term(
            &mut fixture.cas,
            &header,
            crate::model::Operator::Rational(Rational::from_ratio(numerator, 1, &mut ledger()?)?),
            &[],
        )?;
    }
    for work in [834, 833] {
        let mut budget = crate::budget::Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        let result = fixture.cas.retained_enclosure(&key, &mut budget);
        if work == needed {
            assert!(result?.is_some());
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
        }
    }
    Ok(())
}

/// A prefix collision selects the first enclosure receipt before testing its namespace.
/// ´test:unit:retained-enclosure-stale-first-selection´
#[test]
fn retained_enclosure_stale_first_selection() -> TestResult {
    let mut fixture = Fixture::new()?;
    fixture.retain_graph(&mut ledger()?)?;
    let original_key = fixture
        .cas
        .state
        .graph
        .node_weights()
        .find_map(|vertex| {
            if let Vertex::AnonymousLemma(node) = vertex
                && let super::AnonymousLemma::Enclosure(node) = node.as_ref()
            {
                Some(node.inventory.key.clone())
            } else {
                None
            }
        })
        .ok_or("enclosure key")?;
    let value = fixture
        .cas
        .retained_enclosure(&original_key, &mut ledger()?)?
        .ok_or("enclosure receipt")?
        .clone();
    let prefix = [0xff, 0x31];
    let first = [0xff, 0x31, 0x01];
    let second = [0xff, 0x31, 0x02];
    fixture
        .cas
        .retain_enclosure(first.to_vec(), value.clone(), &mut ledger()?)?;
    let selected = fixture
        .cas
        .retained_enclosure(&prefix, &mut ledger()?)?
        .ok_or("first enclosure")?;
    let exact = fixture
        .cas
        .retained_enclosure(&first, &mut ledger()?)?
        .ok_or("exact first enclosure")?;
    assert!(std::ptr::eq(selected, exact));

    fixture.cas.memo_epoch += 1;
    fixture
        .cas
        .retain_enclosure(second.to_vec(), value, &mut ledger()?)?;
    assert!(
        fixture
            .cas
            .retained_enclosure(&second, &mut ledger()?)?
            .is_some()
    );
    assert!(
        fixture
            .cas
            .retained_enclosure(&prefix, &mut ledger()?)?
            .is_none()
    );
    assert!(
        fixture
            .cas
            .retained_enclosure(&first, &mut ledger()?)?
            .is_none()
    );
    Ok(())
}

/// A checked citation pays for its selected key even after unrelated judgments accumulate.
/// ´test:unit:constant-citation-selected-work´
#[test]
fn constant_citation_selected_work() -> TestResult {
    for populated in [false, true] {
        let mut fixture = Fixture::new()?;
        fixture
            .cas
            .prepare_constant(&fixture.context, &fixture.one, &mut ledger()?)?;
        if populated {
            fixture.retain_graph(&mut ledger()?)?;
        }
        assert_eq!(
            fixture.cas.retained_judgment_count(),
            if populated { 4 } else { 1 }
        );
        let before = fixture.cas.counts();
        for short in [false, true] {
            let mut budget = crate::budget::Budget::new(Limits {
                work: if short { 8 } else { 9 },
                ..Limits::default()
            })?;
            budget.work(7, super::AT)?;
            let result = fixture
                .cas
                .prepare_constant(&fixture.context, &fixture.one, &mut budget);
            if short {
                assert!(matches!(
                    result.expect_err("one-below citation accepted").kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        ..
                    }
                ));
                assert_eq!(budget.usage().work, 8);
            } else {
                result?;
                assert_eq!(budget.usage().work, 9);
            }
            assert_eq!(fixture.cas.counts(), before);
        }
    }
    let mut cold_work = None;
    for populated in [false, true] {
        let mut fixture = Fixture::new()?;
        fixture
            .cas
            .prepare_constant(&fixture.context, &fixture.one, &mut ledger()?)?;
        if populated {
            fixture.retain_graph(&mut ledger()?)?;
        }
        assert_eq!(
            fixture.cas.retained_judgment_count(),
            if populated { 4 } else { 1 }
        );
        let mut budget = ledger()?;
        fixture
            .cas
            .prepare_constant(&fixture.context, &fixture.pi, &mut budget)?;
        let measured = budget.usage().work;
        assert_eq!(measured, 10_938);
        if let Some(first) = cold_work {
            assert_eq!(measured, first);
        } else {
            cold_work = Some(measured);
        }
    }
    // The first retained kind pays the same fixed counter tariff as an update.
    let mut empty = Fixture::new()?;
    let mut budget = ledger()?;
    empty
        .cas
        .prepare_constant(&empty.context, &empty.pi, &mut budget)?;
    assert_eq!(budget.usage().work, 10_938);
    Ok(())
}

/// A selected hit still authenticates its concrete checked-evidence edge.
/// ´test:unit:constant-citation-authenticates-evidence´
#[test]
fn constant_citation_authenticates_evidence() -> TestResult {
    let mut fixture = Fixture::new()?;
    fixture
        .cas
        .prepare_constant(&fixture.context, &fixture.one, &mut ledger()?)?;
    let citation = fixture
        .cas
        .state
        .graph
        .node_weights()
        .find_map(|vertex| {
            let Vertex::AnonymousLemma(node) = vertex else {
                return None;
            };
            let super::AnonymousLemma::Constant(node) = node.as_ref() else {
                return None;
            };
            Some(node.citation)
        })
        .ok_or("constant citation")?;
    *fixture
        .cas
        .state
        .graph
        .edge_weight_mut(citation)
        .ok_or("checked evidence edge")? = Edge::Coordinates;
    let fault = fixture
        .cas
        .prepare_constant(&fixture.context, &fixture.one, &mut ledger()?)
        .err()
        .ok_or("wrong-kind citation accepted")?;
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(crate::InvalidCode::Reference)
    );
    Ok(())
}

/// Adding an opt-in boxed kind preserves the existing anonymous node size and pinned tariffs.
/// ´test:unit:exact-cache-anonymous-lemma-168-bytes´
#[test]
fn exact_cache_anonymous_lemma_168_bytes() {
    assert_eq!(size_of::<super::AnonymousLemma>(), 168);
    // Public Cas is pinned at 1,016 bytes; test-only checkpoint and counter refusal hooks share one State word.
    assert_eq!(size_of::<crate::graph::Cas>(), 1_016 + 8);
}

/// Every checked graph kind contributes once; portable proof retention has a separate owner.
/// ´test:unit:retained-judgment-mixed-payload´
#[test]
fn retained_judgment_mixed_payload() -> TestResult {
    let mut fixture = Fixture::new()?;
    let before = fixture.cas.counts();
    let mut budget = ledger()?;
    budget.with_retained_payload(31, super::AT, |budget| fixture.retain_graph(budget))?;
    assert_eq!(
        fixture.cas.counts().payload_bytes - before.payload_bytes,
        4_600
    );
    assert_eq!(budget.checked_records.bytes, 4_728);
    let mut cache = AnonymousLemmaCache::new();
    cache.replay(
        &mut fixture.cas,
        &fixture.witness.bytes,
        fixture.witness.judgment(),
        &mut budget,
    )?;
    let payloads = fixture
        .cas
        .state
        .graph
        .node_weights()
        .filter_map(|node| {
            if let Vertex::AnonymousLemma(node) = node {
                Some(node.payload().expect("checked payload"))
            } else {
                None
            }
        })
        .collect::<Vec<_>>();
    assert_eq!(
        (
            payloads,
            fixture.cas.retained_judgment_count(),
            fixture.cas.retained_judgment_bytes(),
            fixture.cas.counts().payload_bytes - before.payload_bytes,
            cache.len(),
            cache.retained_bytes()
        ),
        (vec![520, 904, 936, 2_240], 4, 4_600, 5_548, 1, 5_672)
    );
    Ok(())
}

/// The complete graph/cache/caller aggregate has an exact boundary after prior Work.
/// ´test:unit:retained-judgment-mixed-reservation´
#[test]
fn retained_judgment_mixed_reservation() -> TestResult {
    for short in [0, 1] {
        mixed_reservation(short)?;
    }
    Ok(())
}

/// A refreshed shared reservation must not reserve the graph aggregate twice.
fn mixed_reservation(short: u64) -> TestResult {
    let mut fixture = Fixture::new()?;
    fixture.retain_graph(&mut ledger()?)?;
    let mut cache = AnonymousLemmaCache::new();
    cache.replay(
        &mut fixture.cas,
        &fixture.witness.bytes,
        fixture.witness.judgment(),
        &mut ledger()?,
    )?;
    let before = fixture.cas.counts();
    assert_eq!(fixture.cas.retained_judgment_bytes(), 4_600);
    assert_eq!(cache.retained_bytes(), 5_672);
    let mut budget = crate::budget::Budget::new(Limits {
        staged_payload_bytes: 10_431 - short,
        work: 10,
        ..Limits::default()
    })?;
    budget.work(7, super::AT)?;
    retained(&fixture.cas, &mut budget, |_| Ok(()))?;
    let result = budget.with_retained_payload(5_672 + 31, super::AT, |budget| {
        budget.check(BudgetKind::StagedPayloadBytes, 0, super::AT)?;
        let caller_scope = budget.limits().staged_payload_bytes;
        let result = fixture
            .cas
            .prepare_constant(&fixture.context, &fixture.one, budget)
            .map(|_| ());
        assert_eq!(budget.limits().staged_payload_bytes, caller_scope);
        result
    });
    if short == 0 {
        result?;
        assert_eq!(budget.usage().work, 10);
    } else {
        assert!(matches!(
            result.err().ok_or("short aggregate accepted")?.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                limit: 10_430,
                needed: 10_431,
                ..
            }
        ));
        assert_eq!(budget.usage().work, 8);
    }
    assert_eq!(budget.checked_records.bytes, 4_728);
    assert_eq!(fixture.cas.counts(), before);
    assert_eq!(cache.len(), 1);
    Ok(())
}

/// A constant added after scalar admission refreshes the existing registration immediately.
/// ´test:unit:retained-judgment-registration-growth´
#[test]
fn retained_judgment_registration_growth() -> TestResult {
    let mut fixture = Fixture::new()?;
    let mut budget = ledger()?;
    fixture
        .cas
        .check_rational_enclosure(&fixture.scalar, &mut budget)?;
    assert_eq!(fixture.cas.retained_judgment_bytes(), 904);
    assert_eq!(budget.checked_records.bytes, 1_032);
    fixture
        .cas
        .prepare_constant(&fixture.context, &fixture.one, &mut budget)?;
    assert_eq!(fixture.cas.retained_judgment_count(), 2);
    assert_eq!(fixture.cas.retained_judgment_bytes(), 1_424);
    assert_eq!(budget.checked_records.bytes, 1_552);
    Ok(())
}

/// An enclosure citation borrows the same shared account beside portable and caller payload.
/// ´test:unit:retained-judgment-enclosure-reservation´
#[test]
fn retained_judgment_enclosure_reservation() -> TestResult {
    let mut fixture = Fixture::new()?;
    fixture.retain_graph(&mut ledger()?)?;
    let mut cache = AnonymousLemmaCache::new();
    cache.replay(
        &mut fixture.cas,
        &fixture.witness.bytes,
        fixture.witness.judgment(),
        &mut ledger()?,
    )?;
    let key = fixture
        .cas
        .state
        .graph
        .node_weights()
        .find_map(|vertex| {
            if let Vertex::AnonymousLemma(node) = vertex
                && let super::AnonymousLemma::Enclosure(node) = node.as_ref()
            {
                Some(node.inventory.key.as_slice())
            } else {
                None
            }
        })
        .ok_or("enclosure key")?;
    let mut budget = crate::budget::Budget::new(Limits {
        staged_payload_bytes: 10_431,
        ..Limits::default()
    })?;
    retained(&fixture.cas, &mut budget, |_| Ok(()))?;
    budget.with_retained_payload(5_672 + 31, super::AT, |budget| -> Result<(), Fault> {
        assert!(fixture.cas.retained_enclosure(key, budget)?.is_some());
        Ok(())
    })?;
    assert_eq!(budget.checked_records.bytes, 4_728);
    assert_eq!(cache.retained_bytes(), 5_672);
    Ok(())
}

/// Warm public callers retain one payload per kind and one registration for their shared owner.
/// ´test:unit:retained-judgment-mixed-warm-callers´
#[test]
fn retained_judgment_mixed_warm_callers() -> TestResult {
    let mut fixture = Fixture::new()?;
    let mut budget = ledger()?;
    fixture.retain_graph(&mut budget)?;
    let before = fixture.cas.canonical_snapshot(&mut ledger()?)?;
    budget.with_retained_payload(31, super::AT, |budget| fixture.retain_graph(budget))?;
    assert_eq!(fixture.cas.retained_judgment_count(), 4);
    assert_eq!(fixture.cas.retained_judgment_bytes(), 4_600);
    assert_eq!(budget.checked_records.bytes, 4_728);
    assert_eq!(fixture.cas.canonical_snapshot(&mut ledger()?)?, before);
    Ok(())
}

/// Refreshing one owner preserves other owners and charges one registration visit.
/// ´test:unit:retained-judgment-multiple-owners´
#[test]
fn retained_judgment_multiple_owners() -> TestResult {
    let mut fixtures = [Fixture::new()?, Fixture::new()?];
    let mut budget = crate::budget::Budget::new(Limits {
        staged_payload_bytes: 9_487,
        ..Limits::default()
    })?;
    for fixture in &mut fixtures {
        fixture.retain_graph(&mut ledger()?)?;
        retained(&fixture.cas, &mut budget, |_| Ok(()))?;
    }
    budget.with_retained_payload(31, super::AT, |budget| -> Result<(), Fault> {
        for fixture in &mut fixtures {
            fixture
                .cas
                .prepare_constant(&fixture.context, &fixture.one, budget)?;
        }
        Ok(())
    })?;
    assert_eq!(budget.checked_records.bytes, 9_456);
    assert_eq!(budget.usage().work, 6);
    Ok(())
}

/// Late enclosing refusal removes the new judgment while preserving earlier evidence and Work.
/// ´test:unit:retained-judgment-late-refusal´
#[test]
fn retained_judgment_late_refusal() -> TestResult {
    let mut fixture = Fixture::new()?;
    let mut budget = ledger()?;
    fixture.retain_graph(&mut budget)?;
    let unrelated = std::sync::Arc::new(());
    budget.refresh_judgment_reservation(&unrelated, 11, super::AT)?;
    let header = fixture.cas.expression_header(&fixture.one, &mut budget)?;
    let two = crate::testing::native::term(
        &mut fixture.cas,
        &header,
        crate::model::Operator::Rational(Rational::from_ratio(2, 1, &mut ledger()?)?),
        &[],
    )?;
    let before = fixture.cas.canonical_snapshot(&mut ledger()?)?;
    let mut spent = 0;
    let result: Result<(), Fault> = fixture.cas.transaction(&mut budget, |cas, budget| {
        budget.with_retained_payload(31, super::AT, |budget| {
            cas.prepare_constant(&fixture.context, &two, budget)?;
            assert_eq!(budget.checked_records.bytes, 5_248 + 11 + 128);
            spent = budget.usage().work;
            budget.work(budget.limits().work, super::AT)
        })
    });
    assert_eq!(
        result,
        Err(Fault::exhausted(
            BudgetKind::Work,
            budget.limits().work,
            budget.limits().work + spent,
            super::AT,
        ))
    );
    assert_eq!(budget.usage().work, spent);
    assert_eq!(fixture.cas.retained_judgment_count(), 4);
    assert_eq!(fixture.cas.retained_judgment_bytes(), 4_600);
    assert_eq!(fixture.cas.canonical_snapshot(&mut ledger()?)?, before);
    assert_eq!(
        budget.checked_records.snapshot(&fixture.cas.memo_owner),
        Some(4_600)
    );
    assert_eq!(budget.checked_records.snapshot(&unrelated), Some(11));
    assert_eq!(budget.checked_records.bytes, 4_728 + 11 + 128);
    let exact = budget.limits().staged_payload_bytes - budget.checked_records.bytes;
    budget.check(BudgetKind::StagedPayloadBytes, exact, super::AT)?;
    assert_eq!(
        budget.check(BudgetKind::StagedPayloadBytes, exact + 1, super::AT),
        Err(Fault::exhausted(
            BudgetKind::StagedPayloadBytes,
            budget.limits().staged_payload_bytes,
            budget.limits().staged_payload_bytes + 1,
            super::AT,
        ))
    );
    Ok(())
}

/// Nested epoch changes preserve the surviving registration; an empty and absent
/// registration remain distinct when a transaction refuses.
/// ´test:unit:retained-judgment-rollback-registration-states´
#[test]
fn rollback_registration_states() -> TestResult {
    for initially_empty in [false, true] {
        let mut fixture = Fixture::new()?;
        let mut budget = ledger()?;
        if initially_empty {
            budget.refresh_judgment_reservation(&fixture.cas.memo_owner, 0, super::AT)?;
        }
        let before = budget.checked_records.snapshot(&fixture.cas.memo_owner);
        let result: Result<(), Fault> = fixture.cas.transaction(&mut budget, |_, budget| {
            budget.work(budget.limits().work, super::AT)
        });
        assert!(result.is_err());
        assert_eq!(
            budget.checked_records.snapshot(&fixture.cas.memo_owner),
            before
        );
    }

    let mut fixture = Fixture::new()?;
    let mut budget = ledger()?;
    fixture.retain_graph(&mut budget)?;
    let header = fixture.cas.expression_header(&fixture.one, &mut budget)?;
    let two = crate::testing::native::term(
        &mut fixture.cas,
        &header,
        crate::model::Operator::Rational(Rational::from_ratio(2, 1, &mut ledger()?)?),
        &[],
    )?;
    let before = fixture.cas.canonical_snapshot(&mut ledger()?)?;
    let result: Result<(), Fault> = fixture.cas.transaction(&mut budget, |cas, budget| {
        cas.prepare_constant(&fixture.context, &two, budget)?;
        assert!(cas.retained_judgment_bytes() > 4_600);
        cas.transaction(budget, |_, budget| {
            budget.work(budget.limits().work, super::AT)
        })
    });
    assert!(result.is_err());
    assert_eq!(fixture.cas.canonical_snapshot(&mut ledger()?)?, before);
    assert_eq!(
        budget.checked_records.snapshot(&fixture.cas.memo_owner),
        Some(4_600)
    );
    assert_eq!(budget.checked_records.bytes, 4_728);
    Ok(())
}

/// A public batch that inserts a speculative source before a conflicting source
/// preserves its earlier retained-judgment reservation immediately on refusal.
/// ´test:unit:retained-judgment-public-admit-rollback´
#[test]
fn public_admit_restores_registration() -> TestResult {
    let mut fixture = Fixture::new()?;
    let mut budget = ledger()?;
    fixture.retain_graph(&mut budget)?;
    let before = fixture.cas.canonical_snapshot(&mut ledger()?)?;
    let spent = budget.usage().work;
    let result = fixture.cas.admit(
        &[
            crate::graph::Draft::Source {
                key: "registration-rollback".into(),
                text: "first".into(),
            },
            crate::graph::Draft::Source {
                key: "registration-rollback".into(),
                text: "conflict".into(),
            },
        ],
        &mut budget,
    );
    assert!(matches!(
        result,
        Err(Fault {
            kind: FaultKind::Invalid(_),
            ..
        })
    ));
    assert!(budget.usage().work > spent);
    assert_eq!(fixture.cas.canonical_snapshot(&mut ledger()?)?, before);
    assert_eq!(
        budget.checked_records.snapshot(&fixture.cas.memo_owner),
        Some(4_600)
    );
    assert_eq!(budget.checked_records.bytes, 4_728);
    Ok(())
}

/// The store checks the full graph peak at the public admission boundary.
/// ´test:unit:registered-owner-public-store-staged-ceiling´
#[test]
fn registered_owner_public_store_staged_ceiling() -> TestResult {
    let mut fixture = Fixture::new()?;
    let mut budget = ledger()?;
    fixture.retain_graph(&mut budget)?;
    let draft = crate::graph::Draft::Source {
        key: "store-ceiling-probe".into(),
        text: "one".into(),
    };
    let pending =
        crate::validation::draft_payload(std::slice::from_ref(&draft), &mut ledger()?)?.bytes;
    let reserved = u64::try_from(fixture.cas.state.retained.len())?
        .checked_mul(64)
        .and_then(|bytes| bytes.checked_add(pending))
        .ok_or("staged peak overflow")?;
    let peak = fixture.cas.state.payload + reserved;
    assert!(fixture.cas.retained_judgment_bytes() > pending);
    fixture.cas.limits.staged_payload_bytes = peak - 1;
    let before = fixture.cas.counts();
    let spent = budget.usage().work;
    let fault = fixture
        .cas
        .admit(std::slice::from_ref(&draft), &mut budget)
        .expect_err("store ceiling accepted a registered graph");
    assert_eq!(
        fault,
        Fault::exhausted(
            BudgetKind::StagedPayloadBytes,
            peak - 1,
            peak,
            crate::Location::new("transaction"),
        )
    );
    assert_eq!(fixture.cas.counts(), before);
    assert!(budget.usage().work > spent);
    // The ledger's owner slot is additional to the full graph peak.
    fixture.cas.limits.staged_payload_bytes = peak + 127;
    assert_eq!(
        fixture
            .cas
            .admit(std::slice::from_ref(&draft), &mut budget)
            .expect_err("the owner slot was omitted"),
        Fault::exhausted(
            BudgetKind::StagedPayloadBytes,
            peak + 127,
            peak + 128,
            crate::Location::new("transaction"),
        )
    );
    assert_eq!(fixture.cas.counts(), before);
    assert_eq!(budget.checked_records.bytes, 4_728);
    // The 31-byte key makes the source node 256 + 3 * 31 = 349 bytes.
    // The slot stays in the ledger, not in the store peak.
    assert_eq!(peak, 9_144);
    fixture.cas.limits.staged_payload_bytes = peak + 348;
    assert_eq!(
        fixture
            .cas
            .admit(std::slice::from_ref(&draft), &mut budget)
            .expect_err("the inserted vertex was omitted"),
        Fault::exhausted(
            BudgetKind::StagedPayloadBytes,
            9_492,
            9_493,
            crate::Location::new("vertex admission"),
        )
    );
    assert_eq!(fixture.cas.counts(), before);
    assert_eq!(budget.checked_records.bytes, 4_728);
    fixture.cas.limits.staged_payload_bytes = 10_000;
    let admitted = fixture.cas.admit(&[draft], &mut budget)?;
    assert_eq!(admitted.len(), 1);
    assert_eq!(fixture.cas.counts().source_bytes, before.source_bytes + 3);
    assert_eq!(budget.checked_records.bytes, 4_728);
    Ok(())
}
