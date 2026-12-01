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
        assert_eq!(measured, 10_932);
        if let Some(first) = cold_work {
            assert_eq!(measured, first);
        } else {
            cold_work = Some(measured);
        }
    }
    // First-kind insertion pays one Work; an existing-kind update pays two.
    // This nonconforming cold difference is recorded for a separate tariff repair.
    let mut empty = Fixture::new()?;
    let mut budget = ledger()?;
    empty
        .cas
        .prepare_constant(&empty.context, &empty.pi, &mut budget)?;
    assert_eq!(budget.usage().work, 10_931);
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
    // Public Cas is pinned at 1,016 bytes; the test-only checkpoint adds 8 bytes.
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
