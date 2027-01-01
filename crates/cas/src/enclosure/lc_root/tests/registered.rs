// SPDX-License-Identifier: AGPL-3.0-only
//! Registered construction, independent receiving-store replay and atomic refusal controls.

use super::super::service::Certificate;
use super::*;

/// Indexed discovery reserves unrelated retained judgments during closure acquisition.
#[test]
fn lc_root_indexed_unrelated_judgment_measure_prefix() -> TestResult {
    let mut f = fixture()?;
    let mut other = f.request.clone();
    other.positions[0] = 3;
    f.cas.construct_lc_root(&other, &mut ledger()?)?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let mut budget = Budget::new(Limits {
        staged_payload_bytes: 11_981 + 504 + 8_110 - 1,
        ..Limits::default()
    })?;
    let error = f
        .cas
        .construct_lc_root_indexed(&mut session, &f.request, &mut budget)
        .expect_err("measurement prefix accepted");
    assert!(matches!(
        error.kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    assert_eq!(budget.usage().work, 1);
    let mut crowded = fixture()?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let mut warm = crate::exact_cache::ExactWarmIndex::new();
    session.seed_unrelated(&crowded.cas, &crowded.request.targets[0], 64)?;
    warm.seed_unrelated(&crowded.cas, &crowded.request.targets[0], 64)?;
    let graph = crowded.cas.counts().payload_bytes;
    let request_bytes = super::super::request_bytes(&crowded.request);
    let indexes = session
        .allocated_bytes()
        .saturating_add(warm.allocated_bytes());
    let mut budget = Budget::new(Limits {
        staged_payload_bytes: graph.saturating_add(request_bytes).saturating_add(indexes) - 1,
        ..Limits::default()
    })?;
    let error = crowded
        .cas
        .construct_lc_root_indexed_with_warm(&mut session, &mut warm, &crowded.request, &mut budget)
        .expect_err("crowded measurement reserve accepted");
    assert!(matches!(
        error.kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    assert_eq!(budget.usage().work, 1);
    Ok(())
}

/// A durable receipt retains the entire conditional inventory and replays into fresh originals.
/// ´test:unit:lc-root-registered-replay´
/// ´claim:cas:lc-root-registered-replay´
#[test]
fn lc_root_registered_replay() -> TestResult {
    let mut source = fixture()?;
    let original = source.request.clone();
    let before = source.cas.counts();
    let receipt = source.cas.construct_lc_root(&original, &mut ledger()?)?;
    assert_eq!(receipt.request(&source.cas, &mut ledger()?)?, &original);
    assert!(
        receipt
            .request(&source.cas.full_copy_for_test(), &mut ledger()?)
            .is_err()
    );
    assert_eq!(receipt.formal_schema(), &SCHEMA);
    assert!(super::super::super::ENCLOSURE_SCHEMAS.contains(&SCHEMA));
    assert_eq!(source.cas.retained_judgment_count(), 1);
    assert_eq!(
        source.cas.counts().edges - before.edges,
        original.handles().count() + 1
    );
    let certificate = receipt.certificate(&source.cas, &mut ledger()?)?;
    let portable = certificate.to_bytes(&mut ledger()?)?;
    golden(&portable);
    let proposal = Certificate::from_bytes(&portable, &mut ledger()?)?;
    super::super::service::certificate_allocation_control(certificate);
    let mut receiver = fixture()?;
    assert!(receipt.request(&receiver.cas, &mut ledger()?).is_err());
    let checked = receiver
        .cas
        .check_lc_root(&receiver.request, &proposal, &mut ledger()?)?;
    assert_eq!(
        checked.request(&receiver.cas, &mut ledger()?)?,
        &receiver.request
    );
    assert_eq!(
        checked.certificate(&receiver.cas, &mut ledger()?)?,
        proposal
    );
    let again = receiver
        .cas
        .check_lc_root(&receiver.request, &proposal, &mut ledger()?)?;
    assert_eq!(
        again.request(&receiver.cas, &mut ledger()?)?,
        &receiver.request
    );
    assert_eq!(receiver.cas.retained_judgment_count(), 1);
    Ok(())
}

/// Observer installation preserves construction and replay results, charges, and retention.
/// ´test:unit:lc-root-observer-equivalence´
/// ´claim:cas:lc-root-observer-equivalence´
#[test]
fn lc_root_observer_equivalence() -> TestResult {
    let mut plain = fixture()?;
    let mut watched = fixture()?;
    let mut plain_build = ledger()?;
    let mut watched_build = ledger()?;
    let plain_receipt = crate::testing::work_trace::without_observation(|| {
        plain
            .cas
            .construct_lc_root(&plain.request, &mut plain_build)
    })?;
    let (watched_receipt, report) = crate::testing::work_trace::observed(128, || {
        watched
            .cas
            .construct_lc_root(&watched.request, &mut watched_build)
    });
    let watched_receipt = watched_receipt?;
    assert!(report.complete);
    assert_eq!(plain_build.usage(), watched_build.usage());
    assert_eq!(plain.cas.counts(), watched.cas.counts());
    let plain_wire = plain_receipt.certificate(&plain.cas, &mut ledger()?)?;
    let watched_wire = watched_receipt.certificate(&watched.cas, &mut ledger()?)?;
    assert_eq!(plain_wire, watched_wire);

    let mut plain_receiver = fixture()?;
    let mut watched_receiver = fixture()?;
    let mut plain_check = ledger()?;
    let mut watched_check = ledger()?;
    crate::testing::work_trace::without_observation(|| {
        plain_receiver
            .cas
            .check_lc_root(&plain_receiver.request, &plain_wire, &mut plain_check)
    })?;
    let (result, report) = crate::testing::work_trace::observed(128, || {
        watched_receiver.cas.check_lc_root(
            &watched_receiver.request,
            &watched_wire,
            &mut watched_check,
        )
    });
    result?;
    assert!(report.complete);
    assert_eq!(plain_check.usage(), watched_check.usage());
    assert_eq!(plain_receiver.cas.counts(), watched_receiver.cas.counts());
    Ok(())
}

/// Registered replay refuses altered law fields and other receipt categories without publishing.
/// ´test:unit:lc-root-registered-mutations´
/// ´claim:cas:lc-root-registered-mutations´
#[test]
fn lc_root_registered_mutations() -> TestResult {
    let mut f = fixture()?;
    let scope = super::super::wire::scope_prepaid(&f.cas, &f.request, &mut ledger()?, "root")?;
    for mutation in 0..7 {
        let mut candidate = proposed(&f)?;
        match mutation {
            0 => candidate.conclusions[3].2 = Term::Reciprocal,
            1 => candidate.conclusions[1] = Predicate(Term::Root, Relation::Less, Term::Zero),
            2 => candidate.conclusions.swap(3, 5),
            3 => candidate.premises[2].1 = Relation::AtMost,
            4 => candidate.recipe = "positive-root-sensitivity",
            5 => candidate.recipe = "lc-root-ground-witness",
            _ => candidate.recipe = "enclosure.root-grid",
        }
        let wire = super::super::wire::encode(&candidate, &scope, &mut ledger()?)?;
        let certificate = Certificate::from_bytes(&wire, &mut ledger()?)?;
        let before = f.cas.canonical_snapshot(&mut ledger()?)?;
        let error = f
            .cas
            .check_lc_root(&f.request, &certificate, &mut ledger()?)
            .err()
            .ok_or("accepted mutation")?;
        assert!(matches!(error.kind, crate::FaultKind::Invalid(_)));
        assert_eq!(f.cas.retained_judgment_count(), 0);
        assert_eq!(f.cas.canonical_snapshot(&mut ledger()?)?, before);
    }
    framing(&mut f, &scope)?;
    Ok(())
}

/// The registered entry reauthenticates foreign and modified original expressions.
/// ´test:unit:lc-root-registered-originals´
/// ´claim:cas:lc-root-registered-originals´
#[test]
fn lc_root_registered_originals() -> TestResult {
    let mut budget = crate::testing::common::default_budget()?;
    let mut source = fixture()?;
    let receipt = source
        .cas
        .construct_lc_root(&source.request, &mut ledger()?)?;
    let certificate = receipt.certificate(&source.cas, &mut ledger()?)?;
    let mut f = fixture()?;
    assert!(
        f.cas
            .check_lc_root(&source.request, &certificate, &mut ledger()?)
            .is_err()
    );
    for mutation in 0..3 {
        let mut changed = f.request.clone();
        match mutation {
            0 => changed.targets[1] = changed.targets[2].clone(),
            1 => {
                changed.targets[1] = term(
                    &mut f.cas,
                    &f.header,
                    Operator::Neg,
                    real(),
                    &[changed.targets[1].clone()],
                )?;
            }
            _ => changed.targets.swap(0, 1),
        }
        let error = f
            .cas
            .check_lc_root(&changed, &certificate, &mut ledger()?)
            .err()
            .ok_or("changed target accepted")?;
        assert!(matches!(error.kind, crate::FaultKind::Invalid(_)));
        assert_eq!(f.cas.retained_judgment_count(), 0);
    }
    let root = f.cas.checked(&f.request.targets[1], &mut budget)?;
    let exponent = f.cas.state.expression(root, &mut budget)?.operands[1];
    let index = f
        .cas
        .state
        .indices
        .peek(&exponent)
        .copied()
        .ok_or("index missing")?;
    let crate::graph::Vertex::Expression(value) = &mut f.cas.state.graph[index] else {
        return Err("exponent".into());
    };
    value.operator = Operator::Rational(Rational::from_ratio(1, 3, &mut ledger()?)?);
    let error = f
        .cas
        .check_lc_root(&f.request, &certificate, &mut ledger()?)
        .err()
        .ok_or("modified exponent accepted")?;
    assert!(matches!(error.kind, crate::FaultKind::Invalid(_)));
    assert_eq!(f.cas.retained_judgment_count(), 0);
    Ok(())
}

/// Literal full lifecycle event lists, Work and byte neighbours preserve original caller usage.
/// ´test:unit:lc-root-registered-boundaries´
/// ´claim:cas:lc-root-registered-boundaries´
#[test]
fn lc_root_registered_boundaries() -> TestResult {
    let mut f = fixture()?;
    assert_eq!(f.cas.counts().payload_bytes, 11_981);
    let mut build = ledger()?;
    let (result, build_rows) =
        crate::testing::work_trace::measured(|| f.cas.construct_lc_root(&f.request, &mut build))?;
    let receipt = result?;
    assert_eq!(f.cas.retained_judgment_bytes(), 8110);
    let certificate = receipt.certificate(&f.cas, &mut ledger()?)?;
    let mut receiver = fixture()?;
    let mut replay = ledger()?;
    let (result, replay_rows) = crate::testing::work_trace::measured(|| {
        receiver
            .cas
            .check_lc_root(&receiver.request, &certificate, &mut replay)
    })?;
    result?;
    assert_eq!(receiver.cas.retained_judgment_bytes(), 8086);
    assert_eq!(
        (build.usage().work, replay.usage().work),
        (150_865, 165_002)
    );
    let events = |rows: Vec<crate::testing::work_trace::Row>| {
        rows.into_iter()
            .map(|row| (row.location, row.work))
            .collect::<Vec<_>>()
    };
    let expected = |rows: &[(&str, u64)]| {
        rows.iter()
            .map(|(name, work)| ((*name).to_owned(), *work))
            .collect::<Vec<_>>()
    };
    assert_eq!(
        events(build_rows),
        expected(&[
            ("LC root family checker", 102),
            ("LC root judgment publication", 7039),
            ("proof transaction", 257),
            ("publication", 8),
            ("rational encoding", 128),
            ("typed witness DAG", 137_965),
            ("typed witness record", 5366),
        ])
    );
    assert_eq!(
        events(replay_rows),
        expected(&[
            ("LC root family checker", 7138),
            ("LC root judgment publication", 7039),
            ("proof transaction", 257),
            ("publication", 8),
            ("rational encoding", 128),
            ("typed witness DAG", 137_965),
            ("typed witness record", 5366),
            ("witness decoding", 7101),
        ])
    );
    // G=11_981, checkpoint=5*64, request=504, wire=13_794+24, receipt=32.
    // Transfer: candidate888 + 2*7038 key buffers + 16 Arc counts + 24 Vec + 16 Arc.
    // Append: retained8110 + (18*4+24) dependency buffer; compare both peaks.
    // Replay retains the supplied 7036+24 bytes and reserves one fewer binder handle (24).
    let build_bytes = minimum_staged(&certificate, false)?;
    let replay_bytes = minimum_staged(&certificate, true)?;
    assert_eq!((build_bytes, replay_bytes), (41_811, 48_847));
    boundaries(&certificate, 0, 150_865, build_bytes)?;
    // The receiving service reserves this getter, not a separately copied buffer.
    assert_eq!(certificate.retained_bytes(), 7036 + 24);
    assert_eq!(
        build_bytes + certificate.retained_bytes() - size_of::<Handle>() as u64,
        replay_bytes
    );
    boundaries(&certificate, 1, 165_002, replay_bytes)?;
    rollback()?;
    shared_ledger()?;
    Ok(())
}

/// Find the exact staged boundary independently of the checked documentation figure.
fn minimum_staged(certificate: &Certificate, replay: bool) -> TestResult<u64> {
    let mut lower = 0_u64;
    let mut upper = 60_000_u64;
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let mut f = fixture()?;
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: middle,
            ..Limits::default()
        })?;
        let result = if replay {
            f.cas.check_lc_root(&f.request, certificate, &mut budget)
        } else {
            f.cas.construct_lc_root(&f.request, &mut budget)
        };
        match result {
            Ok(_) => upper = middle,
            Err(error)
                if matches!(
                    error.kind,
                    crate::FaultKind::Exhausted {
                        budget: BudgetKind::StagedPayloadBytes,
                        ..
                    }
                ) =>
            {
                lower = middle + 1;
            }
            Err(error) => return Err(error.into()),
        }
    }
    Ok(upper)
}

/// Fresh attempts preserve the caller prefix and publish only at the exact admitted boundary.
fn boundaries(certificate: &Certificate, mode: usize, work: u64, bytes: u64) -> TestResult {
    for (kind, exact) in [
        (BudgetKind::Work, work),
        (BudgetKind::StagedPayloadBytes, bytes),
    ] {
        for admitted in [false, true] {
            let mut f = fixture()?;
            let before = f.cas.canonical_snapshot(&mut ledger()?)?;
            let limit = exact - u64::from(!admitted);
            let limits = if kind == BudgetKind::Work {
                Limits {
                    work: limit + 7,
                    ..Limits::default()
                }
            } else {
                Limits {
                    staged_payload_bytes: limit + 37,
                    ..Limits::default()
                }
            };
            let mut budget = Budget::new(limits)?;
            budget.work(7, AT)?;
            let result = budget.with_retained_payload(37, AT, |budget| {
                if mode == 0 {
                    f.cas.construct_lc_root(&f.request, budget)
                } else {
                    f.cas.check_lc_root(&f.request, certificate, budget)
                }
            });
            if admitted {
                assert_eq!(result?.request(&f.cas, &mut ledger()?)?, &f.request);
                assert_eq!(budget.usage().work, work + 7);
                assert_eq!(f.cas.retained_judgment_count(), 1);
            } else {
                let error = result.err().ok_or("one-below accepted")?;
                assert!(
                    matches!(error.kind, crate::FaultKind::Exhausted { budget: actual, .. } if actual == kind)
                );
                assert!(budget.usage().work > 7);
                assert_eq!(f.cas.retained_judgment_count(), 0);
                assert_eq!(f.cas.canonical_snapshot(&mut ledger()?)?, before);
            }
            if kind == BudgetKind::StagedPayloadBytes {
                assert_eq!(budget.limits().staged_payload_bytes, limit + 37);
            }
        }
    }
    Ok(())
}

/// A later enclosing refusal invalidates a returned inner receipt without refunding its Work.
fn rollback() -> TestResult {
    let mut f = fixture()?;
    let request = f.request.clone();
    let before = f.cas.canonical_snapshot(&mut ledger()?)?;
    let counts = f.cas.counts();
    let refusal = Fault::invalid(InvalidCode::Policy, AT);
    let mut receipt = None;
    let mut budget = ledger()?;
    let result: Result<(), Fault> = f.cas.transaction(&mut budget, |cas, budget| {
        receipt = Some(cas.construct_lc_root(&request, budget)?);
        Err(refusal.clone())
    });
    assert_eq!(result, Err(refusal));
    assert!(budget.usage().work > 7);
    assert_eq!(f.cas.counts(), counts);
    assert_eq!(f.cas.canonical_snapshot(&mut ledger()?)?, before);
    assert!(
        receipt
            .ok_or("no completed inner receipt")?
            .request(&f.cas, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// A pre-existing caller registration grows once when another root judgment is published.
fn shared_ledger() -> TestResult {
    let mut f = fixture()?;
    let mut budget = ledger()?;
    f.cas.construct_lc_root(&f.request, &mut budget)?;
    crate::decision_kernel::cache::retained(&f.cas, &mut budget, |_| Ok(()))?;
    let old = f.cas.retained_judgment_bytes();
    assert_eq!(budget.checked_records.bytes, old + 128);
    let mut another = f.request.clone();
    another.positions[0] = 3;
    f.cas.construct_lc_root(&another, &mut budget)?;
    assert_eq!(f.cas.retained_judgment_count(), 2);
    assert!(f.cas.retained_judgment_bytes() > old);
    assert_eq!(
        budget.checked_records.bytes,
        f.cas.retained_judgment_bytes() + 128
    );
    Ok(())
}

/// The receiving reader pays for the declared handles before resolving any index.
#[test]
fn lc_root_direct_decode_boundaries() -> TestResult {
    use super::super::wire;

    let mut f = fixture()?;
    let scope = wire::scope_prepaid(&f.cas, &f.request, &mut ledger()?, "root")?;
    let bytes = wire::encode(&proposed(&f)?, &scope, &mut ledger()?)?;
    golden(&bytes);
    let before = f.cas.canonical_snapshot(&mut ledger()?)?;
    let attempt = |input: &[u8], work, staged_payload_bytes, spent, accepted| -> TestResult {
        let mut budget = Budget::new(Limits {
            work,
            staged_payload_bytes,
            matrix_entries: 9,
            ..Limits::default()
        })?;
        budget.work(7, AT)?;
        let result = wire::decode(&f.request, &scope, input, &mut budget);
        assert_eq!(budget.usage().work, spent);
        assert_eq!(result.is_ok(), accepted);
        Ok(())
    };
    let mut changed = bytes.clone();
    changed[60] ^= 1;
    attempt(&changed, 7108, 272, 6960, false)?;
    let mut oversized = bytes.clone();
    oversized[6897..6901].copy_from_slice(&10_u32.to_le_bytes());
    attempt(&oversized, 7108, 296, 6964, false)?;
    attempt(&bytes[..6936], 7108, 272, 6964, false)?;
    attempt(&bytes, 7108, 271, 6964, false)?;
    attempt(&bytes, 6972, 272, 6964, false)?;
    attempt(&bytes, 6973, 272, 6973, false)?;
    let mut missing = bytes.clone();
    missing[6901..6905].copy_from_slice(&u32::MAX.to_le_bytes());
    attempt(&missing, 7108, 272, 6977, false)?;
    attempt(&bytes[..6937], 7108, 272, 7009, false)?;
    let mut trailing = bytes.clone();
    trailing.push(0);
    attempt(&trailing, 7108, 272, 7108, false)?;
    attempt(&bytes, 7107, 272, 7107, false)?;
    attempt(&bytes, 7108, 272, 7108, true)?;

    let mut empty = bytes.clone();
    empty[6897..6901].fill(0);
    empty.drain(6901..6937);
    attempt(&empty, 7108, 56, 7063, true)?;
    let mut repeated = bytes.clone();
    repeated[6905..6909].copy_from_slice(&1_u32.to_le_bytes());
    let mut reordered = bytes;
    reordered[6901..6909].rotate_left(4);
    for input in [empty, repeated, reordered] {
        let certificate = Certificate::from_bytes(&input, &mut ledger()?)?;
        assert!(
            f.cas
                .check_lc_root(&f.request, &certificate, &mut ledger()?)
                .is_err()
        );
        assert_eq!(f.cas.canonical_snapshot(&mut ledger()?)?, before);
    }
    Ok(())
}

/// New wrapper bytes are fixed independently of the existing original-syntax grammar.
fn golden(bytes: &[u8]) {
    assert_eq!(bytes.len(), 7036);
    assert_eq!(&bytes[..8], b"NRZLCR01");
    assert_eq!(&bytes[8..12], &28_u32.to_le_bytes());
    assert_eq!(&bytes[12..40], b"lc-positive-root-composition");
    assert_eq!(&bytes[40..48], &1_u64.to_le_bytes());
    assert_eq!(&bytes[48..52], &6845_u32.to_le_bytes());
    assert_eq!(&bytes[52..60], &1_u64.to_le_bytes());
    assert_eq!(&bytes[6897..6901], &9_u32.to_le_bytes());
    for (slot, expected) in [1_u32, 2, 3, 8, 9, 10, 11, 12, 13].into_iter().enumerate() {
        assert_eq!(
            &bytes[6901 + 4 * slot..6905 + 4 * slot],
            &expected.to_le_bytes()
        );
    }
    assert_eq!(
        &bytes[6937..],
        &[
            0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 7, 0, 7, 0, 1, 3, 0, 3, 0, 1, 7, 1, 0, 0, 0, 7,
            2, 0, 0, 1, 7, 3, 8, 2, 1, 7, 0, 7, 1, 1, 8, 3, 7, 4, 1, 9, 3, 9, 2, 1, 7, 5, 0, 0, 0,
            3, 0, 0, 0, 0, 4, 0, 6, 0, 2, 0, 0, 7, 2, 1, 4, 0, 4, 0, 1, 7, 3, 7, 4, 1, 5, 0, 5, 0,
            1, 7, 5, 0, 1, 2, 3, 0, 1, 2, 3, 4,
        ]
    );
}

/// Unknown versions and malformed framing cannot bypass the typed registered checker.
fn framing(f: &mut Fixture, scope: &[u8]) -> TestResult {
    let original = super::super::wire::encode(&proposed(f)?, scope, &mut ledger()?)?;
    let count_at = original
        .windows(scope.len())
        .position(|window| window == scope)
        .ok_or("scope absent from wire")?
        + scope.len();
    let mut oversized = original.clone();
    oversized[count_at..count_at + 4].copy_from_slice(&u32::MAX.to_le_bytes());
    let oversized = Certificate::from_bytes(&oversized, &mut ledger()?)?;
    let error = f
        .cas
        .check_lc_root(&f.request, &oversized, &mut ledger()?)
        .expect_err("oversized binder count accepted");
    assert!(matches!(
        error.kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::MatrixEntries,
            ..
        }
    ));
    for offset in [40, 52] {
        let mut changed = original.clone();
        changed[offset] = 2;
        let certificate = Certificate::from_bytes(&changed, &mut ledger()?)?;
        let error = f
            .cas
            .check_lc_root(&f.request, &certificate, &mut ledger()?)
            .err()
            .ok_or("unknown version accepted")?;
        assert_eq!(
            error.kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedVersion)
        );
    }
    let mut trailing = original;
    trailing.push(0);
    let certificate = Certificate::from_bytes(&trailing, &mut ledger()?)?;
    assert!(
        f.cas
            .check_lc_root(&f.request, &certificate, &mut ledger()?)
            .is_err()
    );
    assert_eq!(f.cas.retained_judgment_count(), 0);
    Ok(())
}

/// Observe root event identity, units and explicit incomplete refused prefixes.
/// ´test:unit:lc-root-realization-schema´
/// ´claim:cas:lc-root-realization-schema´
#[expect(
    clippy::too_many_lines,
    reason = "the focused subscriber and its event-field assertions share one control"
)]
#[test]
fn lc_root_realization_schema() -> TestResult {
    use std::collections::BTreeMap;
    use std::sync::{Arc, Mutex};
    use tracing::field::{Field, Visit};
    use tracing::span::{Attributes, Id, Record};
    use tracing::subscriber::Interest;
    use tracing::{Event, Metadata, Subscriber};

    #[derive(Debug, Default)]
    struct Fields(BTreeMap<String, String>);

    impl Visit for Fields {
        fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
            self.0.insert(field.name().to_owned(), format!("{value:?}"));
        }
    }

    #[derive(Debug)]
    struct Seen {
        name: String,
        fields: Fields,
    }

    struct RootSubscriber(Arc<Mutex<Vec<Seen>>>);

    impl Subscriber for RootSubscriber {
        fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
            if metadata.target() == "nrz::work"
                && (metadata.name().starts_with("nrz.root.")
                    || metadata.name().starts_with("nrz.cache."))
            {
                Interest::sometimes()
            } else {
                Interest::never()
            }
        }

        fn enabled(&self, metadata: &Metadata<'_>) -> bool {
            metadata.target() == "nrz::work"
                && (metadata.name().starts_with("nrz.root.")
                    || metadata.name().starts_with("nrz.cache."))
        }

        fn new_span(&self, _attributes: &Attributes<'_>) -> Id {
            Id::from_u64(1)
        }

        fn record(&self, _span: &Id, _values: &Record<'_>) {}

        fn record_follows_from(&self, _span: &Id, _follows: &Id) {}

        fn event(&self, event: &Event<'_>) {
            let mut fields = Fields::default();
            event.record(&mut fields);
            self.0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .push(Seen {
                    name: event.metadata().name().to_owned(),
                    fields,
                });
        }

        fn enter(&self, _span: &Id) {}

        fn exit(&self, _span: &Id) {}
    }

    let seen = Arc::new(Mutex::new(Vec::new()));
    let observer = RootSubscriber(Arc::clone(&seen));
    let _guard = crate::testing::work_trace::dispatcher_guard();
    tracing::subscriber::with_default(observer, || -> TestResult {
        let mut primed = fixture()?;
        let mut prime_limit = Budget::new(Limits {
            vertices: 1,
            ..Limits::default()
        })?;
        assert!(
            primed
                .cas
                .construct_lc_root(&primed.request, &mut prime_limit)
                .is_err()
        );
        tracing::callsite::rebuild_interest_cache();
        seen.lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clear();
        let mut bounded = Budget::new(Limits {
            vertices: 1,
            ..Limits::default()
        })?;
        let mut measured = fixture()?;
        let refusal = measured
            .cas
            .construct_lc_root(&measured.request, &mut bounded)
            .expect_err("vertex limit accepted");
        assert!(
            matches!(
                refusal.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Vertices,
                    ..
                }
            ),
            "{refusal:?}"
        );
        assert_eq!(bounded.usage().work, 1);
        let mut source = fixture()?;
        let receipt = source
            .cas
            .construct_lc_root(&source.request, &mut ledger()?)?;
        let certificate = receipt.certificate(&source.cas, &mut ledger()?)?;
        let mut receiver = fixture()?;
        receiver
            .cas
            .check_lc_root(&receiver.request, &certificate, &mut ledger()?)?;
        let malformed = Certificate::from_bytes(&[0], &mut ledger()?)?;
        assert!(
            receiver
                .cas
                .check_lc_root(&receiver.request, &malformed, &mut ledger()?)
                .is_err()
        );
        let mut indexed = fixture()?;
        let mut session = crate::exact_cache::ExactCacheSession::new();
        let mut warm = crate::exact_cache::ExactWarmIndex::new();
        indexed.cas.construct_lc_root_indexed_with_warm(
            &mut session,
            &mut warm,
            &indexed.request,
            &mut ledger()?,
        )?;
        indexed.cas.construct_lc_root_indexed_with_warm(
            &mut session,
            &mut warm,
            &indexed.request,
            &mut ledger()?,
        )?;
        let mut refused = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        assert!(
            indexed
                .cas
                .construct_lc_root_indexed_with_warm(
                    &mut session,
                    &mut warm,
                    &indexed.request,
                    &mut refused
                )
                .is_err()
        );
        let originals = crate::wire_build::measure_originals(
            &indexed.cas,
            indexed.request.handles(),
            2,
            &mut ledger()?,
        )?;
        let mut retention_refusal = Budget::new(Limits {
            work: 103,
            ..Limits::default()
        })?;
        let query =
            crate::exact_cache::discover("root", &mut retention_refusal, |_| Ok((originals, 0)))?;
        assert!(query.retain("root", &mut retention_refusal).is_err());
        assert_eq!(retention_refusal.usage().work, 103);
        Ok(())
    })?;
    let seen = seen
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    assert!(!seen.is_empty());
    for event in seen.iter() {
        for field in [
            "family",
            "operation",
            "tariff_revision",
            "action",
            "phase",
            "unit",
            "attempt",
            "count",
            "outcome",
            "complete",
            "loss",
        ] {
            assert!(
                event.fields.0.contains_key(field),
                "{}: {field}",
                event.name
            );
        }
    }
    for unit in [
        "records",
        "references",
        "comparisons",
        "handles",
        "relations",
        "steps",
        "bytes",
        "vertices",
        "edges",
    ] {
        assert!(seen.iter().any(|event| {
            event
                .fields
                .0
                .get("unit")
                .is_some_and(|value| value.contains(unit))
        }));
    }
    for action in [
        "compared-wire-bytes",
        "lookup-comparisons",
        "copied-key-bytes",
        "rollback-releases",
        "scope-records",
        "scope-references",
        "binder-selection",
        "quantifier-candidate",
        "quantifier-prior",
    ] {
        assert!(
            seen.iter().any(|event| {
                event
                    .fields
                    .0
                    .get("action")
                    .is_some_and(|value| value.contains(action))
            }),
            "missing {action}"
        );
    }
    for (name, action) in [
        ("nrz.cache.discovery", "typed-closure"),
        ("nrz.cache.discovery", "tariff"),
        ("nrz.cache.lookup", "candidate-probes"),
        ("nrz.cache.lookup", "statement-comparison"),
        ("nrz.cache.lookup", "reason-selected"),
        ("nrz.cache.retention", "key-copy"),
        ("nrz.cache.retention", "planned-victims"),
        ("nrz.cache.retention", "backing-growth"),
        ("nrz.cache.retention", "committed-victims"),
    ] {
        assert!(
            seen.iter().any(|event| event.name == name
                && event
                    .fields
                    .0
                    .get("action")
                    .is_some_and(|value| value.contains(action))),
            "missing {name}:{action}"
        );
    }
    assert!(seen.iter().any(|event| {
        event.name == "nrz.cache.discovery"
            && event
                .fields
                .0
                .get("outcome")
                .is_some_and(|value| value.contains("refused"))
            && event
                .fields
                .0
                .get("complete")
                .is_some_and(|value| value.contains("false"))
    }));
    assert!(seen.iter().any(|event| {
        event.name == "nrz.cache.retention"
            && event
                .fields
                .0
                .get("action")
                .is_some_and(|value| value.contains("admission"))
            && event
                .fields
                .0
                .get("outcome")
                .is_some_and(|value| value.contains("refused"))
            && event
                .fields
                .0
                .get("complete")
                .is_some_and(|value| value.contains("false"))
    }));
    assert!(seen.iter().any(|event| {
        event.name == "nrz.root.realization"
            && event
                .fields
                .0
                .get("operation")
                .is_some_and(|value| value.contains("construct"))
    }));
    assert!(seen.iter().any(|event| {
        event.name == "nrz.root.wire"
            && event
                .fields
                .0
                .get("action")
                .is_some_and(|value| value.contains("scope-bytes"))
            && event
                .fields
                .0
                .get("operation")
                .is_some_and(|value| value.contains("index"))
    }));
    assert!(seen.iter().any(|event| {
        event
            .fields
            .0
            .get("outcome")
            .is_some_and(|value| value.contains("refused"))
            && event
                .fields
                .0
                .get("complete")
                .is_some_and(|value| value.contains("false"))
    }));
    assert!(
        seen.iter().any(|event| {
            event.name == "nrz.root.measure"
                && event
                    .fields
                    .0
                    .get("outcome")
                    .is_some_and(|value| value.contains("refused"))
                && event
                    .fields
                    .0
                    .get("complete")
                    .is_some_and(|value| value.contains("false"))
                && event
                    .fields
                    .0
                    .get("loss")
                    .is_some_and(|value| value.contains("true"))
        }),
        "measure events: {:?}",
        seen.iter()
            .filter(|event| event.name == "nrz.root.measure")
            .map(|event| &event.fields.0)
            .collect::<Vec<_>>()
    );
    drop(seen);
    Ok(())
}
