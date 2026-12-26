// SPDX-License-Identifier: AGPL-3.0-only
//! Independent original DAGs and receiving-store mutation controls.

use super::*;
use crate::budget::{Budget, Limits};
use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::enclosure::lc_root;
use crate::exact_cache::{ExactCacheSession, ExactWarmIndex, Kind};
use crate::graph::{Draft, ExpressionDraft};
use crate::model::{AtomicSort, Branch, Declaration, Environment, Field, Operator, Sort};
use crate::{Cas, Fault, Handle, Rational, Reference};
use std::sync::Arc;

/// Tests preserve structured production faults without panic conversion.
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// One fixture owns all original syntax; the checker borrows it only after construction.
struct Fixture {
    /// Original graph owner.
    cas: Cas,
    /// Shared declaration header.
    header: Handle,
    /// Complete original conditional request.
    request: lc_root::Request,
}

/// Ordinary original ledger, not a replacement inside a production call.
fn ledger() -> Result<Budget, Fault> {
    Budget::new(Limits::default())
}

/// A shared original closure counts repeated source uses without re-expanding nodes.
#[test]
fn indexed_substitution_original_measure() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
    let root = cas.construct_lc_root(&request.root, &mut ledger()?)?;
    let measured = crate::wire_build::measure_originals(
        &cas,
        request.root.handles().chain(request.handles()),
        2,
        &mut ledger()?,
    )?;
    let proof_bytes = cas.lc_root_wire(&root.judgment, &mut ledger()?)?.len() as u64;
    assert_eq!(
        (
            measured.vertices,
            measured.incidences,
            measured.rational_bits,
            proof_bytes
        ),
        (30, 112, 5, 7_036)
    );
    assert_eq!(1 + measured.remainder(proof_bytes)?, 7_184);
    let mut exact = Budget::new(Limits {
        work: 7_184,
        ..Limits::default()
    })?;
    let query =
        crate::exact_cache::discover("substitution", &mut exact, |_| Ok((measured, proof_bytes)))?;
    assert_eq!(exact.usage().work, 7_184);
    let mut short = Budget::new(Limits {
        work: 7_183,
        ..Limits::default()
    })?;
    assert!(
        crate::exact_cache::discover("substitution", &mut short, |_| {
            Ok((measured, proof_bytes))
        })
        .is_err()
    );
    assert_eq!(short.usage().work, 1);
    let mut retention = Budget::new(Limits {
        work: 7_184,
        ..Limits::default()
    })?;
    query.retain("substitution", &mut retention)?;
    assert_eq!(retention.usage().work, 7_184);
    let mut short_retention = Budget::new(Limits {
        work: 7_183,
        ..Limits::default()
    })?;
    assert!(query.retain("substitution", &mut short_retention).is_err());
    assert_eq!(short_retention.usage().work, 1);
    let mut repeated = request.clone();
    repeated.constraints.push(request.constraints[0].clone());
    let shared = crate::wire_build::measure_originals(
        &cas,
        repeated.root.handles().chain(repeated.handles()),
        2,
        &mut ledger()?,
    )?;
    assert_eq!(shared.vertices, measured.vertices);
    assert_eq!(shared.incidences, measured.incidences + 1);
    assert_eq!(shared.rational_bits, measured.rational_bits);
    Ok(())
}

/// Independent closure enumeration pins both producer tariffs and refused prefixes.
/// ´test:unit:lc-substitution-symbolic-tariff-boundaries´
#[expect(
    clippy::too_many_lines,
    reason = "both tags share one measure and refusal table"
)]
#[test]
fn lc_substitution_symbolic_tariff_boundaries() -> TestResult {
    for tag in [Tag::Box, Tag::MappedCover] {
        let (mut cas, request, root) = source_fixture(tag)?;
        let measure = crate::wire_build::measure_originals(
            &cas,
            request.root.handles().chain(request.handles()),
            2,
            &mut ledger()?,
        )?;
        let proof_bytes = cas.lc_root_wire(&root.judgment, &mut ledger()?)?.len() as u64;
        let construction = 1 + measure.remainder(proof_bytes)?;
        let expected = match tag {
            Tag::Box => ((24, 88, 5), 7_154, 13_363),
            Tag::MappedCover => ((30, 112, 5), 7_184, 13_925),
        };
        assert_eq!(
            (measure.vertices, measure.incidences, measure.rational_bits),
            expected.0
        );
        assert_eq!(construction, expected.1);
        let mut short = Budget::new(Limits {
            work: construction - 1,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut short)
                .is_err()
        );
        assert_eq!(short.usage().work, 1);
        let mut exact = Budget::new(Limits {
            work: construction,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut exact)
                .is_err()
        );
        assert_eq!(exact.usage().work, construction);
        let mut full = ledger()?;
        let receipt = cas.construct_lc_source_substitution(&request, &root, &mut full)?;
        let certificate = Certificate::from_bytes(&receipt.wire, &mut ledger()?)?;
        let replay = 1 + measure.remainder(receipt.wire.len() as u64)?;
        assert_eq!(replay, expected.2);
        let mut replay_short = Budget::new(Limits {
            work: replay - 1,
            ..Limits::default()
        })?;
        assert!(
            cas.check_lc_source_substitution(&request, &certificate, &mut replay_short)
                .is_err()
        );
        assert_eq!(replay_short.usage().work, 1);
        let mut replay_exact = Budget::new(Limits {
            work: replay,
            ..Limits::default()
        })?;
        assert!(
            cas.check_lc_source_substitution(&request, &certificate, &mut replay_exact)
                .is_err()
        );
        assert_eq!(replay_exact.usage().work, replay);
        let mut prior = Budget::new(Limits {
            work: construction + 6,
            ..Limits::default()
        })?;
        prior.work(7, AT)?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut prior)
                .is_err()
        );
        assert_eq!(prior.usage().work, 8);
        let mut witness = Budget::new(Limits {
            witness_bytes: receipt.wire.len() as u64 - 1,
            ..Limits::default()
        })?;
        assert!(
            cas.check_lc_source_substitution(&request, &certificate, &mut witness)
                .is_err()
        );
        assert_eq!(witness.usage().work, 1);
        let mut entries = Budget::new(Limits {
            matrix_entries: 0,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut entries)
                .is_err()
        );
        assert_eq!(entries.usage().work, 1);
        let malformed = Certificate::from_bytes(&[0], &mut ledger()?)?;
        let intake = 1 + measure.remainder(1)?;
        let mut malformed_exact = Budget::new(Limits {
            work: intake,
            ..Limits::default()
        })?;
        let refusal = cas
            .check_lc_source_substitution(&request, &malformed, &mut malformed_exact)
            .expect_err("one-byte wire accepted");
        assert!(matches!(
            refusal.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(malformed_exact.usage().work, intake);
        let mut malformed_short = Budget::new(Limits {
            work: intake - 1,
            ..Limits::default()
        })?;
        let refusal = cas
            .check_lc_source_substitution(&request, &malformed, &mut malformed_short)
            .expect_err("short one-byte intake accepted");
        assert!(matches!(
            refusal.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(malformed_short.usage().work, 1);
        let mut malformed_full = ledger()?;
        assert!(
            matches!(cas.check_lc_source_substitution(&request, &malformed, &mut malformed_full), Err(error)
            if matches!(error.kind, crate::FaultKind::Invalid(_)))
        );
        let slots = request.sources.capacity()
            + request.constraints.capacity()
            + request.substitution.capacity()
            + request.root.inputs.capacity()
            + request.root.constraints.capacity();
        let reserved = cas.counts().payload_bytes
            + size_of::<Request>() as u64
            + (slots * size_of::<Handle>()) as u64;
        let mut scratch = Budget::new(Limits {
            staged_payload_bytes: reserved,
            ..Limits::default()
        })?;
        let refusal = cas
            .construct_lc_source_substitution(&request, &root, &mut scratch)
            .expect_err("measurement storage limit accepted");
        assert!(matches!(
            refusal.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        assert_eq!(scratch.usage().work, 1);
    }
    Ok(())
}

/// A refused measure reports an incomplete observation without a diagnostic count pin.
/// ´test:unit:lc-substitution-refused-measure-observation´
#[expect(
    clippy::too_many_lines,
    reason = "each early acquisition refusal must emit the same schema"
)]
#[test]
fn lc_substitution_refused_measure_observation() -> TestResult {
    use std::collections::BTreeMap;
    use std::sync::atomic::{AtomicBool, Ordering};
    use tracing::field::{Field, Visit};
    use tracing::span::{Attributes, Id, Record};
    use tracing::subscriber::Interest;
    use tracing::{Event, Metadata, Subscriber};

    struct Fields(BTreeMap<String, String>);
    impl Visit for Fields {
        fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
            self.0.insert(field.name().to_owned(), format!("{value:?}"));
        }
    }
    struct MeasureSubscriber(Arc<AtomicBool>);
    impl Subscriber for MeasureSubscriber {
        fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
            if metadata.target() == "nrz::work" && metadata.name() == "nrz.substitution.measure" {
                Interest::sometimes()
            } else {
                Interest::never()
            }
        }
        fn enabled(&self, metadata: &Metadata<'_>) -> bool {
            metadata.target() == "nrz::work" && metadata.name() == "nrz.substitution.measure"
        }
        fn new_span(&self, _: &Attributes<'_>) -> Id {
            Id::from_u64(1)
        }
        fn record(&self, _: &Id, _: &Record<'_>) {}
        fn record_follows_from(&self, _: &Id, _: &Id) {}
        fn event(&self, event: &Event<'_>) {
            let mut fields = Fields(BTreeMap::new());
            event.record(&mut fields);
            if fields
                .0
                .get("outcome")
                .is_some_and(|value| value.contains("refused"))
                && fields
                    .0
                    .get("complete")
                    .is_some_and(|value| value.contains("false"))
                && fields
                    .0
                    .get("loss")
                    .is_some_and(|value| value.contains("true"))
            {
                self.0.store(true, Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &Id) {}
        fn exit(&self, _: &Id) {}
    }
    let (mut cas, request, root) = source_fixture(Tag::Box)?;
    let _guard = crate::testing::work_trace::dispatcher_guard();
    let seen = Arc::new(AtomicBool::new(false));
    tracing::subscriber::with_default(MeasureSubscriber(Arc::clone(&seen)), || -> TestResult {
        let mut priming = Budget::new(Limits {
            vertices: 1,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut priming)
                .is_err()
        );
        tracing::callsite::rebuild_interest_cache();
        seen.store(false, Ordering::Relaxed);
        let mut budget = Budget::new(Limits {
            vertices: 1,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut budget)
                .is_err()
        );
        assert_eq!(budget.usage().work, 1);
        assert!(seen.load(Ordering::Relaxed));
        seen.store(false, Ordering::Relaxed);
        let mut entries = Budget::new(Limits {
            matrix_entries: 0,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut entries)
                .is_err()
        );
        assert_eq!(entries.usage().work, 1);
        assert!(seen.load(Ordering::Relaxed));
        seen.store(false, Ordering::Relaxed);
        let mut changed = request.clone();
        changed.root.positions.swap(0, 1);
        assert!(
            cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
                .is_err()
        );
        assert!(seen.load(Ordering::Relaxed));
        seen.store(false, Ordering::Relaxed);
        let foreign = source_fixture(Tag::Box)?.2;
        assert!(
            cas.construct_lc_source_substitution(&request, &foreign, &mut ledger()?)
                .is_err()
        );
        assert!(seen.load(Ordering::Relaxed));
        seen.store(false, Ordering::Relaxed);
        let malformed = Certificate::from_bytes(&[0], &mut ledger()?)?;
        let mut witness = Budget::new(Limits {
            witness_bytes: 0,
            ..Limits::default()
        })?;
        assert!(
            cas.check_lc_source_substitution(&request, &malformed, &mut witness)
                .is_err()
        );
        assert_eq!(witness.usage().work, 1);
        assert!(seen.load(Ordering::Relaxed));
        Ok(())
    })?;
    assert!(seen.load(Ordering::Relaxed));
    Ok(())
}

/// Shared operands are visited by occurrence, while acquisition counts each node once.
/// ´test:unit:lc-substitution-shared-source-observation´
#[expect(
    clippy::too_many_lines,
    reason = "the shared chain and its observer form one control"
)]
#[test]
fn lc_substitution_shared_source_observation() -> TestResult {
    use std::collections::BTreeMap;
    use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
    use tracing::field::{Field, Visit};
    use tracing::span::{Attributes, Id, Record};
    use tracing::subscriber::Interest;
    use tracing::{Event, Metadata, Subscriber};

    struct Fields(BTreeMap<String, String>);
    impl Visit for Fields {
        fn record_debug(&mut self, field: &Field, value: &dyn std::fmt::Debug) {
            self.0.insert(field.name().to_owned(), format!("{value:?}"));
        }
    }
    struct SourceSubscriber(Arc<AtomicU64>, Arc<AtomicBool>);
    impl Subscriber for SourceSubscriber {
        fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
            if self.enabled(metadata) {
                Interest::sometimes()
            } else {
                Interest::never()
            }
        }
        fn enabled(&self, metadata: &Metadata<'_>) -> bool {
            metadata.target() == "nrz::work" && metadata.name() == "nrz.substitution.validation"
        }
        fn new_span(&self, _: &Attributes<'_>) -> Id {
            Id::from_u64(1)
        }
        fn record(&self, _: &Id, _: &Record<'_>) {}
        fn record_follows_from(&self, _: &Id, _: &Id) {}
        fn event(&self, event: &Event<'_>) {
            let mut fields = Fields(BTreeMap::new());
            event.record(&mut fields);
            if fields
                .0
                .get("action")
                .is_some_and(|value| value.contains("source-occurrence"))
                && let Some(count) = fields
                    .0
                    .get("count")
                    .and_then(|value| value.parse::<u64>().ok())
            {
                self.0.store(count, Ordering::Relaxed);
                if fields
                    .0
                    .get("outcome")
                    .is_some_and(|value| value.contains("refused"))
                    && fields
                        .0
                        .get("complete")
                        .is_some_and(|value| value == "false")
                    && fields.0.get("loss").is_some_and(|value| value == "false")
                {
                    self.1.store(true, Ordering::Relaxed);
                }
            }
        }
        fn enter(&self, _: &Id) {}
        fn exit(&self, _: &Id) {}
    }

    let (mut cas, mut request) = source_request_fixture(Tag::MappedCover)?;
    let context_id = cas.checked(&request.context, &mut ledger()?)?;
    let header = cas.handle(cas.state.context(context_id, &mut ledger()?)?.header_id);
    let mut shared = request.substitution[1].clone();
    for _ in 0..5 {
        shared = term(
            &mut cas,
            &header,
            Operator::Add,
            real(),
            &[shared.clone(), shared],
        )?;
    }
    request.substitution[1] = shared.clone();
    request.substitution[3] = shared.clone();
    request.targets = mapped_targets(&mut cas, &header, &shared, &request.root.inputs[2])?;
    let unfolded = cas
        .state
        .expression(cas.checked(&shared, &mut ledger()?)?, &mut ledger()?)?
        .unfolded;
    let measured = crate::wire_build::measure_originals(
        &cas,
        request.root.handles().chain(request.handles()),
        2,
        &mut ledger()?,
    )?;
    assert!(unfolded > measured.vertices);
    let mut plain = ledger()?;
    crate::testing::work_trace::without_observation(|| {
        check::verify_originals_prepaid(&cas, &request, &mut plain)
    })?;
    let _guard = crate::testing::work_trace::dispatcher_guard();
    let mut priming = ledger()?;
    check::verify_originals_prepaid(&cas, &request, &mut priming)?;
    let seen = Arc::new(AtomicU64::new(0));
    let refused = Arc::new(AtomicBool::new(false));
    let mut watched = ledger()?;
    tracing::subscriber::with_default(
        SourceSubscriber(Arc::clone(&seen), Arc::clone(&refused)),
        || {
            tracing::callsite::rebuild_interest_cache();
            check::verify_originals_prepaid(&cas, &request, &mut watched)?;
            let mut invalid = request.clone();
            invalid.targets[3] = invalid.targets[2].clone();
            assert!(check::verify_originals_prepaid(&cas, &invalid, &mut ledger()?).is_err());
            Ok::<(), Fault>(())
        },
    )?;
    assert!(seen.load(Ordering::Relaxed) > measured.vertices);
    assert!(refused.load(Ordering::Relaxed));
    assert_eq!(plain.usage(), watched.usage());
    let next_unfolded = 1 + 2 * unfolded;
    let next = Draft::Expression(ExpressionDraft {
        space: None,
        operator: Operator::Add,
        sort: real(),
        header: Reference::Existing(header),
        scope: Vec::new(),
        binding: None,
        operands: vec![
            Reference::Existing(shared.clone()),
            Reference::Existing(shared),
        ],
    });
    let mut below = Budget::new(Limits {
        peak_expression_size: next_unfolded - 1,
        ..Limits::default()
    })?;
    assert!(
        matches!(cas.admit(std::slice::from_ref(&next), &mut below), Err(error)
        if matches!(error.kind, crate::FaultKind::Exhausted { budget: crate::budget::BudgetKind::PeakExpressionSize, .. }))
    );
    let mut exact = Budget::new(Limits {
        peak_expression_size: next_unfolded,
        ..Limits::default()
    })?;
    assert_eq!(cas.admit(&[next], &mut exact)?.len(), 1);
    Ok(())
}

type ObservationRoutes = (
    Vec<crate::budget::BudgetUsage>,
    Vec<Vec<crate::exact_cache::ProbeRecord>>,
    Vec<Certificate>,
    Vec<(crate::graph::GraphCounts, usize, usize)>,
);

/// Exercise both cache hit tiers, ordinary construction and fresh replay.
#[expect(
    clippy::too_many_lines,
    reason = "the compared routes share one observer sample"
)]
fn observation_routes() -> TestResult<ObservationRoutes> {
    let mut work = Vec::new();
    let mut probes = Vec::new();
    let mut certificates = Vec::new();
    let mut states = Vec::new();
    let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::new();
    let mut budget = ledger()?;
    let root = cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut budget,
    )?;
    work.push(budget.usage());
    probes.push(
        root.probe_receipt()
            .ok_or("root probes")?
            .iter()
            .copied()
            .collect(),
    );
    states.push((cas.counts(), session.len(), warm.len()));
    let mut budget = ledger()?;
    let cold = cas.construct_lc_source_substitution_indexed_with_warm(
        &mut session,
        &mut warm,
        &request,
        &root,
        &mut budget,
    )?;
    work.push(budget.usage());
    states.push((cas.counts(), session.len(), warm.len()));
    probes.push(
        cold.probe_receipt()
            .ok_or("cold probes")?
            .iter()
            .copied()
            .collect(),
    );
    let mut budget = ledger()?;
    let warm_hit = cas.construct_lc_source_substitution_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request,
        &root,
        &mut budget,
    )?;
    work.push(budget.usage());
    states.push((cas.counts(), session.len(), warm.len()));
    probes.push(
        warm_hit
            .probe_receipt()
            .ok_or("warm probes")?
            .iter()
            .copied()
            .collect(),
    );
    let mut budget = ledger()?;
    let session_hit =
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut budget)?;
    work.push(budget.usage());
    states.push((cas.counts(), session.len(), warm.len()));
    probes.push(
        session_hit
            .probe_receipt()
            .ok_or("session probes")?
            .iter()
            .copied()
            .collect(),
    );
    for unrelated in [false, true] {
        let (mut source, request, root) = source_fixture(Tag::MappedCover)?;
        if unrelated {
            let other = lc_root::Request {
                positions: [3, request.root.positions[1]],
                ..request.root.clone()
            };
            source.construct_lc_root_indexed(
                &mut ExactCacheSession::new(),
                &other,
                &mut ledger()?,
            )?;
            assert_eq!(source.retained_judgment_count(), 2);
        }
        let mut budget = ledger()?;
        let ordinary = source.construct_lc_source_substitution(&request, &root, &mut budget)?;
        work.push(budget.usage());
        states.push((source.counts(), 0, 0));
        assert_eq!(ordinary.request(&source, &mut ledger()?)?, &request);
        let foreign = Cas::new(Limits::default())?;
        assert!(
            ordinary
                .authenticated_transcript_byte_len(&foreign, &mut ledger()?)
                .is_err()
        );
        let certificate = ordinary.certificate(&source, &mut ledger()?)?;
        assert_eq!(
            ordinary.authenticated_transcript_byte_len(&source, &mut ledger()?)?,
            u64::try_from(certificate.to_bytes(&mut ledger()?)?.len())?
        );
        certificates.push(certificate.clone());
        let (mut receiver, expected) = source_request_fixture(Tag::MappedCover)?;
        if unrelated {
            let other = lc_root::Request {
                positions: [3, expected.root.positions[1]],
                ..expected.root.clone()
            };
            receiver.construct_lc_root_indexed(
                &mut ExactCacheSession::new(),
                &other,
                &mut ledger()?,
            )?;
            assert!(receiver.retained_judgment_count() > 0);
        }
        let mut budget = ledger()?;
        let replay = receiver.check_lc_source_substitution(&expected, &certificate, &mut budget)?;
        work.push(budget.usage());
        states.push((receiver.counts(), 0, 0));
        assert_eq!(replay.request(&receiver, &mut ledger()?)?, &expected);
        certificates.push(replay.certificate(&receiver, &mut ledger()?)?);
    }
    Ok((work, probes, certificates, states))
}

/// Mirrored observation leaves the route receipts and Work unchanged.
#[test]
fn indexed_cache_observer_equivalence() -> TestResult {
    use std::sync::atomic::{AtomicBool, Ordering};
    use tracing::metadata::Metadata;
    use tracing::span::{Attributes, Id, Record};
    use tracing::subscriber::Interest;
    use tracing::{Event, Subscriber};

    struct CacheSubscriber(Arc<AtomicBool>, Arc<AtomicBool>);
    impl Subscriber for CacheSubscriber {
        fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
            if self.enabled(metadata) {
                Interest::sometimes()
            } else {
                Interest::never()
            }
        }
        fn enabled(&self, metadata: &Metadata<'_>) -> bool {
            metadata.target() == "nrz::work"
                && (metadata.name().starts_with("nrz.cache.")
                    || metadata.name().starts_with("nrz.root.")
                    || metadata.name().starts_with("nrz.substitution."))
        }
        fn new_span(&self, _: &Attributes<'_>) -> Id {
            Id::from_u64(1)
        }
        fn record(&self, _: &Id, _: &Record<'_>) {}
        fn record_follows_from(&self, _: &Id, _: &Id) {}
        fn event(&self, event: &Event<'_>) {
            if event.metadata().name().starts_with("nrz.cache.") {
                self.0.store(true, Ordering::Relaxed);
            }
            if event.metadata().name().starts_with("nrz.substitution.") {
                self.1.store(true, Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &Id) {}
        fn exit(&self, _: &Id) {}
    }
    let plain_result = crate::testing::work_trace::without_observation(observation_routes)?;
    let seen = Arc::new(AtomicBool::new(false));
    let substitution_seen = Arc::new(AtomicBool::new(false));
    let _guard = crate::testing::work_trace::dispatcher_guard();
    let watched_result = tracing::subscriber::with_default(
        CacheSubscriber(Arc::clone(&seen), Arc::clone(&substitution_seen)),
        || -> TestResult<_> {
            tracing::callsite::rebuild_interest_cache();
            observation_routes()
        },
    )?;
    assert!(seen.load(Ordering::Relaxed));
    assert!(substitution_seen.load(Ordering::Relaxed));
    assert_eq!(plain_result.0[4..6], plain_result.0[6..8]);
    assert_eq!(plain_result, watched_result);
    Ok(())
}

/// A session hit pays one reached warm retention after discovery.
#[test]
fn indexed_session_hit_promotes_to_warm() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut ledger()?)?;
    let mut warm = ExactWarmIndex::new();
    let mut root_budget = ledger()?;
    cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut root_budget,
    )?;
    assert_eq!(root_budget.usage().work, 143_663);
    let mut sub_budget = ledger()?;
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut session,
        &mut warm,
        &request,
        &root,
        &mut sub_budget,
    )?;
    assert_eq!(sub_budget.usage().work, 176_612);
    Ok(())
}

/// The admitted scalar parameter sort.
fn real() -> Sort {
    Sort::Value(AtomicSort::Scalar(Field::Real))
}

/// Admit an original node without simplification or numerical evaluation.
fn term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    sort: Sort,
    operands: &[Handle],
) -> TestResult<Handle> {
    let draft = Draft::Expression(ExpressionDraft {
        space: None,
        operator,
        sort,
        header: Reference::Existing(header.clone()),
        scope: Vec::new(),
        binding: None,
        operands: operands.iter().cloned().map(Reference::Existing).collect(),
    });
    cas.admit(&[draft], &mut ledger()?)?
        .into_iter()
        .next()
        .ok_or_else(|| "term".into())
}

/// Original declarations and the complete fibre conditional on q.
fn conditional_context() -> TestResult<(Cas, Handle, Handle, Vec<Handle>)> {
    let mut environment = Environment::default();
    for name in [
        "unused", "l", "c", "pl", "pu", "tl", "tu", "al", "au", "q", "r",
    ] {
        environment.declarations.push(Declaration {
            key: name.into(),
            display_name: name.into(),
            sort: if name == "q" || name == "r" {
                Sort::Value(AtomicSort::Boolean)
            } else {
                real()
            },
        });
    }
    let mut cas = Cas::new(Limits::default())?;
    let drafts = [
        Draft::Header(HeaderDraft::Core(environment)),
        Draft::Region(RegionDraft {
            header: Reference::Local(0),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
    ];
    let [header, ambient]: [Handle; 2] = cas
        .admit(&drafts, &mut ledger()?)?
        .try_into()
        .map_err(|_| "header")?;
    let q = term(
        &mut cas,
        &header,
        Operator::Free("q".into()),
        Sort::Value(AtomicSort::Boolean),
        &[],
    )?;
    let r = term(
        &mut cas,
        &header,
        Operator::Free("r".into()),
        Sort::Value(AtomicSort::Boolean),
        &[],
    )?;
    let [_, context]: [Handle; 2] = cas
        .admit(
            &[
                Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(ambient),
                        predicate: Reference::Existing(q.clone()),
                    },
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Local(0),
                    assumptions: Vec::new(),
                }),
            ],
            &mut ledger()?,
        )?
        .try_into()
        .map_err(|_| "context")?;
    Ok((cas, header, context, vec![q.clone(), r, q]))
}

/// Original positions include one unused input and one repeat, without erasing the fibre.
fn fixture() -> TestResult<Fixture> {
    let (mut cas, header, context, constraints) = conditional_context()?;
    let mut variables = Vec::new();
    for name in ["unused", "l", "c", "pl", "pu", "tl", "tu", "al", "au"] {
        variables.push(term(
            &mut cas,
            &header,
            Operator::Free(name.into()),
            real(),
            &[],
        )?);
    }
    let inputs = vec![
        variables[0].clone(),
        variables[1].clone(),
        variables[2].clone(),
        variables[1].clone(),
    ];
    let endpoints: [Handle; 6] = variables[3..]
        .to_vec()
        .try_into()
        .map_err(|_| "endpoints")?;
    let product = term(&mut cas, &header, Operator::Mul, real(), &inputs[1..3])?;
    let half = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(1, 2, &mut ledger()?)?),
        real(),
        &[],
    )?;
    let root = term(
        &mut cas,
        &header,
        Operator::GeneralPower(Branch::StrictReal),
        real(),
        &[product.clone(), half],
    )?;
    let one = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::one()),
        real(),
        &[],
    )?;
    let reciprocal = term(
        &mut cas,
        &header,
        Operator::Div,
        real(),
        &[one, root.clone()],
    )?;
    let square = term(
        &mut cas,
        &header,
        Operator::Mul,
        real(),
        &[root.clone(), root.clone()],
    )?;
    let reverse = term(
        &mut cas,
        &header,
        Operator::Sub,
        real(),
        &[square, product.clone()],
    )?;
    Ok(Fixture {
        cas,
        header,
        request: lc_root::Request {
            context,
            inputs,
            constraints,
            positions: [1, 2],
            endpoints,
            targets: [product, root, reciprocal, reverse],
            arithmetic: 1,
        },
    })
}

fn mapped_targets(
    cas: &mut Cas,
    header: &Handle,
    l: &Handle,
    c: &Handle,
) -> Result<[Handle; 4], Box<dyn std::error::Error>> {
    let product = term(cas, header, Operator::Mul, real(), &[l.clone(), c.clone()])?;
    let half = term(
        cas,
        header,
        Operator::Rational(Rational::from_ratio(1, 2, &mut ledger()?)?),
        real(),
        &[],
    )?;
    let root = term(
        cas,
        header,
        Operator::GeneralPower(Branch::StrictReal),
        real(),
        &[product.clone(), half],
    )?;
    let one = term(
        cas,
        header,
        Operator::Rational(Rational::one()),
        real(),
        &[],
    )?;
    let reciprocal = term(cas, header, Operator::Div, real(), &[one, root.clone()])?;
    let square = term(
        cas,
        header,
        Operator::Mul,
        real(),
        &[root.clone(), root.clone()],
    )?;
    let reverse = term(
        cas,
        header,
        Operator::Sub,
        real(),
        &[square, product.clone()],
    )?;
    Ok([product, root, reciprocal, reverse])
}

fn source_fixture(
    tag: Tag,
) -> Result<(Cas, Request, lc_root::Receipt), Box<dyn std::error::Error>> {
    let (mut cas, request) = source_request_fixture(tag)?;
    let root = cas.construct_lc_root(&request.root, &mut ledger()?)?;
    Ok((cas, request, root))
}

/// Admit the same original syntax without pre-publishing a root judgment.
fn source_request_fixture(tag: Tag) -> TestResult<(Cas, Request)> {
    let mut f = fixture()?;
    let mut substitution = f.request.inputs.clone();
    let targets = if tag == Tag::MappedCover {
        let one = term(
            &mut f.cas,
            &f.header,
            Operator::Rational(Rational::one()),
            real(),
            &[],
        )?;
        let mapped = term(
            &mut f.cas,
            &f.header,
            Operator::Add,
            real(),
            &[f.request.inputs[1].clone(), one],
        )?;
        substitution[1] = mapped.clone();
        substitution[3] = mapped.clone();
        mapped_targets(&mut f.cas, &f.header, &mapped, &f.request.inputs[2])?
    } else {
        f.request.targets.clone()
    };
    let request = Request {
        root: f.request.clone(),
        context: f.request.context.clone(),
        sources: f.request.inputs.clone(),
        constraints: f.request.constraints.clone(),
        substitution,
        targets,
        tag,
        revision: 1,
    };
    Ok((f.cas, request))
}

/// Source and target correspond to original DAGs, not equal-valued replacement inputs.
#[test]
fn lc_source_substitution_expected_claim() -> TestResult {
    for tag in [Tag::Box, Tag::MappedCover] {
        let (cas, request, root) = source_fixture(tag)?;
        let receipt = cas.construct_lc_source_substitution(&request, &root, &mut ledger()?)?;
        assert_eq!(receipt.request(&cas, &mut ledger()?)?, &request);
        assert_eq!(receipt.formal_schema().name, "lc-source-substitution");
        assert_eq!(receipt.formal_schema().version, 1);
    }
    Ok(())
}

/// Build an independent receiver from the original fixture; proposal bytes grant no authority.
#[test]
fn lc_source_substitution_registered_replay() -> TestResult {
    for tag in [Tag::Box, Tag::MappedCover] {
        let (cas, request, root) = source_fixture(tag)?;
        let receipt = cas.construct_lc_source_substitution(&request, &root, &mut ledger()?)?;
        let certificate = receipt.certificate(&cas, &mut ledger()?)?;
        let (mut receiver, expected) = source_request_fixture(tag)?;
        assert_eq!(receiver.retained_judgment_count(), 0);
        let checked =
            receiver.check_lc_source_substitution(&expected, &certificate, &mut ledger()?)?;
        assert_eq!(checked.request(&receiver, &mut ledger()?)?, &expected);
        assert_eq!(receiver.retained_judgment_count(), 1);
    }
    Ok(())
}

/// A second root request authenticates the retained graph judgment without publication.
/// ´test:unit:exact-cache-root-mutable-second-preparation´
#[test]
fn exact_cache_root_mutable_second_preparation() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let mut cold = ledger()?;
    let first = cas.construct_lc_root_indexed(&mut session, &request.root, &mut cold)?;
    let first_serial = session.last_serial();
    let before = cas.counts();
    let mut warm = ledger()?;
    let second = cas.construct_lc_root_indexed(&mut session, &request.root, &mut warm)?;
    assert_eq!(first.judgment, second.judgment);
    assert_eq!(cas.counts(), before);
    assert_eq!(session.len(), 1);
    assert_eq!(session.last_serial(), first_serial);
    assert!(warm.usage().work < cold.usage().work);
    assert_eq!(warm.usage().work, 143_561);
    assert_eq!(session.retained_bytes(), 6_949);
    Ok(())
}

/// A second source substitution keeps the same particular root dependency and graph node.
/// ´test:unit:exact-cache-substitution-mutable-second-preparation´
#[test]
fn exact_cache_substitution_mutable_second_preparation() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    let mut cold = ledger()?;
    let first =
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut cold)?;
    let before = cas.counts();
    let mut warm = ledger()?;
    let (second, report) = crate::testing::work_trace::observed(512, || {
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut warm)
    });
    let second = second?;
    assert!(report.complete);
    let phase_work = |operation: &str| {
        report
            .receipts
            .iter()
            .filter(|((_, _, _, name), _)| name == operation)
            .map(|(_, receipt)| receipt.inclusive)
            .sum::<u64>()
    };
    assert_eq!(phase_work("scope-key"), 148_171);
    assert_eq!(phase_work("root-proof-key"), 14_073);
    assert_eq!(phase_work("proof-encoding-key"), 0);
    assert_eq!(phase_work("probe"), 0);
    assert_eq!(phase_work("authentication"), 0);
    assert_eq!(phase_work("copy"), 0);
    assert!(
        report
            .receipts
            .keys()
            .any(|(_, _, _, name)| name == "authentication")
    );

    assert_eq!(first.wire, second.wire);
    assert_eq!(cas.counts(), before);
    assert_eq!(session.len(), 2);
    let probes: Vec<_> = second
        .probe_receipt()
        .ok_or("missing substitution probe receipt")?
        .iter()
        .collect();
    assert_eq!(probes.len(), 2);
    assert_eq!(probes[0].reason, crate::exact_cache::ProbeReason::Kind);
    assert_eq!(probes[1].reason, crate::exact_cache::ProbeReason::Selected);
    assert!(warm.usage().work < cold.usage().work);
    assert_eq!(warm.usage().work, 169_428);
    assert_eq!(session.retained_bytes(), 13_778);
    Ok(())
}

/// Changed originals, a corrupted proof and a foreign root cannot borrow the indexed witness.
/// ´test:unit:exact-cache-root-substitution-mutations´
#[test]
fn exact_cache_root_substitution_mutations() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut ledger()?)?;
    let mut changed = request.clone();
    changed.targets.swap(0, 1);
    assert!(matches!(cas.construct_lc_source_substitution_indexed(
        &mut session, &changed, &root, &mut ledger()?,
    ), Err(error) if matches!(error.kind, crate::FaultKind::Invalid(_))));
    // The current closed root schema has one valid transcript per request. A changed
    // transcript is not another proof and must fail independent replay.
    let mut bytes = root
        .certificate(&cas, &mut ledger()?)?
        .to_bytes(&mut ledger()?)?;
    let last = bytes.len() - 1;
    bytes[last] ^= 1;
    let corrupt = lc_root::Certificate::from_bytes(&bytes, &mut ledger()?)?;
    assert!(
        matches!(cas.check_lc_root(&request.root, &corrupt, &mut ledger()?),
        Err(error) if matches!(error.kind, crate::FaultKind::Invalid(_)))
    );
    let statement = wire::scope(&cas, &request, &mut ledger()?)?;
    assert!(
        session
            .lookup_prepaid(
                crate::exact_cache::Kind::Substitution,
                &statement,
                Some(b"wrong complete proof"),
                Some(&root.judgment),
                &mut ledger()?,
                |judgment, budget| {
                    cas.lc_source_substitution_receipt(judgment, budget)
                        .map(|_| true)
                },
            )?
            .selected
            .is_none()
    );
    // Failed replay advances the namespace; the original graph ID is authenticated
    // again and readmitted with a fresh session serial.
    let old_serial = session.last_serial();
    let readmitted = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    assert_eq!(readmitted.judgment, root.judgment);
    assert!(session.last_serial() > old_serial);
    let mut other_request = request.root.clone();
    other_request.positions[0] = 3;
    let other_root = cas.construct_lc_root(&other_request, &mut ledger()?)?;
    assert!(matches!(cas.construct_lc_source_substitution_indexed(
        &mut session, &request, &other_root, &mut ledger()?,
    ), Err(error) if matches!(error.kind, crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))));
    let foreign = source_fixture(Tag::Box)?.2;
    assert!(matches!(cas.construct_lc_source_substitution_indexed(
        &mut session, &request, &foreign, &mut ledger()?,
    ), Err(error) if matches!(error.kind, crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle))));
    Ok(())
}

/// Portable replay reconstructs authority from a receiving store's expected originals.
/// ´test:unit:exact-cache-root-substitution-expected-replay´
#[test]
fn exact_cache_root_substitution_expected_replay() -> TestResult {
    let (mut source, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let root = source.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    let indexed = source.construct_lc_source_substitution_indexed(
        &mut session,
        &request,
        &root,
        &mut ledger()?,
    )?;
    let certificate = indexed.certificate(&source, &mut ledger()?)?;
    let (mut receiver, expected) = source_request_fixture(Tag::Box)?;
    let replayed =
        receiver.check_lc_source_substitution(&expected, &certificate, &mut ledger()?)?;
    assert_eq!(replayed.request(&receiver, &mut ledger()?)?, &expected);
    assert_eq!(receiver.retained_judgment_count(), 1);
    Ok(())
}

/// A foreign store cannot use the session, and rollback requires new admission.
/// ´test:unit:exact-cache-session-foreign-owner-and-epoch-invalidation´
#[test]
fn exact_cache_session_foreign_owner_and_epoch_invalidation() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    let serial = session.last_serial();
    let (mut foreign, other) = source_request_fixture(Tag::Box)?;
    assert!(
        matches!(foreign.construct_lc_root_indexed(&mut session, &other.root, &mut ledger()?),
        Err(error) if matches!(error.kind, crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)))
    );
    assert!(
        cas.transaction(&mut ledger()?, |_, _| {
            Err::<(), _>(Fault::invalid(crate::InvalidCode::Reference, AT))
        })
        .is_err()
    );
    cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    assert_eq!(session.len(), 1);
    assert!(session.last_serial() > serial);
    Ok(())
}

/// A refused graph suffix invalidates older session references without losing the root.
/// ´test:unit:exact-cache-substitution-graph-edge-rollback´
#[test]
fn exact_cache_substitution_graph_edge_rollback() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    let serial = session.last_serial();
    let session_bytes = session.retained_bytes();
    let before = cas.counts();
    let mut short = Budget::new(Limits {
        edges: before.edges as u64,
        ..Limits::default()
    })?;
    assert!(
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut short,)
            .is_err()
    );
    assert_eq!(cas.counts(), before);
    assert_eq!(session.retained_bytes(), session_bytes);
    cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    assert!(session.last_serial() > serial);
    Ok(())
}

/// Public indexed calls refuse an outer graph journal with the existing Reference code.
/// ´test:unit:exact-cache-indexed-nested-transaction-refusal´
#[test]
fn exact_cache_indexed_nested_transaction_refusal() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root(&request.root, &mut ledger()?)?;
    cas.transaction(&mut ledger()?, |cas, budget| {
        let root_error = cas
            .construct_lc_root_indexed(&mut session, &request.root, budget)
            .err()
            .ok_or_else(|| Fault::invalid(crate::InvalidCode::Reference, AT))?;
        let sub_error = cas
            .construct_lc_source_substitution_indexed(&mut session, &request, &root, budget)
            .err()
            .ok_or_else(|| Fault::invalid(crate::InvalidCode::Reference, AT))?;
        assert!(matches!(
            root_error.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::Reference)
        ));
        assert!(matches!(
            sub_error.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::Reference)
        ));
        Ok(())
    })?;
    assert!(session.is_empty());
    Ok(())
}

/// Complete-key mismatches are visited in admission order without added Work.
/// ´test:unit:exact-cache-ordered-probes-batch-collision´
#[test]
fn exact_cache_ordered_probes_batch_collision() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    let statement = wire::scope(&cas, &request, &mut ledger()?)?;
    let mut one = ledger()?;
    assert!(
        session
            .lookup_prepaid(
                crate::exact_cache::Kind::Substitution,
                &statement,
                Some(b"wrong complete proof"),
                Some(&root.judgment),
                &mut one,
                |judgment, budget| {
                    cas.lc_source_substitution_receipt(judgment, budget)
                        .map(|_| true)
                },
            )?
            .selected
            .is_none()
    );
    cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut ledger()?)?;
    let mut two = ledger()?;
    assert!(
        session
            .lookup_prepaid(
                crate::exact_cache::Kind::Substitution,
                &statement,
                Some(b"wrong complete proof"),
                Some(&root.judgment),
                &mut two,
                |judgment, budget| {
                    cas.lc_source_substitution_receipt(judgment, budget)
                        .map(|_| true)
                },
            )?
            .selected
            .is_none()
    );
    assert_eq!(two.usage().work, one.usage().work);
    assert_eq!(session.len(), 2);
    Ok(())
}

/// Unrelated ordered entries change neither hit lookup nor miss admission Work.
/// ´test:unit:exact-cache-lookup-and-admission-locality´
#[test]
fn exact_cache_lookup_and_admission_locality() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut single = ExactCacheSession::new();
    let mut crowded = ExactCacheSession::new();
    crowded.seed_unrelated(&cas, &request.targets[0], 64)?;
    let root = cas.construct_lc_root_indexed(&mut single, &request.root, &mut ledger()?)?;
    cas.construct_lc_root_indexed(&mut crowded, &request.root, &mut ledger()?)?;
    let mut root_single = ledger()?;
    cas.construct_lc_root_indexed(&mut single, &request.root, &mut root_single)?;
    let mut root_crowded = ledger()?;
    cas.construct_lc_root_indexed(&mut crowded, &request.root, &mut root_crowded)?;
    assert_eq!(root_single.usage().work, root_crowded.usage().work);

    cas.construct_lc_source_substitution_indexed(&mut single, &request, &root, &mut ledger()?)?;
    cas.construct_lc_source_substitution_indexed(&mut crowded, &request, &root, &mut ledger()?)?;
    let mut sub_single = ledger()?;
    cas.construct_lc_source_substitution_indexed(&mut single, &request, &root, &mut sub_single)?;
    let mut sub_crowded = ledger()?;
    cas.construct_lc_source_substitution_indexed(&mut crowded, &request, &root, &mut sub_crowded)?;
    assert_eq!(sub_single.usage().work, sub_crowded.usage().work);

    let (mut root_cas_a, root_request_a) = source_request_fixture(Tag::Box)?;
    let (mut root_cas_b, root_request_b) = source_request_fixture(Tag::Box)?;
    let mut root_miss_a = ExactCacheSession::new();
    let mut root_miss_b = ExactCacheSession::new();
    root_miss_b.seed_unrelated(&root_cas_b, &root_request_b.targets[0], 64)?;
    let mut cold_a = ledger()?;
    root_cas_a.construct_lc_root_indexed(&mut root_miss_a, &root_request_a.root, &mut cold_a)?;
    let mut cold_b = ledger()?;
    root_cas_b.construct_lc_root_indexed(&mut root_miss_b, &root_request_b.root, &mut cold_b)?;
    assert_eq!(cold_a.usage().work, cold_b.usage().work);

    let (mut sub_cas_a, sub_request_a) = source_request_fixture(Tag::Box)?;
    let (mut sub_cas_b, sub_request_b) = source_request_fixture(Tag::Box)?;
    let sub_root_a = sub_cas_a.construct_lc_root(&sub_request_a.root, &mut ledger()?)?;
    let sub_root_b = sub_cas_b.construct_lc_root(&sub_request_b.root, &mut ledger()?)?;
    let mut sub_miss_a = ExactCacheSession::new();
    let mut sub_miss_b = ExactCacheSession::new();
    sub_miss_b.seed_unrelated(&sub_cas_b, &sub_request_b.targets[0], 64)?;
    let mut cold_a = ledger()?;
    sub_cas_a.construct_lc_source_substitution_indexed(
        &mut sub_miss_a,
        &sub_request_a,
        &sub_root_a,
        &mut cold_a,
    )?;
    let mut cold_b = ledger()?;
    sub_cas_b.construct_lc_source_substitution_indexed(
        &mut sub_miss_b,
        &sub_request_b,
        &sub_root_b,
        &mut cold_b,
    )?;
    assert_eq!(cold_a.usage().work, cold_b.usage().work);
    Ok(())
}

/// Unrelated warm entries change neither a hit nor a cold miss Work charge.
/// ´test:unit:exact-cache-warm-lookup-locality´
#[test]
fn exact_cache_warm_lookup_locality() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut clean_session = ExactCacheSession::new();
    let mut crowded_session = ExactCacheSession::new();
    let mut clean_warm = ExactWarmIndex::new();
    let mut crowded_warm = ExactWarmIndex::new();
    crowded_warm.seed_unrelated(&cas, &request.targets[0], 64)?;
    cas.construct_lc_root_indexed_with_warm(
        &mut clean_session,
        &mut clean_warm,
        &request.root,
        &mut ledger()?,
    )?;
    cas.construct_lc_root_indexed_with_warm(
        &mut crowded_session,
        &mut crowded_warm,
        &request.root,
        &mut ledger()?,
    )?;
    let mut clean = ledger()?;
    cas.construct_lc_root_indexed_with_warm(
        &mut clean_session,
        &mut clean_warm,
        &request.root,
        &mut clean,
    )?;
    let mut crowded = ledger()?;
    cas.construct_lc_root_indexed_with_warm(
        &mut crowded_session,
        &mut crowded_warm,
        &request.root,
        &mut crowded,
    )?;
    assert_eq!(clean.usage().work, crowded.usage().work);

    let (mut clean_cas, clean_request) = source_request_fixture(Tag::Box)?;
    let (mut crowded_cas, crowded_request) = source_request_fixture(Tag::Box)?;
    let mut clean_session = ExactCacheSession::new();
    let mut crowded_session = ExactCacheSession::new();
    let mut clean_warm = ExactWarmIndex::new();
    let mut crowded_warm = ExactWarmIndex::new();
    crowded_warm.seed_unrelated(&crowded_cas, &crowded_request.targets[0], 64)?;
    let mut clean = ledger()?;
    clean_cas.construct_lc_root_indexed_with_warm(
        &mut clean_session,
        &mut clean_warm,
        &clean_request.root,
        &mut clean,
    )?;
    let mut crowded = ledger()?;
    crowded_cas.construct_lc_root_indexed_with_warm(
        &mut crowded_session,
        &mut crowded_warm,
        &crowded_request.root,
        &mut crowded,
    )?;
    assert_eq!(clean.usage().work, crowded.usage().work);
    Ok(())
}

/// Measured warm Work is an exact caller limit; one less refuses after a consumed prefix.
/// ´test:unit:exact-cache-root-substitution-boundaries´
#[test]
fn exact_cache_root_substitution_boundaries() -> TestResult {
    const PREFIX: u64 = 7;
    let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    let first = cas.construct_lc_source_substitution_indexed(
        &mut session,
        &request,
        &root,
        &mut ledger()?,
    )?;
    let mut measured = ledger()?;
    let retained =
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut measured)?;
    assert_eq!(
        retained.retained_bytes() - first.retained_bytes(),
        size_of::<crate::exact_cache::ProbeRecord>() as u64
    );
    let work = measured.usage().work;
    assert!(work > 1);
    let before = cas.counts();
    let mut exact = Budget::new(Limits {
        work: work + PREFIX,
        ..Limits::default()
    })?;
    exact.work(PREFIX, AT)?;
    cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut exact)?;
    assert_eq!(exact.usage().work, work + PREFIX);
    let mut short = Budget::new(Limits {
        work: work + PREFIX - 1,
        ..Limits::default()
    })?;
    short.work(PREFIX, AT)?;
    assert!(
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut short,)
            .is_err()
    );
    assert_eq!(work, 169_428);
    assert_eq!(short.usage().work, 162_399);
    assert_eq!(cas.counts(), before);
    let output = cas
        .retained_judgment_bytes()
        .saturating_add(retained.retained_bytes());
    let mut exact_output = Budget::new(Limits {
        output_bytes: output,
        ..Limits::default()
    })?;
    cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut exact_output)?;
    let mut short_output = Budget::new(Limits {
        output_bytes: output - 1,
        ..Limits::default()
    })?;
    let fault = cas
        .construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut short_output)
        .expect_err("one below indexed output residence");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::OutputBytes,
            ..
        }
    ));
    assert!(short_output.usage().work > 0);
    let mut root_work = ledger()?;
    cas.construct_lc_root_indexed(&mut session, &request.root, &mut root_work)?;
    let root_work = root_work.usage().work;
    let mut root_exact = Budget::new(Limits {
        work: root_work + PREFIX,
        ..Limits::default()
    })?;
    root_exact.work(PREFIX, AT)?;
    cas.construct_lc_root_indexed(&mut session, &request.root, &mut root_exact)?;
    assert_eq!(root_exact.usage().work, root_work + PREFIX);
    let mut root_short = Budget::new(Limits {
        work: root_work + PREFIX - 1,
        ..Limits::default()
    })?;
    root_short.work(PREFIX, AT)?;
    assert!(
        cas.construct_lc_root_indexed(&mut session, &request.root, &mut root_short)
            .is_err()
    );
    assert_eq!(root_work, 143_561);
    assert_eq!(root_short.usage().work, 143_564);

    check_crowded_byte_limits(&mut cas, &request, &root, &mut session, output, work)?;
    Ok(())
}

/// Warm references precede a new session and evict the oldest eligible reference.
/// ´test:unit:exact-cache-warm-before-store-and-eviction´
#[expect(
    clippy::too_many_lines,
    reason = "the eviction and pin controls share one warm index"
)]
#[test]
fn exact_cache_warm_before_store_and_eviction() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::with_limits(7_000, 1);
    let first = cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.len(), 1);
    let serial = warm.last_serial();
    let mut both_hit = ledger()?;
    cas.construct_lc_root_indexed_with_warm(&mut session, &mut warm, &request.root, &mut both_hit)?;
    assert_eq!(both_hit.usage().work, 143_561);
    assert_eq!(warm.len(), 1);
    assert_eq!(warm.last_serial(), serial);
    let mut fresh = ExactCacheSession::new();
    let mut hit = ledger()?;
    let again =
        cas.construct_lc_root_indexed_with_warm(&mut fresh, &mut warm, &request.root, &mut hit)?;
    assert_eq!(again.judgment, first.judgment);
    assert!(fresh.is_empty());
    assert_eq!(warm.last_serial(), serial);
    assert!(warm.pin(serial.ok_or("missing warm serial")?));
    let mut substitution = ExactCacheSession::new();
    assert!(
        cas.construct_lc_source_substitution_indexed_with_warm(
            &mut substitution,
            &mut warm,
            &request,
            &first,
            &mut ledger()?,
        )
        .is_err()
    );
    assert_eq!(warm.len(), 1);
    assert!(warm.unpin(serial.ok_or("missing warm serial")?));
    let scope = wire::scope(&cas, &request, &mut ledger()?)?;
    let short = Budget::new(Limits {
        payload_bytes: 13_374,
        staged_payload_bytes: 13_469,
        output_bytes: 6_305,
        ..Limits::default()
    })?;
    let fault = warm
        .reserve_prepaid(&scope, &short, 0, 0)
        .expect_err("one below physical staged peak");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    let short_residence = Budget::new(Limits {
        payload_bytes: 13_373,
        staged_payload_bytes: 13_470,
        output_bytes: 6_305,
        ..Limits::default()
    })?;
    let fault = warm
        .reserve_prepaid(&scope, &short_residence, 0, 0)
        .expect_err("one below physical retained backing");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::PayloadBytes,
            ..
        }
    ));
    let exact = Budget::new(Limits {
        payload_bytes: 13_374,
        staged_payload_bytes: 13_470,
        output_bytes: 6_305,
        ..Limits::default()
    })?;
    assert_eq!(
        warm.reserve_prepaid(&scope, &exact, 0, 0)?.staged_bytes(),
        6_305
    );
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut substitution,
        &mut warm,
        &request,
        &first,
        &mut ledger()?,
    )?;
    assert_eq!(warm.len(), 1);
    assert_eq!(warm.history_len(), 1);
    assert_eq!(warm.last_evicted_serial(), serial);
    assert_eq!(warm.recovered_bytes(), 6_957);
    assert_eq!(warm.retained_bytes(), 6_321);
    let before = cas.counts();
    assert!(
        cas.construct_lc_root_indexed_with_warm(
            &mut ExactCacheSession::new(),
            &mut warm,
            &request.root,
            &mut ledger()?,
        )
        .is_err()
    );
    assert_eq!(cas.counts(), before);
    assert!(warm.allocated_bytes() > warm.retained_bytes());
    warm.release();
    assert_eq!(warm.allocated_bytes(), size_of::<ExactWarmIndex>() as u64);
    check_session_warm_admission()?;
    Ok(())
}

/// An already checked session hit seeds a newly supplied warm index in both kinds.
fn check_session_warm_admission() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let root = cas.construct_lc_root_indexed(&mut session, &request.root, &mut ledger()?)?;
    cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, &mut ledger()?)?;
    let before = cas.counts();
    let mut warm = ExactWarmIndex::new();
    cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.len(), 1);
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut session,
        &mut warm,
        &request,
        &root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.len(), 2);
    let serial = warm.last_serial();
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request,
        &root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.last_serial(), serial);
    assert_eq!(cas.counts(), before);
    Ok(())
}

/// A graph refusal after reservation discards the victim plan and preserves pin state.
/// ´test:unit:exact-cache-warm-late-publication-refusal´
#[test]
fn exact_cache_warm_late_publication_refusal() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::with_limits(7_000, 2);
    let root = cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    warm.seed_unrelated(&cas, &root.judgment, 1)?;
    assert!(warm.pin(1));
    let counts = cas.counts();
    let retained = warm.retained_bytes();
    let mut refused = Budget::new(Limits {
        edges: counts.edges as u64,
        ..Limits::default()
    })?;
    assert!(matches!(
        cas.construct_lc_source_substitution_indexed_with_warm(
            &mut ExactCacheSession::new(),
            &mut warm,
            &request,
            &root,
            &mut refused,
        ),
        Err(Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Edges,
                ..
            },
            ..
        })
    ));
    assert!(refused.usage().work > 0);
    assert_eq!(cas.counts(), counts);
    assert_eq!(warm.len(), 2);
    assert_eq!(warm.history_len(), 0);
    assert_eq!(warm.retained_bytes(), retained);
    assert_eq!(warm.last_serial(), Some(1));
    assert_eq!(warm.last_evicted_serial(), None);
    assert!(warm.pinned_for_test(1));
    let scope = wire::scope(&cas, &request, &mut ledger()?)?;
    let proposal = warm.reserve_prepaid(&scope, &ledger()?, 0, 0)?;
    proposal.admit(
        Kind::Substitution,
        Arc::from([0_u8, 0_u8]),
        Some(root.judgment.clone()),
        root.judgment.clone(),
    );
    assert_eq!(warm.last_serial(), Some(2));
    assert_eq!(warm.last_evicted_serial(), Some(0));
    assert!(warm.pinned_for_test(1));
    Ok(())
}

/// A discarded victim plan cannot survive a graph rollback or authenticate old entries.
/// ´test:unit:exact-cache-warm-proposal-rollback´
#[test]
fn exact_cache_warm_proposal_rollback() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut warm = ExactWarmIndex::with_limits(7_000, 2);
    let root = cas.construct_lc_root_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    warm.seed_unrelated(&cas, &root.judgment, 1)?;
    let former = warm.last_serial().ok_or("warm serial")?;
    let scope = wire::scope(&cas, &request, &mut ledger()?)?;
    let proposal = warm.reserve_prepaid(&scope, &ledger()?, 0, 0)?;
    assert_eq!(proposal.staged_bytes(), 6_305);
    drop(proposal);
    assert!(
        cas.transaction(&mut ledger()?, |_, _| {
            Err::<(), _>(Fault::invalid(crate::InvalidCode::Reference, AT))
        })
        .is_err()
    );
    warm.prepare(&cas)?;
    assert!(warm.is_empty());
    assert_eq!(warm.history_len(), 0);
    assert_eq!(warm.retained_bytes(), 0);
    cas.construct_lc_root_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.len(), 1);
    assert!(warm.last_serial().ok_or("new warm serial")? > former);
    Ok(())
}

/// Dropping caller references cannot remove the graph theorem or import foreign authority.
/// ´test:unit:exact-cache-warm-release-authority´
#[test]
fn exact_cache_warm_release_authority() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::new();
    let receipt = cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    let serial = warm.last_serial();
    let before = cas.counts();
    let bytes = warm.retained_bytes();
    let mut short = Budget::new(Limits {
        edges: before.edges as u64,
        ..Limits::default()
    })?;
    assert!(
        cas.construct_lc_source_substitution_indexed_with_warm(
            &mut session,
            &mut warm,
            &request,
            &receipt,
            &mut short,
        )
        .is_err()
    );
    assert_eq!(warm.retained_bytes(), bytes);
    assert_eq!(warm.last_serial(), serial);
    assert_eq!(cas.counts(), before);
    let mut readmitted = ExactCacheSession::new();
    cas.construct_lc_root_indexed_with_warm(
        &mut readmitted,
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    assert!(warm.last_serial() > serial);
    assert_eq!(warm.len(), 1);
    drop(session);
    drop(readmitted);
    warm.release();
    assert_eq!(warm.retained_bytes(), 0);
    assert_eq!(receipt.request(&cas, &mut ledger()?)?, &request.root);
    assert_eq!(cas.counts(), before);
    let (mut foreign, other) = source_request_fixture(Tag::Box)?;
    assert!(matches!(foreign.construct_lc_root_indexed_with_warm(
        &mut ExactCacheSession::new(), &mut warm, &other.root, &mut ledger()?,
    ), Err(error) if matches!(error.kind, crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle))));
    assert!(
        cas.transaction(&mut ledger()?, |_, _| {
            Err::<(), _>(Fault::invalid(crate::InvalidCode::Reference, AT))
        })
        .is_err()
    );
    let mut fresh = ExactCacheSession::new();
    cas.construct_lc_root_indexed_with_warm(&mut fresh, &mut warm, &request.root, &mut ledger()?)?;
    assert!(warm.last_serial() > serial);
    warm.saturate_serial_for_test();
    let before = cas.counts();
    assert!(
        cas.construct_lc_source_substitution_indexed_with_warm(
            &mut fresh,
            &mut warm,
            &request,
            &receipt,
            &mut ledger()?,
        )
        .is_err()
    );
    assert_eq!(cas.counts(), before);
    Ok(())
}

/// Warm lookup Work is local to the candidate, and exact limits refuse at N minus one.
/// ´test:unit:exact-cache-warm-byte-work-neighbors´
#[test]
#[allow(clippy::too_many_lines)]
fn exact_cache_warm_byte_work_neighbors() -> TestResult {
    const PREFIX: u64 = 7;
    let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::new();
    let mut root_cold = ledger()?;
    let root = cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut root_cold,
    )?;
    let mut root_hit = ledger()?;
    cas.construct_lc_root_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request.root,
        &mut root_hit,
    )?;
    let mut sub_cold = ledger()?;
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut session,
        &mut warm,
        &request,
        &root,
        &mut sub_cold,
    )?;
    let mut sub_hit = ledger()?;
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request,
        &root,
        &mut sub_hit,
    )?;
    let (mut ordinary_cas, ordinary_request) = source_request_fixture(Tag::MappedCover)?;
    let mut root_ordinary = ledger()?;
    let ordinary_root =
        ordinary_cas.construct_lc_root(&ordinary_request.root, &mut root_ordinary)?;
    let mut sub_ordinary = ledger()?;
    ordinary_cas.construct_lc_source_substitution(
        &ordinary_request,
        &ordinary_root,
        &mut sub_ordinary,
    )?;
    let root_work = root_hit.usage().work;
    let sub_work = sub_hit.usage().work;
    assert_eq!(root_cold.usage().work, 294_630);
    assert_eq!(root_work, 143_561);
    assert_eq!(sub_cold.usage().work, 205_024);
    assert_eq!(sub_work, 169_428);
    assert_eq!(root_ordinary.usage().work, 150_865);
    assert_eq!(sub_ordinary.usage().work, 169_428);
    assert_eq!(warm.retained_bytes(), 13_794);
    let scope = wire::scope(&cas, &request, &mut ledger()?)?;
    let exact_bytes = Budget::new(Limits {
        payload_bytes: 6_933,
        staged_payload_bytes: 6_933,
        output_bytes: 6_837,
        ..Limits::default()
    })?;
    let mut local_warm = ExactWarmIndex::new();
    assert_eq!(
        local_warm
            .reserve_prepaid(&scope, &exact_bytes, 0, 0)?
            .retained_bytes(),
        6_837
    );
    let short_bytes = Budget::new(Limits {
        payload_bytes: 6_933,
        staged_payload_bytes: 6_933,
        output_bytes: 6_836,
        ..Limits::default()
    })?;
    assert!(
        local_warm
            .reserve_prepaid(&scope, &short_bytes, 0, 0)
            .is_err()
    );
    let short_payload = Budget::new(Limits {
        payload_bytes: 6_932,
        staged_payload_bytes: 6_933,
        output_bytes: 6_837,
        ..Limits::default()
    })?;
    assert!(
        local_warm
            .reserve_prepaid(&scope, &short_payload, 0, 0)
            .is_err()
    );
    let short_staged = Budget::new(Limits {
        payload_bytes: 6_933,
        staged_payload_bytes: 6_932,
        output_bytes: 6_837,
        ..Limits::default()
    })?;
    assert!(
        local_warm
            .reserve_prepaid(&scope, &short_staged, 0, 0)
            .is_err()
    );
    let mut crowded_reserve = ExactWarmIndex::new();
    crowded_reserve.seed_unrelated(&cas, &request.targets[0], 64)?;
    let crowded_budget = ledger()?;
    crowded_reserve.reserve_prepaid(&scope, &crowded_budget, 0, 0)?;
    assert_eq!(crowded_budget.usage().work, exact_bytes.usage().work);
    for (work, root_call) in [(root_work, true), (sub_work, false)] {
        let mut exact = Budget::new(Limits {
            work: work + PREFIX,
            ..Limits::default()
        })?;
        exact.work(PREFIX, AT)?;
        if root_call {
            cas.construct_lc_root_indexed_with_warm(
                &mut ExactCacheSession::new(),
                &mut warm,
                &request.root,
                &mut exact,
            )?;
        } else {
            cas.construct_lc_source_substitution_indexed_with_warm(
                &mut ExactCacheSession::new(),
                &mut warm,
                &request,
                &root,
                &mut exact,
            )?;
        }
        assert_eq!(exact.usage().work, work + PREFIX);
        let mut short = Budget::new(Limits {
            work: work + PREFIX - 1,
            ..Limits::default()
        })?;
        short.work(PREFIX, AT)?;
        let refused = if root_call {
            cas.construct_lc_root_indexed_with_warm(
                &mut ExactCacheSession::new(),
                &mut warm,
                &request.root,
                &mut short,
            )
            .is_err()
        } else {
            cas.construct_lc_source_substitution_indexed_with_warm(
                &mut ExactCacheSession::new(),
                &mut warm,
                &request,
                &root,
                &mut short,
            )
            .is_err()
        };
        assert!(refused);
        assert_eq!(
            short.usage().work,
            if root_call { 143_564 } else { 162_399 }
        );
    }
    let root_peak = warm_staged_limit(|budget| {
        cas.construct_lc_root_indexed_with_warm(
            &mut ExactCacheSession::new(),
            &mut warm,
            &request.root,
            budget,
        )
        .map(|_| ())
    })?;
    let sub_peak = warm_staged_limit(|budget| {
        cas.construct_lc_source_substitution_indexed_with_warm(
            &mut ExactCacheSession::new(),
            &mut warm,
            &request,
            &root,
            budget,
        )
        .map(|_| ())
    })?;
    let session_root_peak = warm_staged_limit(|budget| {
        cas.construct_lc_root_indexed(&mut session, &request.root, budget)
            .map(|_| ())
    })?;
    let session_sub_peak = warm_staged_limit(|budget| {
        cas.construct_lc_source_substitution_indexed(&mut session, &request, &root, budget)
            .map(|_| ())
    })?;
    let mut trace_ledger = ledger()?;
    let source_key = wire::scope(&cas, &request, &mut trace_ledger)?;
    let root_wire = root
        .certificate(&cas, &mut trace_ledger)?
        .to_bytes(&mut trace_ledger)?;
    let proof_key = wire::encode(&source_key, &root_wire, &mut trace_ledger)?;
    assert_eq!(cas.counts().payload_bytes, 52_296);
    assert_eq!(cas.retained_judgment_bytes(), 36_946);
    assert_eq!(session.allocated_bytes(), 13_834);
    assert_eq!(warm.allocated_bytes(), 13_890);
    assert_eq!(source_key.capacity(), 6_864);
    assert_eq!(root_wire.capacity(), 7_036);
    assert_eq!(proof_key.capacity(), 26_948);
    assert_eq!(root_peak, 90_410);
    assert_eq!(sub_peak, 107_378);
    assert_eq!(session_root_peak, 90_298);
    assert_eq!(session_sub_peak, 107_266);
    check_crowded_warm_history()?;
    let (mut other, other_request) = source_request_fixture(Tag::MappedCover)?;
    let mut crowded = ExactWarmIndex::new();
    crowded.seed_unrelated(&other, &other_request.targets[0], 64)?;
    let mut other_session = ExactCacheSession::new();
    let mut other_root_cold = ledger()?;
    let other_root = other.construct_lc_root_indexed_with_warm(
        &mut other_session,
        &mut crowded,
        &other_request.root,
        &mut other_root_cold,
    )?;
    assert_eq!(other_root_cold.usage().work, root_cold.usage().work);
    let mut root_crowded = ledger()?;
    other.construct_lc_root_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut crowded,
        &other_request.root,
        &mut root_crowded,
    )?;
    assert_eq!(root_crowded.usage().work, root_work);
    let mut other_sub_cold = ledger()?;
    other.construct_lc_source_substitution_indexed_with_warm(
        &mut other_session,
        &mut crowded,
        &other_request,
        &other_root,
        &mut other_sub_cold,
    )?;
    assert_eq!(other_sub_cold.usage().work, sub_cold.usage().work);
    let mut sub_crowded = ledger()?;
    other.construct_lc_source_substitution_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut crowded,
        &other_request,
        &other_root,
        &mut sub_crowded,
    )?;
    assert_eq!(sub_crowded.usage().work, sub_work);
    Ok(())
}

/// A cold substitution publication holds the root proof and both cache owners at once.
/// ´test:unit:lc-substitution-indexed-publication-storage-peak´
#[test]
fn lc_substitution_indexed_publication_storage_peak() -> TestResult {
    fn attempt(limit: u64) -> TestResult<Result<(), Fault>> {
        let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
        let root = cas.construct_lc_root(&request.root, &mut ledger()?)?;
        let mut session = ExactCacheSession::new();
        let mut warm = ExactWarmIndex::new();
        session.seed_unrelated(&cas, &request.targets[0], 16)?;
        warm.seed_unrelated(&cas, &request.targets[0], 16)?;
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: limit,
            ..Limits::default()
        })?;
        Ok(cas
            .construct_lc_source_substitution_indexed_with_warm(
                &mut session,
                &mut warm,
                &request,
                &root,
                &mut budget,
            )
            .map(|_| ()))
    }

    let mut lower = 0_u64;
    let mut upper = Limits::default().staged_payload_bytes;
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        match attempt(middle)? {
            Ok(()) => upper = middle,
            Err(error)
                if matches!(
                    error.kind,
                    crate::FaultKind::Exhausted {
                        budget: crate::budget::BudgetKind::StagedPayloadBytes,
                        ..
                    }
                ) =>
            {
                lower = middle + 1;
            }
            Err(error) => return Err(error.into()),
        }
    }
    // One cold publication: graph and root proof, both index owners, two
    // proposal keys, scope/root-wire/proof keys, 32 probes and receipt backing.
    assert_eq!(upper, 127_695);
    assert!(attempt(upper)?.is_ok());
    let error = attempt(upper - 1)?.expect_err("one below substitution publication peak");
    assert!(matches!(
        error.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    Ok(())
}

/// A Work stop after scope construction exposes its concurrent storage ceiling.
/// ´test:unit:lc-substitution-indexed-key-storage-peaks´
#[test]
fn lc_substitution_indexed_key_storage_peaks() -> TestResult {
    fn backing(count: u8) -> TestResult<(u64, u64)> {
        let (cas, request) = source_request_fixture(Tag::MappedCover)?;
        let mut session = ExactCacheSession::new();
        let mut warm = ExactWarmIndex::new();
        session.seed_unrelated(&cas, &request.targets[0], count)?;
        warm.seed_unrelated(&cas, &request.targets[0], count)?;
        Ok((session.allocated_bytes(), warm.allocated_bytes()))
    }

    fn attempt(staged: u64, work: u64, count: u8) -> TestResult<crate::FaultKind> {
        let (mut cas, request) = source_request_fixture(Tag::MappedCover)?;
        let root = cas.construct_lc_root(&request.root, &mut ledger()?)?;
        let mut session = ExactCacheSession::new();
        let mut warm = ExactWarmIndex::new();
        session.seed_unrelated(&cas, &request.targets[0], count)?;
        warm.seed_unrelated(&cas, &request.targets[0], count)?;
        let mut budget = Budget::new(Limits {
            work,
            staged_payload_bytes: staged,
            ..Limits::default()
        })?;
        let fault = cas
            .construct_lc_source_substitution_indexed_with_warm(
                &mut session,
                &mut warm,
                &request,
                &root,
                &mut budget,
            )
            .expect_err("later Work stop must precede publication");
        Ok(fault.kind)
    }

    let (small_session, small_warm) = backing(16)?;
    let (large_session, large_warm) = backing(64)?;
    assert_eq!(large_session - small_session, 11_160);
    assert_eq!(large_warm - small_warm, 5_472);
    assert_eq!(
        large_session - small_session + large_warm - small_warm,
        16_632
    );

    for (phase, work, expected, count) in [
        ("scope", 155_355, 55_435, 16),
        ("root-proof-copy", 169_427, 72_067, 64),
        ("proof-encoding-and-probes", 169_428, 92_971, 64),
    ] {
        let mut lower = 0_u64;
        let mut upper = Limits::default().staged_payload_bytes;
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            match attempt(middle, work, count)? {
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::StagedPayloadBytes,
                    ..
                } => lower = middle + 1,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                } => upper = middle,
                other => return Err(format!("unexpected key refusal: {other:?}").into()),
            }
        }
        // Encoding and lookup add no Work after the root-proof copy.
        assert_eq!(upper, expected, "{phase} at {work} Work");
        assert!(matches!(
            attempt(upper, work, count)?,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ));
        assert!(matches!(
            attempt(upper - 1, work, count)?,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
    }
    Ok(())
}

/// A planned eviction leaves only the incoming reference's local charge.
fn check_crowded_warm_history() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::with_limits(7_000, 2);
    let root = cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &request.root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.allocated_bytes(), 96 + 112 + 6_845);
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut session,
        &mut warm,
        &request,
        &root,
        &mut ledger()?,
    )?;
    assert_eq!(warm.history_len(), 1);
    let scope = wire::scope(&cas, &request, &mut ledger()?)?;
    let empty_budget = ledger()?;
    let mut empty = ExactWarmIndex::new();
    let empty_proposal = empty.reserve_prepaid(&scope, &empty_budget, 0, 0)?;
    assert_eq!(empty_proposal.retained_bytes(), 6_305);
    let budget = ledger()?;
    let proposal = warm.reserve_prepaid(&scope, &budget, 0, 0)?;
    assert_eq!(proposal.retained_bytes(), 6_305);
    assert_eq!(budget.usage().work, 0);
    assert_eq!(empty_budget.usage().work, budget.usage().work);
    let mut many = ExactWarmIndex::with_limits(6_500, 3);
    many.seed_unrelated(&cas, &root.judgment, 3)?;
    assert!(many.pin(1));
    let many_budget = ledger()?;
    let many_proposal = many.reserve_prepaid(&scope, &many_budget, 0, 0)?;
    assert_eq!(many_budget.usage().work, budget.usage().work);
    assert_eq!(many_proposal.staged_bytes(), 6_305);
    many_proposal.admit(
        Kind::Substitution,
        Arc::from([0_u8, 0_u8]),
        None,
        root.judgment.clone(),
    );
    assert_eq!(many.history_len(), 2);
    assert_eq!(many.last_evicted_serial(), Some(2));
    assert_eq!(many.len(), 2);
    assert!(many.unpin(1));
    let measured = crate::wire_build::measure_originals(
        &cas,
        request.root.handles().chain(request.handles()),
        2,
        &mut ledger()?,
    )?;
    let proof_bytes = cas.lc_root_wire(&root.judgment, &mut ledger()?)?.len() as u64;
    let retention_work = 1 + measured.remainder(proof_bytes)?;
    assert_eq!(retention_work, 7_154);
    let query = crate::exact_cache::discover("substitution", &mut ledger()?, |_| {
        Ok((measured, proof_bytes))
    })?;
    let mut exact_work = Budget::new(Limits {
        work: retention_work,
        ..Limits::default()
    })?;
    query.retain("warm", &mut exact_work)?;
    assert_eq!(exact_work.usage().work, retention_work);
    let mut short_work = Budget::new(Limits {
        work: retention_work - 1,
        ..Limits::default()
    })?;
    assert!(matches!(query.retain("warm", &mut short_work), Err(error)
        if matches!(error.kind, crate::FaultKind::Exhausted { budget: crate::budget::BudgetKind::Work, .. })));
    assert_eq!(short_work.usage().work, 1);
    assert_eq!(warm.history_len(), 1);
    Ok(())
}

/// Find the exact staged-byte peak by monotone bounded calls on a fixed hit.
fn warm_staged_limit(mut call: impl FnMut(&mut Budget) -> Result<(), Fault>) -> TestResult<u64> {
    let mut lower = 0_u64;
    let mut upper = Limits::default().staged_payload_bytes;
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: middle,
            ..Limits::default()
        })?;
        if call(&mut budget).is_ok() {
            upper = middle;
        } else {
            lower = middle + 1;
        }
    }
    let mut exact = Budget::new(Limits {
        staged_payload_bytes: upper,
        ..Limits::default()
    })?;
    call(&mut exact)?;
    if upper > 0 {
        let mut short = Budget::new(Limits {
            staged_payload_bytes: upper - 1,
            ..Limits::default()
        })?;
        assert!(call(&mut short).is_err());
    }
    Ok(upper)
}

/// Bound the complete ordinary producer and fresh receiving-store replay peaks.
/// ´test:unit:lc-substitution-ordinary-staged-neighbors´
#[test]
fn lc_substitution_ordinary_staged_neighbors() -> TestResult {
    for tag in [Tag::Box, Tag::MappedCover] {
        let (cas, request, root) = source_fixture(tag)?;
        let construction = warm_staged_limit(|budget| {
            cas.construct_lc_source_substitution(&request, &root, budget)
                .map(|_| ())
        })?;
        let receipt = cas.construct_lc_source_substitution(&request, &root, &mut ledger()?)?;
        let certificate = receipt.certificate(&cas, &mut ledger()?)?;
        let replay = warm_staged_limit(|budget| {
            let (mut receiver, expected) =
                source_request_fixture(tag).map_err(|_| Fault::allocation(AT))?;
            receiver
                .check_lc_source_substitution(&expected, &certificate, budget)
                .map(|_| ())
        })?;
        let expected = match tag {
            Tag::Box => (27_279, 49_167),
            Tag::MappedCover => (30_648, 52_536),
        };
        assert_eq!((construction, replay), expected);
    }
    Ok(())
}

/// Bound Box indexed cold and warm-hit Work on a particular retained root.
/// ´test:unit:lc-substitution-box-indexed-work-neighbors´
#[test]
fn lc_substitution_box_indexed_work_neighbors() -> TestResult {
    let (mut cas, request, root) = source_fixture(Tag::Box)?;
    let mut session = ExactCacheSession::new();
    let mut warm = ExactWarmIndex::new();
    let mut cold = ledger()?;
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut session,
        &mut warm,
        &request,
        &root,
        &mut cold,
    )?;
    let mut hit = ledger()?;
    cas.construct_lc_source_substitution_indexed_with_warm(
        &mut ExactCacheSession::new(),
        &mut warm,
        &request,
        &root,
        &mut hit,
    )?;
    let mut one_below = Budget::new(Limits {
        work: hit.usage().work - 1,
        ..Limits::default()
    })?;
    let before = cas.counts();
    assert!(
        matches!(cas.construct_lc_source_substitution_indexed_with_warm(
        &mut ExactCacheSession::new(), &mut warm, &request, &root, &mut one_below,
    ), Err(error) if matches!(error.kind, crate::FaultKind::Exhausted { budget: crate::budget::BudgetKind::Work, .. }))
    );
    assert_eq!(cas.counts(), before);
    assert_eq!(cold.usage().work, 186_956);
    assert_eq!(hit.usage().work, 151_982);
    assert_eq!(one_below.usage().work, 144_946);
    Ok(())
}

/// A crowded session meets the uncrowded exact byte ceilings on the same fixture.
#[expect(
    clippy::too_many_lines,
    reason = "the crowded and uncrowded boundaries share one fixture"
)]
fn check_crowded_byte_limits(
    cas: &mut Cas,
    request: &Request,
    root: &lc_root::Receipt,
    session: &mut ExactCacheSession,
    output: u64,
    work: u64,
) -> TestResult {
    // Find the exact staged limit of this uncrowded warm call, then reuse both
    // exact byte ceilings after many unrelated entries are already resident.
    let mut lower = 0_u64;
    let mut upper = Limits::default().staged_payload_bytes;
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let mut probe = Budget::new(Limits {
            staged_payload_bytes: middle,
            ..Limits::default()
        })?;
        if cas
            .construct_lc_source_substitution_indexed(session, request, root, &mut probe)
            .is_ok()
        {
            upper = middle;
        } else {
            lower = middle + 1;
        }
    }
    let staged = upper;
    let mut uncrowded = Budget::new(Limits {
        output_bytes: output,
        staged_payload_bytes: staged,
        ..Limits::default()
    })?;
    cas.construct_lc_source_substitution_indexed(session, request, root, &mut uncrowded)?;
    let (mut crowded_cas, crowded_request) = source_request_fixture(Tag::MappedCover)?;
    let mut crowded = ExactCacheSession::new();
    crowded.seed_unrelated(&crowded_cas, &crowded_request.targets[0], 64)?;
    let crowded_root = crowded_cas.construct_lc_root_indexed(
        &mut crowded,
        &crowded_request.root,
        &mut ledger()?,
    )?;
    crowded_cas.construct_lc_source_substitution_indexed(
        &mut crowded,
        &crowded_request,
        &crowded_root,
        &mut ledger()?,
    )?;
    let crowded_hit = crowded_cas.construct_lc_source_substitution_indexed(
        &mut crowded,
        &crowded_request,
        &crowded_root,
        &mut ledger()?,
    )?;
    let crowded_output = crowded_cas
        .retained_judgment_bytes()
        .saturating_add(crowded_hit.retained_bytes());
    let crowded_probes = crowded_hit
        .probe_receipt()
        .ok_or("missing crowded probe receipt")?
        .iter()
        .count();
    assert_eq!(crowded_probes, 66);
    let extra_probes = crowded_probes - 2; // The uncrowded hit examines root then substitution.
    assert_eq!(
        crowded_output - output,
        (extra_probes * size_of::<crate::exact_cache::ProbeRecord>()) as u64
    );
    let crowded_staged = warm_staged_limit(|budget| {
        crowded_cas
            .construct_lc_source_substitution_indexed(
                &mut crowded,
                &crowded_request,
                &crowded_root,
                budget,
            )
            .map(|_| ())
    })?;
    let mut crowded_bytes = Budget::new(Limits {
        output_bytes: crowded_output,
        staged_payload_bytes: crowded_staged,
        ..Limits::default()
    })?;
    crowded_cas.construct_lc_source_substitution_indexed(
        &mut crowded,
        &crowded_request,
        &crowded_root,
        &mut crowded_bytes,
    )?;
    assert_eq!(crowded_bytes.usage().work, work);
    let mut crowded_short = Budget::new(Limits {
        output_bytes: crowded_output - 1,
        staged_payload_bytes: crowded_staged,
        ..Limits::default()
    })?;
    let fault = crowded_cas
        .construct_lc_source_substitution_indexed(
            &mut crowded,
            &crowded_request,
            &crowded_root,
            &mut crowded_short,
        )
        .expect_err("one below crowded receipt output");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::OutputBytes,
            ..
        }
    ));
    Ok(())
}

/// A failed composite replay rolls back any root judgment published during the attempt.
#[test]
fn lc_source_substitution_replay_atomicity() -> TestResult {
    let (cas, request, root) = source_fixture(Tag::Box)?;
    let certificate = cas
        .construct_lc_source_substitution(&request, &root, &mut ledger()?)?
        .certificate(&cas, &mut ledger()?)?;
    let (mut measured_receiver, expected) = source_request_fixture(Tag::Box)?;
    assert_eq!(measured_receiver.retained_judgment_count(), 0);
    let mut measured = ledger()?;
    let checked =
        measured_receiver.check_lc_source_substitution(&expected, &certificate, &mut measured)?;
    let work = measured.usage().work;
    let output = checked.retained_bytes();
    assert_eq!(measured_receiver.retained_judgment_count(), 1);
    let (mut receiver, expected) = source_request_fixture(Tag::Box)?;
    assert_eq!(receiver.retained_judgment_count(), 0);
    let mut short = Budget::new(Limits {
        work: work - 1,
        ..Limits::default()
    })?;
    assert!(
        receiver
            .check_lc_source_substitution(&expected, &certificate, &mut short)
            .is_err()
    );
    assert_eq!(receiver.retained_judgment_count(), 0);
    let mut late = Budget::new(Limits {
        output_bytes: output - 1,
        ..Limits::default()
    })?;
    let refusal = receiver
        .check_lc_source_substitution(&expected, &certificate, &mut late)
        .expect_err("late receipt output accepted");
    assert!(matches!(
        refusal.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::OutputBytes,
            ..
        }
    ));
    assert_eq!(late.usage().work, work);
    assert_eq!(receiver.retained_judgment_count(), 0);
    receiver.check_lc_source_substitution(&expected, &certificate, &mut ledger()?)?;
    assert_eq!(receiver.retained_judgment_count(), 1);
    Ok(())
}

/// Malformed expected root positions refuse before indexing during composite replay.
#[test]
fn lc_source_substitution_replay_bad_positions() -> TestResult {
    let (cas, request, root) = source_fixture(Tag::Box)?;
    let certificate = cas
        .construct_lc_source_substitution(&request, &root, &mut ledger()?)?
        .certificate(&cas, &mut ledger()?)?;
    let (mut receiver, mut expected) = source_request_fixture(Tag::Box)?;
    expected.root.positions[1] = expected.root.inputs.len();
    assert!(
        receiver
            .check_lc_source_substitution(&expected, &certificate, &mut ledger()?)
            .is_err()
    );
    assert_eq!(receiver.retained_judgment_count(), 0);
    Ok(())
}

/// Each independent expected original component is part of the checked statement.
#[test]
fn lc_source_substitution_mutations() -> TestResult {
    let (cas, request, root) = source_fixture(Tag::MappedCover)?;
    let certificate = cas
        .construct_lc_source_substitution(&request, &root, &mut ledger()?)?
        .certificate(&cas, &mut ledger()?)?;
    let (mut receiver, expected, _) = source_fixture(Tag::MappedCover)?;
    let mut changed = expected.clone();
    changed.sources.swap(0, 1);
    assert!(
        receiver
            .check_lc_source_substitution(&changed, &certificate, &mut ledger()?)
            .is_err()
    );
    let mut changed = expected.clone();
    changed.substitution.swap(1, 2);
    assert!(
        receiver
            .check_lc_source_substitution(&changed, &certificate, &mut ledger()?)
            .is_err()
    );
    let mut changed = expected.clone();
    changed.targets.swap(0, 1);
    assert!(
        receiver
            .check_lc_source_substitution(&changed, &certificate, &mut ledger()?)
            .is_err()
    );
    let mut changed = expected.clone();
    changed.constraints.swap(0, 1);
    assert!(
        receiver
            .check_lc_source_substitution(&changed, &certificate, &mut ledger()?)
            .is_err()
    );
    let mut changed = expected;
    changed.tag = Tag::Box;
    assert!(
        receiver
            .check_lc_source_substitution(&changed, &certificate, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// A source operation outside the admitted grammar has no accelerated receipt.
#[test]
fn lc_source_substitution_fallback_boundary() -> TestResult {
    let mut f = fixture()?;
    let root = f.cas.construct_lc_root(&f.request, &mut ledger()?)?;
    let negated = term(
        &mut f.cas,
        &f.header,
        Operator::Neg,
        real(),
        &[f.request.inputs[1].clone()],
    )?;
    let mut substitution = f.request.inputs.clone();
    substitution[1] = negated.clone();
    substitution[3] = negated.clone();
    let targets = mapped_targets(&mut f.cas, &f.header, &negated, &f.request.inputs[2])?;
    let request = Request {
        root: f.request.clone(),
        context: f.request.context.clone(),
        sources: f.request.inputs.clone(),
        constraints: f.request.constraints.clone(),
        substitution,
        targets,
        tag: Tag::MappedCover,
        revision: 1,
    };
    assert!(
        f.cas
            .construct_lc_source_substitution(&request, &root, &mut ledger()?)
            .is_err()
    );
    let divided = term(
        &mut f.cas,
        &f.header,
        Operator::Div,
        real(),
        &[f.request.inputs[1].clone(), f.request.inputs[2].clone()],
    )?;
    let mut unsigned = request;
    unsigned.substitution[1] = divided.clone();
    unsigned.substitution[3] = divided.clone();
    unsigned.targets = mapped_targets(&mut f.cas, &f.header, &divided, &f.request.inputs[2])?;
    assert!(
        f.cas
            .construct_lc_source_substitution(&unsigned, &root, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// The same original request has exact and one-below caller-ledger boundaries.
#[test]
fn lc_source_substitution_resource_boundaries() -> TestResult {
    for tag in [Tag::Box, Tag::MappedCover] {
        let (cas, request, root) = source_fixture(tag)?;
        let mut measured = ledger()?;
        let receipt = cas.construct_lc_source_substitution(&request, &root, &mut measured)?;
        let work = measured.usage().work;
        let expected = match tag {
            Tag::Box => (151_982, 329_864),
            Tag::MappedCover => (169_428, 348_374),
        };
        assert_eq!(work, expected.0);
        let bytes = receipt.retained_bytes();
        assert!(work > 0 && bytes > 0);
        let mut exact = Budget::new(Limits {
            work,
            output_bytes: bytes,
            ..Limits::default()
        })?;
        cas.construct_lc_source_substitution(&request, &root, &mut exact)?;
        assert_eq!(exact.usage().work, work);
        let mut one_below_work = Budget::new(Limits {
            work: work - 1,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut one_below_work)
                .is_err()
        );
        assert!(one_below_work.usage().work > 0);
        assert!(one_below_work.usage().work < work);
        let mut one_below_bytes = Budget::new(Limits {
            output_bytes: bytes - 1,
            ..Limits::default()
        })?;
        assert!(
            cas.construct_lc_source_substitution(&request, &root, &mut one_below_bytes)
                .is_err()
        );
        let certificate = receipt.certificate(&cas, &mut ledger()?)?;
        let (mut receiver, expected_request) = source_request_fixture(tag)?;
        let mut replay_measured = ledger()?;
        receiver.check_lc_source_substitution(
            &expected_request,
            &certificate,
            &mut replay_measured,
        )?;
        assert_eq!(replay_measured.usage().work, expected.1);
        let (mut receiver, expected_request) = source_request_fixture(tag)?;
        let mut replay_exact = Budget::new(Limits {
            work: expected.1,
            ..Limits::default()
        })?;
        receiver.check_lc_source_substitution(
            &expected_request,
            &certificate,
            &mut replay_exact,
        )?;
        assert_eq!(replay_exact.usage().work, expected.1);
        let (mut receiver, expected_request) = source_request_fixture(tag)?;
        let mut replay_short = Budget::new(Limits {
            work: expected.1 - 1,
            ..Limits::default()
        })?;
        assert!(
            matches!(receiver.check_lc_source_substitution(&expected_request, &certificate, &mut replay_short), Err(error)
            if matches!(error.kind, crate::FaultKind::Exhausted { budget: crate::budget::BudgetKind::Work, .. }))
        );
        assert!(replay_short.usage().work < expected.1);
    }
    Ok(())
}

/// Standalone receipt access retains its charged verification and byte-copy entries.
/// ´test:unit:lc-substitution-standalone-accessor-work´
#[test]
fn lc_substitution_standalone_accessor_work() -> TestResult {
    for tag in [Tag::Box, Tag::MappedCover] {
        let (cas, request, root) = source_fixture(tag)?;
        let receipt = cas.construct_lc_source_substitution(&request, &root, &mut ledger()?)?;
        let (request_work, certificate_work) = match tag {
            Tag::Box => (27, 13_272),
            Tag::MappedCover => (29, 13_806),
        };
        let mut request_exact = Budget::new(Limits {
            work: request_work,
            ..Limits::default()
        })?;
        assert_eq!(receipt.request(&cas, &mut request_exact)?, &request);
        assert_eq!(request_exact.usage().work, request_work);
        let mut request_short = Budget::new(Limits {
            work: request_work - 1,
            ..Limits::default()
        })?;
        assert!(
            matches!(receipt.request(&cas, &mut request_short), Err(error)
            if matches!(error.kind, crate::FaultKind::Exhausted { budget: crate::budget::BudgetKind::Work, .. }))
        );
        let mut certificate_exact = Budget::new(Limits {
            work: certificate_work,
            ..Limits::default()
        })?;
        receipt.certificate(&cas, &mut certificate_exact)?;
        assert_eq!(certificate_exact.usage().work, certificate_work);
        let mut certificate_short = Budget::new(Limits {
            work: certificate_work - 1,
            ..Limits::default()
        })?;
        assert!(
            matches!(receipt.certificate(&cas, &mut certificate_short), Err(error)
            if matches!(error.kind, crate::FaultKind::Exhausted { budget: crate::budget::BudgetKind::Work, .. }))
        );
    }
    Ok(())
}

/// Ordinary construction authenticates the supplied root's owner and live graph.
/// ´test:unit:lc-substitution-ordinary-root-authority´
#[test]
fn lc_substitution_ordinary_root_authority() -> TestResult {
    let (mut cas, request) = source_request_fixture(Tag::Box)?;
    let foreign = source_fixture(Tag::Box)?.2;
    let refusal = cas
        .construct_lc_source_substitution(&request, &foreign, &mut ledger()?)
        .expect_err("foreign root accepted");
    assert!(matches!(
        refusal.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
    ));
    let mut stale = None;
    let aborted: Result<(), Fault> = cas.transaction(&mut ledger()?, |candidate, budget| {
        stale = Some(candidate.construct_lc_root(&request.root, budget)?);
        Err(Fault::invalid(crate::InvalidCode::Reference, AT))
    });
    assert!(aborted.is_err());
    let stale = stale.ok_or("missing rolled-back root")?;
    let before = cas.counts();
    assert!(
        cas.construct_lc_source_substitution(&request, &stale, &mut ledger()?)
            .is_err()
    );
    assert_eq!(cas.counts(), before);
    Ok(())
}

/// Semantic mutations run through the checker, before any canonical-scope comparison.
#[test]
fn lc_source_substitution_checker_controls() -> TestResult {
    let (mut cas, request, root) = source_fixture(Tag::Box)?;
    let mut changed = request.clone();
    changed.constraints.clear();
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    let header = cas.context_header(&request.context, &mut ledger()?)?;
    let ambient = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            })],
            &mut ledger()?,
        )?
        .remove(0);
    let alternate = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(ambient),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .remove(0);
    changed = request.clone();
    changed.context = alternate;
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    changed = request.clone();
    let pl = request.root.endpoints[0].clone();
    changed.sources.push(pl.clone());
    changed.substitution[1] = pl.clone();
    changed.substitution[3] = pl.clone();
    changed.targets = mapped_targets(&mut cas, &header, &pl, &request.root.inputs[2])?;
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    changed = request.clone();
    changed.sources[0] = request.root.endpoints[0].clone();
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    changed = request.clone();
    changed.substitution[0] = request.root.endpoints[0].clone();
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    changed = request.clone();
    changed.substitution[request.root.positions[1]] =
        changed.substitution[request.root.positions[0]].clone();
    changed.targets = mapped_targets(
        &mut cas,
        &header,
        &changed.substitution[1],
        &changed.substitution[2],
    )?;
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    let constant = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::one()),
        real(),
        &[],
    )?;
    changed = request.clone();
    changed.substitution[1] = constant.clone();
    changed.substitution[3] = constant.clone();
    changed.targets = mapped_targets(&mut cas, &header, &constant, &request.root.inputs[2])?;
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    changed = request;
    changed.substitution[3] = changed.substitution[2].clone();
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// Portable format controls distinguish the outer framing from the root transcript.
#[test]
fn lc_source_substitution_wire_controls() -> TestResult {
    let (cas, request, root) = source_fixture(Tag::Box)?;
    let receipt = cas.construct_lc_source_substitution(&request, &root, &mut ledger()?)?;
    let good = receipt
        .certificate(&cas, &mut ledger()?)?
        .to_bytes(&mut ledger()?)?;
    assert!(good.starts_with(b"NRZLSS01"));
    let scope = wire::scope(&cas, &request, &mut ledger()?)?;
    assert_eq!(
        &scope[..29],
        &[
            b"NRZLCS01".as_slice(),
            &1_u64.to_le_bytes(),
            &[0],
            &4_u32.to_le_bytes(),
            &3_u32.to_le_bytes(),
            &4_u32.to_le_bytes()
        ]
        .concat()
    );
    assert_eq!(
        &good[..12],
        &[
            b"NRZLSS01".as_slice(),
            &(u32::try_from(scope.len())?).to_le_bytes()
        ]
        .concat()
    );
    assert!(good.windows(scope.len()).any(|part| part == scope));
    let (mapped_cas, mapped, _) = source_fixture(Tag::MappedCover)?;
    let mapped_scope = wire::scope(&mapped_cas, &mapped, &mut ledger()?)?;
    assert_eq!(mapped_scope[16], 1);

    let mut changed = good.clone();
    changed[0] ^= 1;
    assert!(wire::decode(&changed, &scope, &mut ledger()?).is_err());
    changed = good.clone();
    changed.push(0);
    assert!(wire::decode(&changed, &scope, &mut ledger()?).is_err());
    let mut revision = request;
    revision.revision = 2;
    assert!(
        cas.construct_lc_source_substitution(&revision, &root, &mut ledger()?)
            .is_err()
    );
    let mut changed = good;
    *changed.last_mut().ok_or("empty wire")? ^= 1;
    let (mut receiver, expected, _) = source_fixture(Tag::Box)?;
    assert!(
        receiver
            .check_lc_source_substitution(
                &expected,
                &Certificate::from_bytes(&changed, &mut ledger()?)?,
                &mut ledger()?
            )
            .is_err()
    );
    Ok(())
}

/// Domain predicates, leaf declarations and exact root exponent are checked as syntax.
#[test]
fn lc_source_substitution_map_premises() -> TestResult {
    let (mut cas, request, root) = source_fixture(Tag::MappedCover)?;
    let header = cas.context_header(&request.context, &mut ledger()?)?;
    let l = request.root.inputs[1].clone();
    let c = request.root.inputs[2].clone();
    let positive_l = term(
        &mut cas,
        &header,
        Operator::Predicate(crate::model::PredicateKind::Positive),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(&l),
    )?;
    let positive_c = term(
        &mut cas,
        &header,
        Operator::Predicate(crate::model::PredicateKind::Positive),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(&c),
    )?;
    let half = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(1, 2, &mut ledger()?)?),
        real(),
        &[],
    )?;
    let two = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(2, 1, &mut ledger()?)?),
        real(),
        &[],
    )?;
    for (operator, operands) in [
        (Operator::Div, vec![l.clone(), c.clone()]),
        (Operator::Mul, vec![l.clone(), c.clone()]),
        (
            Operator::GeneralPower(Branch::StrictReal),
            vec![l.clone(), half],
        ),
    ] {
        let mapped = term(&mut cas, &header, operator, real(), &operands)?;
        let mut changed = request.clone();
        changed.substitution[1] = mapped.clone();
        changed.substitution[3] = mapped.clone();
        changed.targets = mapped_targets(&mut cas, &header, &mapped, &c)?;
        assert!(
            cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
                .is_err()
        );
        changed
            .constraints
            .extend([positive_l.clone(), positive_c.clone()]);
        assert!(
            cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
                .is_ok()
        );
    }
    let bad_root = term(
        &mut cas,
        &header,
        Operator::GeneralPower(Branch::StrictReal),
        real(),
        &[l, two],
    )?;
    let mut changed = request.clone();
    changed.constraints.extend([positive_l, positive_c]);
    changed.substitution[1] = bad_root.clone();
    changed.substitution[3] = bad_root.clone();
    changed.targets = mapped_targets(&mut cas, &header, &bad_root, &c)?;
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    changed = request;
    changed.sources.remove(0);
    assert!(
        cas.construct_lc_source_substitution(&changed, &root, &mut ledger()?)
            .is_err()
    );
    Ok(())
}
