// SPDX-License-Identifier: AGPL-3.0-only
//! Independent conditional claims, adversarial originals and literal local budgets.

use super::*;

mod adversarial;
mod oracle;
mod registered;
use crate::budget::Limits;
use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::graph::{Draft, ExpressionDraft};
use crate::model::{AtomicSort, Branch, Declaration, Environment, Field, Operator, Sort};
use crate::{Rational, Reference};

/// Tests preserve structured production faults without panic conversion.
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// One fixture owns all original syntax; the checker borrows it only after construction.
struct Fixture {
    /// Original graph owner.
    cas: Cas,
    /// Shared declaration header.
    header: Handle,
    /// Complete original conditional request.
    request: Request,
}

/// Ordinary original ledger, not a replacement inside a production call.
fn ledger() -> Result<Budget, Fault> {
    Budget::new(Limits::default())
}

/// Original closure measurement is independent of root publication.
#[test]
fn lc_root_original_measure() -> TestResult {
    let f = fixture()?;
    let measure =
        crate::wire_build::measure_originals(&f.cas, f.request.handles(), 2, &mut ledger()?)?;
    // The original graph shares the header and expression dependencies; the two
    // canonical rational fields are one half (1+2 bits) and one (1+1 bits).
    assert_eq!(
        (measure.vertices, measure.incidences, measure.rational_bits),
        (24, 72, 5)
    );
    let mut repeated = f.request.clone();
    repeated.constraints.push(f.request.constraints[0].clone());
    let shared =
        crate::wire_build::measure_originals(&f.cas, repeated.handles(), 2, &mut ledger()?)?;
    assert_eq!(
        (shared.vertices, shared.incidences, shared.rational_bits),
        (24, 73, 5)
    );
    Ok(())
}

/// Entry and remainder debits precede preparation and retain an earlier caller prefix.
#[test]
fn lc_root_symbolic_entry_boundaries() -> TestResult {
    let measure = crate::wire_build::OriginalMeasure {
        vertices: u64::MAX,
        incidences: 1,
        rational_bits: 0,
    };
    assert!(matches!(
        measure
            .remainder(0)
            .expect_err("overflowed measure accepted")
            .kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    ));
    let tariff = 1 + 24 + 72 + 5;
    for (prior, limit, spent) in [
        (0, 0, 0),
        (0, tariff - 1, 1),
        (0, tariff, tariff),
        (7, 7 + tariff, 7 + tariff),
    ] {
        let mut f = fixture()?;
        let mut budget = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        budget.work(prior, AT)?;
        let error = f
            .cas
            .construct_lc_root(&f.request, &mut budget)
            .expect_err("bounded entry cannot complete publication");
        assert!(matches!(
            error.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(budget.usage().work, spent);
        assert_eq!(f.cas.retained_judgment_count(), 0);
    }
    let supplied = Certificate::from_bytes(&[0], &mut ledger()?)?;
    let mut f = fixture()?;
    let mut budget = Budget::new(Limits {
        work: 103,
        ..Limits::default()
    })?;
    assert!(
        f.cas
            .check_lc_root(&f.request, &supplied, &mut budget)
            .is_err()
    );
    assert_eq!(budget.usage().work, 103);
    Ok(())
}

/// A bounded original walk refuses while retaining its paid entry unit.
#[test]
fn lc_root_measure_scratch_boundary() -> TestResult {
    let mut f = fixture()?;
    let mut budget = Budget::new(Limits {
        staged_payload_bytes: 12_000,
        ..Limits::default()
    })?;
    let error = f
        .cas
        .construct_lc_root(&f.request, &mut budget)
        .expect_err("measure scratch accepted");
    assert!(matches!(
        error.kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    assert_eq!(budget.usage().work, 1);
    assert_eq!(f.cas.retained_judgment_count(), 0);
    Ok(())
}

/// A selected warm root remains the same authority and exports independently replayable proof.
/// ´test:unit:lc-root-cache-cold-warm-replay´
#[test]
fn lc_root_cache_cold_warm_replay() -> TestResult {
    let mut source = fixture()?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let mut warm = crate::exact_cache::ExactWarmIndex::new();
    let mut cold_budget = ledger()?;
    let cold = source.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &source.request,
        &mut cold_budget,
    )?;
    assert_eq!(cold_budget.usage().work, 294_630);
    let before = source.cas.counts();

    let mut fresh_session = crate::exact_cache::ExactCacheSession::new();
    let mut hit_budget = Budget::new(Limits {
        work: 143_568,
        ..Limits::default()
    })?;
    hit_budget.work(7, AT)?;
    let hit = source.cas.construct_lc_root_indexed_with_warm(
        &mut fresh_session,
        &mut warm,
        &source.request,
        &mut hit_budget,
    )?;
    assert_eq!(hit_budget.usage().work, 143_568);
    assert_eq!(hit.judgment, cold.judgment);
    assert_eq!(source.cas.counts(), before);
    assert!(fresh_session.is_empty());
    assert!(
        hit.probe_receipt()
            .ok_or("missing warm selection receipt")?
            .iter()
            .any(|probe| probe.reason == crate::exact_cache::ProbeReason::Selected)
    );

    let mut short = Budget::new(Limits {
        work: 143_567,
        ..Limits::default()
    })?;
    short.work(7, AT)?;
    let fault = source
        .cas
        .construct_lc_root_indexed_with_warm(
            &mut fresh_session,
            &mut warm,
            &source.request,
            &mut short,
        )
        .expect_err("one below cumulative warm Work");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(short.usage().work, 143_564);
    assert_eq!(source.cas.counts(), before);

    let foreign = Cas::new(Limits::default())?;
    assert!(
        hit.authenticated_transcript_byte_len(&foreign, &mut ledger()?)
            .is_err()
    );
    let certificate = hit.certificate(&source.cas, &mut ledger()?)?;
    assert_eq!(
        hit.authenticated_transcript_byte_len(&source.cas, &mut ledger()?)?,
        u64::try_from(certificate.to_bytes(&mut ledger()?)?.len())?
    );
    let mut receiver = fixture()?;
    let replayed = receiver
        .cas
        .check_lc_root(&receiver.request, &certificate, &mut ledger()?)?;
    assert_eq!(
        replayed.request(&receiver.cas, &mut ledger()?)?,
        &receiver.request
    );
    assert_eq!(
        replayed.certificate(&receiver.cas, &mut ledger()?)?,
        certificate
    );
    let mut changed_bytes = certificate.to_bytes(&mut ledger()?)?;
    let last = changed_bytes.len() - 1;
    changed_bytes[last] ^= 1;
    let changed = Certificate::from_bytes(&changed_bytes, &mut ledger()?)?;
    let mut altered_receiver = fixture()?;
    let fault = altered_receiver
        .cas
        .check_lc_root(&altered_receiver.request, &changed, &mut ledger()?)
        .expect_err("changed proof must fail independent replay");
    assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
    Ok(())
}

/// Eviction loses a finder route while the checked root and rollback authority remain distinct.
/// ´test:unit:lc-root-cache-eviction-and-rollback´
#[test]
fn lc_root_cache_eviction_and_rollback() -> TestResult {
    let mut f = fixture()?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let mut warm = crate::exact_cache::ExactWarmIndex::with_limits(7_000, 2);
    let first = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &f.request,
        &mut ledger()?,
    )?;
    let first_serial = warm.last_serial().ok_or("missing root admission")?;
    let mut changed = f.request.clone();
    changed.positions[0] = 3;
    let second = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &changed,
        &mut ledger()?,
    )?;
    assert_ne!(second.judgment, first.judgment);
    assert!(
        second
            .probe_receipt()
            .ok_or("missing probes")?
            .iter()
            .any(|probe| probe.reason == crate::exact_cache::ProbeReason::Statement)
    );
    assert_eq!(warm.last_evicted_serial(), Some(first_serial));
    assert_eq!(first.request(&f.cas, &mut ledger()?)?, &f.request);

    let mut foreign = fixture()?;
    let fault = foreign
        .cas
        .construct_lc_root_indexed_with_warm(
            &mut crate::exact_cache::ExactCacheSession::new(),
            &mut warm,
            &foreign.request,
            &mut ledger()?,
        )
        .expect_err("foreign owner cannot inherit warm authority");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
    ));

    let before_rollback = warm.last_serial().ok_or("missing second admission")?;
    let fault = f
        .cas
        .transaction(&mut ledger()?, |_, _| {
            Err::<(), _>(Fault::invalid(crate::InvalidCode::Reference, AT))
        })
        .expect_err("rolled-back graph suffix");
    assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
    assert_eq!(first.request(&f.cas, &mut ledger()?)?, &f.request);
    warm.prepare(&f.cas)?;
    assert!(warm.is_empty());
    let readmitted = f.cas.construct_lc_root_indexed_with_warm(
        &mut crate::exact_cache::ExactCacheSession::new(),
        &mut warm,
        &f.request,
        &mut ledger()?,
    )?;
    assert_eq!(readmitted.judgment, first.judgment);
    assert!(warm.last_serial().ok_or("missing readmission")? > before_rollback);
    Ok(())
}

/// A changed quantified input, even one the conclusion does not use, has a different complete key and needs a new root proof.
/// ´test:unit:lc-root-cache-dependency-mutation´
#[test]
fn lc_root_cache_dependency_mutation() -> TestResult {
    let mut f = fixture()?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let mut warm = crate::exact_cache::ExactWarmIndex::new();
    let first = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &f.request,
        &mut ledger()?,
    )?;
    let first_serial = warm.last_serial().ok_or("missing first root")?;
    let mut changed = f.request.clone();
    changed.inputs[0] = f.request.inputs[3].clone();
    let second = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &changed,
        &mut ledger()?,
    )?;
    assert_ne!(second.judgment, first.judgment);
    assert!(
        second
            .probe_receipt()
            .ok_or("missing dependency probes")?
            .iter()
            .any(|probe| probe.reason == crate::exact_cache::ProbeReason::Statement)
    );
    assert_ne!(warm.last_serial(), Some(first_serial));
    assert_eq!(first.request(&f.cas, &mut ledger()?)?, &f.request);
    assert_eq!(second.request(&f.cas, &mut ledger()?)?, &changed);
    Ok(())
}

/// A protected victim and a full eviction history refuse without publishing another entry.
/// ´test:unit:lc-root-cache-eviction-refusals´
#[test]
fn lc_root_cache_eviction_refusals() -> TestResult {
    for pinned in [false, true] {
        let mut f = fixture()?;
        let mut session = crate::exact_cache::ExactCacheSession::new();
        let mut warm = crate::exact_cache::ExactWarmIndex::with_limits(7_000, usize::from(pinned));
        let first = f.cas.construct_lc_root_indexed_with_warm(
            &mut session,
            &mut warm,
            &f.request,
            &mut ledger()?,
        )?;
        let serial = warm.last_serial().ok_or("missing first root")?;
        if pinned {
            assert!(warm.pin(serial));
        }
        let mut changed = f.request.clone();
        changed.positions[0] = 3;
        let before = f.cas.counts();
        let session_len = session.len();
        let warm_len = warm.len();
        let mut budget = ledger()?;
        budget.work(7, AT)?;
        let fault = f
            .cas
            .construct_lc_root_indexed_with_warm(&mut session, &mut warm, &changed, &mut budget)
            .expect_err("eviction refusal");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                reason: crate::Exhaustion::Capacity,
                budget: crate::budget::BudgetKind::PayloadBytes,
                ..
            }
        ));
        assert_eq!(f.cas.counts(), before);
        assert_eq!(session.len(), session_len);
        assert_eq!(warm.len(), warm_len);
        assert_eq!(warm.last_serial(), Some(serial));
        assert_eq!(first.request(&f.cas, &mut ledger()?)?, &f.request);
        assert_eq!(budget.usage().work, 143_772);
    }
    Ok(())
}

/// Root admission pays the request once while old index backing changes the physical peak.
/// ´test:unit:lc-root-cache-admission-victim-boundaries´
#[test]
fn lc_root_cache_admission_victim_boundaries() -> TestResult {
    fn attempt(
        many: bool,
        work_limit: u64,
        staged_limit: u64,
    ) -> TestResult<(Result<(), Fault>, u64, usize)> {
        let mut f = fixture()?;
        let mut session = crate::exact_cache::ExactCacheSession::new();
        let mut warm = crate::exact_cache::ExactWarmIndex::with_limits(9_000, 128);
        if many {
            warm.seed_unrelated(&f.cas, &f.header, 32)?;
        }
        let mut budget = Budget::new(Limits {
            work: work_limit,
            staged_payload_bytes: staged_limit,
            ..Limits::default()
        })?;
        budget.work(7, AT)?;
        let result = f
            .cas
            .construct_lc_root_indexed_with_warm(&mut session, &mut warm, &f.request, &mut budget)
            .map(|_| ());
        Ok((result, budget.usage().work, warm.history_len()))
    }

    for many in [false, true] {
        let (result, work, victims) = attempt(
            many,
            Limits::default().work,
            Limits::default().staged_payload_bytes,
        )?;
        result?;
        assert_eq!(work, 294_637);
        if many {
            assert!(victims > 1);
        } else {
            assert_eq!(victims, 0);
        }
        let (short, spent, _) = attempt(many, 294_636, Limits::default().staged_payload_bytes)?;
        let fault = short.expect_err("one below cumulative admission Work");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(spent, 294_635);

        let mut lower = 0_u64;
        let mut upper = Limits::default().staged_payload_bytes;
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            match attempt(many, Limits::default().work, middle)?.0 {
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
        assert_eq!(upper, if many { 74_956 } else { 69_501 });
        assert!(attempt(many, Limits::default().work, upper)?.0.is_ok());
        let (short, spent, _) = attempt(many, Limits::default().work, upper - 1)?;
        let fault = short.expect_err("one below admission backing peak");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        assert_eq!(spent, 287_591);
    }
    Ok(())
}

/// A late checked failure retains child spend and leaves admitted consumers graph-owned.
/// ´test:unit:lc-root-cache-late-refusal-epoch-reset´
#[test]
fn lc_root_cache_late_refusal_epoch_reset() -> TestResult {
    let mut successful = fixture()?;
    let mut successful_session = crate::exact_cache::ExactCacheSession::new();
    let mut successful_warm = crate::exact_cache::ExactWarmIndex::with_limits(7_000, 2);
    successful.cas.construct_lc_root_indexed_with_warm(
        &mut successful_session,
        &mut successful_warm,
        &successful.request,
        &mut ledger()?,
    )?;
    let mut changed = successful.request.clone();
    changed.positions[0] = 3;
    let mut full = ledger()?;
    full.work(7, AT)?;
    successful.cas.construct_lc_root_indexed_with_warm(
        &mut successful_session,
        &mut successful_warm,
        &changed,
        &mut full,
    )?;
    let exact = full.usage().work;
    assert_eq!(exact, 294_637);

    let mut f = fixture()?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let mut warm = crate::exact_cache::ExactWarmIndex::with_limits(7_000, 2);
    let first = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &f.request,
        &mut ledger()?,
    )?;
    let mut changed = f.request.clone();
    changed.positions[0] = 3;
    let before = f.cas.counts();
    let session_len = session.len();
    let warm_len = warm.len();
    let mut short = Budget::new(Limits {
        work: exact - 1,
        ..Limits::default()
    })?;
    short.work(7, AT)?;
    let fault = f
        .cas
        .construct_lc_root_indexed_with_warm(&mut session, &mut warm, &changed, &mut short)
        .expect_err("one below checked admission Work");
    assert!(matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(short.usage().work, 294_635);
    assert!(short.usage().arithmetic_steps > 0);
    assert_eq!(f.cas.counts(), before);
    assert_eq!(session.len(), session_len);
    assert_eq!(warm.len(), warm_len);
    assert_eq!(first.request(&f.cas, &mut ledger()?)?, &f.request);
    // Epoch advance as by rollback; the real rollback route is covered by lc-root-cache-eviction-and-rollback.
    f.cas.memo_epoch += 1;
    warm.prepare(&f.cas)?;
    assert!(warm.is_empty());
    assert_eq!(first.request(&f.cas, &mut ledger()?)?, &f.request);
    Ok(())
}

/// A matching index key cannot promote an unrelated graph handle to root authority.
/// ´test:unit:lc-root-cache-skips-ineligible-first-proof´
#[test]
fn lc_root_cache_skips_ineligible_first_proof() -> TestResult {
    let mut f = fixture()?;
    let mut cache = crate::exact_cache::ExactCacheSession::new();
    let first = f
        .cas
        .construct_lc_root_indexed(&mut cache, &f.request, &mut ledger()?)?;
    cache.prepend_candidate_for_test(f.header.clone());

    let mut budget = ledger()?;
    let selected = f
        .cas
        .construct_lc_root_indexed(&mut cache, &f.request, &mut budget)?;
    assert_eq!(selected.judgment, first.judgment);
    assert_eq!(cache.len(), 2);
    assert!(cache.allocated_bytes() > cache.retained_bytes());
    assert!(budget.usage().work > 0);
    let probes: Vec<_> = selected
        .probe_receipt()
        .ok_or("missing indexed probe receipt")?
        .iter()
        .collect();
    assert_eq!(probes.len(), 2);
    assert!(matches!(
        probes[0].reason,
        crate::exact_cache::ProbeReason::Refused(crate::FaultKind::Invalid(_))
    ));
    assert_eq!(probes[1].reason, crate::exact_cache::ProbeReason::Selected);

    let mut warm = crate::exact_cache::ExactWarmIndex::new();
    f.cas
        .construct_lc_root_indexed_with_warm(&mut cache, &mut warm, &f.request, &mut ledger()?)?;
    warm.replace_first_judgment_for_test(f.header.clone());
    let selected = f.cas.construct_lc_root_indexed_with_warm(
        &mut cache,
        &mut warm,
        &f.request,
        &mut ledger()?,
    )?;
    assert_eq!(selected.judgment, first.judgment);
    assert_eq!(warm.len(), 2);
    let probes: Vec<_> = selected
        .probe_receipt()
        .ok_or("missing warm and session probes")?
        .iter()
        .collect();
    assert_eq!(probes.len(), 3);
    assert!(matches!(
        probes[0].reason,
        crate::exact_cache::ProbeReason::Refused(crate::FaultKind::Invalid(_))
    ));
    assert!(matches!(
        probes[1].reason,
        crate::exact_cache::ProbeReason::Refused(crate::FaultKind::Invalid(_))
    ));
    assert_eq!(probes[2].reason, crate::exact_cache::ProbeReason::Selected);
    Ok(())
}

/// Same-key stale entries change ordered probes but not the request's Work charge.
/// ´test:unit:lc-root-cache-stale-candidate-work-locality´
#[test]
fn lc_root_cache_stale_candidate_work_locality() -> TestResult {
    let mut f = fixture()?;
    let mut session = crate::exact_cache::ExactCacheSession::new();
    let first = f
        .cas
        .construct_lc_root_indexed(&mut session, &f.request, &mut ledger()?)?;
    let mut other_request = f.request.clone();
    other_request.positions[0] = 3;
    let other = f.cas.construct_lc_root(&other_request, &mut ledger()?)?;

    let mut clean = ledger()?;
    let selected = f
        .cas
        .construct_lc_root_indexed(&mut session, &f.request, &mut clean)?;
    assert_eq!(selected.judgment, first.judgment);
    for _ in 0..3 {
        session.prepend_candidate_for_test(other.judgment.clone());
    }
    let mut stale = ledger()?;
    let selected = f
        .cas
        .construct_lc_root_indexed(&mut session, &f.request, &mut stale)?;
    assert_eq!(selected.judgment, first.judgment);
    assert_eq!(stale.usage().work, clean.usage().work);
    let probes: Vec<_> = selected
        .probe_receipt()
        .ok_or("missing session probe receipt")?
        .iter()
        .collect();
    assert_eq!(probes.len(), 4);
    assert!(
        probes[..3]
            .iter()
            .all(|probe| probe.reason == crate::exact_cache::ProbeReason::Claim)
    );
    assert_eq!(probes[3].reason, crate::exact_cache::ProbeReason::Selected);

    let mut warm = crate::exact_cache::ExactWarmIndex::new();
    f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &f.request,
        &mut ledger()?,
    )?;
    let mut clean = ledger()?;
    let selected = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &f.request,
        &mut clean,
    )?;
    assert_eq!(selected.judgment, first.judgment);
    for _ in 0..3 {
        warm.prepend_candidate_for_test(other.judgment.clone());
    }
    let mut stale = ledger()?;
    let selected = f.cas.construct_lc_root_indexed_with_warm(
        &mut session,
        &mut warm,
        &f.request,
        &mut stale,
    )?;
    assert_eq!(selected.judgment, first.judgment);
    assert_eq!(stale.usage().work, clean.usage().work);
    let probes: Vec<_> = selected
        .probe_receipt()
        .ok_or("missing warm probe receipt")?
        .iter()
        .collect();
    assert_eq!(probes.len(), 4);
    assert!(
        probes[..3]
            .iter()
            .all(|probe| probe.reason == crate::exact_cache::ProbeReason::Claim)
    );
    assert_eq!(probes[3].reason, crate::exact_cache::ProbeReason::Selected);
    Ok(())
}

/// A cold indexed publication keeps graph, both indexes, key copies and probe backing live.
/// ´test:unit:lc-root-indexed-publication-storage-peak´
#[test]
fn lc_root_indexed_publication_storage_peak() -> TestResult {
    fn attempt(limit: u64) -> TestResult<Result<(), crate::Fault>> {
        let mut f = fixture()?;
        let mut session = crate::exact_cache::ExactCacheSession::new();
        let mut warm = crate::exact_cache::ExactWarmIndex::new();
        session.seed_unrelated(&f.cas, &f.header, 16)?;
        warm.seed_unrelated(&f.cas, &f.header, 16)?;
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: limit,
            ..Limits::default()
        })?;
        Ok(f.cas
            .construct_lc_root_indexed_with_warm(&mut session, &mut warm, &f.request, &mut budget)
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
    // One cold publication: graph and proof, both index owners, two proposal keys,
    // statement key, 32 probe records, receipt and their concurrent backing.
    assert_eq!(upper, 76_580);
    assert!(attempt(upper)?.is_ok());
    let error = attempt(upper - 1)?.expect_err("one below publication peak");
    assert!(matches!(
        error.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    Ok(())
}

/// A separate retained judgment and supplied wire occupy storage during closure acquisition.
/// ´test:unit:lc-root-unrelated-judgment-intake-boundary´
/// ´claim:cas:lc-root-unrelated-judgment-intake-boundary´
#[test]
fn lc_root_unrelated_judgment_intake_boundary() -> TestResult {
    let mut source = fixture()?;
    let receipt = source
        .cas
        .construct_lc_root(&source.request, &mut ledger()?)?;
    let certificate = receipt.certificate(&source.cas, &mut ledger()?)?;
    let attempt = |limit| -> TestResult<Result<(), Fault>> {
        let mut f = fixture()?;
        let mut other = f.request.clone();
        other.positions[0] = 3;
        f.cas.construct_lc_root(&other, &mut ledger()?)?;
        let mut budget = Budget::new(Limits {
            staged_payload_bytes: limit,
            ..Limits::default()
        })?;
        Ok(f.cas
            .check_lc_root(&f.request, &certificate, &mut budget)
            .map(|_| ()))
    };
    let mut prefix = fixture()?;
    let mut other = prefix.request.clone();
    other.positions[0] = 3;
    prefix.cas.construct_lc_root(&other, &mut ledger()?)?;
    let mut prefix_budget = Budget::new(Limits {
        staged_payload_bytes: 11_981 + 7_060 + 504 + 8_110 - 1,
        ..Limits::default()
    })?;
    let prefix_error = prefix
        .cas
        .check_lc_root(&prefix.request, &certificate, &mut prefix_budget)
        .expect_err("measurement prefix accepted");
    assert!(matches!(
        prefix_error.kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    assert_eq!(prefix_budget.usage().work, 1);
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
    assert!(upper > 48_847);
    // The prior 8,110-byte judgment and its 64-byte checkpoint kind record stay live.
    assert_eq!(upper, 57_021);
    assert!(attempt(upper)?.is_ok());
    let refusal = attempt(upper - 1)?.expect_err("one below live intake peak");
    assert!(matches!(
        refusal.kind,
        crate::FaultKind::Exhausted {
            budget: BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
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
        request: Request {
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

/// Construct a proposal outside the independently consumed checker ledger.
fn proposed(f: &Fixture) -> Result<Candidate, Fault> {
    claim::construct(&f.cas, &f.request, &mut ledger()?, &mut Events::default())
}

/// The independent expected inventory keeps all original constraints and conditional fibres.
/// ´test:unit:lc-root-family-expected-claim´
/// ´claim:cas:lc-root-family-expected-claim´
#[test]
fn lc_root_family_expected_claim() -> TestResult {
    let f = fixture()?;
    let p = proposed(&f)?;
    let checked = check::verify(
        &f.cas,
        &f.request,
        &p,
        &mut ledger()?,
        &mut Events::default(),
    )?;
    assert!(std::ptr::eq(checked.owner, std::ptr::from_ref(&f.cas)));
    assert!(std::ptr::eq(checked.candidate, std::ptr::from_ref(&p)));
    assert_eq!(p.original, f.request);
    assert_eq!(
        p.universal,
        f.request.inputs[..3]
            .iter()
            .chain(&f.request.endpoints)
            .cloned()
            .collect::<Vec<_>>()
    );
    assert_eq!(
        p.premises[2],
        Predicate(Term::Zero, Relation::Less, Term::Endpoint(0))
    );
    assert_eq!(
        p.premises[5],
        Predicate(Term::Zero, Relation::Less, Term::Endpoint(2))
    );
    assert_eq!(
        p.premises[7],
        Predicate(Term::Square(2), Relation::AtMost, Term::Endpoint(0))
    );
    assert_eq!(
        p.premises[8],
        Predicate(Term::Endpoint(1), Relation::AtMost, Term::Square(3))
    );
    assert_eq!(
        p.conclusions[2],
        Predicate(Term::Reverse, Relation::Equal, Term::Zero)
    );
    assert_eq!(
        p.native,
        [
            Native::ProductTotal,
            Native::RootTotal,
            Native::ReciprocalTotal,
            Native::ReciprocalLocalOperation
        ]
    );
    assert_eq!(
        p.expansion,
        [
            Step::ProductPositive,
            Step::RootUnique,
            Step::RootBracket,
            Step::ReciprocalOrder,
            Step::ReciprocalBracket
        ]
    );
    Ok(())
}

/// Reject a changed claim without letting a resource error disguise a semantic refusal.
fn refused(f: &Fixture, expected: &Request, p: &Candidate) -> TestResult {
    let error = check::verify(&f.cas, expected, p, &mut ledger()?, &mut Events::default())
        .err()
        .ok_or("accepted mutation")?;
    assert!(
        matches!(error.kind, crate::FaultKind::Invalid(_)),
        "{error:?}"
    );
    Ok(())
}

/// Every premise, conclusion, native obligation and proof step is checked, not just the recipe key.
/// ´test:unit:lc-root-family-mutations´
/// ´claim:cas:lc-root-family-mutations´
#[test]
fn lc_root_family_mutations() -> TestResult {
    let f = fixture()?;
    let original = proposed(&f)?;
    for index in 0..11 {
        let mut p = original.clone();
        p.premises[index] = Predicate(Term::Zero, Relation::Equal, Term::Zero);
        refused(&f, &f.request, &p)?;
    }
    for index in 0..7 {
        let mut p = original.clone();
        p.conclusions[index].0 = Term::Inverse(0);
        refused(&f, &f.request, &p)?;
    }
    for index in 0..4 {
        let mut p = original.clone();
        p.native.swap(index, (index + 1) % 4);
        refused(&f, &f.request, &p)?;
    }
    for index in 0..5 {
        let mut p = original.clone();
        p.expansion.swap(index, (index + 1) % 5);
        refused(&f, &f.request, &p)?;
    }
    for index in [0, 1, 2, 5] {
        let mut p = original.clone();
        p.premises[index].1 = Relation::AtMost;
        refused(&f, &f.request, &p)?;
    }
    let mut p = original.clone();
    p.universal.swap(1, 2);
    refused(&f, &f.request, &p)?;
    let mut p = original.clone();
    p.universal.pop();
    refused(&f, &f.request, &p)?;
    let mut p = original.clone();
    p.original.constraints.swap(0, 1);
    refused(&f, &f.request, &p)?;
    let mut p = original.clone();
    p.original.constraints.pop();
    refused(&f, &f.request, &p)?;
    let mut p = original.clone();
    p.original.inputs.swap(0, 3);
    refused(&f, &f.request, &p)?;
    let mut p = original.clone();
    p.original.positions.swap(0, 1);
    refused(&f, &f.request, &p)?;
    let mut p = original.clone();
    p.original.arithmetic = 2;
    let error = check::verify(
        &f.cas,
        &f.request,
        &p,
        &mut ledger()?,
        &mut Events::default(),
    )
    .err()
    .ok_or("accepted arithmetic revision")?;
    assert_eq!(
        error.kind,
        crate::FaultKind::Invalid(InvalidCode::UnsupportedVersion)
    );
    let mut p = original;
    p.version = 2;
    refused(&f, &f.request, &p)?;
    Ok(())
}

/// Wrong roots, sign-flipped targets and swapped Product operands are refused before any family claim.
/// ´test:unit:lc-root-family-original-refusals´
/// ´claim:cas:lc-root-family-original-refusals´
#[test]
fn lc_root_family_original_refusals() -> TestResult {
    let mut budget = crate::testing::common::default_budget()?;
    let mut f = fixture()?;
    let p = proposed(&f)?;
    let wrong = term(
        &mut f.cas,
        &f.header,
        Operator::Neg,
        real(),
        &[f.request.targets[1].clone()],
    )?;
    let swapped = term(
        &mut f.cas,
        &f.header,
        Operator::Mul,
        real(),
        &[f.request.inputs[2].clone(), f.request.inputs[1].clone()],
    )?;
    let flipped = term(
        &mut f.cas,
        &f.header,
        Operator::Neg,
        real(),
        &[f.request.targets[2].clone()],
    )?;
    for (slot, target) in [
        (1, wrong),
        (0, swapped),
        (2, flipped),
        (1, f.request.targets[3].clone()),
    ] {
        let mut request = f.request.clone();
        request.targets[slot] = target;
        assert!(
            claim::construct(&f.cas, &request, &mut ledger()?, &mut Events::default()).is_err()
        );
        refused(&f, &request, &p)?;
    }
    let mut request = f.request.clone();
    request.positions.swap(0, 1);
    refused(&f, &request, &p)?;
    let mut request = f.request.clone();
    request.endpoints[0] = request.inputs[0].clone();
    refused(&f, &request, &p)?;
    let foreign = fixture()?;
    refused(&f, &foreign.request, &proposed(&foreign)?)?;
    // Corrupt original exponent metadata in place: replay must not trust a cached shape flag.
    let root = f.cas.checked(&f.request.targets[1], &mut budget)?;
    let exponent = f.cas.state.expression(root, &mut budget)?.operands[1];
    let index = f
        .cas
        .state
        .indices
        .peek(&exponent)
        .copied()
        .ok_or("index missing")?;
    if let crate::graph::Vertex::Expression(value) = &mut f.cas.state.graph[index] {
        value.operator = Operator::Rational(Rational::from_ratio(1, 3, &mut ledger()?)?);
    } else {
        return Err("exponent".into());
    }
    refused(&f, &f.request, &p)?;
    Ok(())
}

/// Receipt identities from other judgments never select the family checker law.
/// ´test:unit:lc-root-family-receipt-separation´
/// ´claim:cas:lc-root-family-receipt-separation´
#[test]
fn lc_root_family_receipt_separation() -> TestResult {
    let f = fixture()?;
    for recipe in [
        "enclosure.root-grid",
        "positive-root-sensitivity",
        "lc-root-ground-witness",
    ] {
        let mut p = proposed(&f)?;
        p.recipe = recipe;
        refused(&f, &f.request, &p)?;
    }
    Ok(())
}

/// Local record construction and rechecking have independent exact Work and storage neighbours.
/// ´test:unit:lc-root-family-local-boundaries´
/// ´claim:cas:lc-root-family-local-boundaries´
#[test]
fn lc_root_family_local_boundaries() -> TestResult {
    let f = fixture()?;
    let mut build = ledger()?;
    let mut build_events = Events::default();
    let p = claim::construct(&f.cas, &f.request, &mut build, &mut build_events)?;
    let mut replay = ledger()?;
    let mut replay_events = Events::default();
    let _checked = check::verify(&f.cas, &f.request, &p, &mut replay, &mut replay_events)?;
    assert_eq!(build.usage().work, 163);
    assert_eq!(replay.usage().work, 135);
    // Request: eleven 24-byte handles + two 24-byte Vec headers + 16 positions + 4 revision
    // = 332, padded to 336. Candidate: 336 request + 16 name + 24 Vec + 4 version
    // + 18*5 predicates + 4 native obligations + 5 steps = 479, padded to 480.
    assert_eq!(
        (
            size_of::<Term>(),
            size_of::<Relation>(),
            size_of::<Predicate>()
        ),
        (2, 1, 5)
    );
    assert_eq!((size_of::<Native>(), size_of::<Step>()), (1, 1));
    assert_eq!(
        (
            size_of::<Handle>(),
            size_of::<Request>(),
            size_of::<Candidate>(),
            size_of::<Checked<'_>>()
        ),
        (24, 336, 480, 16)
    );
    // Original request: 336 + seven handles = 504. Candidate: 480 + seventeen handles
    // (four inputs, three constraints, ten reserved binders) = 888. Recheck adds two borrows.
    assert_eq!((request_bytes(&f.request), bytes(&f.request)), (504, 888));
    assert_eq!(candidate_bytes(&p), 888);
    for (construct, work, storage) in [(true, 163, 1392), (false, 135, 1408)] {
        for (work_limit, byte_limit, success, spent) in [
            (work, storage, true, work),
            (work - 1, storage, false, work - 1),
            (work, storage - 1, false, 0),
        ] {
            let mut budget = Budget::new(Limits {
                work: work_limit + 7,
                staged_payload_bytes: byte_limit,
                ..Limits::default()
            })?;
            budget.work(7, Location::new("caller prefix"))?;
            let mut events = Events::default();
            let result = if construct {
                claim::construct(&f.cas, &f.request, &mut budget, &mut events).map(|_| ())
            } else {
                check::verify(&f.cas, &f.request, &p, &mut budget, &mut events).map(|_| ())
            };
            assert_eq!(result.is_ok(), success, "{result:?}");
            assert_eq!(budget.usage().work, spent + 7);
        }
    }
    Ok(())
}

/// Squared endpoint and reciprocal order checks use exact rational arithmetic, not native floats.
/// ´test:unit:lc-root-family-endpoint-oracles´
/// ´claim:cas:lc-root-family-endpoint-oracles´
#[test]
fn lc_root_family_endpoint_oracles() -> TestResult {
    use std::cmp::Ordering;
    for lower in 1..=8_i64 {
        for upper in lower..=9_i64 {
            let mut budget = ledger()?;
            let pl = Rational::from_ratio(lower * lower, 4, &mut budget)?;
            let pu = Rational::from_ratio(upper * upper, 4, &mut budget)?;
            let tl = Rational::from_ratio(lower, 2, &mut budget)?;
            let tu = Rational::from_ratio(upper, 2, &mut budget)?;
            let input = super::super::Interval::new(pl.clone(), pu.clone(), &mut budget)?;
            let root = super::super::Interval::new(tl.clone(), tu.clone(), &mut budget)?;
            super::super::roots::check(&input, &root, 1, &mut budget)?;
            assert_eq!(tl.mul(&tl, &mut budget)?, pl);
            assert_eq!(tu.mul(&tu, &mut budget)?, pu);
            let al = Rational::from_ratio(2, u64::try_from(upper)?, &mut budget)?;
            let au = Rational::from_ratio(2, u64::try_from(lower)?, &mut budget)?;
            assert_eq!(al.mul(&tu, &mut budget)?, Rational::one());
            assert_eq!(au.mul(&tl, &mut budget)?, Rational::one());
            assert_ne!(al.compare(&au, &mut budget)?, Ordering::Greater);
            // Integer inequalities independently give the same antitone ordering.
            assert!(2 * lower <= 2 * upper);
            let negative =
                super::super::Interval::new(tl.negated(&mut budget)?, tu.clone(), &mut budget)?;
            assert!(super::super::roots::check(&input, &negative, 1, &mut budget).is_err());
        }
    }
    Ok(())
}
