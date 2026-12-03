// SPDX-License-Identifier: AGPL-3.0-only
//! Complete Machin byte keys, unchanged cold checking and bounded warm citations.

use super::*;
use crate::budget::Limits;
use crate::decision_kernel::cache::{atomic, attempt, retained, synchronized};
use crate::encoding::Encoder;
use crate::testing::common::TestResult;
use crate::{FaultKind, InvalidCode, Rational};

/// Ordinary finite ledger shared by setup and the measured checker.
fn ledger() -> Result<Budget, Fault> {
    Budget::new(Limits::default())
}

/// The existing two/one-term LC Machin theorem instance.
fn certificate() -> TestResult<PiBoundCertificate> {
    let mut budget = ledger()?;
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [
            Rational::from_ratio(74, 375, &mut budget)?,
            Rational::from_ratio(1, 239, &mut budget)?,
        ],
        lower: Rational::from_ratio(128, 41, &mut budget)?,
        upper: Rational::from_ratio(640, 203, &mut budget)?,
    })
}

/// One original consumer anchors the graph's checked-evidence edge.
fn store() -> TestResult<Cas> {
    use crate::domain_model::HeaderDraft;
    use crate::graph::{Draft, ExpressionDraft};
    use crate::model::{AtomicSort, Constant, Environment, Field, Operator, Sort};
    let mut cas = Cas::new(Limits::default())?;
    cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(Environment::default())),
            Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Constant(Constant::Pi),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                header: crate::graph::Reference::Local(0),
                scope: Vec::new(),
                binding: None,
                operands: Vec::new(),
            }),
        ],
        &mut ledger()?,
    )?;
    Ok(cas)
}

/// The finite theorem is context independent; this fixture cites its first original expression.
fn anchor(cas: &Cas) -> LogicalId {
    *cas.state
        .indices
        .keys()
        .find(|id| id.kind == crate::graph::VertexKind::Expression)
        .expect("fixture original expression")
}

/// Match the same guarded attempt and cumulative reservation used by public enclosures.
fn check(
    cas: &mut Cas,
    certificate: &PiBoundCertificate,
    budget: &mut Budget,
) -> Result<u64, Fault> {
    attempt(cas, budget, |cas, budget| {
        synchronized(cas, budget, |budget| {
            atomic(cas, budget, |budget| {
                retained(cas, budget, |budget| {
                    validate(cas, anchor(cas), certificate, budget)
                })
            })
        })
    })
}

/// Borrowed key bytes equal the existing canonical encoder for signed, zero and multi-limb values.
/// ´test:unit:machin-cache-canonical-byte-view´
/// ´claim:cas:machin-cache-canonical-byte-view´
#[test]
fn machin_cache_canonical_byte_view() -> TestResult {
    for value in ["74/375", "0", "-1/3", "4294967297/1099511627791"] {
        let mut certificate = certificate()?;
        let mut budget = ledger()?;
        certificate.sums[0] = Rational::parse(value, &mut budget)?;
        let mut out = Encoder::new(&mut budget, AT);
        out.unsigned(u64::from(certificate.version))?;
        for terms in certificate.terms {
            out.unsigned(u64::from(terms))?;
        }
        for number in [
            &certificate.sums[0],
            &certificate.sums[1],
            &certificate.lower,
            &certificate.upper,
        ] {
            out.number(number)?;
        }
        let expected = out.finish();
        assert_eq!(certificate.canonical_key()?.collect::<Vec<_>>(), expected);
        assert_eq!(certificate.key_bytes(&budget)?, size(expected.len(), AT)?);
    }
    Ok(())
}

/// One store checks the full Machin certificate once and later cites its identical byte key.
/// ´test:unit:machin-cache-reuses-certificate´
/// ´claim:cas:machin-cache-reuses-certificate´
#[test]
fn machin_cache_reuses_certificate() -> TestResult {
    let mut cas = store()?;
    let certificate = certificate()?;
    let before = cas.counts();
    let mut cold = ledger()?;
    assert_eq!(check(&mut cas, &certificate, &mut cold)?, 680);
    let committed = cas.canonical_snapshot(&mut ledger()?)?;
    let mut warm = ledger()?;
    assert_eq!(check(&mut cas, &certificate, &mut warm)?, 680);
    assert_eq!(cas.counts().vertices, before.vertices + 1);
    assert_eq!(cas.counts().edges, before.edges + 2);
    assert_eq!(cas.counts().payload_bytes, before.payload_bytes + 936);
    assert_eq!(cas.canonical_snapshot(&mut ledger()?)?, committed);
    assert_eq!(cold.usage().work, 17_576);
    assert_eq!(warm.usage().work, 72);
    assert_eq!(cas.state.pi_judgments.len(), 1);
    assert_eq!(cas.retained_judgment_bytes(), 936);
    assert_eq!(warm.checked_records.bytes, 1_064);
    let mut independent = ledger()?;
    certificate.check(&mut independent)?;
    assert_eq!(independent.usage().work, 18_179);
    Ok(())
}

/// Change one complete certificate field while preserving the other claims.
fn change(certificate: &mut PiBoundCertificate, kind: u8) -> TestResult<InvalidCode> {
    let mut budget = ledger()?;
    match kind {
        0 => {
            certificate.version = 2;
            Ok(InvalidCode::UnsupportedVersion)
        }
        1 => {
            certificate.terms[0] = 3;
            Ok(InvalidCode::EndpointMismatch)
        }
        2 => {
            let value = Rational::from_ratio(73, 375, &mut budget)?;
            assert_eq!(value.component_bits(), certificate.sums[0].component_bits());
            assert_eq!(value.is_negative(), certificate.sums[0].is_negative());
            certificate.sums[0] = value;
            Ok(InvalidCode::EndpointMismatch)
        }
        3 => {
            certificate.sums[1] = Rational::from_ratio(1, 237, &mut budget)?;
            Ok(InvalidCode::EndpointMismatch)
        }
        4 => {
            certificate.lower = Rational::from_ratio(129, 41, &mut budget)?;
            Ok(InvalidCode::DecisionBox)
        }
        _ => {
            certificate.upper = Rational::from_ratio(636, 203, &mut budget)?;
            Ok(InvalidCode::DecisionBox)
        }
    }
}

/// Every mutated field misses the checked byte key and refuses at the finite Machin checker.
/// ´test:unit:machin-cache-forged-fields´
/// ´claim:cas:machin-cache-forged-fields´
#[test]
fn machin_cache_forged_fields() -> TestResult {
    let mut cas = store()?;
    let original = certificate()?;
    check(&mut cas, &original, &mut ledger()?)?;
    for kind in 0..6 {
        let mut changed = original.clone();
        let expected = change(&mut changed, kind)?;
        assert!(!original.canonical_key()?.eq(changed.canonical_key()?));
        let Err(fault) = check(&mut cas, &changed, &mut ledger()?) else {
            panic!("mutated Machin field must refuse at the finite checker");
        };
        assert_eq!(fault.kind, FaultKind::Invalid(expected));
        assert_eq!(fault.location, Location::new("Machin pi bounds"));
        assert_eq!(cas.state.pi_judgments.len(), 1);
        assert_eq!(cas.retained_judgment_bytes(), 936);
    }
    Ok(())
}

/// Fresh stores, rollback and a saturated generation never reuse a previous Machin judgment.
/// ´test:unit:machin-cache-owner-and-rollback´
/// ´claim:cas:machin-cache-owner-and-rollback´
#[test]
fn machin_cache_owner_and_rollback() -> TestResult {
    let mut cas = store()?;
    let certificate = certificate()?;
    check(&mut cas, &certificate, &mut ledger()?)?;
    let mut fresh = cas.full_copy_for_test();
    let mut independent = ledger()?;
    check(&mut fresh, &certificate, &mut independent)?;
    assert_eq!(independent.usage().work, 17_571);
    let Err(fault) = cas.transaction(&mut ledger()?, |cas, budget| {
        check(cas, &certificate, budget)?;
        Err::<(), _>(Fault::invalid(InvalidCode::Reference, AT))
    }) else {
        panic!("deliberate Machin transaction refusal");
    };
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Reference));
    assert_eq!(cas.state.pi_judgments.len(), 1);
    let mut after = ledger()?;
    check(&mut cas, &certificate, &mut after)?;
    assert_eq!(after.usage().work, 17_571);
    cas.memo_epoch = u64::MAX;
    for _ in 0..2 {
        let mut saturated = ledger()?;
        check(&mut cas, &certificate, &mut saturated)?;
        assert_eq!(saturated.usage().work, 17_500);
        assert_eq!(cas.state.pi_judgments.len(), 1);
    }
    Ok(())
}

/// Cold and warm literal Work boundaries preserve the monotone ledger and atomic retention.
/// ´test:unit:machin-cache-work-boundaries´
/// ´claim:cas:machin-cache-work-boundaries´
#[test]
fn machin_cache_work_boundaries() -> TestResult {
    let certificate = certificate()?;
    for (warm, needed) in [(false, 17_593), (true, 89)] {
        for work in [needed, needed - 1] {
            let mut cas = store()?;
            if warm {
                check(&mut cas, &certificate, &mut ledger()?)?;
            }
            let mut budget = Budget::new(Limits {
                work,
                ..Limits::default()
            })?;
            budget.work(17, AT)?;
            let result = check(&mut cas, &certificate, &mut budget);
            if work == needed {
                assert_eq!(result?, 680);
                assert_eq!(budget.usage().work, needed);
                assert_eq!(cas.state.pi_judgments.len(), 1);
            } else {
                let Err(fault) = result else {
                    panic!("complete Machin validation or citation must refuse below N");
                };
                assert!(matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, limit, needed: actual, ..
                } if limit == work && actual == needed));
                assert!(budget.usage().work >= 17);
                assert_eq!(cas.state.pi_judgments.len(), usize::from(warm));
                assert_eq!(budget.checked_records.bytes, 0);
            }
        }
    }
    Ok(())
}

/// Empty and populated indexes pay one local key-sized probe before selection.
/// ´test:unit:machin-cache-local-lookup´
#[test]
fn machin_cache_local_lookup() -> TestResult {
    let original = certificate()?;
    let mut absent = original.clone();
    absent.lower = Rational::from_ratio(-9, 1, &mut ledger()?)?;
    let floor = absent.key_bytes(&ledger()?)? + 1;
    let mut cas = store()?;
    for work in [floor + 17, floor + 16] {
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        budget.work(17, AT)?;
        let result = lookup(&cas, &absent, &mut budget);
        if work == floor + 17 {
            assert!(result?.is_none());
            assert_eq!(budget.usage().work, work);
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
            assert_eq!(budget.usage().work, 17);
        }
    }
    check(&mut cas, &original, &mut ledger()?)?;
    let mut one = ledger()?;
    assert!(lookup(&cas, &original, &mut one)?.is_some());
    let hit = one.usage().work;
    for lower in -8..0 {
        let mut other = original.clone();
        other.lower = Rational::from_ratio(lower, 1, &mut ledger()?)?;
        check(&mut cas, &other, &mut ledger()?)?;
    }
    assert_eq!(cas.state.pi_judgments.len(), 9);
    let mut large_hit = ledger()?;
    assert!(lookup(&cas, &original, &mut large_hit)?.is_some());
    assert_eq!(large_hit.usage().work, hit);
    let mut large_miss = ledger()?;
    assert!(lookup(&cas, &absent, &mut large_miss)?.is_none());
    assert_eq!(large_miss.usage().work, floor);
    Ok(())
}

/// The live LC certificate's distinct dyadic bounds have their own complete 73-byte citation.
/// ´test:unit:machin-cache-dyadic-citation´
/// ´claim:cas:machin-cache-dyadic-citation´
#[test]
fn machin_cache_dyadic_citation() -> TestResult {
    let mut cas = store()?;
    let mut certificate = certificate()?;
    certificate.lower = Rational::from_ratio(3215, 1024, &mut ledger()?)?;
    certificate.upper = Rational::from_ratio(1609, 512, &mut ledger()?)?;
    let mut cold = ledger()?;
    assert_eq!(check(&mut cas, &certificate, &mut cold)?, 692);
    assert_eq!(cold.usage().work, 18_099);
    for work in [92, 91] {
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        budget.work(17, AT)?;
        let result = check(&mut cas, &certificate, &mut budget);
        if work == 92 {
            assert_eq!(result?, 692);
            assert_eq!(budget.usage().work, 92);
        } else {
            let Err(fault) = result else {
                panic!("dyadic Machin citation must refuse one below its complete key cost");
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    limit: 91,
                    needed: 92,
                    ..
                }
            ));
            assert_eq!(budget.usage().work, 18);
        }
    }
    Ok(())
}

/// A later enclosing operation cannot publish a new Pi judgment after its own refusal.
/// ´test:unit:machin-cache-late-refusal´
/// ´claim:cas:machin-cache-late-refusal´
#[test]
fn machin_cache_late_refusal() -> TestResult {
    let cas = store()?;
    let certificate = certificate()?;
    let mut budget = Budget::new(Limits {
        work: 17_571,
        ..Limits::default()
    })?;
    let Err(fault) = synchronized(&cas, &mut budget, |budget| {
        atomic(&cas, budget, |budget| {
            retained(&cas, budget, |budget| {
                validate(&cas, anchor(&cas), &certificate, budget)?;
                budget.work(1, AT)
            })
        })
    }) else {
        panic!("late enclosing operation must exhaust after complete Pi checking");
    };
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            limit: 17_571,
            needed: 17_572,
            ..
        }
    ));
    assert_eq!(budget.usage().work, 17_571);
    assert_eq!(budget.checked_records.bytes, 0);
    assert_eq!(cas.state.pi_judgments.len(), 0);
    assert_eq!(cas.retained_judgment_bytes(), 0);
    assert_eq!(records(&cas)?.pending.capacity(), 0);
    Ok(())
}

/// A refused multi-certificate attempt releases speculative capacity while preserving prior evidence.
/// ´test:unit:machin-cache-refusal-releases-growth´
/// ´claim:cas:machin-cache-refusal-releases-growth´
#[test]
fn machin_cache_refusal_releases_growth() -> TestResult {
    let mut cas = store()?;
    let original = certificate()?;
    check(&mut cas, &original, &mut ledger()?)?;
    let mut budget = ledger()?;
    let Err(fault) = synchronized(&cas, &mut budget, |budget| {
        atomic(&cas, budget, |budget| {
            retained(&cas, budget, |budget| {
                for lower in -8..0 {
                    let mut changed = original.clone();
                    changed.lower = Rational::from_ratio(lower, 1, budget)?;
                    validate(&cas, anchor(&cas), &changed, budget)?;
                }
                Err::<(), _>(Fault::invalid(InvalidCode::Reference, AT))
            })
        })
    }) else {
        panic!("deliberate enclosing refusal must discard all new Machin judgments");
    };
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Reference));
    assert_eq!(cas.state.pi_judgments.len(), 1);
    assert_eq!(records(&cas)?.pending.capacity(), 0);
    assert_eq!(cas.retained_judgment_bytes(), 936);
    assert_eq!(budget.checked_records.bytes, 0);
    assert!(budget.usage().work > 17_499);
    let mut citation = ledger()?;
    check(&mut cas, &original, &mut citation)?;
    assert_eq!(citation.usage().work, 72);
    Ok(())
}

/// Complete retained certificate storage remains reserved beside one extra caller byte.
/// ´test:unit:machin-cache-storage-boundaries´
/// ´claim:cas:machin-cache-storage-boundaries´
#[test]
fn machin_cache_storage_boundaries() -> TestResult {
    let mut cas = store()?;
    check(&mut cas, &certificate()?, &mut ledger()?)?;
    for bytes in [1_065, 1_064] {
        let limits = Limits {
            staged_payload_bytes: bytes,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits.clone())?;
        let result = retained(&cas, &mut budget, |budget| {
            budget.with_retained_payload(1, AT, |budget| {
                budget.check(BudgetKind::StagedPayloadBytes, 0, AT)
            })
        });
        if bytes == 1_065 {
            result?;
        } else {
            let Err(fault) = result else {
                panic!("checked Pi storage must reserve the caller's extra byte");
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    limit: 1_064,
                    needed: 1_065,
                    ..
                }
            ));
        }
        assert_eq!(budget.limits(), &limits);
        assert_eq!(budget.usage().work, 1);
        assert_eq!(cas.retained_judgment_bytes(), 936);
    }
    Ok(())
}

/// A warm Machin citation authenticates the actual incoming graph edge before reuse.
/// ´test:unit:machin-graph-evidence-authentication´
/// ´claim:cas:machin-graph-evidence-authentication´
#[test]
fn machin_graph_evidence_authentication() -> TestResult {
    let mut budget = crate::testing::common::default_budget()?;
    let mut cas = store()?;
    let certificate = certificate()?;
    check(&mut cas, &certificate, &mut ledger()?)?;
    let id = cas
        .state
        .pi_judgments
        .get(&certificate, &mut budget)?
        .ok_or("Machin node")?;
    let source = cas.pi_inventory(id, &mut ledger()?)?.original;
    let edge = cas
        .state
        .graph
        .find_edge(
            cas.state
                .indices
                .peek(&source)
                .copied()
                .ok_or("index missing")?,
            cas.state
                .indices
                .peek(&id)
                .copied()
                .ok_or("index missing")?,
        )
        .ok_or("checked evidence edge")?;
    cas.state.graph.remove_edge(edge);
    let before = cas.canonical_snapshot(&mut ledger()?)?;
    let Err(fault) = check(&mut cas, &certificate, &mut ledger()?) else {
        panic!("missing Machin checked evidence must refuse");
    };
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Reference));
    assert_eq!(fault.location, AT);
    assert_eq!(cas.canonical_snapshot(&mut ledger()?)?, before);
    Ok(())
}

/// A later consumer refusal discards the staged Machin node and keeps its full checking Work.
/// ´test:unit:machin-graph-enclosing-refusal´
/// ´claim:cas:machin-graph-enclosing-refusal´
#[test]
fn machin_graph_enclosing_refusal() -> TestResult {
    let mut cas = store()?;
    let certificate = certificate()?;
    let before = cas.canonical_snapshot(&mut ledger()?)?;
    let mut budget = ledger()?;
    let Err(fault) = attempt(&mut cas, &mut budget, |cas, budget| {
        check(cas, &certificate, budget)?;
        Err::<(), _>(Fault::invalid(InvalidCode::Reference, AT))
    }) else {
        panic!("enclosing consumer must refuse after complete finite checking");
    };
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Reference));
    assert_eq!(fault.location, AT);
    assert_eq!(budget.usage().work, 17_572);
    assert_eq!(budget.checked_records.bytes, 0);
    assert_eq!(cas.canonical_snapshot(&mut ledger()?)?, before);
    assert_eq!(cas.retained_judgment_count(), 0);
    assert_eq!(cas.state.pi_judgments.len(), 0);
    let cache = records(&cas)?;
    assert_eq!(cache.pending.len(), 0);
    assert_eq!(cache.pending.capacity(), 0);
    drop(cache);
    Ok(())
}
