// SPDX-License-Identifier: AGPL-3.0-only
//! Physical sinusoid isolation over paired frozen requests.

#[path = "support/sinusoid_isolation.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "the same fixture is nested under the native loan tests"
)]
mod physical;

use nrz_bindings::readings::algebra as nrz_cas;
use nrz_bindings::*;
use nrz_bindings::{
    CheckedSinusoidDerivative as Proof, CheckedSinusoidIsolation as Isolation,
    SinusoidOrder as Order,
};
use nrz_cas::enclosure::sinusoid_isolation::{Disposition, Leaf, Predicate, Quantifier, Status};
use nrz_cas::limits::{BudgetKind, Limits};
use nrz_cas::{FaultKind, SincosTaylorClaim};
use physical::*;

/// Discard the original pair before asking the sealed owner for transport bytes.
fn detached(tight: bool, pending: bool) -> TestResult<Vec<u8>> {
    let (owner, original) = publication(
        |i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]),
        tight,
        pending,
        0,
        |_| Ok(()),
    )?;
    drop(original);
    Ok(owner.export_snapshot(&mut ledger(allowance())?)?)
}

/// ´test:integration:snapshot-detached-round-trip´
#[test]
fn snapshot_detached_round_trip() -> TestResult {
    for (tight, pending) in [(false, false), (true, false), (false, true)] {
        let bytes = detached(tight, pending)?;
        let result = Isolation::replay_snapshot(&bytes, &mut ledger(allowance())?)?;
        drop(bytes);
        assert_eq!(result.certificate().complete, !pending);
        assert_eq!(result.question().cells().len(), 1);
        assert_eq!(result.question().versions()[0], 1);
    }
    Ok(())
}

/// ´test:integration:snapshot-distinct-declarations´
#[test]
fn snapshot_distinct_declarations() -> TestResult {
    let standard = detached(false, false)?;
    let other = detached_variant(false)?.export_snapshot(&mut ledger(allowance())?)?;
    assert_ne!(standard, other);
    for frame in [standard, other] {
        let historical = Isolation::replay_snapshot(&frame, &mut ledger(allowance())?)?;
        assert!(historical.certificate().complete);
    }
    assert!(detached_variant(true).is_err());
    Ok(())
}

/// ´test:integration:snapshot-rejects-malformed-fields´
#[test]
fn snapshot_rejects_malformed_fields() -> TestResult {
    let mut frame = detached(false, true)?;
    let mut ends = vec![34_usize];
    for offset in [10, 18, 26] {
        let extent = usize::try_from(u64::from_be_bytes(frame[offset..offset + 8].try_into()?))?;
        ends.push(
            ends.last()
                .ok_or("missing extent")?
                .checked_add(extent)
                .ok_or("extent")?,
        );
    }
    assert_eq!(ends[3], frame.len());
    for i in (0..34).chain([
        34,
        59,
        ends[1] - 1,
        ends[1],
        ends[2] - 1,
        ends[2],
        ends[3] - 1,
    ]) {
        frame[i] ^= 128;
        assert!(
            Isolation::replay_snapshot(&frame, &mut ledger(allowance())?).is_err(),
            "offset {i}"
        );
        frame[i] ^= 128;
    }
    semantic_changes(&frame, ends[1], ends[2])?;
    for end in ends {
        assert!(Isolation::replay_snapshot(&frame[..end - 1], &mut ledger(allowance())?).is_err());
    }
    frame.push(0);
    assert!(Isolation::replay_snapshot(&frame, &mut ledger(allowance())?).is_err());
    Ok(())
}

/// Independent bitwise CRC for deliberately resealed frames.
fn checksum(parts: [&[u8]; 3]) -> [u8; 8] {
    let mut value = 0_u64;
    for part in parts {
        for byte in (part.len() as u64).to_be_bytes().iter().chain(part) {
            for bit in (0..8).rev() {
                let feedback = (value >> 63) ^ u64::from((byte >> bit) & 1);
                value <<= 1;
                if feedback != 0 {
                    value ^= 0x42f0_e1eb_a9ea_3693;
                }
            }
        }
    }
    value.to_be_bytes()
}

/// Change well-framed claim inputs independently of transport integrity.
fn semantic_changes(frame: &[u8], question: usize, wire: usize) -> TestResult {
    let seal = question - 8;
    let check = |data: &[u8]| checksum([&data[34..seal], &data[question..wire], &data[wire..]]);
    assert_eq!(frame[seal..question], check(frame));
    let length = |offset: usize| -> TestResult<usize> {
        Ok(usize::try_from(u64::from_be_bytes(
            frame[offset..offset + 8].try_into()?,
        ))?)
    };
    let mut pos = 34 + 25 + 4 * length(34 + 17)?;
    pos += 8 + length(pos)?;
    let rows = length(pos)?;
    pos += 8;
    for _ in 0..rows {
        pos += 1;
        for _ in 0..4 {
            pos += 8 + length(pos)?;
        }
    }
    pos += 9;
    pos += 8 + length(pos)?;
    let operand = pos + 8 + 1 + 7;
    let upper = question + 24 + 8 + length(question + 24)?;
    let count = length(question + 8)?;
    let mut face = question + 16;
    for _ in 0..count {
        face += 8;
        for _ in 0..2 {
            face += 8 + length(face)?;
        }
    }
    if frame[face] == 1 {
        face += 1;
        let points = length(face)?;
        face += 8;
        for _ in 0..points {
            face += 8 + length(face)?;
        }
    } else {
        face += 1;
    }
    for _ in 0..4 {
        face += 8 + length(face)?;
    }
    for index in [wire - 1, face, upper + 8, operand] {
        let mut changed = frame.to_vec();
        changed[index] ^= 1;
        let crc = check(&changed);
        changed[seal..question].copy_from_slice(&crc);
        assert!(
            Isolation::replay_snapshot(&changed, &mut ledger(allowance())?).is_err(),
            "offset {index}"
        );
    }
    Ok(())
}

/// ´test:integration:snapshot-unused-symbol´
#[test]
fn snapshot_unused_symbol() -> TestResult {
    incompatible(Change::Unused)
}

/// ´test:integration:snapshot-display-name´
#[test]
fn snapshot_display_name() -> TestResult {
    incompatible(Change::Display)
}

/// ´test:integration:snapshot-expression-work´
#[test]
fn snapshot_expression_work() -> TestResult {
    let frame = detached(false, true)?;
    let mut budget = ledger(Limits {
        work: 135_000,
        ..allowance()
    })?;
    let result = Isolation::replay_snapshot(&frame, &mut budget);
    if let Err(AdmissionError::Algebra(fault)) = &result {
        assert_eq!(fault.location.operation, "original expression parsing");
    }
    exhausted(result, BudgetKind::Work)
}

/// Admit portable attachment with each storage ceiling shortened independently.
fn capture_limits() -> TestResult {
    let capture = Limits {
        work: 4_405_525,
        witness_bytes: 102_396,
        output_bytes: 199_139,
        staged_payload_bytes: 1_005_108,
        payload_bytes: 57_494,
        ..allowance()
    };
    portable_control(capture.clone())?;
    for (short, kind) in [
        (
            Limits {
                work: capture.work - 1,
                ..capture
            },
            BudgetKind::Work,
        ),
        (
            Limits {
                witness_bytes: capture.witness_bytes - 1,
                ..capture
            },
            BudgetKind::WitnessBytes,
        ),
        (
            Limits {
                output_bytes: capture.output_bytes - 1,
                ..capture
            },
            BudgetKind::OutputBytes,
        ),
        (
            Limits {
                staged_payload_bytes: capture.staged_payload_bytes - 1,
                ..capture
            },
            BudgetKind::StagedPayloadBytes,
        ),
        (
            Limits {
                payload_bytes: capture.payload_bytes - 1,
                ..capture
            },
            BudgetKind::PayloadBytes,
        ),
    ] {
        let Err(error) = portable_control(short) else {
            return Err("short capture".into());
        };
        exhausted::<()>(Err(*error.downcast::<AdmissionError>()?), kind)?;
    }
    Ok(())
}

/// Check the limiting resource even through nested admission.
fn exhausted<T>(result: Result<T, AdmissionError>, expected: BudgetKind) -> TestResult {
    let Err(AdmissionError::Algebra(fault)) = result else {
        return Err("missing exhaustion".into());
    };
    let FaultKind::Exhausted { budget, .. } = fault.kind else {
        return Err("missing resource".into());
    };
    assert_eq!(budget, expected);
    Ok(())
}

/// ´test:integration:snapshot-admission-boundaries´
#[test]
fn snapshot_admission_boundaries() -> TestResult {
    capture_limits()?;
    let owner = checked_snapshot(
        |i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]),
        false,
        true,
        0,
        |_| Ok(()),
    )?;
    let frame = owner.export_snapshot(&mut ledger(allowance())?)?;
    let n = frame.len() as u64;
    let copy = Limits {
        work: 17 + 3 + n,
        witness_bytes: n,
        output_bytes: n,
        staged_payload_bytes: owner.retained_payload_bytes() + n,
        ..allowance()
    };
    for (short, kind) in [
        Limits {
            work: copy.work - 1,
            ..copy
        },
        Limits {
            witness_bytes: n - 1,
            ..copy
        },
        Limits {
            output_bytes: n - 1,
            ..copy
        },
        Limits {
            staged_payload_bytes: copy.staged_payload_bytes - 1,
            ..copy
        },
    ]
    .into_iter()
    .zip([
        BudgetKind::Work,
        BudgetKind::WitnessBytes,
        BudgetKind::OutputBytes,
        BudgetKind::StagedPayloadBytes,
    ]) {
        let mut b = ledger(short)?;
        exhausted(owner.export_snapshot(&mut b), kind)?;
        assert!(b.usage().work > 17);
    }
    let mut copy_budget = ledger(copy)?;
    assert_eq!(frame, owner.export_snapshot(&mut copy_budget)?);
    assert_eq!(copy_budget.usage().work, 20 + n);
    let exact = Limits {
        work: 15_241_922,
        witness_bytes: n,
        output_bytes: 241_925,
        staged_payload_bytes: 804_208,
        payload_bytes: 629_069,
        ..allowance()
    };
    Isolation::replay_snapshot(&frame, &mut ledger(exact.clone())?)?;
    for (short, kind) in [
        Limits {
            work: exact.work - 1,
            ..exact
        },
        Limits {
            witness_bytes: n - 1,
            ..exact
        },
        Limits {
            output_bytes: exact.output_bytes - 1,
            ..exact
        },
        Limits {
            staged_payload_bytes: exact.staged_payload_bytes - 1,
            ..exact
        },
        Limits {
            payload_bytes: exact.payload_bytes - 1,
            ..exact
        },
    ]
    .into_iter()
    .zip([
        BudgetKind::Work,
        BudgetKind::WitnessBytes,
        BudgetKind::OutputBytes,
        BudgetKind::StagedPayloadBytes,
        BudgetKind::PayloadBytes,
    ]) {
        let mut b = ledger(short)?;
        exhausted(Isolation::replay_snapshot(&frame, &mut b), kind)?;
        assert!(b.usage().work > 17);
    }
    Ok(())
}

/// Independent thresholds with identical fresh receiving stores.
fn boundaries(bytes: &[u8]) -> TestResult {
    let run = |limits: Limits| -> TestResult<(bool, u64)> {
        let ([x, y], _) = circuit()?;
        x.with_request(Order::First, |first| {
            y.with_request(Order::Second, |second| {
                let cells = boxes(first);
                let request = question(first, second, &cells);
                let mut b = ledger(limits)?;
                let before = x.owner.cas()?.retained_judgment_count();
                let replay = Isolation::replay(&request, bytes, &mut b);
                let accepted = replay.is_ok();
                if !accepted {
                    assert_eq!(before, x.owner.cas()?.retained_judgment_count());
                }
                assert!(b.usage().work > 17);
                Ok((accepted, b.usage().work))
            })
        })
    };
    let exact = Limits {
        work: 13_325_189,
        output_bytes: 241_659,
        staged_payload_bytes: 692_857,
        payload_bytes: 618_715,
        condition_steps: 10_000_000,
        replay_work: 1_000_000_000,
        ..Limits::default()
    };
    let (ok, spend) = run(exact.clone())?;
    assert!(ok, "replay refused at {spend}");
    for refusal in [
        Limits {
            work: exact.work - 1,
            ..exact
        },
        Limits {
            output_bytes: exact.output_bytes - 1,
            ..exact
        },
        Limits {
            staged_payload_bytes: exact.staged_payload_bytes - 1,
            ..exact
        },
        Limits {
            payload_bytes: exact.payload_bytes - 1,
            ..exact
        },
    ] {
        let (accepted, used) = run(refusal)?;
        assert!(!accepted);
        assert!(used <= spend);
    }
    assert_eq!(run(exact)?, (true, spend));
    Ok(())
}

/// Check invalid question shapes against the complete pre-admission inventory.
fn preflight(
    first: &SinusoidRequest<'_>,
    second: &SinusoidRequest<'_>,
    b: &mut Budget,
) -> TestResult {
    let cells = boxes(first);
    let mut q = question(first, second, &cells);
    let before = first.owner.cas()?.counts();
    let swapped = SinusoidIsolationRequest {
        first: second,
        second: first,
        ..question(first, second, &cells)
    };
    assert!(Isolation::replay(&swapped, &[], b).is_err());
    let (foreign, _) = circuit()?;
    foreign[1].with_request(Order::Second, |other| {
        let mixed = question(first, other, &cells);
        assert!(Isolation::replay(&mixed, &[], b).is_err());
        Ok(())
    })?;
    let mut repeated = boxes(first);
    repeated[0].bounds.swap(0, 1);
    repeated[0].bounds[1] = repeated[0].bounds[0].clone();
    let duplicate = question(first, second, &repeated);
    assert!(Isolation::replay(&duplicate, &[], b).is_err());
    let mut invalid = boxes(first);
    invalid[0].point = Some(vec![Rational::zero(); invalid[0].bounds.len()]);
    let mut witness = question(first, second, &invalid);
    witness.quantifier = Quantifier::Existential;
    assert!(Isolation::replay(&witness, &[], b).is_err());
    q.tau = Rational::zero();
    assert!(Isolation::replay(&q, &[], b).is_err());
    q.tau = Rational::one();
    q.quantifier = Quantifier::Existential;
    assert!(Isolation::replay(&q, &[], b).is_err());
    q.quantifier = Quantifier::PerFibre;
    assert_eq!(before, first.owner.cas()?.counts());
    let mut short = ledger(Limits {
        output_bytes: 1,
        ..Limits::default()
    })?;
    assert!(Isolation::replay(&q, &[], &mut short).is_err());
    assert_eq!(short.usage().work, 18);
    assert_eq!(before, first.owner.cas()?.counts());
    Ok(())
}

/// Prove each alternate physical inventory refuses before graph expansion.
fn reject_substitutions() -> TestResult {
    for change in [Change::Sine, Change::Reading, Change::Schedule] {
        let ([x, y], _) = variant(change)?;
        x.with_request(Order::First, |first| {
            y.with_request(Order::Second, |second| {
                let cells = boxes(first);
                let request = question(first, second, &cells);
                let mut b = ledger(Limits {
                    work: 1_000_000_000,
                    ..Limits::default()
                })?;
                if change != Change::Sine {
                    Proof::generate(first, &mut b)?;
                    Proof::generate(second, &mut b)?;
                }
                let before = x.owner.cas()?.counts();
                let refusal = Isolation::replay(&request, &[], &mut b);
                assert!(
                    matches!(refusal, Err(AdmissionError::ValueMismatch)),
                    "{change:?}: {refusal:?}"
                );
                assert_eq!(before, x.owner.cas()?.counts());
                Ok(())
            })
        })?;
    }
    Ok(())
}

/// ´test:integration:sinusoid-physical-isolation´
#[test]
fn sinusoid_physical_isolation() -> TestResult {
    reject_substitutions()?;
    let ([x, y], environment) = circuit()?;
    x.with_request(Order::First, |first| {
        y.with_request(Order::Second, |second| {
            let mut b = ledger(Limits {
                work: 1_000_000_000,
                condition_steps: 10_000_000,
                replay_work: 1_000_000_000,
                ..Limits::default()
            })?;
            preflight(first, second, &mut b)?;
            let cells = boxes(first);
            let mut q = question(first, second, &cells);
            let initial = plan(first, second, environment.clone(), &mut b)?;
            let mut forest = Isolation::propose(&q, initial, &mut b)?.certificate;
            assert!(!forest.complete);
            assert_eq!(forest.nodes.len(), 1);
            let bytes = Isolation::encode(&q, &forest, &mut b)?;
            boundaries(&bytes)?;
            let checked = Isolation::replay(&q, &bytes, &mut b)?;
            let handle = checked.evidence().clone();
            let changed = SinusoidRequest {
                token: first.token,
                ..*second
            };
            let replaced = question(first, &changed, &cells);
            assert!(Isolation::attach(&replaced, &handle, &forest, &mut b).is_err());
            let mut schedules = second.schedules.to_vec();
            schedules.swap(7, 8);
            let altered = SinusoidRequest {
                schedules: &schedules,
                ..*second
            };
            let reversed = question(first, &altered, &cells);
            assert!(Isolation::replay(&reversed, &bytes, &mut b).is_err());
            let mut reordered = boxes(first);
            reordered[0].bounds.swap(0, 1);
            let reordered = question(first, second, &reordered);
            assert!(Isolation::attach(&reordered, &handle, &forest, &mut b).is_err());
            assert!(Isolation::attach(&q, checked.source_expression(), &forest, &mut b).is_err());
            let mut starved = ledger(Limits {
                work: 17,
                ..Limits::default()
            })?;
            assert!(Isolation::encode(&q, &forest, &mut starved).is_err());
            assert_eq!(starved.usage().work, 17);
            assert_eq!(bytes, Isolation::encode(&q, &forest, &mut b)?);
            assert_eq!(
                Isolation::attach(&q, &handle, &forest, &mut b)?.source_expression(),
                checked.source_expression()
            );
            q.versions = &[3, 2];
            assert!(Isolation::attach(&q, &handle, &forest, &mut b).is_err());
            q.versions = &[3, 1];
            q.predicate = Predicate::Rising;
            assert!(Isolation::replay(&q, &bytes, &mut b).is_err());
            q.predicate = Predicate::Level;
            q.window.owned[1] = true;
            assert!(Isolation::attach(&q, &handle, &forest, &mut b).is_err());
            q.window.owned[1] = false;
            q.epsilon = Rational::zero();
            assert!(Isolation::replay(&q, &bytes, &mut b).is_err());
            q.epsilon = Rational::one();
            forest.nodes.clear();
            assert!(Isolation::attach(&q, &handle, &forest, &mut b).is_err());
            assert!(Isolation::replay(&q, &bytes, &mut b).is_ok());
            let mut plan = plan(first, second, environment, &mut b)?;
            let tail = Rational::parse("1/1000000", &mut b)?;
            plan.nodes = 3;
            plan.depth = 1;
            plan.attempts = 1;
            plan.evidence = 3;
            plan.schedule.push(SincosTaylorClaim {
                degree: 4,
                radius: Rational::parse("9/10", &mut b)?,
                sine_tail: tail.clone(),
                cosine_tail: tail,
            });
            q.window.lower.a = Rational::parse("3/2", &mut b)?;
            q.window.upper.a = Rational::parse("15/8", &mut b)?;
            q.window.owned = [true, true];
            let proposal = Isolation::propose(&q, plan, &mut b)?;
            assert!(proposal.exhausted.is_none());
            let forest = proposal.certificate;
            assert!(forest.complete);
            assert_eq!(forest.nodes.len(), 1);
            let Status::Terminal(leaf) = &forest.nodes[0].status else {
                return Err("expected one terminal bracket".into());
            };
            assert!(matches!(
                leaf.as_ref(),
                Leaf::Isolated(_, Disposition::Emit)
            ));
            let bytes = Isolation::encode(&q, &forest, &mut b)?;
            let checked = Isolation::replay(&q, &bytes, &mut b)?;
            Isolation::attach(&q, checked.evidence(), &forest, &mut b)?;
            Ok(())
        })
    })
}

/// Independent live publication words seal before the request borrows expire.
/// ´test:integration:sinusoid-owned-publications´
#[test]
fn sinusoid_owned_publications() -> TestResult {
    let result = checked_snapshot(
        |i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]),
        false,
        false,
        0,
        |_| Ok(()),
    )?;
    for index in 0..7 {
        let refused = checked_snapshot(
            |i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]),
            false,
            false,
            0,
            |sources| {
                match index {
                    5 => sources.swap(0, 1),
                    6 => {
                        sources.pop();
                    }
                    word => sources[0].publication[word] += 1,
                }
                Ok(())
            },
        );
        assert!(refused.is_err());
    }
    assert_eq!(result.versions().len(), result.sources().len() * 5);
    assert!(result.certificate().complete);
    Ok(())
}

/// Refused imports leave the receiving graph intact and preserve prior spend.
fn refuse_replay(q: &SinusoidIsolationRequest<'_>, bytes: &[u8], b: &mut Budget) -> TestResult {
    let count = q.first.owner.cas()?.retained_judgment_count();
    let spent = b.usage().work;
    assert!(Isolation::replay(q, bytes, b).is_err());
    assert_eq!(count, q.first.owner.cas()?.retained_judgment_count());
    assert!(b.usage().work > spent);
    Ok(())
}

/// ´test:integration:sinusoid-independent-replay´
#[test]
fn sinusoid_independent_replay() -> TestResult {
    let (bytes, mut versions) = {
        let (proof, original) = ordinary(
            |i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]),
            false,
            false,
            0,
            |_| Ok(()),
        )?;
        (original.export(&proof)?, proof.versions().to_vec())
    };
    for word in 0..5 {
        versions[word] += 1;
        receive(&versions, false, |q, b| refuse_replay(q, &bytes, b))?;
        versions[word] -= 1;
    }
    // Each original coefficient must still have its full checking allowance.
    let ceiling = 13_384_596;
    receive(&versions, false, |q, _| {
        let mut full = ledger(Limits {
            work: ceiling,
            ..allowance()
        })?;
        Isolation::replay(q, &bytes, &mut full)?;
        Ok(())
    })?;
    receive(&versions, false, |q, _| {
        let mut short = ledger(Limits {
            work: ceiling - 1,
            ..allowance()
        })?;
        let count = q.first.owner.cas()?.retained_judgment_count();
        let prior = short.usage().work;
        let Err(AdmissionError::Algebra(fault)) = Isolation::replay(q, &bytes, &mut short) else {
            return Err("expected a Work refusal".into());
        };
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert!(short.usage().work > prior);
        assert_eq!(count, q.first.owner.cas()?.retained_judgment_count());
        Ok(())
    })?;
    receive(&versions, false, |q, b| {
        q.window.owned[1] = false;
        refuse_replay(q, &bytes, b)?;
        q.window.owned[1] = true;
        refuse_replay(q, &bytes[..bytes.len() - 1], b)?;
        let mut damaged = bytes.clone();
        damaged.push(0);
        refuse_replay(q, &damaged, b)?;
        let mut short = ledger(Limits {
            work: 100,
            ..Limits::default()
        })?;
        let count = q.first.owner.cas()?.retained_judgment_count();
        let prior = short.usage().work;
        let Err(AdmissionError::Algebra(fault)) = Isolation::replay(q, &bytes, &mut short) else {
            return Err("expected a Work refusal".into());
        };
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert!(short.usage().work > prior);
        assert_eq!(count, q.first.owner.cas()?.retained_judgment_count());
        Isolation::replay(q, &bytes, b)?;
        Ok(())
    })
}

/// Determine the staged ceiling independently for identical logical publications.
/// ´test:integration:attachment-storage´
#[test]
fn attachment_storage() -> TestResult {
    for (spare, peak) in [(0, 1_007_028), (131_072, 1_134_708)] {
        let exact = Limits {
            staged_payload_bytes: peak,
            work: 2_162_454,
            ..allowance()
        };
        let owner = capacity_control(spare, exact.clone())?;
        assert_eq!(owner.retained_payload_bytes(), 97_703);
        for short in [
            Limits {
                staged_payload_bytes: peak - 1,
                ..exact.clone()
            },
            Limits {
                work: exact.work - 1,
                ..exact
            },
        ] {
            assert!(capacity_control(spare, short).is_err());
        }
    }
    Ok(())
}
