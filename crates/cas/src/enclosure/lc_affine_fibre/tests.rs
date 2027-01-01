// SPDX-License-Identifier: AGPL-3.0-only
//! Independent exact timing topology, restoration and mutation controls.

use super::*;
use crate::budget::{Budget, Limits};
use crate::{Cas, Fault, FaultKind, InvalidCode};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn ledger() -> Result<Budget, Fault> {
    Budget::new(Limits::default())
}

fn wide() -> Result<Budget, Fault> {
    Budget::new(Limits::blind_cubic())
}

fn invalid_code(result: Result<impl Sized, Fault>, code: InvalidCode) {
    assert_eq!(
        result.err().map(|fault| fault.kind),
        Some(FaultKind::Invalid(code))
    );
}

fn topology_refusal(result: Result<impl Sized, Fault>) {
    let fault = result.err().expect("expected topology refusal");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, TOPOLOGY_AT);
}

fn sign_refusal(result: Result<impl Sized, Fault>) {
    let fault = result.err().expect("expected sign refusal");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, SIGN_AT);
}

fn q(n: i64, d: u64, b: &mut Budget) -> Result<Rational, Fault> {
    Rational::from_ratio(n, d, b)
}

fn pi(b: &mut Budget) -> Result<PiBoundCertificate, Fault> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [q(74, 375, b)?, q(1, 239, b)?],
        lower: q(128, 41, b)?,
        upper: q(640, 203, b)?,
    })
}

fn request(
    rate: [i64; 2],
    initial: [i64; 2],
    observations: Vec<([i64; 2], [i64; 2])>,
) -> Result<TimingRequest, Fault> {
    let b = &mut ledger()?;
    let observations = observations
        .into_iter()
        .map(|(time, phase)| {
            Ok(TimingObservation {
                time: [q(time[0], 1, b)?, q(time[1], 1, b)?],
                phase: [q(phase[0], 1, b)?, q(phase[1], 1, b)?],
                time_declarations: vec![[q(time[0], 1, b)?, q(time[1], 1, b)?]],
                phase_declarations: vec![[q(phase[0], 1, b)?, q(phase[1], 1, b)?]],
                lift: 0,
                lift_domain: [0, 0],
            })
        })
        .collect::<Result<Vec<_>, Fault>>()?;
    let mut source_order = vec![
        TimingSourceSlot {
            kind: TimingSourceKind::Rate,
            declaration: 0,
        },
        TimingSourceSlot {
            kind: TimingSourceKind::Initial,
            declaration: 0,
        },
    ];
    for index in 0..observations.len() {
        source_order.push(TimingSourceSlot {
            kind: TimingSourceKind::Time(index),
            declaration: 0,
        });
        source_order.push(TimingSourceSlot {
            kind: TimingSourceKind::Phase(index),
            declaration: 0,
        });
    }
    Ok(TimingRequest {
        epoch: "test epoch".into(),
        nominal: vec![Rational::zero(); observations.len()],
        source_order,
        rate: [q(rate[0], 1, b)?, q(rate[1], 1, b)?],
        initial: [q(initial[0], 1, b)?, q(initial[1], 1, b)?],
        source_versions: vec![1; observations.len() * 2 + 2],
        rate_declarations: vec![[q(rate[0], 1, b)?, q(rate[1], 1, b)?]],
        initial_declarations: vec![[q(initial[0], 1, b)?, q(initial[1], 1, b)?]],
        observations,
        pi: pi(b)?,
        revision: 1,
    })
}

fn exact(value: &PiAffine, expected: i64) -> TestResult {
    assert_eq!(value.base, q(expected, 1, &mut ledger()?)?);
    assert_eq!(value.pi, Rational::zero());
    Ok(())
}

/// Topology and row entries refuse at zero Work; later refusals retain the debit.
/// ´test:unit:lc-affine-entry-work-before-sizing-and-rows´
#[test]
fn lc_affine_entry_work_before_sizing_and_rows() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let cas = Cas::new(Limits::default())?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut ledger()?)?;
    let topology = receipt.topology(&cas, &mut ledger()?)?;
    let mut zero = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    let fault = topology.copy_charged(&mut zero).expect_err("entry Work");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(zero.usage().work, 0);
    let mut late = Budget::new(Limits {
        work: 1,
        output_bytes: 0,
        ..Limits::default()
    })?;
    let fault = topology
        .copy_charged(&mut late)
        .expect_err("output refusal");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::OutputBytes,
            ..
        }
    ));
    assert_eq!(late.usage().work, 1);

    let mut bad = original;
    bad.source_versions.pop();
    let mut zero = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    let fault = claim::rows(&bad, &mut zero).err().expect("entry Work");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(zero.usage().work, 0);
    let mut late = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    let fault = claim::rows(&bad, &mut late).err().expect("source count");
    assert!(matches!(fault.kind, FaultKind::Invalid(_)));
    assert_eq!(late.usage().work, 1);
    Ok(())
}

#[test]
fn lc_affine_timing_expected_claim() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let cas = Cas::new(Limits::default())?;
    let mut construct_budget = ledger()?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut construct_budget)?;
    assert_eq!(construct_budget.usage().work, 1_160_505);
    assert_eq!(receipt.formal_schema().name, "lc-affine-fibre");
    let topology = receipt.topology(&cas, &mut ledger()?)?;
    assert_eq!(topology.dimension, Dimension::Polygon);
    assert_eq!(topology.vertices.len(), 4);
    assert_eq!(topology.edges.len(), 4);
    let mut copy_budget = ledger()?;
    let copy = topology.copy_charged(&mut copy_budget)?;
    assert_eq!(&copy, topology);
    assert_eq!(copy_budget.usage().work, 57);
    let output_short = Limits {
        output_bytes: 1_535,
        ..Limits::default()
    };
    assert!(matches!(
        topology.copy_charged(&mut Budget::new(output_short)?),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::OutputBytes,
                ..
            },
            ..
        })
    ));
    let staged_short = Limits {
        staged_payload_bytes: 3_071,
        ..Limits::default()
    };
    assert!(matches!(
        topology.copy_charged(&mut Budget::new(staged_short)?),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            },
            ..
        })
    ));
    for (vertex, [rate, phase]) in topology
        .vertices
        .iter()
        .zip([[1, 0], [1, 1], [2, 0], [2, 1]])
    {
        exact(&vertex.point[0], rate)?;
        exact(&vertex.point[1], phase)?;
    }
    let mut spurious = topology.clone();
    spurious.vertices.push(Vertex {
        point: [
            PiAffine::rational(q(3, 1, &mut ledger()?)?),
            PiAffine::rational(Rational::zero()),
        ],
        active: Vec::new(),
    });
    assert!(check::verify(&original, &spurious, &mut ledger()?).is_err());
    let certificate = receipt.certificate(&cas, &mut ledger()?)?;
    let mut receiver = Cas::new(Limits::default())?;
    let mut replay_budget = ledger()?;
    let replay = receiver.check_lc_affine_timing(&original, &certificate, &mut replay_budget)?;
    assert_eq!(replay_budget.usage().work, 826_461);
    let mut apply_budget = ledger()?;
    receipt.apply(&cas, &original, &mut apply_budget)?;
    assert_eq!(apply_budget.usage().work, 2_237);
    assert_eq!(replay.topology(&receiver, &mut ledger()?)?, topology);
    Ok(())
}

#[test]
fn lc_affine_timing_incidence() -> TestResult {
    for (rate, initial, phase, dimension, vertices, edges) in [
        ([1, 2], [0, 1], [2, 3], Dimension::Empty, 0, 0),
        ([1, 1], [0, 0], [0, 0], Dimension::Point, 1, 0),
        ([1, 2], [0, 0], [0, 0], Dimension::Segment, 2, 1),
        ([1, 2], [0, 1], [0, 1], Dimension::Polygon, 4, 4),
    ] {
        let original = request(rate, initial, vec![([0, 0], phase)])?;
        let cas = Cas::new(Limits::default())?;
        let receipt = cas.construct_lc_affine_timing(&original, &mut ledger()?)?;
        let topology = receipt.topology(&cas, &mut ledger()?)?;
        assert_eq!(topology.dimension, dimension);
        assert_eq!(topology.vertices.len(), vertices);
        assert_eq!(topology.edges.len(), edges);
        if dimension != Dimension::Empty {
            let omitted = Topology {
                dimension: Dimension::Empty,
                vertices: Vec::new(),
                edges: Vec::new(),
            };
            assert!(check::verify(&original, &omitted, &mut ledger()?).is_err());
        }
        let mut missing = topology.clone();
        if !missing.vertices.is_empty() {
            missing.vertices.pop();
            assert!(check::verify(&original, &missing, &mut ledger()?).is_err());
        }
        let mut bad_dimension = topology.clone();
        bad_dimension.dimension = Dimension::Empty;
        if dimension != Dimension::Empty {
            assert!(check::verify(&original, &bad_dimension, &mut ledger()?).is_err());
        }
    }
    Ok(())
}

#[test]
fn lc_affine_timing_restoration() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 2], [1, 2]), ([1, 3], [1, 3])])?;
    let cas = Cas::new(Limits::default())?;
    let mut construct_budget = wide()?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut construct_budget)?;
    assert_eq!(construct_budget.usage().work, 2_654_977);
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(Limits::default())?;
    let mut replay = wide()?;
    receiver.check_lc_affine_timing(&original, &certificate, &mut replay)?;
    assert_eq!(replay.usage().work, 2_058_221);
    let topology = receipt.topology(&cas, &mut wide()?)?;
    for vertex in &topology.vertices {
        let witness = receipt.restore(&cas, &original, &vertex.point, &mut wide()?)?;
        assert_eq!(witness.timestamps.len(), 2);
        assert_eq!(witness.rate, vertex.point[0]);
        assert_eq!(witness.initial, vertex.point[1]);
    }
    let point = [
        PiAffine::rational(Rational::one()),
        PiAffine::rational(Rational::zero()),
    ];
    // Two coordinates: one and three zeros, each denominator uses one byte.
    let price = 1 + 2 + 5;
    for (work, spent) in [(price, price), (price - 1, 1)] {
        let mut caller = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        assert_eq!(charge::restore(&point, &mut caller).is_ok(), work == price);
        assert_eq!(caller.usage().work, spent);
    }
    let witness = receipt.restore(&cas, &original, &point, &mut wide()?)?;
    for time in &witness.timestamps {
        exact(&time.numerator, 1)?;
        exact(&time.denominator, 1)?;
    }
    let mut changed = original.clone();
    changed.initial[1] = Rational::zero();
    changed.initial_declarations[0][1] = Rational::zero();
    changed.source_versions[1] += 1;
    let mut changed_budget = wide()?;
    topology_refusal(receipt.restore(&cas, &changed, &point, &mut changed_budget));
    // This pin distinguishes the topology refusal from a later sign refusal.
    assert_eq!(changed_budget.usage().work, 1_159_860);
    let mut apply_budget = wide()?;
    receipt.apply(&cas, &original, &mut apply_budget)?;
    assert_eq!(apply_budget.usage().work, 3_205);
    let mut default_budget = ledger()?;
    receipt.apply(&cas, &original, &mut default_budget)?;
    assert_eq!(default_budget.usage().work, 3_205);
    let mut version_only = changed;
    version_only.initial = original.initial.clone();
    version_only.initial_declarations = original.initial_declarations.clone();
    assert!(receipt.apply(&cas, &version_only, &mut wide()?).is_ok());
    Ok(())
}

#[test]
fn lc_affine_timing_mutations() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let cas = Cas::new(Limits::default())?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut ledger()?)?;
    let bytes = receipt
        .certificate(&cas, &mut ledger()?)?
        .to_bytes(&mut ledger()?)?;
    let mut receiver = Cas::new(Limits::default())?;
    let before = receiver.counts();
    let mut changed = original.clone();
    changed.source_versions[0] += 1;
    assert!(
        receiver
            .check_lc_affine_timing(
                &changed,
                &Certificate::from_bytes(&bytes, &mut ledger()?)?,
                &mut ledger()?
            )
            .is_err()
    );
    assert_eq!(receiver.counts(), before);
    let mut corrupt = bytes;
    corrupt.push(0);
    assert!(
        receiver
            .check_lc_affine_timing(
                &original,
                &Certificate::from_bytes(&corrupt, &mut ledger()?)?,
                &mut ledger()?
            )
            .is_err()
    );
    assert_eq!(receiver.counts(), before);
    let mut incomplete = original.clone();
    incomplete.observations[0].lift_domain = [1, 1];
    assert!(
        cas.construct_lc_affine_timing(&incomplete, &mut ledger()?)
            .is_err()
    );
    let omitted_feasible = request([1, 1], [0, 0], vec![([0, 0], [0, 7])])?;
    assert!(
        cas.construct_lc_affine_timing(&omitted_feasible, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

#[test]
fn lc_affine_timing_stale_same_version() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let cas = Cas::new(Limits::default())?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut ledger()?)?;
    let mut stale = original;
    stale.rate[1] = q(3, 1, &mut ledger()?)?;
    stale.rate_declarations[0][1] = q(3, 1, &mut ledger()?)?;
    invalid_code(
        receipt.apply(&cas, &stale, &mut ledger()?),
        InvalidCode::UnsupportedCertificate,
    );
    stale.source_versions[0] += 1;
    let mut changed_budget = ledger()?;
    assert!(receipt.apply(&cas, &stale, &mut changed_budget).is_ok());
    assert_eq!(changed_budget.usage().work, 1_160_439);
    Ok(())
}

#[test]
fn lc_affine_timing_changed_live_incidence() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let cas = Cas::new(Limits::default())?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut ledger()?)?;
    let mut changed = original;
    changed.initial = [Rational::one(), Rational::one()];
    changed.initial_declarations[0] = changed.initial.clone();
    changed.source_versions[1] += 1;
    let mut b = ledger()?;
    topology_refusal(receipt.apply(&cas, &changed, &mut b));
    // This pin distinguishes the topology refusal from a later sign refusal.
    assert_eq!(b.usage().work, 659_186);
    Ok(())
}

#[test]
fn lc_affine_timing_sign_stratum() -> TestResult {
    let mut original = request([1, 2], [0, 1], vec![([1, 1], [0, 4]), ([2, 2], [0, 6])])?;
    let a_upper = q(7, 2, &mut wide()?)?;
    let b_upper = q(27, 5, &mut wide()?)?;
    original.observations[0].phase[1] = a_upper.clone();
    original.observations[0].phase_declarations[0][1] = a_upper;
    original.observations[1].phase[1] = b_upper.clone();
    original.observations[1].phase_declarations[0][1] = b_upper;
    let cas = Cas::new(Limits::default())?;
    let mut budget = wide()?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut budget)?;
    assert_eq!(budget.usage().work, 2_609_745);
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(Limits::default())?;
    let mut replay_budget = wide()?;
    receiver.check_lc_affine_timing(&original, &certificate, &mut replay_budget)?;
    assert_eq!(replay_budget.usage().work, 2_052_358);
    assert!(matches!(
        receiver.check_lc_affine_timing(&original, &certificate, &mut ledger()?),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    assert!(matches!(
        cas.construct_lc_affine_timing(&original, &mut ledger()?),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    let mut budget = wide()?;
    receipt.apply(&cas, &original, &mut budget)?;
    assert_eq!(budget.usage().work, 3_197);
    let mut same_stratum = original.clone();
    let close = q(53, 10, &mut wide()?)?;
    same_stratum.observations[1].phase[1] = close.clone();
    same_stratum.observations[1].phase_declarations[0][1] = close;
    same_stratum.source_versions[5] += 1;
    let mut budget = wide()?;
    receipt.apply(&cas, &same_stratum, &mut budget)?;
    assert_eq!(budget.usage().work, 2_613_211);
    let mut changed = original.clone();
    let flip = q(28, 5, &mut wide()?)?;
    changed.observations[1].phase[1] = flip.clone();
    changed.observations[1].phase_declarations[0][1] = flip;
    changed.source_versions[5] += 1;
    assert_eq!(
        claim::propose(&original, &mut wide()?)?,
        claim::propose(&changed, &mut wide()?)?
    );
    let two = q(2, 1, &mut wide()?)?;
    let before = q(27, 5, &mut wide()?)?
        .sub(&q(7, 2, &mut wide()?)?, &mut wide()?)?
        .sub(&two, &mut wide()?)?;
    let after = q(28, 5, &mut wide()?)?
        .sub(&q(7, 2, &mut wide()?)?, &mut wide()?)?
        .sub(&two, &mut wide()?)?;
    assert_eq!(before, q(-1, 10, &mut wide()?)?);
    assert_eq!(after, q(1, 10, &mut wide()?)?);
    let old_signs = claim::predicates(&original, &mut wide()?)?;
    let new_signs = claim::predicates(&changed, &mut wide()?)?;
    assert_eq!(old_signs.len(), new_signs.len());
    let flipped_index = old_signs
        .iter()
        .zip(&new_signs)
        .position(|(old, new)| {
            old.image == [before.clone(), before.clone()]
                && new.image == [after.clone(), after.clone()]
        })
        .expect("a <= 2 residual at the upper-row intersection");
    assert_eq!(flipped_index, 113);
    assert!(
        old_signs
            .iter()
            .zip(&new_signs)
            .any(|(old, new)| old.required != new.required)
    );
    sign_refusal(receipt.apply(&cas, &changed, &mut wide()?));
    Ok(())
}

#[test]
fn lc_affine_timing_pi_lift_and_boundaries() -> TestResult {
    let mut lifted = request([1, 2], [0, 1], vec![([0, 0], [-6, -6])])?;
    lifted.observations[0].lift = 1;
    lifted.observations[0].lift_domain = [1, 1];
    let cas = Cas::new(Limits::default())?;
    let mut construct_budget = ledger()?;
    let receipt = cas.construct_lc_affine_timing(&lifted, &mut construct_budget)?;
    let construction_work = construct_budget.usage().work;
    assert_eq!(construction_work, 1_163_149);
    let topology = receipt.topology(&cas, &mut ledger()?)?;
    assert_eq!(topology.dimension, Dimension::Segment);
    assert_eq!(topology.vertices.len(), 2);
    for vertex in &topology.vertices {
        assert_eq!(vertex.point[1].base, q(-6, 1, &mut ledger()?)?);
        assert_eq!(vertex.point[1].pi, q(2, 1, &mut ledger()?)?);
        let witness = receipt.restore(&cas, &lifted, &vertex.point, &mut ledger()?)?;
        assert_eq!(witness.timestamps.len(), 1);
        assert_eq!(
            witness.timestamps[0].numerator,
            PiAffine::rational(Rational::zero())
        );
    }
    let (rows, _) = claim::rows(&lifted, &mut ledger()?)?;
    let two = q(2, 1, &mut ledger()?)?;
    assert!(rows.iter().any(|row| row.bound.pi == two));
    let exact_limit = Limits {
        work: construction_work,
        ..Limits::default()
    };
    let mut exact_budget = Budget::new(exact_limit)?;
    cas.construct_lc_affine_timing(&lifted, &mut exact_budget)?;
    assert_eq!(exact_budget.usage().work, construction_work);
    let one_below = Limits {
        work: construction_work - 1,
        ..Limits::default()
    };
    assert!(matches!(
        cas.construct_lc_affine_timing(&lifted, &mut Budget::new(one_below)?),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    let mut undecided = lifted;
    let near_pi = q(-44, 7, &mut ledger()?)?;
    undecided.observations[0].phase = [near_pi.clone(), near_pi.clone()];
    undecided.observations[0].phase_declarations[0] = [near_pi.clone(), near_pi];
    undecided.initial = [Rational::zero(), Rational::zero()];
    undecided.initial_declarations[0] = undecided.initial.clone();
    invalid_code(
        cas.construct_lc_affine_timing(&undecided, &mut ledger()?),
        InvalidCode::PendingPremise,
    );
    Ok(())
}

/// Four declarations, eight source slots, ten epoch bytes and seventeen
/// rational occurrences (nine zero numerators) plus one observation and entry.
#[test]
fn receipt_input_boundaries() -> TestResult {
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let price = 1 + 4 + 8 + 10 + (17 * 2 - 9) + 1;
    let mut sum = charge::Measure::default();
    sum.add(u64::MAX)?;
    assert!(sum.add(1).is_err());
    for (limit, spent) in [(0, 0), (1, 1), (price - 1, 1), (price, price)] {
        let mut b = Budget::new(Limits {
            work: limit,
            ..Limits::default()
        })?;
        let admitted = original.admit(0, &mut b);
        assert_eq!(admitted.is_ok(), limit == price);
        assert_eq!(b.usage().work, spent);
    }
    let mut malformed = original.clone();
    malformed.observations[0]
        .time_declarations
        .resize(9, original.rate);
    let mut b = Budget::new(Limits {
        work: 1,
        matrix_entries: 8,
        ..Limits::default()
    })?;
    let cas = Cas::new(Limits::default())?;
    let failure = cas
        .construct_lc_affine_timing(&malformed, &mut b)
        .expect_err("nested header");
    assert!(matches!(
        failure.kind,
        FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::MatrixEntries,
            ..
        }
    ));
    assert_eq!(b.usage().work, 1);
    Ok(())
}

/// Reconcile forwarding with independent children under bounded observation.
#[test]
fn receipt_forwarding_and_observation() -> TestResult {
    use crate::testing::work_trace::{observed, without_observation};
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let cas = Cas::new(Limits::default())?;
    let receipt = cas.construct_lc_affine_timing(&original, &mut wide()?)?;
    let mut children = wide()?;
    receipt.topology(&cas, &mut children)?;
    let wire = receipt
        .certificate(&cas, &mut wide()?)?
        .to_bytes(&mut children)?;
    let run = || -> Result<_, Fault> {
        let mut b = wide()?;
        let certificate = receipt.certificate(&cas, &mut b)?;
        Ok((certificate, b.usage().work))
    };
    let plain = without_observation(run)?;
    let (seen, report) = observed(4096, run);
    assert_eq!(seen?, plain);
    assert_eq!(plain.1, children.usage().work);
    assert_eq!(plain.0.to_bytes(&mut wide()?)?, wire);
    assert!(report.complete);
    let (limited, loss) = observed(0, run);
    assert_eq!(limited?, plain);
    assert!(!loss.complete);
    Ok(())
}

#[test]
fn affine_wire_layout_and_shapes() -> TestResult {
    assert_eq!(size_of::<[Rational; 2]>(), 144);
    assert_eq!(size_of::<TimingObservation>(), 360);
    assert_eq!(size_of::<Rational>(), 72);
    assert_eq!(size_of::<TimingSourceSlot>(), 24);
    assert_eq!(size_of::<u64>(), 8);
    assert_eq!(size_of::<Vertex>(), 312);
    assert_eq!(size_of::<Edge>(), 32);
    for (rate, initial, phase, dimension, vertices, edges) in [
        ([1, 2], [0, 1], [2, 3], Dimension::Empty, 0, 0),
        ([1, 1], [0, 0], [0, 0], Dimension::Point, 1, 0),
        ([1, 2], [0, 0], [0, 0], Dimension::Segment, 2, 1),
        ([1, 2], [0, 1], [0, 1], Dimension::Polygon, 4, 4),
    ] {
        let original = request(rate, initial, vec![([0, 0], phase)])?;
        let cas = Cas::new(Limits::default())?;
        let receipt = cas.construct_lc_affine_timing(&original, &mut ledger()?)?;
        let topology = receipt.topology(&cas, &mut ledger()?)?;
        assert_eq!(topology.dimension, dimension);
        assert_eq!(topology.vertices.len(), vertices);
        assert_eq!(topology.edges.len(), edges);
        let bytes = wire::encode(&[], topology, &mut wide()?)?;
        // Each coordinate pair has four signs and eight magnitude lengths.
        let active = topology.vertices.iter().map(|v| v.active.len());
        let supporting = topology.edges.iter().map(|e| e.supports.len());
        let indices = active.sum::<usize>();
        let supports = supporting.sum::<usize>();
        let rows = indices + supports;
        let magnitudes = bytes.len() - 21 - 40 * vertices - 12 * edges - 4 * rows;
        let storage = (312 * vertices + 32 * edges + 4 * rows + 2 * magnitudes) as u64;
        let mut budget = wide()?;
        assert_eq!(&wire::decode(&bytes, &[], &mut budget)?, topology);
        let work = budget.usage().work;
        for (limit, staged_payload_bytes, success) in [
            (work, storage, true),
            (work - 1, storage, false),
            (work, storage.saturating_sub(1), storage == 0),
        ] {
            let mut caller = Budget::new(Limits {
                work: limit,
                staged_payload_bytes,
                ..Limits::blind_cubic()
            })?;
            assert_eq!(wire::decode(&bytes, &[], &mut caller).is_ok(), success);
        }
    }
    Ok(())
}

#[test]
fn affine_wire_refusal_prefixes() -> TestResult {
    use crate::budget::BudgetKind::{MatrixEntries, StagedPayloadBytes, Work};

    let exhausted = |kind, limit, needed| Fault::exhausted(kind, limit, needed, AT).kind;
    let encoding = FaultKind::Invalid(InvalidCode::Encoding);
    let mut frame = b"NRZLAT01".to_vec();
    frame.extend_from_slice(&[0; 5]);
    frame.extend_from_slice(&1_u32.to_le_bytes());
    frame.push(255);
    for (matrix_entries, staged_payload_bytes, work, spent, expected) in [
        (0, 312, 26, 24, exhausted(MatrixEntries, 0, 1)),
        (1, 311, 26, 24, exhausted(StagedPayloadBytes, 311, 312)),
        (1, 312, 24, 24, exhausted(Work, 24, 25)),
        (1, 312, 25, 25, exhausted(Work, 25, 26)),
        (1, 312, 26, 26, encoding),
    ] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes,
            work,
            matrix_entries,
            ..Limits::blind_cubic()
        })?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame, &[], &mut caller).expect_err("vertex");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, spent);
    }
    frame.pop();
    let mut short = wide()?;
    short.work(7, AT)?;
    let fault = wire::decode(&frame, &[], &mut short).expect_err("short vertex frame");
    assert_eq!(fault.kind, encoding);
    assert_eq!(short.usage().work, 24);

    frame.truncate(13);
    frame.extend_from_slice(&0_u32.to_le_bytes());
    frame.extend_from_slice(&1_u32.to_le_bytes());
    frame.extend_from_slice(&[0; 8]);
    for (limit, expected) in [
        (28, exhausted(Work, 28, 29)),
        (29, exhausted(Work, 29, 33)),
        (37, encoding),
    ] {
        let mut caller = Budget::new(Limits {
            work: limit,
            ..Limits::blind_cubic()
        })?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame, &[], &mut caller).expect_err("edge");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, limit);
    }
    let mut original = request([1, 2], [1, 2], Vec::new())?;
    original.source_versions = vec![1, u64::MAX];
    let mut scope = wire::scope(&original, &mut wide()?)?;
    let end = scope
        .windows(8)
        .position(|bytes| bytes == u64::MAX.to_le_bytes())
        .ok_or("missing source version")?
        + 8;
    let start = end - 34;
    let mut prefix = wide()?;
    let fault = wire::decode_scope(&scope[..start], &mut prefix).expect_err("short slots");
    assert_eq!(fault.kind, encoding);
    let paid = prefix.usage().work;
    // Two ranges, eight unit-width numerator/denominator pairs and the epoch.
    let prior = 2 * 144 + 8 * 4 + 2 * u64::try_from(original.epoch.len())?;
    let storage = exhausted(StagedPayloadBytes, prior + 63, prior + 64);
    let unpaid = exhausted(Work, paid + 1, paid + 2);
    for (length, bytes, extra, retained, expected) in [
        (34, 63, 2, 0, storage),
        (34, 64, 1, 0, unpaid),
        (34, 64, 2, 2, exhausted(Work, paid + 2, paid + 3)),
        (17, 64, 19, 19, encoding),
        (34, 64, 36, 36, encoding),
    ] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: prior + bytes,
            work: paid + extra,
            ..Limits::blind_cubic()
        })?;
        let truncated = &scope[..start + length];
        let fault = wire::decode_scope(truncated, &mut caller).expect_err("source slots");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, paid + retained);
    }
    scope[start] = 255;
    let mut caller = wide()?;
    let fault = wire::decode_scope(&scope, &mut caller).expect_err("source tag");
    assert_eq!(fault.kind, claim::invalid().kind);
    assert_eq!(caller.usage().work, paid + 7);
    Ok(())
}

#[test]
fn affine_wire_observation_and_retry() -> TestResult {
    use crate::testing::work_trace::{observed, without_observation};
    let original = request([1, 2], [0, 1], vec![([0, 0], [0, 1])])?;
    let scope = wire::scope(&original, &mut wide()?)?;
    let run = || -> Result<_, Fault> {
        let mut caller = wide()?;
        caller.work(7, AT)?;
        for end in 0..scope.len() {
            assert!(wire::decode_scope(&scope[..end], &mut caller).is_err());
        }
        let prior = caller.usage().work;
        let decoded = wire::decode_scope(&scope, &mut caller)?;
        assert_eq!(wire::scope(&decoded, &mut wide()?)?, scope);
        Ok((prior, caller.usage().work))
    };
    let plain = without_observation(run)?;
    let (seen, _) = observed(4096, run);
    assert_eq!(seen?, plain);
    Ok(())
}
