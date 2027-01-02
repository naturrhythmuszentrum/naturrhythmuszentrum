// SPDX-License-Identifier: AGPL-3.0-only
//! Exact clock-phase branch controls.

use super::*;
use crate::budget::{Budget, BudgetKind, Limits};
use crate::{Cas, Fault, FaultKind, InvalidCode};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Construct the wide finite caller ledger.
fn wide() -> Result<Budget, Fault> {
    Budget::new(Limits::blind_cubic())
}
/// Construct an exact small integer rational.
fn q(value: i64, b: &mut Budget) -> Result<Rational, Fault> {
    Rational::from_ratio(value, 1, b)
}
/// Construct the checked Machin pi certificate fixture.
fn pi(b: &mut Budget) -> Result<PiBoundCertificate, Fault> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [
            Rational::from_ratio(74, 375, b)?,
            Rational::from_ratio(1, 239, b)?,
        ],
        lower: Rational::from_ratio(128, 41, b)?,
        upper: Rational::from_ratio(640, 203, b)?,
    })
}
/// Construct the complete one-observation fixture.
fn request() -> Result<ClockPhaseRequest, Fault> {
    let b = &mut wide()?;
    let rate = [q(1, b)?, q(2, b)?];
    let initial = [q(0, b)?, q(1, b)?];
    let clock = [q(0, b)?, q(1, b)?];
    let offset = [q(0, b)?, q(1, b)?];
    let time = [
        Rational::from_ratio(5, 4, b)?,
        Rational::from_ratio(3, 2, b)?,
    ];
    let measured = [q(0, b)?, q(4, b)?];
    let physical = [q(1, b)?, q(4, b)?];
    let kinds = [
        ClockPhaseSourceKind::Rate,
        ClockPhaseSourceKind::Initial,
        ClockPhaseSourceKind::Clock,
        ClockPhaseSourceKind::Offset,
        ClockPhaseSourceKind::Time(0),
        ClockPhaseSourceKind::Measured(0),
        ClockPhaseSourceKind::Physical(0),
    ];
    Ok(ClockPhaseRequest {
        rate: rate.clone(),
        rate_declarations: vec![rate],
        initial: initial.clone(),
        initial_declarations: vec![initial],
        clock: clock.clone(),
        clock_declarations: vec![clock],
        offset: offset.clone(),
        offset_declarations: vec![offset],
        observations: vec![ClockPhaseObservation {
            reported: q(1, b)?,
            time_declarations: vec![time],
            measured_declarations: vec![measured],
            physical_declarations: vec![physical],
            lift: 0,
            lift_domain: [0, 0],
        }],
        epoch: "joint epoch".into(),
        source_order: kinds
            .map(|kind| ClockPhaseSourceSlot {
                kind,
                declaration: 0,
            })
            .to_vec(),
        source_versions: vec![1; 7],
        pi: pi(b)?,
        revision: 1,
    })
}

/// Embed four integer coordinates as exact affine values.
fn point(values: [i64; 4]) -> Result<[PiAffine; 4], Fault> {
    let b = &mut wide()?;
    Ok(values.map(|value| PiAffine::rational(q(value, b).expect("small integer"))))
}

#[test]
/// Compare the complete vertex, active-row and edge oracle with the checked fibre.
#[expect(
    clippy::too_many_lines,
    reason = "the exact external vertex and edge oracle is kept together"
)]
fn lc_affine_clock_phase_expected_claim() -> TestResult {
    let original = request()?;
    let cas = Cas::new(Limits::blind_cubic())?;
    assert_eq!(claim::rows(&original, &mut wide()?)?.0.len(), 14);
    let mut construction = wide()?;
    let receipt = cas.construct_lc_affine_clock_phase(&original, &mut construction)?;
    let topology = receipt.topology(&cas, &mut wide()?)?;
    assert_eq!(topology.dimension, Some(4));
    // Enumerated outside Rust from the 14 rational inequalities by independent
    // Fraction Gaussian elimination of every four-row subset, then row evaluation.
    let expected = [
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(-3, 4, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 4, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(-1, 2, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 4, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 4, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 4, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 4, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(5, 4, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 4, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(3, 2, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(-1, 2, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(3, 2, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(Rational::from_ratio(1, 2, &mut wide()?)?),
        ],
        [
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(q(2, &mut wide()?)?),
            PiAffine::rational(q(0, &mut wide()?)?),
            PiAffine::rational(q(1, &mut wide()?)?),
        ],
    ];
    let active = [
        vec![0, 2, 7, 8],
        vec![0, 2, 7, 9],
        vec![0, 2, 6, 8],
        vec![0, 3, 7, 8],
        vec![0, 2, 6, 9],
        vec![0, 3, 7, 9],
        vec![0, 3, 6, 8],
        vec![0, 3, 6, 9],
        vec![1, 2, 7, 8],
        vec![1, 2, 7, 9],
        vec![1, 2, 6, 8],
        vec![1, 3, 7, 8],
        vec![1, 2, 6, 9],
        vec![1, 3, 7, 9, 13],
        vec![1, 3, 6, 8],
        vec![1, 3, 6, 9, 11, 13],
    ];
    let edges = [
        ([0, 1], vec![0, 2, 7]),
        ([0, 2], vec![0, 2, 8]),
        ([0, 3], vec![0, 7, 8]),
        ([0, 8], vec![2, 7, 8]),
        ([1, 4], vec![0, 2, 9]),
        ([1, 5], vec![0, 7, 9]),
        ([1, 9], vec![2, 7, 9]),
        ([2, 4], vec![0, 2, 6]),
        ([2, 6], vec![0, 6, 8]),
        ([2, 10], vec![2, 6, 8]),
        ([3, 5], vec![0, 3, 7]),
        ([3, 6], vec![0, 3, 8]),
        ([3, 11], vec![3, 7, 8]),
        ([4, 7], vec![0, 6, 9]),
        ([4, 12], vec![2, 6, 9]),
        ([5, 7], vec![0, 3, 9]),
        ([5, 13], vec![3, 7, 9]),
        ([6, 7], vec![0, 3, 6]),
        ([6, 14], vec![3, 6, 8]),
        ([7, 15], vec![3, 6, 9]),
        ([8, 9], vec![1, 2, 7]),
        ([8, 10], vec![1, 2, 8]),
        ([8, 11], vec![1, 7, 8]),
        ([9, 12], vec![1, 2, 9]),
        ([9, 13], vec![1, 7, 9]),
        ([10, 12], vec![1, 2, 6]),
        ([10, 14], vec![1, 6, 8]),
        ([11, 13], vec![1, 3, 7]),
        ([11, 14], vec![1, 3, 8]),
        ([12, 15], vec![1, 6, 9]),
        ([13, 15], vec![1, 3, 9, 13]),
        ([14, 15], vec![1, 3, 6]),
    ];
    assert_eq!(topology.vertices.len(), expected.len());
    for ((vertex, coordinates), rows) in topology.vertices.iter().zip(expected).zip(active) {
        assert_eq!(vertex.point, coordinates);
        assert_eq!(vertex.active, rows);
    }
    assert_eq!(topology.edges.len(), edges.len());
    for (edge, (ends, supports)) in topology.edges.iter().zip(edges) {
        assert_eq!(edge.ends, ends);
        assert_eq!(edge.supports, supports);
    }
    assert_eq!(receipt.formal_schema(), &SCHEMA);
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let mut replay = wide()?;
    let checked_receipt =
        receiver.check_lc_affine_clock_phase(&original, &certificate, &mut replay)?;
    assert_eq!(checked_receipt.topology(&receiver, &mut wide()?)?, topology);
    let mut apply = wide()?;
    let (same, _) = receipt.apply(&cas, &original, &mut apply)?;
    assert!(matches!(same, std::borrow::Cow::Borrowed(_)));
    assert_eq!(construction.usage().work, 482_464_271);
    assert_eq!(replay.usage().work, 281_159_078);
    let mut scope_charge = wide()?;
    let encoded = wire::scope(&original, &mut wide()?)?;
    assert_eq!(wire::decode_scope(&encoded, &mut scope_charge)?, original);
    assert_eq!(scope_charge.usage().work, 5_461);
    let mut limited = Budget::new(Limits::default())?;
    let refusal = receiver
        .check_lc_affine_clock_phase(&original, &certificate, &mut limited)
        .expect_err("verification");
    assert_eq!(refusal.location, REPLAY_AT);
    assert_eq!(limited.usage().work, 1_999_982);
    assert_eq!(apply.usage().work, 2_925);

    let mut by_pass = wide()?;
    let proposed = geometry::propose(&original, &mut by_pass)?;
    let proposal_work = by_pass.usage().work;
    check::verify(&original, &proposed, &mut by_pass)?;
    let verification_work = by_pass.usage().work - proposal_work;
    let scope = wire::scope(&original, &mut by_pass)?;
    let scope_work = by_pass.usage().work - proposal_work - verification_work;
    let bytes = wire::encode(&scope, &proposed, &mut by_pass)?;
    let encoding_work = by_pass.usage().work - proposal_work - verification_work - scope_work;
    let signs = geometry::predicates(&original, &mut by_pass)?;
    let predicate_work =
        by_pass.usage().work - proposal_work - verification_work - scope_work - encoding_work;
    let request_work = construction.usage().work - by_pass.usage().work;
    let inventory_bytes = service::storage_bytes(&original, &proposed, &signs, bytes.len());
    assert_eq!(inventory_bytes, 1_100_601);
    assert_eq!(
        [
            proposal_work,
            verification_work,
            scope_work,
            encoding_work,
            predicate_work,
            request_work
        ],
        [201_326_689, 36_765_184, 1_390, 7_082, 244_363_853, 73]
    );
    let mut receive_pass = wide()?;
    let scope2 = wire::scope(&original, &mut receive_pass)?;
    let receive_scope = receive_pass.usage().work;
    drop(wire::decode(&bytes, &scope2, &mut receive_pass)?);
    let decode_work = receive_pass.usage().work - receive_scope;
    check::verify(&original, &proposed, &mut receive_pass)?;
    let receive_verify = receive_pass.usage().work - receive_scope - decode_work;
    drop(geometry::predicates(&original, &mut receive_pass)?);
    let receive_predicates =
        receive_pass.usage().work - receive_scope - decode_work - receive_verify;
    let replay_tariff = replay.usage().work - receive_pass.usage().work;
    assert_eq!(replay_tariff, request_work + bytes.len() as u64 + 256);
    assert_eq!(
        [
            receive_scope,
            decode_work,
            receive_verify,
            receive_predicates,
            replay_tariff
        ],
        [1_390, 25_336, 36_765_184, 244_363_853, 3_315]
    );
    Ok(())
}

#[test]
/// Restore one point with nonzero common phase and clock offsets.
fn lc_affine_clock_phase_joint_restoration() -> TestResult {
    let original = request()?;
    let cas = Cas::new(Limits::blind_cubic())?;
    let receipt = cas.construct_lc_affine_clock_phase(&original, &mut wide()?)?;
    let witness = receipt.restore(&cas, &original, &point([2, 1, 1, 1])?, &mut wide()?)?;
    assert_eq!(witness.rate, PiAffine::rational(q(2, &mut wide()?)?));
    assert_eq!(witness.initial, PiAffine::rational(q(1, &mut wide()?)?));
    assert_eq!(
        witness.clock_offset.numerator,
        PiAffine::rational(q(1, &mut wide()?)?)
    );
    assert_eq!(witness.clock_offset.denominator, witness.rate);
    assert_eq!(witness.measured[0], PiAffine::rational(q(3, &mut wide()?)?));
    assert_eq!(witness.physical[0], PiAffine::rational(q(4, &mut wide()?)?));
    assert_eq!(
        witness.measured_intercept,
        PiAffine::rational(q(1, &mut wide()?)?)
    );
    assert_eq!(
        witness.phase_offset,
        PiAffine::rational(q(1, &mut wide()?)?)
    );
    assert!(
        receipt
            .restore(&cas, &original, &point([2, 3, 1, 2])?, &mut wide()?)
            .is_err()
    );
    Ok(())
}

/// An owned topology copy reserves its vectors after both exact byte preflights.
#[test]
fn lc_affine_clock_phase_copy_limits() -> TestResult {
    let original = request()?;
    let cas = Cas::new(Limits::blind_cubic())?;
    let receipt = cas.construct_lc_affine_clock_phase(&original, &mut wide()?)?;
    let topology = receipt.topology(&cas, &mut wide()?)?;
    let mut budget = wide()?;
    assert_eq!(&topology.copy_charged(&mut budget)?, topology);
    let bytes = topology.copy_bytes();
    let short_output = Limits {
        output_bytes: bytes - 1,
        ..Limits::blind_cubic()
    };
    let fault = topology
        .copy_charged(&mut Budget::new(short_output)?)
        .expect_err("one below output bytes");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            ..
        }
    ));
    let short_staging = Limits {
        staged_payload_bytes: 2 * bytes - 1,
        ..Limits::blind_cubic()
    };
    let fault = topology
        .copy_charged(&mut Budget::new(short_staging)?)
        .expect_err("one below staging bytes");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::StagedPayloadBytes,
            ..
        }
    ));
    Ok(())
}

#[test]
/// Refuse stale versions, changed strata, incomplete turns and default Work.
fn lc_affine_clock_phase_refusals() -> TestResult {
    let original = request()?;
    let cas = Cas::new(Limits::blind_cubic())?;
    let receipt = cas.construct_lc_affine_clock_phase(&original, &mut wide()?)?;
    let mut stale = original.clone();
    stale.clock[1] = q(0, &mut wide()?)?;
    stale.clock_declarations[0][1] = stale.clock[1].clone();
    let fault = receipt
        .apply(&cas, &stale, &mut wide()?)
        .expect_err("stale source");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    let mut changed = original.clone();
    changed.source_versions[2] += 1;
    let mut version_only = original.clone();
    version_only.source_versions[2] += 1;
    let (live, signs) = receipt.apply(&cas, &version_only, &mut wide()?)?;
    assert!(matches!(live, std::borrow::Cow::Owned(_)));
    assert!(!signs.is_empty());
    changed.clock[1] = q(0, &mut wide()?)?;
    changed.clock_declarations[0][1] = changed.clock[1].clone();
    let result = receipt.apply(&cas, &changed, &mut wide()?);
    let fault = result.expect_err("changed topology refuses");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, TOPOLOGY_AT);
    let mut changed_sign = original.clone();
    changed_sign.source_versions[5] += 1;
    changed_sign.observations[0].measured_declarations[0][0] = q(-1, &mut wide()?)?;
    let fault = receipt
        .apply(&cas, &changed_sign, &mut wide()?)
        .err()
        .ok_or("changed exact sign stratum must refuse")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, SIGN_AT);
    let mut bad = original.clone();
    bad.observations[0].lift = 5;
    let fault = cas
        .construct_lc_affine_clock_phase(&bad, &mut wide()?)
        .expect_err("selected turn is outside its lift domain");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    let default =
        cas.construct_lc_affine_clock_phase(&original, &mut Budget::new(Limits::default())?);
    let fault = default.expect_err("default Work refusal");
    assert_eq!(fault.location, PROPOSAL_AT);
    let mut incomplete = original.clone();
    incomplete.initial[1] = q(7, &mut wide()?)?;
    incomplete.initial_declarations[0][1] = incomplete.initial[1].clone();
    let fault = cas
        .construct_lc_affine_clock_phase(&incomplete, &mut wide()?)
        .expect_err("adjacent turn intersects outer physical image");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    let mut incomplete_lower = original.clone();
    incomplete_lower.initial[0] = q(-4, &mut wide()?)?;
    incomplete_lower.initial_declarations[0][0] = incomplete_lower.initial[0].clone();
    let fault = cas
        .construct_lc_affine_clock_phase(&incomplete_lower, &mut wide()?)
        .expect_err("lower adjacent turn intersects outer physical image");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let fault = receiver
        .check_lc_affine_clock_phase(
            &original,
            &certificate,
            &mut Budget::new(Limits::default())?,
        )
        .expect_err("default replay Work refusal");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(fault.location, REPLAY_AT);
    Ok(())
}

/// Check clock phase wire layout and shapes.
#[test]
fn clock_phase_wire_layout_and_shapes() -> TestResult {
    assert_eq!(size_of::<ClockPhaseObservation>(), 168);
    assert_eq!(size_of::<ClockPhaseSourceSlot>(), 24);
    assert_eq!(size_of::<u64>(), 8);
    assert_eq!(size_of::<ClockPhaseVertex>(), 600);
    assert_eq!(size_of::<ClockPhaseEdge>(), 32);
    let vertex = ClockPhaseVertex {
        point: std::array::from_fn(|_| PiAffine::rational(Rational::zero())),
        active: vec![0, 1],
    };
    for (count, edges) in [
        (0, vec![]),
        (1, vec![]),
        (
            2,
            vec![ClockPhaseEdge {
                ends: [0, 1],
                supports: vec![0, 1],
            }],
        ),
    ] {
        let topology = ClockPhaseTopology {
            dimension: u8::checked_sub(count, 1),
            vertices: vec![vertex.clone(); usize::from(count)],
            edges,
        };
        let bytes = wire::encode(&[], &topology, &mut wide()?)?;
        let mut caller = wide()?;
        assert_eq!(wire::decode(&bytes, &[], &mut caller)?, topology);
        let work = caller.usage().work;
        let vertices = u64::from(count);
        let edges = topology.edges.len() as u64;
        // Eight signs and sixteen magnitude lengths per vertex precede its index list.
        let storage = 608 * vertices
            + 40 * edges
            + 2 * (bytes.len() as u64 - 21 - 84 * vertices - 20 * edges);
        for (limit, staged_payload_bytes, success) in [
            (work, storage, true),
            (work - 1, storage, false),
            (work, storage.saturating_sub(1), storage == 0),
        ] {
            let mut budget = Budget::new(Limits {
                work: limit,
                staged_payload_bytes,
                ..Limits::blind_cubic()
            })?;
            assert_eq!(wire::decode(&bytes, &[], &mut budget).is_ok(), success);
        }
    }
    Ok(())
}

/// Check clock phase wire refusal prefixes.
#[test]
fn clock_phase_wire_refusal_prefixes() -> TestResult {
    use crate::budget::BudgetKind::{MatrixEntries, StagedPayloadBytes, Work};
    let exhausted = |kind, limit, needed| Fault::exhausted(kind, limit, needed, AT).kind;
    let encoding = FaultKind::Invalid(InvalidCode::Encoding);
    let mut frame = b"NRZLCT01".to_vec();
    frame.extend_from_slice(&[0; 5]);
    frame.extend_from_slice(&1_u32.to_le_bytes());
    frame.push(255);
    for (matrix_entries, staged_payload_bytes, work, spent, expected) in [
        (0, 600, 26, 24, exhausted(MatrixEntries, 0, 1)),
        (1, 599, 26, 24, exhausted(StagedPayloadBytes, 599, 600)),
        (1, 600, 24, 24, exhausted(Work, 24, 25)),
        (1, 600, 25, 25, exhausted(Work, 25, 26)),
        (1, 600, 26, 26, encoding),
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
    for (length, paid) in [(16, 20), (17, 24)] {
        let mut caller = wide()?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame[..length], &[], &mut caller).expect_err("short vertex");
        assert_eq!(fault.kind, encoding);
        assert_eq!(caller.usage().work, paid);
    }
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
    frame.extend_from_slice(&[1, 0, 0, 0, 0]);
    let mut caller = wide()?;
    caller.work(7, AT)?;
    assert_eq!(
        wire::decode(&frame, &[], &mut caller)
            .expect_err("support")
            .kind,
        encoding
    );
    assert_eq!(caller.usage().work, 45);
    assert_eq!(
        wire::decode(&frame, b"x", &mut wide()?)
            .expect_err("scope")
            .kind,
        claim::invalid().kind
    );
    frame[12] = 5;
    assert_eq!(
        wire::decode(&frame, &[], &mut wide()?)
            .expect_err("dimension")
            .kind,
        claim::invalid().kind
    );
    Ok(())
}

/// Check clock phase wire source slot boundaries.
#[test]
fn clock_phase_wire_source_slot_boundaries() -> TestResult {
    use crate::budget::BudgetKind::{StagedPayloadBytes, Work};
    let mut original = request()?;
    original.source_order.truncate(2);
    original.source_versions = vec![1, u64::MAX];
    let mut scope = wire::scope(&original, &mut wide()?)?;
    let end = scope
        .windows(8)
        .position(|bytes| bytes == u64::MAX.to_le_bytes())
        .ok_or("version")?
        + 8;
    let start = end - 34;
    let mut prefix = wide()?;
    prefix.work(17, AT)?;
    let encoding = FaultKind::Invalid(InvalidCode::Encoding);
    assert_eq!(
        wire::decode_scope(&scope[..start - 4], &mut prefix)
            .expect_err("count")
            .kind,
        encoding
    );
    let prior = prefix.usage().work;
    // Find the cumulative prefix independently of the two slot vectors.
    let mut lower = 0;
    let mut upper = 4096;
    while lower < upper {
        let mid = u64::midpoint(lower, upper);
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: mid,
            ..Limits::blind_cubic()
        })?;
        let fault = wire::decode_scope(&scope[..start], &mut caller).expect_err("short frame");
        if fault.kind == encoding {
            upper = mid;
        } else {
            lower = mid + 1;
        }
    }
    let storage = Fault::exhausted(StagedPayloadBytes, lower + 63, lower + 64, AT).kind;
    let unpaid = Fault::exhausted(Work, prior + 5, prior + 6, AT).kind;
    for (length, bytes, extra, spent, expected) in [
        (34, 63, 6, 4, storage),
        (34, 64, 5, 4, unpaid),
        (
            34,
            64,
            6,
            6,
            Fault::exhausted(Work, prior + 6, prior + 7, AT).kind,
        ),
        (16, 64, 23, 15, encoding),
        (17, 64, 23, 23, encoding),
        (34, 64, 40, 40, encoding),
    ] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: lower + bytes,
            work: prior + extra,
            ..Limits::blind_cubic()
        })?;
        caller.work(17, AT)?;
        let fault = wire::decode_scope(&scope[..start + length], &mut caller).expect_err("slots");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, prior + spent);
    }
    for offset in [17, 0] {
        scope[start + offset] = 255;
        let mut caller = wide()?;
        caller.work(17, AT)?;
        let fault = wire::decode_scope(&scope, &mut caller).expect_err("tag");
        assert_eq!(fault.kind, claim::invalid().kind);
        assert_eq!(caller.usage().work, prior + 11 + offset as u64);
    }
    Ok(())
}

/// Check clock phase wire scope refusals.
#[test]
fn clock_phase_wire_scope_refusals() -> TestResult {
    let mut original = request()?;
    original.observations.clear();
    original.epoch = "unique epoch".into();
    let mut scope = wire::scope(&original, &mut wide()?)?;
    let start = scope
        .windows(original.epoch.len())
        .position(|v| v == original.epoch.as_bytes())
        .ok_or("epoch")?
        - 4;
    scope.truncate(start);
    let mut prefix = wide()?;
    assert!(wire::decode_scope(&scope, &mut prefix).is_err());
    let paid = prefix.usage().work;
    scope[start - 4..].copy_from_slice(&2_u32.to_le_bytes());
    scope.extend_from_slice(&[255, 0]);
    for (entries, length, extra, expected) in [
        (
            1,
            0,
            0,
            Fault::exhausted(BudgetKind::MatrixEntries, 1, 2, AT).kind,
        ),
        (2, 1, 0, FaultKind::Invalid(InvalidCode::Encoding)),
        (2, 2, 3, FaultKind::Invalid(InvalidCode::Encoding)),
    ] {
        let mut caller = Budget::new(Limits {
            matrix_entries: entries,
            ..Limits::blind_cubic()
        })?;
        let fault =
            wire::decode_scope(&scope[..start + length], &mut caller).expect_err("observation");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, paid + extra);
    }
    Ok(())
}

/// Check clock phase wire observation and retry.
#[test]
fn clock_phase_wire_observation_and_retry() -> TestResult {
    use crate::testing::work_trace::{observed, without_observation};
    let original = request()?;
    let scope = wire::scope(&original, &mut wide()?)?;
    let mut trailing = scope.clone();
    trailing.push(0);
    assert_eq!(
        wire::decode_scope(&trailing, &mut wide()?)
            .expect_err("trailing bytes")
            .kind,
        FaultKind::Invalid(InvalidCode::Encoding)
    );
    let run = || -> Result<_, Fault> {
        let mut caller = wide()?;
        caller.work(17, AT)?;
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
