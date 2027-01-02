// SPDX-License-Identifier: AGPL-3.0-only
//! Complete timing, clock and phase branch controls.

use super::*;
use crate::budget::{Budget, BudgetKind, Limits};
use crate::{Cas, Fault, FaultKind, InvalidCode};
use std::mem::size_of;
type TestResult = Result<(), Box<dyn std::error::Error>>;

fn limits() -> Limits {
    Limits {
        work: 20_000_000_000,
        replay_work: 20_000_000_000,
        arithmetic_steps: 20_000_000_000,
        witness_bytes: 32_000_000,
        output_bytes: 32_000_000,
        staged_payload_bytes: 64_000_000,
        matrix_entries: 1_000_000,
        ..Limits::blind_cubic()
    }
}
fn wide() -> Result<Budget, Fault> {
    Budget::new(limits())
}
fn q(n: i64, d: u64, b: &mut Budget) -> Result<Rational, Fault> {
    Rational::from_ratio(n, d, b)
}
fn integer(n: i64, b: &mut Budget) -> Result<Rational, Fault> {
    q(n, 1, b)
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
/// Share the complete independent timing/clock/phase fixture with future-ray controls.
#[expect(
    clippy::redundant_pub_crate,
    reason = "the fixture is reexported for future-ray controls"
)]
pub(crate) fn request() -> Result<TimingClockPhaseRequest, Fault> {
    let b = &mut wide()?;
    let rate = [integer(1, b)?, integer(2, b)?];
    let initial = [integer(0, b)?, integer(1, b)?];
    let clock = [integer(0, b)?, integer(1, b)?];
    let offset = [integer(0, b)?, integer(1, b)?];
    let error = [integer(0, b)?, q(1, 4, b)?];
    let time = [q(5, 4, b)?, q(7, 4, b)?];
    let measured = [integer(0, b)?, integer(5, b)?];
    let physical = [integer(1, b)?, integer(5, b)?];
    let kinds = [
        TimingClockPhaseSourceKind::Rate,
        TimingClockPhaseSourceKind::Initial,
        TimingClockPhaseSourceKind::Clock,
        TimingClockPhaseSourceKind::Offset,
        TimingClockPhaseSourceKind::Error(0),
        TimingClockPhaseSourceKind::Time(0),
        TimingClockPhaseSourceKind::Measured(0),
        TimingClockPhaseSourceKind::Physical(0),
    ];
    Ok(TimingClockPhaseRequest {
        rate: rate.clone(),
        rate_declarations: vec![rate],
        initial: initial.clone(),
        initial_declarations: vec![initial],
        clock: clock.clone(),
        clock_declarations: vec![clock],
        offset: offset.clone(),
        offset_declarations: vec![offset],
        observations: vec![TimingClockPhaseObservation {
            reported: integer(1, b)?,
            error: error.clone(),
            error_declarations: vec![error],
            time_declarations: vec![time],
            measured_declarations: vec![measured],
            physical_declarations: vec![physical],
            lift: 0,
            lift_domain: [0, 0],
        }],
        epoch: "joint epoch".into(),
        source_order: kinds
            .map(|kind| TimingClockPhaseSourceSlot {
                kind,
                declaration: 0,
            })
            .to_vec(),
        source_versions: vec![1; 8],
        pi: pi(b)?,
        revision: 1,
    })
}
fn fraction(text: &str, b: &mut Budget) -> Result<Rational, Box<dyn std::error::Error>> {
    let (n, d) = text.split_once('/').unwrap_or((text, "1"));
    Ok(q(n.parse()?, d.parse()?, b)?)
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "full independent rational vertex and edge oracle is kept together"
)]
fn lc_affine_timing_clock_phase_expected_claim() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    let receipt = cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    assert_eq!(
        receipt.formal_schema().label,
        "thm:cas:lc-affine-fibre-timing-clock-phase"
    );
    let topology = receipt.topology(&cas, &mut wide()?)?;
    assert_eq!(topology.dimension, Some(5));
    // Independent Fraction Gaussian elimination over all 4368 five-row subsets
    // of the sixteen exact rows, followed by all-row feasibility and normal rank.
    let vertices: [([&str; 5], &[u32]); 32] = [
        (["1", "-1", "1", "0", "1/4"], &[0, 2, 4, 7, 9, 10]),
        (["1", "-3/4", "1", "1/4", "0"], &[0, 2, 7, 8, 10]),
        (["1", "-1/2", "1", "1/2", "1/4"], &[0, 2, 7, 9, 11]),
        (["1", "-1/4", "1", "3/4", "0"], &[0, 2, 7, 8, 11]),
        (["1", "0", "0", "0", "1/4"], &[0, 2, 4, 6, 9, 10]),
        (["1", "0", "1", "0", "1/4"], &[0, 3, 4, 7, 9, 10]),
        (["1", "1/4", "0", "1/4", "0"], &[0, 2, 6, 8, 10]),
        (["1", "1/4", "1", "1/4", "0"], &[0, 3, 7, 8, 10]),
        (["1", "1/2", "0", "1/2", "1/4"], &[0, 2, 6, 9, 11]),
        (["1", "1/2", "1", "1/2", "1/4"], &[0, 3, 7, 9, 11]),
        (["1", "3/4", "0", "3/4", "0"], &[0, 2, 6, 8, 11]),
        (["1", "3/4", "1", "3/4", "0"], &[0, 3, 7, 8, 11]),
        (["1", "1", "0", "0", "1/4"], &[0, 3, 4, 6, 9, 10]),
        (["1", "5/4", "0", "1/4", "0"], &[0, 3, 6, 8, 10]),
        (["1", "3/2", "0", "1/2", "1/4"], &[0, 3, 6, 9, 11]),
        (["1", "7/4", "0", "3/4", "0"], &[0, 3, 6, 8, 11]),
        (["2", "-1", "1", "0", "1/2"], &[1, 2, 4, 7, 9, 10]),
        (["2", "-1/2", "1", "1/2", "0"], &[1, 2, 7, 8, 10]),
        (["2", "0", "0", "0", "1/2"], &[1, 2, 4, 6, 9, 10]),
        (["2", "0", "1", "0", "1/2"], &[1, 3, 4, 7, 9, 10]),
        (["2", "0", "1", "1", "1/2"], &[1, 2, 7, 9, 11]),
        (["2", "1/2", "0", "1/2", "0"], &[1, 2, 6, 8, 10]),
        (["2", "1/2", "1", "1/2", "0"], &[1, 3, 7, 8, 10]),
        (["2", "1/2", "1", "3/2", "0"], &[1, 2, 7, 8, 11]),
        (["2", "1", "0", "0", "1/2"], &[1, 3, 4, 6, 9, 10]),
        (["2", "1", "0", "1", "1/2"], &[1, 2, 6, 9, 11]),
        (["2", "1", "1", "1", "1/2"], &[1, 3, 7, 9, 11]),
        (["2", "3/2", "0", "1/2", "0"], &[1, 3, 6, 8, 10]),
        (["2", "3/2", "0", "3/2", "0"], &[1, 2, 6, 8, 11]),
        (["2", "3/2", "1", "3/2", "0"], &[1, 3, 7, 8, 11]),
        (["2", "2", "0", "1", "1/2"], &[1, 3, 6, 9, 11]),
        (["2", "5/2", "0", "3/2", "0"], &[1, 3, 6, 8, 11]),
    ];
    assert_eq!(topology.vertices.len(), vertices.len());
    for (actual, (coords, active)) in topology.vertices.iter().zip(vertices) {
        assert_eq!(actual.active, active);
        for (value, expected) in actual.point.iter().zip(coords) {
            assert_eq!(
                *value,
                PiAffine::rational(fraction(expected, &mut wide()?)?)
            );
        }
    }
    let edges: [([u32; 2], &[u32]); 80] = [
        ([0, 1], &[0, 2, 7, 10]),
        ([0, 2], &[0, 2, 7, 9]),
        ([0, 4], &[0, 2, 4, 9, 10]),
        ([0, 5], &[0, 4, 7, 9, 10]),
        ([0, 16], &[2, 4, 7, 9, 10]),
        ([1, 3], &[0, 2, 7, 8]),
        ([1, 6], &[0, 2, 8, 10]),
        ([1, 7], &[0, 7, 8, 10]),
        ([1, 17], &[2, 7, 8, 10]),
        ([2, 3], &[0, 2, 7, 11]),
        ([2, 8], &[0, 2, 9, 11]),
        ([2, 9], &[0, 7, 9, 11]),
        ([2, 20], &[2, 7, 9, 11]),
        ([3, 10], &[0, 2, 8, 11]),
        ([3, 11], &[0, 7, 8, 11]),
        ([3, 23], &[2, 7, 8, 11]),
        ([4, 6], &[0, 2, 6, 10]),
        ([4, 8], &[0, 2, 6, 9]),
        ([4, 12], &[0, 4, 6, 9, 10]),
        ([4, 18], &[2, 4, 6, 9, 10]),
        ([5, 7], &[0, 3, 7, 10]),
        ([5, 9], &[0, 3, 7, 9]),
        ([5, 12], &[0, 3, 4, 9, 10]),
        ([5, 19], &[3, 4, 7, 9, 10]),
        ([6, 10], &[0, 2, 6, 8]),
        ([6, 13], &[0, 6, 8, 10]),
        ([6, 21], &[2, 6, 8, 10]),
        ([7, 11], &[0, 3, 7, 8]),
        ([7, 13], &[0, 3, 8, 10]),
        ([7, 22], &[3, 7, 8, 10]),
        ([8, 10], &[0, 2, 6, 11]),
        ([8, 14], &[0, 6, 9, 11]),
        ([8, 25], &[2, 6, 9, 11]),
        ([9, 11], &[0, 3, 7, 11]),
        ([9, 14], &[0, 3, 9, 11]),
        ([9, 26], &[3, 7, 9, 11]),
        ([10, 15], &[0, 6, 8, 11]),
        ([10, 28], &[2, 6, 8, 11]),
        ([11, 15], &[0, 3, 8, 11]),
        ([11, 29], &[3, 7, 8, 11]),
        ([12, 13], &[0, 3, 6, 10]),
        ([12, 14], &[0, 3, 6, 9]),
        ([12, 24], &[3, 4, 6, 9, 10]),
        ([13, 15], &[0, 3, 6, 8]),
        ([13, 27], &[3, 6, 8, 10]),
        ([14, 15], &[0, 3, 6, 11]),
        ([14, 30], &[3, 6, 9, 11]),
        ([15, 31], &[3, 6, 8, 11]),
        ([16, 17], &[1, 2, 7, 10]),
        ([16, 18], &[1, 2, 4, 9, 10]),
        ([16, 19], &[1, 4, 7, 9, 10]),
        ([16, 20], &[1, 2, 7, 9]),
        ([17, 21], &[1, 2, 8, 10]),
        ([17, 22], &[1, 7, 8, 10]),
        ([17, 23], &[1, 2, 7, 8]),
        ([18, 21], &[1, 2, 6, 10]),
        ([18, 24], &[1, 4, 6, 9, 10]),
        ([18, 25], &[1, 2, 6, 9]),
        ([19, 22], &[1, 3, 7, 10]),
        ([19, 24], &[1, 3, 4, 9, 10]),
        ([19, 26], &[1, 3, 7, 9]),
        ([20, 23], &[1, 2, 7, 11]),
        ([20, 25], &[1, 2, 9, 11]),
        ([20, 26], &[1, 7, 9, 11]),
        ([21, 27], &[1, 6, 8, 10]),
        ([21, 28], &[1, 2, 6, 8]),
        ([22, 27], &[1, 3, 8, 10]),
        ([22, 29], &[1, 3, 7, 8]),
        ([23, 28], &[1, 2, 8, 11]),
        ([23, 29], &[1, 7, 8, 11]),
        ([24, 27], &[1, 3, 6, 10]),
        ([24, 30], &[1, 3, 6, 9]),
        ([25, 28], &[1, 2, 6, 11]),
        ([25, 30], &[1, 6, 9, 11]),
        ([26, 29], &[1, 3, 7, 11]),
        ([26, 30], &[1, 3, 9, 11]),
        ([27, 31], &[1, 3, 6, 8]),
        ([28, 31], &[1, 6, 8, 11]),
        ([29, 31], &[1, 3, 8, 11]),
        ([30, 31], &[1, 3, 6, 11]),
    ];
    assert_eq!(topology.edges.len(), edges.len());
    for (actual, (ends, supports)) in topology.edges.iter().zip(edges) {
        assert_eq!(actual.ends, ends);
        assert_eq!(actual.supports, supports);
    }
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_all_rows() -> TestResult {
    let original = request()?;
    let (rows, _) = claim::rows(&original, &mut wide()?)?;
    let expected: [([&str; 5], &str); 16] = [
        (["-1", "0", "0", "0", "0"], "-1"),
        (["1", "0", "0", "0", "0"], "2"),
        (["0", "-1", "-1", "1", "0"], "0"),
        (["0", "1", "1", "-1", "0"], "1"),
        (["0", "0", "0", "-1", "0"], "0"),
        (["-1", "0", "0", "1", "0"], "0"),
        (["0", "0", "-1", "0", "0"], "0"),
        (["0", "0", "1", "0", "0"], "1"),
        (["0", "0", "0", "0", "-1"], "0"),
        (["-1/4", "0", "0", "0", "1"], "0"),
        (["1/4", "0", "0", "-1", "-1"], "0"),
        (["-3/4", "0", "0", "1", "1"], "0"),
        (["-1", "-1", "0", "0", "-1"], "0"),
        (["1", "1", "0", "0", "1"], "5"),
        (["-1", "-1", "-1", "0", "-1"], "-1"),
        (["1", "1", "1", "0", "1"], "5"),
    ];
    assert_eq!(rows.len(), expected.len());
    for (row, (coefficients, bound)) in rows.iter().zip(expected) {
        for (actual, text) in row.coefficient.iter().zip(coefficients) {
            assert_eq!(*actual, fraction(text, &mut wide()?)?);
        }
        assert_eq!(
            row.bound,
            PiAffine::rational(fraction(bound, &mut wide()?)?)
        );
    }
    let cas = Cas::new(limits())?;
    let receipt = cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(limits())?;
    let replay =
        receiver.check_lc_affine_timing_clock_phase(&original, &certificate, &mut wide()?)?;
    assert_eq!(
        replay.topology(&receiver, &mut wide()?)?,
        receipt.topology(&cas, &mut wide()?)?
    );
    let mut changed = original.clone();
    changed.source_versions[4] += 1;
    changed.observations[0].error[1] = integer(0, &mut wide()?)?;
    changed.observations[0].error_declarations[0][1] = changed.observations[0].error[1].clone();
    let fault = receipt
        .apply(&cas, &changed, &mut wide()?)
        .expect_err("changed w row must refuse");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, TOPOLOGY_AT);
    let mut changed_sign = original.clone();
    changed_sign.source_versions[6] += 1;
    changed_sign.observations[0].measured_declarations[0][0] = integer(-1, &mut wide()?)?;
    let fault = receipt
        .apply(&cas, &changed_sign, &mut wide()?)
        .expect_err("changed exact residual sign must refuse");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, SIGN_AT);
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_restoration() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    let receipt = cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    let b = &mut wide()?;
    let point = [
        integer(2, b)?,
        integer(0, b)?,
        integer(1, b)?,
        integer(1, b)?,
        q(1, 2, b)?,
    ]
    .map(PiAffine::rational);
    let witness = receipt.restore(&cas, &original, &point, b)?;
    assert_eq!(witness.initial, PiAffine::rational(integer(0, b)?));
    assert_eq!(
        witness.clock_offset.numerator,
        PiAffine::rational(integer(1, b)?)
    );
    assert_eq!(witness.errors[0].numerator, PiAffine::rational(q(1, 2, b)?));
    assert_eq!(
        witness.clock_offset.denominator,
        PiAffine::rational(integer(2, b)?)
    );
    assert_eq!(
        witness.errors[0].denominator,
        PiAffine::rational(integer(2, b)?)
    );
    assert_eq!(
        witness.timestamps[0].denominator,
        PiAffine::rational(integer(2, b)?)
    );
    assert_eq!(
        witness.timestamps[0].numerator,
        PiAffine::rational(q(7, 2, b)?)
    );
    assert_eq!(witness.measured[0], PiAffine::rational(q(5, 2, b)?));
    assert_eq!(witness.physical[0], PiAffine::rational(q(7, 2, b)?));
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_weak_pi() -> TestResult {
    let mut strong = request()?;
    strong.observations[0].physical_declarations[0][1] = integer(7, &mut wide()?)?;
    let cas = Cas::new(limits())?;
    cas.construct_lc_affine_timing_clock_phase(&strong, &mut wide()?)?;
    let mut weak = strong;
    weak.pi.lower = integer(3, &mut wide()?)?;
    weak.pi.upper = integer(4, &mut wide()?)?;
    let fault = cas
        .construct_lc_affine_timing_clock_phase(&weak, &mut wide()?)
        .expect_err("weak pi cannot separate preceding turn");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PendingPremise));
    assert_eq!(fault.location, PI_AT);
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_same_version_content() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    let receipt = cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    let mut stale = original;
    stale.observations[0].error[1] = integer(0, &mut wide()?)?;
    stale.observations[0].error_declarations[0][1] = stale.observations[0].error[1].clone();
    let fault = receipt
        .apply(&cas, &stale, &mut wide()?)
        .expect_err("changed content under the same source versions must refuse");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_decided_adjacent_turn() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    let mut adjacent = original;
    adjacent.observations[0].physical_declarations[0][1] = integer(8, &mut wide()?)?;
    let Err(fault) = claim::rows(&adjacent, &mut wide()?) else {
        panic!("the preceding turn is decided to intersect the physical interval");
    };
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    let mut upper_adjacent = request()?;
    upper_adjacent.observations[0].physical_declarations[0][0] = integer(-1, &mut wide()?)?;
    let Err(fault) = claim::rows(&upper_adjacent, &mut wide()?) else {
        panic!("the following turn is decided to intersect the physical interval");
    };
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_lift_membership() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    let mut outside = original;
    outside.observations[0].lift = 5;
    let Err(fault) = claim::rows(&outside, &mut wide()?) else {
        panic!("selected lift is outside its complete domain");
    };
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    outside.observations[0].lift = -5;
    let Err(fault) = claim::rows(&outside, &mut wide()?) else {
        panic!("selected lift is below its complete domain");
    };
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(fault.location, AT);
    Ok(())
}

#[test]
fn lc_affine_timing_clock_phase_corrupt_replay_atomic() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    let receipt = cas.construct_lc_affine_timing_clock_phase(&original, &mut wide()?)?;
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(limits())?;
    receiver.check_lc_affine_timing_clock_phase(&original, &certificate, &mut wide()?)?;
    let before = receiver.counts();
    let mut bytes = certificate.to_bytes(&mut wide()?)?;
    bytes.push(0);
    let corrupt = TimingClockPhaseCertificate::from_bytes(&bytes, &mut wide()?)?;
    let fault = receiver
        .check_lc_affine_timing_clock_phase(&original, &corrupt, &mut wide()?)
        .expect_err("trailing certificate byte must refuse");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Encoding));
    assert_eq!(fault.location, crate::Location::new("witness decoding"));
    assert_eq!(receiver.counts(), before);
    receiver.check_lc_affine_timing_clock_phase(&original, &certificate, &mut wide()?)?;
    Ok(())
}

fn rational_bytes(value: &Rational) -> u64 {
    let (n, d) = value.component_bits();
    (n.saturating_add(7) / 8).max(1) + (d.saturating_add(7) / 8).max(1)
}

#[test]
#[expect(
    clippy::too_many_lines,
    reason = "all measured pass and retained-byte boundaries remain together"
)]
fn lc_affine_timing_clock_phase_resource_boundaries() -> TestResult {
    let original = request()?;
    let cas = Cas::new(limits())?;
    let mut b = wide()?;
    let topology = geometry::propose(&original, &mut b)?;
    let proposal = b.usage().work;
    check::verify(&original, &topology, &mut b)?;
    let verification = b.usage().work - proposal;
    let scope = wire::scope(&original, &mut b)?;
    let scope_work = b.usage().work - proposal - verification;
    let bytes = wire::encode(&scope, &topology, &mut b)?;
    let encoding = b.usage().work - proposal - verification - scope_work;
    let signs = geometry::predicates(&original, &mut b)?;
    let predicates = b.usage().work - proposal - verification - scope_work - encoding;
    let storage = service::storage_bytes(&original, &topology, &signs, bytes.len());
    let header = size_of::<TimingClockPhaseReceipt>() as u64;
    let mut request_bytes = (original.observations.len() * size_of::<TimingClockPhaseObservation>()
        + original.source_order.len() * size_of::<TimingClockPhaseSourceSlot>()
        + original.source_versions.len() * size_of::<u64>()
        + original.epoch.len()) as u64;
    for ranges in [
        &original.rate_declarations,
        &original.initial_declarations,
        &original.clock_declarations,
        &original.offset_declarations,
    ] {
        request_bytes += (ranges.len() * size_of::<[Rational; 2]>()) as u64;
        for range in ranges {
            request_bytes += rational_bytes(&range[0]) + rational_bytes(&range[1]);
        }
    }
    for range in [
        &original.rate,
        &original.initial,
        &original.clock,
        &original.offset,
    ] {
        request_bytes += rational_bytes(&range[0]) + rational_bytes(&range[1]);
    }
    for item in &original.observations {
        request_bytes += rational_bytes(&item.reported)
            + rational_bytes(&item.error[0])
            + rational_bytes(&item.error[1]);
        for ranges in [
            &item.error_declarations,
            &item.time_declarations,
            &item.measured_declarations,
            &item.physical_declarations,
        ] {
            request_bytes += (ranges.len() * size_of::<[Rational; 2]>()) as u64;
            for range in ranges {
                request_bytes += rational_bytes(&range[0]) + rational_bytes(&range[1]);
            }
        }
    }
    for value in original
        .pi
        .sums
        .iter()
        .chain([&original.pi.lower, &original.pi.upper])
    {
        request_bytes += rational_bytes(value);
    }
    let mut topology_bytes = (topology.vertices.len() * size_of::<TimingClockPhaseVertex>()
        + topology.edges.len() * size_of::<TimingClockPhaseEdge>())
        as u64;
    for vertex in &topology.vertices {
        topology_bytes += (vertex.point.len() * size_of::<PiAffine>()
            + vertex.active.len() * size_of::<u32>()) as u64;
        for value in &vertex.point {
            topology_bytes += rational_bytes(&value.base) + rational_bytes(&value.pi);
        }
    }
    for edge in &topology.edges {
        topology_bytes += (edge.supports.len() * size_of::<u32>()) as u64;
    }
    let mut signs_bytes = (signs.len() * size_of::<super::super::SignPredicate>()) as u64;
    for sign in &signs {
        for value in &sign.image {
            signs_bytes += rational_bytes(value);
        }
    }
    assert_eq!(
        storage,
        header + request_bytes + topology_bytes + signs_bytes + bytes.len() as u64
    );
    assert_eq!(
        [
            header,
            request_bytes,
            topology_bytes,
            signs_bytes,
            scope.len() as u64,
            bytes.len() as u64,
            signs.len() as u64
        ],
        [1_192, 1_819, 29_776, 4_147_260, 589, 7_141, 26_585]
    );
    let mut construction_budget = wide()?;
    let receipt =
        cas.construct_lc_affine_timing_clock_phase(&original, &mut construction_budget)?;
    let construction = construction_budget.usage().work;
    let tariff = 82;
    assert_eq!(
        construction,
        proposal + verification + scope_work + encoding + predicates + tariff
    );
    let certificate = receipt.certificate(&cas, &mut wide()?)?;
    let mut receiver = Cas::new(limits())?;
    let mut replay_budget = wide()?;
    receiver.check_lc_affine_timing_clock_phase(&original, &certificate, &mut replay_budget)?;
    let replay = replay_budget.usage().work;
    let mut reading = wide()?;
    assert_eq!(wire::decode_scope(&scope, &mut reading)?, original);
    assert_eq!(reading.usage().work, 6_274);
    let mut receive_pass = wide()?;
    let receiving_scope = wire::scope(&original, &mut receive_pass)?;
    let receive_scope = receive_pass.usage().work;
    drop(wire::decode(
        &bytes,
        &receiving_scope,
        original.observations.len() + 4,
        &mut receive_pass,
    )?);
    let decoding = receive_pass.usage().work - receive_scope;
    check::verify(&original, &topology, &mut receive_pass)?;
    let receive_verify = receive_pass.usage().work - receive_scope - decoding;
    drop(geometry::predicates(&original, &mut receive_pass)?);
    let receive_predicates = receive_pass.usage().work - receive_scope - decoding - receive_verify;
    let replay_tariff = replay - receive_pass.usage().work;
    assert_eq!(replay_tariff, tariff + bytes.len() as u64 + 256);
    assert_eq!(storage, 4_187_188);
    assert_eq!(
        [receive_scope, receive_verify, receive_predicates],
        [scope_work, verification, predicates]
    );
    let mut unchanged_budget = wide()?;
    receipt.apply(&cas, &original, &mut unchanged_budget)?;
    let unchanged = unchanged_budget.usage().work;
    let mut changed = original.clone();
    changed.source_versions[4] += 1;
    let mut changed_budget = wide()?;
    receipt.apply(&cas, &changed, &mut changed_budget)?;
    let changed_work = changed_budget.usage().work;
    assert_eq!(
        [
            proposal,
            verification,
            scope_work,
            encoding,
            predicates,
            tariff,
            construction,
            decoding,
            replay,
            unchanged,
            changed_work
        ],
        [
            177_940_524,
            185_536_134,
            1_581,
            17_381,
            379_317_900,
            82,
            742_813_602,
            63_371,
            564_926_465,
            3_325,
            742_797_965
        ]
    );
    let mut limited = Budget::new(Limits::default())?;
    let default = cas.construct_lc_affine_timing_clock_phase(&original, &mut limited);
    assert_eq!(limited.usage().work, 1_999_972);
    let fault = default.expect_err("default construction Work refusal");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(fault.location, PROPOSAL_AT);
    let mut default_receiver = Cas::new(limits())?;
    let mut receiving = Budget::new(Limits::default())?;
    let fault = default_receiver
        .check_lc_affine_timing_clock_phase(&original, &certificate, &mut receiving)
        .expect_err("default replay Work refusal");
    assert_eq!(receiving.usage().work, 1_999_980);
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

/// Check timing clock phase wire layout and shapes.
#[cfg(target_arch = "x86_64")]
#[test]
fn timing_clock_phase_wire_layout_and_shapes() -> TestResult {
    assert_eq!(size_of::<Rational>(), 72);
    assert_eq!(size_of::<PiAffine>(), 144);
    assert_eq!(size_of::<TimingClockPhaseSourceKind>(), 16);
    assert_eq!(size_of::<TimingClockPhaseObservation>(), 336);
    assert_eq!(size_of::<TimingClockPhaseSourceSlot>(), 24);
    assert_eq!(size_of::<u64>(), 8);
    assert_eq!(size_of::<TimingClockPhaseVertex>(), 48);
    assert_eq!(size_of::<TimingClockPhaseEdge>(), 32);
    let vertex = TimingClockPhaseVertex {
        point: vec![PiAffine::rational(Rational::zero()); 5],
        active: vec![0, 1],
    };
    for (count, edges) in [
        (0, vec![]),
        (1, vec![]),
        (
            2,
            vec![TimingClockPhaseEdge {
                ends: [0, 1],
                supports: vec![0, 1],
            }],
        ),
    ] {
        let topology = TimingClockPhaseTopology {
            dimension: u8::checked_sub(count, 1),
            vertices: vec![vertex.clone(); usize::from(count)],
            edges,
        };
        let bytes = wire::encode(&[], &topology, &mut wide()?)?;
        let mut caller = wide()?;
        assert_eq!(wire::decode(&bytes, &[], 5, &mut caller)?, topology);
        let work = caller.usage().work;
        let vertices = u64::from(count);
        let edges = topology.edges.len() as u64;
        // Ten signs and twenty magnitude lengths per vertex precede its index list.
        let storage = 56 * vertices
            + 40 * edges
            + 2 * (bytes.len() as u64 - 21 - 106 * vertices - 20 * edges);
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
            assert_eq!(wire::decode(&bytes, &[], 5, &mut budget).is_ok(), success);
        }
    }
    Ok(())
}

/// Check timing clock phase wire refusal prefixes.
#[test]
fn timing_clock_phase_wire_refusal_prefixes() -> TestResult {
    use crate::budget::BudgetKind::{MatrixEntries, StagedPayloadBytes, Work};
    let exhausted = |kind, limit, needed| Fault::exhausted(kind, limit, needed, AT).kind;
    let encoding = FaultKind::Invalid(InvalidCode::Encoding);
    let mut frame = b"NRZLTT01".to_vec();
    frame.extend_from_slice(&[0; 5]);
    frame.extend_from_slice(&1_u32.to_le_bytes());
    frame.extend_from_slice(&0_u32.to_le_bytes());
    for (matrix_entries, staged_payload_bytes, work, spent, expected) in [
        (0, 48, 26, 24, exhausted(MatrixEntries, 0, 1)),
        (1, 47, 26, 24, exhausted(StagedPayloadBytes, 47, 48)),
        (1, 48, 24, 24, exhausted(Work, 24, 25)),
        (1, 48, 25, 25, exhausted(Work, 25, 29)),
        (1, 48, 29, 29, claim::invalid().kind),
    ] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes,
            work,
            matrix_entries,
            ..Limits::blind_cubic()
        })?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame, &[], 5, &mut caller).expect_err("vertex");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, spent);
    }
    for (length, paid) in [(16, 20), (17, 24)] {
        let mut caller = wide()?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame[..length], &[], 5, &mut caller).expect_err("short vertex");
        assert_eq!(fault.kind, encoding);
        assert_eq!(caller.usage().work, paid);
    }
    frame.truncate(17);
    for (length, spent) in [(4_u32, 29), (5, 30)] {
        let mut malformed = frame.clone();
        malformed.extend_from_slice(&length.to_le_bytes());
        malformed.push(255);
        let mut caller = wide()?;
        caller.work(7, AT)?;
        let fault = wire::decode(&malformed, &[], 5, &mut caller).expect_err("point");
        assert_eq!(caller.usage().work, spent);
        assert_eq!(
            fault.kind,
            if length == 4 {
                claim::invalid().kind
            } else {
                encoding
            }
        );
    }
    edge_prefixes()
}

/// Check edge admission and the fixed support index width.
fn edge_prefixes() -> TestResult {
    use crate::budget::BudgetKind::{StagedPayloadBytes, Work};
    let exhausted = |kind, limit, needed| Fault::exhausted(kind, limit, needed, AT).kind;
    let encoding = FaultKind::Invalid(InvalidCode::Encoding);
    let mut frame = b"NRZLTT01".to_vec();
    frame.extend_from_slice(&[0; 5]);
    frame.extend_from_slice(&0_u32.to_le_bytes());
    frame.extend_from_slice(&1_u32.to_le_bytes());
    frame.extend_from_slice(&[0; 8]);
    for (bytes, spent) in [(31, 28), (32, 29)] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: bytes,
            work: 29,
            ..limits()
        })?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame, &[], 5, &mut caller).expect_err("edge storage");
        assert_eq!(
            fault.kind,
            if bytes == 31 {
                exhausted(StagedPayloadBytes, 31, 32)
            } else {
                exhausted(Work, 29, 33)
            }
        );
        assert_eq!(caller.usage().work, spent);
    }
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
        let fault = wire::decode(&frame, &[], 5, &mut caller).expect_err("edge");
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, limit);
    }
    frame.extend_from_slice(&[1, 0, 0, 0, 0]);
    let mut caller = wide()?;
    caller.work(7, AT)?;
    assert_eq!(
        wire::decode(&frame, &[], 5, &mut caller)
            .expect_err("support")
            .kind,
        encoding
    );
    assert_eq!(caller.usage().work, 45);
    frame.extend_from_slice(&[0; 3]);
    for (bytes, limit, spent) in [(35, 45, 41), (36, 44, 41), (36, 45, 45)] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: bytes,
            work: limit,
            ..limits()
        })?;
        caller.work(7, AT)?;
        let fault = wire::decode(&frame, &[], 5, &mut caller).expect_err("support limit");
        let expected = if bytes == 35 {
            exhausted(StagedPayloadBytes, 35, 36)
        } else {
            exhausted(Work, limit, spent + 4)
        };
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, spent);
    }
    let mut paid = wide()?;
    paid.work(7, AT)?;
    drop(wire::decode(&frame, &[], 5, &mut paid)?);
    assert_eq!(paid.usage().work, 49);
    assert_eq!(
        wire::decode(&frame, b"x", 5, &mut wide()?)
            .expect_err("scope")
            .kind,
        claim::invalid().kind
    );
    frame[12] = 6;
    assert_eq!(
        wire::decode(&frame, &[], 5, &mut wide()?)
            .expect_err("dimension")
            .kind,
        claim::invalid().kind
    );
    Ok(())
}

/// Check timing clock phase wire source slot boundaries.
#[test]
fn timing_clock_phase_wire_source_slot_boundaries() -> TestResult {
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

/// Check timing clock phase wire scope refusals.
#[test]
fn timing_clock_phase_wire_scope_refusals() -> TestResult {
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
    let mut lower = 0;
    let mut upper = 4096;
    while lower < upper {
        let mid = u64::midpoint(lower, upper);
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: mid,
            ..limits()
        })?;
        let fault = wire::decode_scope(&scope, &mut caller).expect_err("missing epoch");
        if fault.kind == FaultKind::Invalid(InvalidCode::Encoding) {
            upper = mid;
        } else {
            lower = mid + 1;
        }
    }
    scope[start - 4..].copy_from_slice(&1_u32.to_le_bytes());
    scope.push(255);
    for (bytes, work, spent) in [(335, 5, 0), (336, 4, 0), (336, 5, 1), (336, 6, 2)] {
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: lower + bytes,
            work: paid - 4 + work,
            ..limits()
        })?;
        let fault = wire::decode_scope(&scope, &mut caller).expect_err("reported sign");
        let expected = match (bytes, work) {
            (335, _) => {
                Fault::exhausted(BudgetKind::StagedPayloadBytes, lower + 335, lower + 336, AT).kind
            }
            (_, 6) => FaultKind::Invalid(InvalidCode::Encoding),
            _ => Fault::exhausted(BudgetKind::Work, paid + spent, paid + spent + 1, AT).kind,
        };
        assert_eq!(fault.kind, expected);
        assert_eq!(caller.usage().work, paid + spent);
    }
    scope.truncate(start);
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

/// Check timing clock phase wire observation and retry.
#[test]
fn timing_clock_phase_wire_observation_and_retry() -> TestResult {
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
