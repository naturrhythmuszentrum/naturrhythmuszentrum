// SPDX-License-Identifier: AGPL-3.0-only
//! Rational sine/cosine reconstruction independent of the native schedule.

use crate::testing::{Binary, Rational};
use nrz_scalar::{
    ArithmeticContext, Enclosure, Finite, PiBudget, PiEnclosure, PiLimits, Scalar, SincosFailure,
    SincosOutput, SincosProgram,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, Zero};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn pi<P: Scalar>(tolerance: P, context: &ArithmeticContext) -> PiEnclosure<P> {
    let mut budget = PiBudget::new(PiLimits {
        work: 100_000,
        steps: 100,
        staged_bytes: 1024,
        output_bytes: 4096,
    });
    PiEnclosure::new(
        Finite::new(tolerance).expect("finite tolerance"),
        context,
        &mut budget,
    )
    .expect("certified pi")
}

/// Independent identity pi/4 = atan(1/2) + atan(1/3), with alternating tails.
fn independent_pi() -> (Rational, Rational) {
    fn atan(denominator: u32) -> (Rational, Rational) {
        let mut sum = Rational::zero();
        let mut power = BigInt::from(denominator);
        for index in 0_u32..80 {
            let term = Rational::new(BigInt::one(), &power * (2 * index + 1));
            if index.is_multiple_of(2) {
                sum += term;
            } else {
                sum -= term;
            }
            power *= denominator * denominator;
        }
        (sum.clone(), sum + Rational::new(BigInt::one(), power * 161))
    }
    let (a_lower, a_upper) = atan(2);
    let (b_lower, b_upper) = atan(3);
    (
        (a_lower + b_lower) * BigInt::from(4),
        (a_upper + b_upper) * BigInt::from(4),
    )
}

/// Exact rational Taylor center and the next-term alternating error.
fn series(residual: &Rational) -> ((Rational, Rational), (Rational, Rational)) {
    let mut sine = Rational::zero();
    let mut cosine = Rational::zero();
    let mut sin_term = residual.clone();
    let mut cos_term = Rational::one();
    let squared = residual * residual;
    for j in 0_u32..=21 {
        sine += &sin_term;
        cosine += &cos_term;
        sin_term = -sin_term * &squared / BigInt::from((2 * j + 2) * (2 * j + 3));
        cos_term = -cos_term * &squared / BigInt::from((2 * j + 1) * (2 * j + 2));
    }
    let sin_tail = sin_term.abs();
    let cos_tail = cos_term.abs();
    (
        (&sine - &sin_tail, sine + sin_tail),
        (&cosine - &cos_tail, cosine + cos_tail),
    )
}

fn oracle<P: Binary>(x: P, quadrant: i8) -> ((Rational, Rational), (Rational, Rational)) {
    let (pi_lower, pi_upper) = independent_pi();
    let pi_mid = (&pi_lower + &pi_upper) / BigInt::from(2);
    let k = Rational::from_integer(BigInt::from(quadrant));
    let residual = x.rational() - &k * pi_mid / BigInt::from(2);
    assert!(residual.abs() < Rational::one());
    let delta = Rational::from_integer(BigInt::from(quadrant.unsigned_abs()))
        * (pi_upper - pi_lower)
        / BigInt::from(4);
    let (sine, cosine) = series(&residual);
    let (sine, cosine) = match quadrant.rem_euclid(4) {
        0 => (sine, cosine),
        1 => (cosine, (-sine.1, -sine.0)),
        2 => ((-sine.1, -sine.0), (-cosine.1, -cosine.0)),
        _ => ((-cosine.1, -cosine.0), sine),
    };
    (
        (sine.0 - &delta, sine.1 + &delta),
        (cosine.0 - &delta, cosine.1 + delta),
    )
}

fn check<P: Binary>(x: P, result: SincosOutput<P>, bits: u32) {
    let quadrant = result.alternatives[0].expect("covering quadrant").quadrant;
    let (sine, cosine) = oracle(x, quadrant);
    for (actual, expected) in [(result.sine, sine), (result.cosine, cosine)] {
        let lower = actual.lower().get().rational();
        let upper = actual.upper().get().rational();
        assert!(
            lower <= expected.0,
            "lower enclosure lost the rational oracle"
        );
        assert!(
            upper >= expected.1,
            "upper enclosure lost the rational oracle"
        );
        let target = Rational::new(BigInt::one(), BigInt::from(2).pow(bits));
        assert!(upper - lower <= target, "component target widened");
    }
}

/// The native pair encloses independently bounded rational values in both formats.
/// # Panics
/// Panics if independent pi or Taylor bounds escape a published component.
/// ´claim:scalar:sincos-independent-rational-values´
/// ´test:integration:sincos-independent-rational-values´
#[test]
fn sincos_independent_rational_values() -> TestResult {
    let context = ArithmeticContext::new()?;
    let f32_program = SincosProgram::prepare(pi(0.000_000_3_f32, &context), 8, 10, &context)?;
    assert!(f32_program.degree() <= 8);
    for x in [
        0.0_f32,
        f32::from_bits(1),
        0.1,
        -0.8,
        1.0,
        3.0,
        -7.0,
        -16.0,
        16.0,
    ] {
        check(x, f32_program.evaluate(x, &context)?, 10);
    }
    for center in [
        std::f32::consts::FRAC_PI_2,
        std::f32::consts::PI,
        std::f32::consts::TAU,
    ] {
        for x in [center.next_down(), center, center.next_up()] {
            check(x, f32_program.evaluate(x, &context)?, 10);
        }
    }
    let f64_program = SincosProgram::prepare(pi(5e-16_f64, &context), 12, 35, &context)?;
    assert!(f64_program.degree() <= 12);
    for x in [
        0.0_f64,
        f64::from_bits(1),
        0.1,
        -0.8,
        1.0,
        3.0,
        -7.0,
        -16.0,
        16.0,
    ] {
        check(x, f64_program.evaluate(x, &context)?, 35);
    }
    for center in [
        std::f64::consts::FRAC_PI_2,
        std::f64::consts::PI,
        std::f64::consts::TAU,
    ] {
        for x in [center.next_down(), center, center.next_up()] {
            check(x, f64_program.evaluate(x, &context)?, 35);
        }
    }
    let low_degree = SincosProgram::new(pi(5e-16_f64, &context), 0, 0, &context)?;
    check(0.5_f64, low_degree.evaluate(0.5, &context)?, 0);
    Ok(())
}

/// Weak pi evidence retains a boundary's adjacent quadrants as separate alternatives.
/// # Panics
/// Panics if one covering quadrant is discarded.
/// ´claim:scalar:sincos-ambiguous-quadrant-cover´
/// ´test:integration:sincos-ambiguous-quadrant-cover´
#[test]
fn sincos_ambiguous_quadrant_cover() -> TestResult {
    let context = ArithmeticContext::new()?;
    let program = SincosProgram::new(pi(0.01_f64, &context), 8, 0, &context)?;
    let x = std::f64::consts::FRAC_PI_4;
    let result = program.evaluate(x, &context)?;
    assert_eq!(result.alternatives[0].expect("left").quadrant, 0);
    assert_eq!(result.alternatives[1].expect("right").quadrant, 1);
    check(x, result, 0);
    Ok(())
}

/// A pointwise input enclosure keeps import width separate from the full physical stratum.
/// # Panics
/// Panics if one original endpoint or the frozen native width escapes its rational oracle.
/// ´claim:scalar:sincos-allocated-pointwise-import´
/// ´test:integration:sincos-allocated-pointwise-import´
#[test]
fn sincos_allocated_pointwise_import() -> TestResult {
    fn run<P: Binary>(goal: P, bits: u32) -> TestResult {
        let context = ArithmeticContext::new()?;
        let x = P::ONE;
        let next = x.next_up();
        // The runtime stratum check rounds its binary64 diameter upper once.
        let diameter = (next - x).next_up();
        let mut budget = PiBudget::new(PiLimits {
            work: 1_000_000,
            steps: 100,
            staged_bytes: 4096,
            output_bytes: 8192,
        });
        let program = SincosProgram::prepare_allocated(
            &[goal],
            12,
            bits,
            P::from_u8(16),
            diameter,
            &context,
            &mut budget,
        )?;
        assert_eq!(program.schedule_revision(), 2);
        assert!(program.allocation_width().is_some());
        let output = program.evaluate_enclosure(Enclosure::new(x, next)?, &context)?;
        check(x, output, bits);
        check(next, output, bits);
        let mut exact_only_budget = PiBudget::new(PiLimits {
            work: 1_000_000,
            steps: 100,
            staged_bytes: 4096,
            output_bytes: 8192,
        });
        let exact_only = SincosProgram::prepare_allocated(
            &[goal],
            12,
            bits,
            P::from_u8(16),
            P::ZERO,
            &context,
            &mut exact_only_budget,
        )?;
        assert_eq!(
            exact_only
                .evaluate_enclosure(Enclosure::new(x, next)?, &context)
                .expect_err("wider import lacks input-error evidence"),
            SincosFailure::OutsideReductionRange
        );
        Ok(())
    }
    run(0.000_000_3_f32, 10)?;
    run(5e-16_f64, 35)?;
    Ok(())
}
