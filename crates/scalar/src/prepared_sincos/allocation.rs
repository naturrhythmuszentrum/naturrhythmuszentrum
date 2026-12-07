// SPDX-License-Identifier: AGPL-3.0-only
//! Provisional pointwise diameter transfer for the fixed native sine/cosine schedule.
//!
//! Each finite `f64` quantity here denotes its exact dyadic rational value.
//! `up` rounds every nonnegative bound operation outward. The resulting records
//! are proposals for independent exact replay, not prepared authority.

use super::SincosFailure;
use crate::{ArithmeticContext, Enclosure, PiEnclosure, Precision, Scalar};

/// A pointwise endpoint magnitude and interval diameter upper bound.
#[derive(Clone, Copy, Debug)]
struct Bound {
    /// Rational upper bound on both endpoint magnitudes.
    magnitude: f64,
    /// Rational upper bound on diameter for one original point.
    diameter: f64,
}

impl Bound {
    /// An exact constant has no interval width.
    const fn exact(magnitude: f64) -> Self {
        Self {
            magnitude,
            diameter: 0.0,
        }
    }

    /// Addition and subtraction have the same width transfer.
    fn add(self, rhs: Self, format: Precision) -> Option<Self> {
        let magnitude = add(self.magnitude, rhs.magnitude);
        let diameter = add(
            add(self.diameter, rhs.diameter),
            twice(eta(magnitude, format)),
        );
        Self::rounded(magnitude, diameter, format)
    }

    /// Squaring has one native multiplication rounding and nonnegative intersection.
    fn square(self, format: Precision) -> Option<Self> {
        let magnitude = mul(self.magnitude, self.magnitude);
        let diameter = add(
            mul(mul(2.0, self.magnitude), self.diameter),
            twice(eta(magnitude, format)),
        );
        Self::rounded(magnitude, diameter, format)
    }

    /// One outward fused multiply-add, with no intermediate product rounding.
    fn fma(self, factor: Self, addend: Self, format: Precision) -> Option<Self> {
        let magnitude = add(mul(self.magnitude, factor.magnitude), addend.magnitude);
        let diameter = add(
            add(
                mul(self.magnitude, factor.diameter),
                mul(factor.magnitude, self.diameter),
            ),
            add(addend.diameter, twice(eta(magnitude, format))),
        );
        Self::rounded(magnitude, diameter, format)
    }

    /// One outward product, including both operand widths.
    fn mul(self, rhs: Self, format: Precision) -> Option<Self> {
        let magnitude = mul(self.magnitude, rhs.magnitude);
        let diameter = add(
            add(
                mul(self.magnitude, rhs.diameter),
                mul(rhs.magnitude, self.diameter),
            ),
            twice(eta(magnitude, format)),
        );
        Self::rounded(magnitude, diameter, format)
    }

    /// Division by an exactly represented positive integer.
    fn div(self, divisor: f64, format: Precision) -> Option<Self> {
        let magnitude = div(self.magnitude, divisor);
        let diameter = add(div(self.diameter, divisor), twice(eta(magnitude, format)));
        Self::rounded(magnitude, diameter, format)
    }

    /// The finite-neighbor proof uses a deliberately generous magnitude cap.
    /// Every stage below 128 is far from either format's finite maximum.
    fn rounded(magnitude: f64, diameter: f64, format: Precision) -> Option<Self> {
        let error = eta(magnitude, format);
        let magnitude = add(magnitude, error);
        if !magnitude.is_finite() || magnitude >= 128.0 || !diameter.is_finite() {
            return None;
        }
        Some(Self {
            magnitude,
            diameter,
        })
    }
}

/// Next dyadic upper bound after one round-to-nearest binary64 operation.
fn up(value: f64) -> f64 {
    if value == 0.0 { value } else { value.next_up() }
}

/// Upward binary64 sum of two nonnegative dyadic bounds.
fn add(left: f64, right: f64) -> f64 {
    up(left + right)
}

/// Upward binary64 product, preserving a positive subnormal underflow.
fn mul(left: f64, right: f64) -> f64 {
    let rounded = left * right;
    if rounded == 0.0 && left > 0.0 && right > 0.0 {
        f64::from_bits(1)
    } else {
        up(rounded)
    }
}

/// Upward binary64 quotient, preserving a positive subnormal underflow.
fn div(numerator: f64, divisor: f64) -> f64 {
    let rounded = numerator / divisor;
    if rounded == 0.0 && numerator > 0.0 {
        f64::from_bits(1)
    } else {
        up(rounded)
    }
}

/// Upward doubling of a nonnegative dyadic bound.
fn twice(value: f64) -> f64 {
    mul(2.0, value)
}

/// One rounding followed by either outward neighbor in the selected format.
fn eta(magnitude: f64, format: Precision) -> f64 {
    let (unit, least) = match format {
        Precision::F32 => (2.0_f64.powi(-24), f64::from(f32::from_bits(1))),
        Precision::F64 => (2.0_f64.powi(-53), f64::from_bits(1)),
    };
    add(mul(mul(4.0, unit), magnitude), twice(least))
}

/// Candidate width over every exact point in one magnitude/diameter stratum.
#[derive(Clone, Copy, Debug)]
pub(super) struct Width {
    /// Upper bound for each guarded residual endpoint magnitude.
    pub(super) rho: f64,
    /// Complete sine projection diameter after possible quadrant swap and hull.
    pub(super) sine: f64,
    /// Complete cosine projection diameter after possible quadrant swap and hull.
    pub(super) cosine: f64,
}

/// Transfer all native stages at one degree through the guarded two-alternative program.
///
/// The calculation uses the worst admitted `|k|=12`; the quarter-pi guard plus
/// that residual diameter bounds every retained alternative's endpoint magnitude.
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "the fixed native transfer keeps all independently replayed stages in one inventory"
)]
pub(super) fn candidate<P: Scalar>(
    pi: PiEnclosure<P>,
    degree: usize,
    input_magnitude: f64,
    input_diameter: f64,
    frozen_rho: Option<f64>,
    sine_tail: P,
    cosine_tail: P,
    context: &ArithmeticContext,
) -> Result<Width, SincosFailure> {
    let format = P::PRECISION;
    if !input_magnitude.is_finite()
        || input_magnitude < 0.0
        || input_magnitude > 16.0
        || !input_diameter.is_finite()
        || input_diameter < 0.0
        || input_diameter > 32.0
    {
        return Err(SincosFailure::OutsideReductionRange);
    }
    let pi_interval = pi.enclosure();
    let pi_lower = pi_interval.lower().get().to_f64();
    let pi_upper = pi_interval.upper().get().to_f64();
    let pi_bound = Bound {
        magnitude: pi_upper,
        diameter: up(pi_upper - pi_lower),
    };
    let half = pi_bound
        .div(2.0, format)
        .ok_or(SincosFailure::TargetNotCertifiable)?;
    let two = Enclosure::singleton(crate::Finite::new(P::from_u8(2))?);
    let quarter = pi_interval
        .div(two, context)?
        .div(two, context)?
        .upper()
        .get()
        .to_f64();
    let high = 201.0 / 128.0;
    let low = half
        .add(Bound::exact(high), format)
        .ok_or(SincosFailure::TargetNotCertifiable)?;
    let k = Bound::exact(12.0);
    let low_multiple = low
        .mul(k, format)
        .ok_or(SincosFailure::TargetNotCertifiable)?;
    let first = Bound {
        magnitude: input_magnitude,
        diameter: input_diameter,
    }
    .add(Bound::exact(12.0 * high), format)
    .ok_or(SincosFailure::TargetNotCertifiable)?;
    let residual = first
        .add(low_multiple, format)
        .ok_or(SincosFailure::TargetNotCertifiable)?;
    let required_rho = add(quarter, residual.diameter);
    let rho = frozen_rho.unwrap_or(required_rho);
    if rho < required_rho {
        return Err(SincosFailure::UnresolvedReduction);
    }
    if !rho.is_finite() || rho >= 1.0 {
        return Err(SincosFailure::UnresolvedReduction);
    }
    let reduced = Bound {
        magnitude: rho,
        diameter: residual.diameter,
    };
    let squared = reduced
        .square(format)
        .ok_or(SincosFailure::TargetNotCertifiable)?;
    let mut sine_coefficients = [Bound::exact(1.0); 13];
    let mut cosine_coefficients = [Bound::exact(1.0); 13];
    for j in 1..=degree {
        let twice_j = f64::from(u8::try_from(2 * j).map_err(|_| SincosFailure::ScheduleLimit)?);
        sine_coefficients[j] = sine_coefficients[j - 1]
            .div(twice_j, format)
            .and_then(|bound| bound.div(twice_j + 1.0, format))
            .ok_or(SincosFailure::TargetNotCertifiable)?;
        cosine_coefficients[j] = cosine_coefficients[j - 1]
            .div(twice_j - 1.0, format)
            .and_then(|bound| bound.div(twice_j, format))
            .ok_or(SincosFailure::TargetNotCertifiable)?;
    }
    let mut sine = sine_coefficients[degree];
    let mut cosine = cosine_coefficients[degree];
    for j in (0..degree).rev() {
        sine = sine
            .fma(squared, sine_coefficients[j], format)
            .ok_or(SincosFailure::TargetNotCertifiable)?;
        cosine = cosine
            .fma(squared, cosine_coefficients[j], format)
            .ok_or(SincosFailure::TargetNotCertifiable)?;
    }
    sine = sine
        .mul(reduced, format)
        .ok_or(SincosFailure::TargetNotCertifiable)?;
    let sine_radius = sine_tail.to_f64();
    let cosine_radius = cosine_tail.to_f64();
    let sine_width = add(
        add(sine.diameter, twice(sine_radius)),
        twice(eta(add(sine.magnitude, sine_radius), format)),
    );
    let cosine_width = add(
        add(cosine.diameter, twice(cosine_radius)),
        twice(eta(add(cosine.magnitude, cosine_radius), format)),
    );
    let hull = twice(sine_width.max(cosine_width));
    let final_width = add(hull, eta(hull, format));
    Ok(Width {
        rho,
        sine: final_width,
        cosine: final_width,
    })
}
