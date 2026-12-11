// SPDX-License-Identifier: AGPL-3.0-only
//! Independent exact replay of the fixed sine/cosine native width transfer.
//!
//! The theorem is conditional on the supplied binary pi import, native input
//! enclosure and guard upper bound matching the later frozen scalar schedule.
//! Its checked result does not authenticate that external correspondence.

use std::cmp::Ordering;

use num_bigint::BigUint;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::number::Rational;

use super::taylor::{SincosTaylorClaim, check_sincos_taylor};

/// Resource and invalid-claim location for the fixed native transfer.
const AT: Location = Location::new("sine cosine native allocation replay");

/// Format-specific nearest rounding and gradual-underflow constants.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SincosBinaryFormat {
    /// IEEE binary32 with 24 significant bits.
    Binary32,
    /// IEEE binary64 with 53 significant bits.
    Binary64,
}

/// Proposed fixed-schedule input and complete output width.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SincosWidthClaim {
    /// Native format whose rounding error is bounded.
    pub format: SincosBinaryFormat,
    /// Inclusive shared sine/cosine Taylor degree.
    pub degree: u32,
    /// Exact decoding of the imported pi interval's lower endpoint.
    pub pi_lower: Rational,
    /// Exact decoding of the imported pi interval's upper endpoint.
    pub pi_upper: Rational,
    /// Exact decoding of the runtime quarter-pi guard's upper endpoint.
    pub quarter_upper: Rational,
    /// Maximum absolute native input endpoint over the original stratum.
    pub input_magnitude: Rational,
    /// Pointwise native input-enclosure diameter bound.
    pub input_diameter: Rational,
    /// Frozen maximum absolute residual endpoint.
    pub rho: Rational,
    /// Frozen upward imported sine tail radius.
    pub sine_tail: Rational,
    /// Frozen upward imported cosine tail radius.
    pub cosine_tail: Rational,
    /// Proposed whole-program component width bound after the final diagnostic margin.
    pub proposed_width: Rational,
    /// Requested maximum width for both components in this first conditional candidate.
    pub target: Rational,
}

/// One independently reconstructed rational magnitude and diameter checkpoint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SincosWidthCheckpoint {
    /// Upper bound on either exact endpoint magnitude.
    pub magnitude: Rational,
    /// Upper bound on width for one exact original evaluation point.
    pub diameter: Rational,
}

/// Checked finite transfer record; the external original and pi evidence remain required.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedSincosWidth {
    /// Exact replayed input claim.
    claim: SincosWidthClaim,
    /// Complete fixed-order exact checkpoint trace.
    checkpoints: Vec<SincosWidthCheckpoint>,
    /// Reconstructed whole-program width before comparison with the proposal.
    checked_width: Rational,
}

impl CheckedSincosWidth {
    /// Original numeric claim, whose external correspondences remain obligations.
    #[must_use]
    pub const fn claim(&self) -> &SincosWidthClaim {
        &self.claim
    }

    /// Complete fixed-order exact magnitude and diameter trace.
    #[must_use]
    pub fn checkpoints(&self) -> &[SincosWidthCheckpoint] {
        &self.checkpoints
    }

    /// Exact checked width, no larger than the proposal and requested target.
    #[must_use]
    pub const fn checked_width(&self) -> &Rational {
        &self.checked_width
    }

    /// Direct retained checkpoint backing and conservative rational payload allowance.
    ///
    /// The containing record is counted by its owner, so this reports only owned
    /// heap storage. Saturation is a capacity refusal for the retaining owner.
    #[must_use]
    pub fn retained_heap_bytes(&self) -> u64 {
        let backing = u64::try_from(self.checkpoints.capacity())
            .unwrap_or(u64::MAX)
            .saturating_mul(size_of::<SincosWidthCheckpoint>() as u64);
        let number = |value: &Rational| {
            let (n, d) = value.component_bits();
            n.div_ceil(8)
                .saturating_add(d.div_ceil(8))
                .saturating_mul(4)
                .saturating_add(128)
        };
        let claim = &self.claim;
        let fixed = [
            &claim.pi_lower,
            &claim.pi_upper,
            &claim.quarter_upper,
            &claim.input_magnitude,
            &claim.input_diameter,
            &claim.rho,
            &claim.sine_tail,
            &claim.cosine_tail,
            &claim.proposed_width,
            &claim.target,
            &self.checked_width,
        ];
        let fixed_bytes = fixed
            .into_iter()
            .fold(0_u64, |sum, value| sum.saturating_add(number(value)));
        self.checkpoints
            .iter()
            .fold(backing.saturating_add(fixed_bytes), |sum, row| {
                sum.saturating_add(number(&row.magnitude))
                    .saturating_add(number(&row.diameter))
            })
    }
}

/// Exact dyadic 2^exponent under the caller's bit and Work limits.
fn power_of_two(exponent: i32, budget: &mut Budget) -> Result<Rational, Fault> {
    let shift = usize::try_from(exponent.unsigned_abs())
        .map_err(|_| Fault::capacity(BudgetKind::ComponentBits, AT))?;
    let power = BigUint::from(1_u8) << shift;
    if exponent < 0 {
        Rational::new(false, &BigUint::from(1_u8), &power, budget)
    } else {
        Rational::new(false, &power, &BigUint::from(1_u8), budget)
    }
}

/// Exact unit roundoff and least subnormal for the selected binary format.
pub(crate) fn rounding_parameters(
    format: SincosBinaryFormat,
    budget: &mut Budget,
) -> Result<(Rational, Rational), Fault> {
    let (unit_power, least_power) = match format {
        SincosBinaryFormat::Binary32 => (-24, -149),
        SincosBinaryFormat::Binary64 => (-53, -1074),
    };
    Ok((
        power_of_two(unit_power, budget)?,
        power_of_two(least_power, budget)?,
    ))
}

/// Exact endpoint-rounding allowance 4*u*M+2*lambda.
pub(crate) fn eta(
    magnitude: &Rational,
    unit: &Rational,
    least: &Rational,
    budget: &mut Budget,
) -> Result<Rational, Fault> {
    let four = Rational::from_ratio(4, 1, budget)?;
    let two = Rational::from_ratio(2, 1, budget)?;
    four.mul(unit, budget)?
        .mul(magnitude, budget)?
        .add(&two.mul(least, budget)?, budget)
}

/// Fixed native transfer builder with a bounded retained checkpoint sequence.
pub(crate) struct Replay<'a> {
    /// Caller-owned exact arithmetic and Work ledger.
    pub(crate) budget: &'a mut Budget,
    /// Format's unit roundoff as an exact rational.
    pub(crate) unit: Rational,
    /// Format's least positive subnormal as an exact rational.
    pub(crate) least: Rational,
    /// Fixed-order retained stage records.
    pub(crate) rows: Vec<SincosWidthCheckpoint>,
}

impl<'a> Replay<'a> {
    /// Reserve one independent fixed-schedule trace on the caller's ledger.
    pub(crate) fn for_phase(
        format: SincosBinaryFormat,
        capacity: usize,
        budget: &'a mut Budget,
    ) -> Result<Self, Fault> {
        let bytes = u64::try_from(capacity.saturating_mul(size_of::<SincosWidthCheckpoint>()))
            .map_err(|_| Fault::capacity(BudgetKind::OutputBytes, AT))?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.work(2, AT)?;
        let (unit, least) = rounding_parameters(format, budget)?;
        let mut rows = Vec::new();
        rows.try_reserve_exact(capacity)
            .map_err(|_| Fault::capacity(BudgetKind::OutputBytes, AT))?;
        Ok(Self {
            budget,
            unit,
            least,
            rows,
        })
    }
}

impl Replay<'_> {
    /// Divide two outward stages using a separately proved positive lower
    /// magnitude for the actual denominator enclosure.
    pub(crate) fn quotient(
        &mut self,
        numerator: usize,
        denominator: usize,
        floor: &Rational,
    ) -> Result<usize, Fault> {
        self.budget.work(1, AT)?;
        floor.check(self.budget, AT)?;
        if floor.compare(&Rational::zero(), self.budget)? != Ordering::Greater
            || floor.compare(&self.rows[denominator].magnitude, self.budget)? == Ordering::Greater
        {
            return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
        }
        let n = &self.rows[numerator];
        let d = &self.rows[denominator];
        let magnitude = n.magnitude.div(floor, self.budget)?;
        let factor = floor.mul(floor, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = n
            .diameter
            .div(floor, self.budget)?
            .add(
                &n.magnitude
                    .mul(&d.diameter, self.budget)?
                    .div(&factor, self.budget)?,
                self.budget,
            )?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }

    /// Positive square-root transfer with an exact rational Lipschitz bound.
    pub(crate) fn positive_root(
        &mut self,
        value: usize,
        floor: &Rational,
        factor: &Rational,
        result_magnitude: &Rational,
    ) -> Result<usize, Fault> {
        self.budget.work(1, AT)?;
        for bound in [floor, factor, result_magnitude] {
            bound.check(self.budget, AT)?;
        }
        let zero = Rational::zero();
        let four = Rational::from_ratio(4, 1, self.budget)?;
        let valid = floor.compare(&zero, self.budget)? == Ordering::Greater
            && factor.compare(&zero, self.budget)? != Ordering::Less
            && result_magnitude.compare(&zero, self.budget)? != Ordering::Less
            && four
                .mul(factor, self.budget)?
                .mul(factor, self.budget)?
                .mul(floor, self.budget)?
                .compare(&Rational::one(), self.budget)?
                != Ordering::Less
            && result_magnitude
                .mul(result_magnitude, self.budget)?
                .compare(&self.rows[value].magnitude, self.budget)?
                != Ordering::Less;
        if !valid {
            return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
        }
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(result_magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = self.rows[value]
            .diameter
            .mul(factor, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(result_magnitude, diameter)
    }

    /// Validate one stage and retain it after paying its logical record edge.
    pub(crate) fn push(&mut self, magnitude: Rational, diameter: Rational) -> Result<usize, Fault> {
        self.budget.work(2, AT)?;
        let zero = Rational::zero();
        let ceiling = Rational::from_ratio(128, 1, self.budget)?;
        let valid = magnitude.compare(&zero, self.budget)? != Ordering::Less
            && diameter.compare(&zero, self.budget)? != Ordering::Less
            && magnitude.compare(&ceiling, self.budget)? == Ordering::Less;
        if !valid || self.rows.len() == self.rows.capacity() {
            return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
        }
        let index = self.rows.len();
        self.rows.push(SincosWidthCheckpoint {
            magnitude,
            diameter,
        });
        Ok(index)
    }

    /// Import one exact nonnegative constant with zero diameter.
    pub(crate) fn exact(&mut self, magnitude: Rational) -> Result<usize, Fault> {
        self.push(magnitude, Rational::zero())
    }

    /// Round a stage's exact-expression magnitude and pointwise diameter.
    pub(crate) fn rounded(
        &mut self,
        magnitude: &Rational,
        diameter: Rational,
    ) -> Result<usize, Fault> {
        let error = eta(magnitude, &self.unit, &self.least, self.budget)?;
        let rounded_magnitude = magnitude.add(&error, self.budget)?;
        self.push(rounded_magnitude, diameter)
    }

    /// Addition/subtraction transfer, with two outward endpoint roundings.
    pub(crate) fn add(&mut self, left: usize, right: usize) -> Result<usize, Fault> {
        let a = &self.rows[left];
        let b = &self.rows[right];
        let magnitude = a.magnitude.add(&b.magnitude, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = a
            .diameter
            .add(&b.diameter, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }

    /// Multiplication transfer, including both operand widths.
    pub(crate) fn mul(&mut self, left: usize, right: usize) -> Result<usize, Fault> {
        let a = &self.rows[left];
        let b = &self.rows[right];
        let magnitude = a.magnitude.mul(&b.magnitude, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = a
            .magnitude
            .mul(&b.diameter, self.budget)?
            .add(&b.magnitude.mul(&a.diameter, self.budget)?, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }

    /// One FMA transfer; the product is not separately rounded.
    pub(crate) fn fma(
        &mut self,
        left: usize,
        factor: usize,
        addend: usize,
    ) -> Result<usize, Fault> {
        let a = &self.rows[left];
        let b = &self.rows[factor];
        let c = &self.rows[addend];
        let magnitude = a
            .magnitude
            .mul(&b.magnitude, self.budget)?
            .add(&c.magnitude, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = a
            .magnitude
            .mul(&b.diameter, self.budget)?
            .add(&b.magnitude.mul(&a.diameter, self.budget)?, self.budget)?
            .add(&c.diameter, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }

    /// Division by a positive exact small integer.
    pub(crate) fn div(&mut self, value: usize, divisor: i64) -> Result<usize, Fault> {
        let a = &self.rows[value];
        let n = Rational::from_ratio(divisor, 1, self.budget)?;
        let magnitude = a.magnitude.div(&n, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = a
            .diameter
            .div(&n, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }

    /// Square uses the fixed nonnegative intersection but a conservative width.
    pub(crate) fn square(&mut self, value: usize) -> Result<usize, Fault> {
        let a = &self.rows[value];
        let magnitude = a.magnitude.mul(&a.magnitude, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = two
            .mul(&a.magnitude, self.budget)?
            .mul(&a.diameter, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }

    /// Widen a polynomial by one imported symmetric tail interval.
    pub(crate) fn widen(&mut self, value: usize, tail: &Rational) -> Result<usize, Fault> {
        let a = &self.rows[value];
        let magnitude = a.magnitude.add(tail, self.budget)?;
        let two = Rational::from_ratio(2, 1, self.budget)?;
        let error = eta(&magnitude, &self.unit, &self.least, self.budget)?;
        let diameter = a
            .diameter
            .add(&two.mul(tail, self.budget)?, self.budget)?
            .add(&two.mul(&error, self.budget)?, self.budget)?;
        self.rounded(&magnitude, diameter)
    }
}

/// Prepay and validate every scalar claim before allocating checkpoint storage.
fn validate_claim(claim: &SincosWidthClaim, budget: &mut Budget) -> Result<(), Fault> {
    budget.work(1, AT)?;
    budget.check(BudgetKind::PolynomialDegree, u64::from(claim.degree), AT)?;
    if claim.degree > 12 {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    let fields = [
        &claim.pi_lower,
        &claim.pi_upper,
        &claim.quarter_upper,
        &claim.input_magnitude,
        &claim.input_diameter,
        &claim.rho,
        &claim.sine_tail,
        &claim.cosine_tail,
        &claim.proposed_width,
        &claim.target,
    ];
    for value in fields {
        value.check(budget, AT)?;
    }
    let copy_bytes = fields
        .into_iter()
        .try_fold(0_u64, |total, value| {
            let (numerator, denominator) = value.component_bits();
            let bytes = numerator.div_ceil(8).checked_add(denominator.div_ceil(8))?;
            total.checked_add(bytes)
        })
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(copy_bytes.saturating_mul(4), AT)?;
    let zero = Rational::zero();
    let one = Rational::one();
    let sixteen = Rational::from_ratio(16, 1, budget)?;
    let thirty_two = Rational::from_ratio(32, 1, budget)?;
    let valid_input = claim.pi_lower.compare(&zero, budget)? == Ordering::Greater
        && claim.pi_upper.compare(&claim.pi_lower, budget)? != Ordering::Less
        && claim.input_magnitude.compare(&zero, budget)? != Ordering::Less
        && claim.input_magnitude.compare(&sixteen, budget)? != Ordering::Greater
        && claim.input_diameter.compare(&zero, budget)? != Ordering::Less
        && claim.input_diameter.compare(&thirty_two, budget)? != Ordering::Greater
        && claim.rho.compare(&zero, budget)? != Ordering::Less
        && claim.rho.compare(&one, budget)? == Ordering::Less
        && claim.target.compare(&zero, budget)? == Ordering::Greater;
    if !valid_input {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    check_sincos_taylor(
        SincosTaylorClaim {
            degree: claim.degree,
            radius: claim.rho.clone(),
            sine_tail: claim.sine_tail.clone(),
            cosine_tail: claim.cosine_tail.clone(),
        },
        budget,
    )?;
    Ok(())
}

/// Independently reconstruct the complete first-candidate pointwise native width.
///
/// The returned trace is conditional on the exact decoded binary inputs matching
/// one frozen scalar schedule and on the pi enclosure's independent theorem.
/// # Errors
/// Refuses malformed bounds, unsupported degree, exhausted exact resources,
/// analytic tails below the theorem, or a proposed/target width below the replay.
pub fn check_sincos_native_width(
    claim: SincosWidthClaim,
    budget: &mut Budget,
) -> Result<CheckedSincosWidth, Fault> {
    validate_claim(&claim, budget)?;
    let capacity = 128_usize;
    let bytes = u64::try_from(capacity.saturating_mul(size_of::<SincosWidthCheckpoint>()))
        .map_err(|_| Fault::capacity(BudgetKind::OutputBytes, AT))?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    budget.work(2, AT)?;
    let (unit, least) = rounding_parameters(claim.format, budget)?;
    let mut rows = Vec::new();
    rows.try_reserve_exact(capacity)
        .map_err(|_| Fault::capacity(BudgetKind::OutputBytes, AT))?;
    let mut replay = Replay {
        budget,
        unit,
        least,
        rows,
    };
    let pi_diameter = claim.pi_upper.sub(&claim.pi_lower, replay.budget)?;
    let pi_row = replay.push(claim.pi_upper.clone(), pi_diameter)?;
    let half = replay.div(pi_row, 2)?;
    let quarter_min = claim
        .pi_upper
        .div(&Rational::from_ratio(4, 1, replay.budget)?, replay.budget)?;
    if claim.quarter_upper.compare(&quarter_min, replay.budget)? == Ordering::Less {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    let high_value = Rational::from_ratio(201, 128, replay.budget)?;
    let high = replay.exact(high_value)?;
    let low = replay.add(half, high)?;
    let k_value = Rational::from_ratio(12, 1, replay.budget)?;
    let k = replay.exact(k_value)?;
    let low_multiple = replay.mul(low, k)?;
    let input = replay.push(claim.input_magnitude.clone(), claim.input_diameter.clone())?;
    let high_multiple_value = Rational::from_ratio(603, 32, replay.budget)?;
    let high_multiple = replay.exact(high_multiple_value)?;
    let first = replay.add(input, high_multiple)?;
    let residual = replay.add(first, low_multiple)?;
    let rho_min = claim
        .quarter_upper
        .add(&replay.rows[residual].diameter, replay.budget)?;
    if claim.rho.compare(&rho_min, replay.budget)? == Ordering::Less {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    let reduced = replay.push(claim.rho.clone(), replay.rows[residual].diameter.clone())?;
    let squared = replay.square(reduced)?;
    let mut sine_coefficients = [0_usize; 13];
    let mut cosine_coefficients = [0_usize; 13];
    sine_coefficients[0] = replay.exact(Rational::one())?;
    cosine_coefficients[0] = sine_coefficients[0];
    for j in 1..=usize::try_from(claim.degree)
        .map_err(|_| Fault::capacity(BudgetKind::PolynomialDegree, AT))?
    {
        replay.budget.work(1, AT)?;
        let twice_j =
            i64::try_from(2 * j).map_err(|_| Fault::capacity(BudgetKind::PolynomialDegree, AT))?;
        let sine_half = replay.div(sine_coefficients[j - 1], twice_j)?;
        sine_coefficients[j] = replay.div(sine_half, twice_j + 1)?;
        let cosine_half = replay.div(cosine_coefficients[j - 1], twice_j - 1)?;
        cosine_coefficients[j] = replay.div(cosine_half, twice_j)?;
    }
    let degree = usize::try_from(claim.degree)
        .map_err(|_| Fault::capacity(BudgetKind::PolynomialDegree, AT))?;
    let mut sine = sine_coefficients[degree];
    let mut cosine = cosine_coefficients[degree];
    for j in (0..degree).rev() {
        replay.budget.work(1, AT)?;
        sine = replay.fma(sine, squared, sine_coefficients[j])?;
        cosine = replay.fma(cosine, squared, cosine_coefficients[j])?;
    }
    sine = replay.mul(sine, reduced)?;
    sine = replay.widen(sine, &claim.sine_tail)?;
    cosine = replay.widen(cosine, &claim.cosine_tail)?;
    let pair_diameter = if replay.rows[sine]
        .diameter
        .compare(&replay.rows[cosine].diameter, replay.budget)?
        == Ordering::Greater
    {
        &replay.rows[sine].diameter
    } else {
        &replay.rows[cosine].diameter
    };
    let two = Rational::from_ratio(2, 1, replay.budget)?;
    let hull = two.mul(pair_diameter, replay.budget)?;
    let checked_width = hull.add(
        &eta(&hull, &replay.unit, &replay.least, replay.budget)?,
        replay.budget,
    )?;
    if claim
        .proposed_width
        .compare(&checked_width, replay.budget)?
        == Ordering::Less
        || claim.target.compare(&claim.proposed_width, replay.budget)? == Ordering::Less
    {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    Ok(CheckedSincosWidth {
        claim,
        checkpoints: replay.rows,
        checked_width,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::error::FaultKind;

    /// One exact width replay accepts; inward proposal and one-below Work refuse.
    /// # Panics
    /// Panics if the checker trusts a producer's final width or refunds Work.
    /// ´test:unit:trig-native-width-replay-boundaries´
    #[expect(
        clippy::too_many_lines,
        reason = "one fixture pins the exact replay boundaries and maximum row count"
    )]
    #[test]
    fn trig_native_width_replay_boundaries() -> Result<(), Box<dyn std::error::Error>> {
        fn rational(n: i64, d: u64) -> Result<Rational, Fault> {
            Rational::from_ratio(n, d, &mut Budget::new(Limits::default())?)
        }
        let claim = SincosWidthClaim {
            format: SincosBinaryFormat::Binary32,
            degree: 0,
            pi_lower: rational(314, 100)?,
            pi_upper: rational(315, 100)?,
            quarter_upper: rational(4, 5)?,
            input_magnitude: rational(16, 1)?,
            input_diameter: Rational::zero(),
            rho: rational(9, 10)?,
            sine_tail: rational(1, 5)?,
            cosine_tail: rational(1, 2)?,
            proposed_width: rational(4, 1)?,
            target: rational(4, 1)?,
        };
        let limits = Limits {
            work: 100_000_000,
            component_bits: 32_768,
            intermediate_bits: 65_536,
            output_bytes: 65_536,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits.clone())?;
        let checked = check_sincos_native_width(claim.clone(), &mut budget)?;
        assert!(checked.retained_heap_bytes() >= 128 * size_of::<SincosWidthCheckpoint>() as u64);
        let used = budget.usage().work;
        assert_eq!(used, 712_741);
        assert_eq!(checked.checkpoints().len(), 16);
        assert_ne!(
            checked
                .checked_width()
                .compare(&claim.target, &mut budget)?,
            Ordering::Greater
        );
        let mut inward = claim.clone();
        inward.proposed_width = Rational::zero();
        let fault = check_sincos_native_width(inward, &mut Budget::new(limits.clone())?)
            .expect_err("inward final width");
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::EndpointMismatch)
        );
        let mut binary64 = claim.clone();
        binary64.format = SincosBinaryFormat::Binary64;
        let checked64 = check_sincos_native_width(binary64, &mut Budget::new(limits.clone())?)?;
        assert_eq!(checked64.checkpoints().len(), 16);
        let mut degree_twelve = claim.clone();
        degree_twelve.degree = 12;
        degree_twelve.proposed_width = rational(100, 1)?;
        degree_twelve.target = rational(100, 1)?;
        let checked_twelve = check_sincos_native_width(
            degree_twelve,
            &mut Budget::new(Limits {
                work: 1_000_000_000_000,
                arithmetic_steps: 10_000_000,
                ..limits
            })?,
        )?;
        assert_eq!(checked_twelve.checkpoints().len(), 88);
        let mut degree_one = claim.clone();
        degree_one.degree = 1;
        let checked_one =
            check_sincos_native_width(degree_one.clone(), &mut Budget::new(limits.clone())?)?;
        let mut arithmetic = Budget::new(limits.clone())?;
        let rows = checked_one.checkpoints();
        let sine_width = &rows[rows.len() - 2].diameter;
        let cosine_width = &rows[rows.len() - 1].diameter;
        let maximum = if sine_width.compare(cosine_width, &mut arithmetic)? == Ordering::Greater {
            sine_width
        } else {
            cosine_width
        };
        let hull = rational(2, 1)?.mul(maximum, &mut arithmetic)?;
        let mut without_margin = degree_one.clone();
        without_margin.proposed_width = hull;
        let fault = check_sincos_native_width(without_margin, &mut Budget::new(limits.clone())?)
            .expect_err("final diagnostic margin absent");
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::EndpointMismatch)
        );
        // A separate rational threshold lies above one alternative's width
        // and below the required two-alternative hull for this degree.
        degree_one.proposed_width = rational(3, 2)?;
        let fault = check_sincos_native_width(degree_one, &mut Budget::new(limits.clone())?)
            .expect_err("hull factor missing from the proposed width");
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::EndpointMismatch)
        );
        let mut one_below = Budget::new(Limits {
            work: used - 1,
            ..limits
        })?;
        let fault = check_sincos_native_width(claim, &mut one_below).expect_err("one-below Work");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(one_below.usage().work, 712_709);
        Ok(())
    }
}
