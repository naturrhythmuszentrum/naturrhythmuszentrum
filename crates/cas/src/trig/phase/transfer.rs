// SPDX-License-Identifier: AGPL-3.0-only
//! Metered exact checks of the two extra guarded-phase transfer formulas.
//!
//! An admitted transfer is conditional on independently checked magnitude and
//! diameter bounds for the actual outward native operands. It does not certify
//! a whole phase schedule or an original source on its own.

use std::cmp::Ordering;

use crate::budget::Budget;
use crate::error::{Fault, InvalidCode, Location};
use crate::number::Rational;

/// Resource and invalid-claim location for the exact transfer checkpoint.
const AT: Location = Location::new("guarded phase native transfer");

/// The two admitted native binary formats and their rational rounding constants.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseBinaryFormat {
    /// Binary32 with 24 significant bits and least subnormal 2^-149.
    Binary32,
    /// Binary64 with 53 significant bits and least subnormal 2^-1074.
    Binary64,
}

impl PhaseBinaryFormat {
    /// Return the unit exponent and a bounded factorization of the subnormal exponent.
    const fn exponents(self) -> (i64, i64, i64) {
        match self {
            Self::Binary32 => (-24, -149, 1),
            // The fixed subnormal constant is (2^-179)^6. Each checked
            // exponent fits the ordinary exact-arithmetic request limit.
            Self::Binary64 => (-53, -179, 6),
        }
    }
}

/// Conditional exact bounds for one fixed native division or positive root.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PhaseTransferClaim {
    /// `d_N/beta + M_N*d_D/beta^2 + 2*eta(M_result)`.
    Division {
        /// Selected native format.
        format: PhaseBinaryFormat,
        /// Pointwise numerator diameter.
        numerator_diameter: Rational,
        /// Pointwise denominator diameter.
        denominator_diameter: Rational,
        /// Numerator endpoint magnitude.
        numerator_magnitude: Rational,
        /// Positive lower magnitude of the outward denominator endpoints.
        denominator_floor: Rational,
        /// Bound on the exact quotient endpoint magnitude before rounding.
        result_magnitude: Rational,
        /// Claimed bound on the outward quotient diameter.
        output_diameter: Rational,
    },
    /// `d_A*B + 2*eta(M_result)`, where `4*B^2*alpha >= 1`.
    SquareRoot {
        /// Selected native format.
        format: PhaseBinaryFormat,
        /// Pointwise input diameter.
        input_diameter: Rational,
        /// Positive lower endpoint of the outward input enclosure.
        input_floor: Rational,
        /// Rational upper bound on the square-root Lipschitz factor.
        factor: Rational,
        /// Bound on the exact root endpoint magnitude before rounding.
        result_magnitude: Rational,
        /// Claimed bound on the outward root diameter.
        output_diameter: Rational,
    },
}

/// Exact conditional transfer result with private construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPhaseTransfer {
    /// Exact checked transfer operands retained by the caller.
    claim: PhaseTransferClaim,
}

impl CheckedPhaseTransfer {
    /// Borrow the exact checked formula operands.
    #[must_use]
    pub const fn claim(&self) -> &PhaseTransferClaim {
        &self.claim
    }
}

/// Validate a nonnegative exact bound before it enters a transfer inequality.
fn valid_nonnegative(value: &Rational, budget: &mut Budget) -> Result<bool, Fault> {
    value.check(budget, AT)?;
    Ok(value.compare(&Rational::zero(), budget)? != Ordering::Less)
}

/// Reconstruct the format-specific round-to-nearest plus outward-neighbor allowance.
fn eta(
    format: PhaseBinaryFormat,
    magnitude: &Rational,
    budget: &mut Budget,
) -> Result<Rational, Fault> {
    let (unit_exponent, least_chunk, least_count) = format.exponents();
    let two = Rational::from_ratio(2, 1, budget)?;
    let four = Rational::from_ratio(4, 1, budget)?;
    let unit = two.pow(unit_exponent, budget)?;
    let least = two.pow(least_chunk, budget)?.pow(least_count, budget)?;
    four.mul(&unit, budget)?
        .mul(magnitude, budget)?
        .add(&two.mul(&least, budget)?, budget)
}

/// Check one exact transfer inequality on the caller's cumulative ledger.
///
/// The claim's floors must come from the actual outward denominator or root
/// operand, and its magnitude and diameter premises need independent checking
/// by preparation. This function validates only the closed arithmetic formula.
/// Finite-neighbor and correctly rounded native operation proofs remain scalar
/// environment obligations.
///
/// # Errors
/// Refuses a negative magnitude or diameter, an invalid positive floor or root
/// factor, a short claimed output diameter, or exhausted exact resources.
pub fn check_phase_transfer(
    claim: PhaseTransferClaim,
    budget: &mut Budget,
) -> Result<CheckedPhaseTransfer, Fault> {
    budget.work(1, AT)?;
    let zero = Rational::zero();
    let (format, magnitude, output, required) = match &claim {
        PhaseTransferClaim::Division {
            format,
            numerator_diameter,
            denominator_diameter,
            numerator_magnitude,
            denominator_floor,
            result_magnitude,
            output_diameter,
        } => {
            let valid = valid_nonnegative(numerator_diameter, budget)?
                && valid_nonnegative(denominator_diameter, budget)?
                && valid_nonnegative(numerator_magnitude, budget)?
                && valid_nonnegative(denominator_floor, budget)?
                && denominator_floor.compare(&zero, budget)? == Ordering::Greater;
            if !valid {
                return Err(Fault::invalid(InvalidCode::PhaseTransfer, AT));
            }
            let first = numerator_diameter.div(denominator_floor, budget)?;
            let second = numerator_magnitude
                .mul(denominator_diameter, budget)?
                .div(&denominator_floor.mul(denominator_floor, budget)?, budget)?;
            (
                *format,
                result_magnitude,
                output_diameter,
                first.add(&second, budget)?,
            )
        }
        PhaseTransferClaim::SquareRoot {
            format,
            input_diameter,
            input_floor,
            factor,
            result_magnitude,
            output_diameter,
        } => {
            let valid = valid_nonnegative(input_diameter, budget)?
                && valid_nonnegative(input_floor, budget)?
                && valid_nonnegative(factor, budget)?
                && input_floor.compare(&zero, budget)? == Ordering::Greater;
            if !valid {
                return Err(Fault::invalid(InvalidCode::PhaseTransfer, AT));
            }
            let four = Rational::from_ratio(4, 1, budget)?;
            let factor_test = four
                .mul(factor, budget)?
                .mul(factor, budget)?
                .mul(input_floor, budget)?;
            if factor_test.compare(&Rational::one(), budget)? == Ordering::Less {
                return Err(Fault::invalid(InvalidCode::PhaseTransfer, AT));
            }
            (
                *format,
                result_magnitude,
                output_diameter,
                input_diameter.mul(factor, budget)?,
            )
        }
    };
    if !valid_nonnegative(magnitude, budget)? || !valid_nonnegative(output, budget)? {
        return Err(Fault::invalid(InvalidCode::PhaseTransfer, AT));
    }
    let two = Rational::from_ratio(2, 1, budget)?;
    let required = required.add(&two.mul(&eta(format, magnitude, budget)?, budget)?, budget)?;
    if output.compare(&required, budget)? == Ordering::Less {
        return Err(Fault::invalid(InvalidCode::PhaseTransfer, AT));
    }
    Ok(CheckedPhaseTransfer { claim })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::{BudgetKind, Limits};
    use crate::error::FaultKind;

    /// Construct a small independently selected rational control value.
    fn ratio(numerator: i64, denominator: u64) -> Result<Rational, Fault> {
        Rational::from_ratio(numerator, denominator, &mut Budget::new(Limits::default())?)
    }

    /// Pair an accepted transfer with short-diameter and weak-root refusals.
    /// # Panics
    /// Panics if one-below Work or either invalid transfer is accepted.
    fn check_format(format: PhaseBinaryFormat) -> Result<(), Fault> {
        let mut division = PhaseTransferClaim::Division {
            format,
            numerator_diameter: ratio(1, 10)?,
            denominator_diameter: ratio(1, 10)?,
            numerator_magnitude: Rational::one(),
            denominator_floor: Rational::one(),
            result_magnitude: ratio(2, 1)?,
            output_diameter: ratio(1, 4)?,
        };
        let mut budget = Budget::new(Limits::default())?;
        check_phase_transfer(division.clone(), &mut budget)?;
        let measured = budget.usage().work;
        let mut one_below = Budget::new(Limits {
            work: measured - 1,
            ..Limits::default()
        })?;
        let short_work = check_phase_transfer(division.clone(), &mut one_below)
            .expect_err("one below exact transfer Work");
        assert!(matches!(
            short_work.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        let PhaseTransferClaim::Division {
            output_diameter, ..
        } = &mut division
        else {
            unreachable!("fixed division fixture")
        };
        *output_diameter = ratio(3, 20)?;
        let short_diameter = check_phase_transfer(division, &mut Budget::new(Limits::default())?)
            .expect_err("denominator-error contribution omitted");
        assert_eq!(
            short_diameter.kind,
            FaultKind::Invalid(InvalidCode::PhaseTransfer)
        );

        let root = PhaseTransferClaim::SquareRoot {
            format,
            input_diameter: ratio(1, 10)?,
            input_floor: ratio(1, 4)?,
            factor: Rational::one(),
            result_magnitude: ratio(2, 1)?,
            output_diameter: ratio(1, 8)?,
        };
        check_phase_transfer(root.clone(), &mut Budget::new(Limits::default())?)?;
        let mut weak_root = root;
        let PhaseTransferClaim::SquareRoot { factor, .. } = &mut weak_root else {
            unreachable!("fixed root fixture")
        };
        *factor = ratio(1, 2)?;
        assert_eq!(
            check_phase_transfer(weak_root, &mut Budget::new(Limits::default())?)
                .expect_err("too small root factor")
                .kind,
            FaultKind::Invalid(InvalidCode::PhaseTransfer)
        );
        Ok(())
    }

    /// Division and positive-root transfers retain both rational terms in binary32.
    /// # Panics
    /// Panics if one-below Work, omitted denominator error or weak root factor passes.
    /// ´test:unit:phase-transfer-binary32´
    #[test]
    fn phase_transfer_binary32() -> Result<(), Fault> {
        check_format(PhaseBinaryFormat::Binary32)
    }

    /// Division and positive-root transfers retain both rational terms in binary64.
    /// # Panics
    /// Panics if one-below Work, omitted denominator error or weak root factor passes.
    /// ´test:unit:phase-transfer-binary64´
    #[test]
    fn phase_transfer_binary64() -> Result<(), Fault> {
        check_format(PhaseBinaryFormat::Binary64)
    }
}
