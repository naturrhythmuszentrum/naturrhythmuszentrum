// SPDX-License-Identifier: AGPL-3.0-only
//! Independent exact width replay of one finite guarded phase row.
//!
//! The floor and positive-root premises name actual outward native stages.
//! The preparing owner must authenticate their decoded endpoints, the original
//! chart, pi theorem and coefficient imports before using this conditional trace.

use std::cmp::Ordering;

use crate::budget::Budget;
use crate::error::{Fault, InvalidCode, Location};
use crate::number::Rational;
use crate::trig::allocation::{Replay, SincosBinaryFormat, SincosWidthCheckpoint, eta};

use super::{PhaseAtanClaim, PhaseBinaryFormat, check_phase_atan};

/// Resource and invalid-claim location for one complete guarded row.
const AT: Location = Location::new("guarded phase native width replay");

/// Exact scalar reconstruction selected by an already checked original chart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseWidthRecipe {
    /// Axis value is exactly zero.
    PositiveRealAxis,
    /// Axis value is the owned positive Pi.
    NegativeRealAxis,
    /// Axis value is positive Pi/2.
    PositiveImaginaryAxis,
    /// Axis value is negative Pi/2.
    NegativeImaginaryAxis,
    /// An a-denominator row with no Pi shift.
    ADenominator,
    /// An a-denominator row with one signed Pi shift.
    ADenominatorPi,
    /// A b-denominator row with one signed Pi/2 shift.
    BDenominatorHalfPi,
}

/// Exact bounds replayed through the fixed two-reduction native program.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseWidthClaim {
    /// Native binary format.
    pub format: PhaseBinaryFormat,
    /// Exact selected original chart recipe class.
    pub recipe: PhaseWidthRecipe,
    /// Inclusive arctangent polynomial degree, at most 31.
    pub degree: u32,
    /// Exact rational reduced radius, strictly between zero and one.
    pub radius: Rational,
    /// Rational upper bound on the selected exact ratio magnitude.
    pub ratio_bound: Rational,
    /// Exact lower and upper Pi enclosure endpoints.
    pub pi: [Rational; 2],
    /// Directly imported half-Pi enclosure endpoints.
    pub half_pi: [Rational; 2],
    /// Rational Pi theorem endpoints before either native import.
    pub pi_source: [Rational; 2],
    /// Decoded signed native imports of the active coefficients.
    pub coefficient_imports: Vec<[Rational; 2]>,
    /// Scaled source magnitude bounds, in a then b order.
    pub inputs: [Rational; 2],
    /// Pointwise import diameters of the scaled sources.
    pub discrepancies: [Rational; 2],
    /// Positive lower magnitudes of the three actual native denominators.
    pub denominator_floors: [Rational; 3],
    /// Positive lower endpoints of both actual outward root inputs.
    pub root_floors: [Rational; 2],
    /// Rational upper bounds on both root Lipschitz factors.
    pub root_factors: [Rational; 2],
    /// Upper magnitudes of both outward positive roots.
    pub root_magnitudes: [Rational; 2],
    /// Upward imported absolute reduced arctangent tail.
    pub tail: Rational,
    /// Proposed upward representable endpoint-error bound.
    pub proposed_width: Rational,
    /// Requested absolute radian target.
    pub target: Rational,
}

/// Exact fixed-order width record, conditional on authenticated native guards.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPhaseWidth {
    /// Exact conditional input retained for external correspondence checks.
    claim: PhaseWidthClaim,
    /// Every shared exact transfer checkpoint in scalar schedule order.
    checkpoints: Vec<SincosWidthCheckpoint>,
    /// Complete pointwise width after the native width diagnostic margin.
    checked_width: Rational,
}

impl CheckedPhaseWidth {
    /// Original conditional claim.
    #[must_use]
    pub const fn claim(&self) -> &PhaseWidthClaim {
        &self.claim
    }

    /// Exact fixed-order transfer trace.
    #[must_use]
    pub fn checkpoints(&self) -> &[SincosWidthCheckpoint] {
        &self.checkpoints
    }

    /// Replayed pointwise endpoint width including the diagnostic rounding.
    #[must_use]
    pub const fn checked_width(&self) -> &Rational {
        &self.checked_width
    }
}

/// Refuse an inward or malformed finite row claim.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::EndpointMismatch, AT)
}

/// Validate the finite exact inputs before allocating a trace.
fn validate(claim: &PhaseWidthClaim, budget: &mut Budget) -> Result<(), Fault> {
    budget.work(1, AT)?;
    if claim.degree > 31 {
        return Err(invalid());
    }
    let zero = Rational::zero();
    let one = Rational::one();
    let fields = claim
        .pi
        .iter()
        .chain(&claim.half_pi)
        .chain(&claim.pi_source)
        .chain(claim.coefficient_imports.iter().flatten())
        .chain(&claim.inputs)
        .chain(&claim.discrepancies)
        .chain(&claim.denominator_floors)
        .chain(&claim.root_floors)
        .chain(&claim.root_factors)
        .chain(&claim.root_magnitudes)
        .chain([
            &claim.ratio_bound,
            &claim.radius,
            &claim.tail,
            &claim.proposed_width,
            &claim.target,
        ]);
    for value in fields {
        value.check(budget, AT)?;
    }
    let pi_valid = claim.pi_source[0].compare(&zero, budget)? == Ordering::Greater
        && claim.pi_source[1].compare(&claim.pi_source[0], budget)? != Ordering::Less
        && claim.pi[0].compare(&claim.pi_source[0], budget)? != Ordering::Greater
        && claim.pi[1].compare(&claim.pi_source[1], budget)? != Ordering::Less
        && claim.pi[1].compare(&claim.pi[0], budget)? != Ordering::Less
        && claim.half_pi[0].compare(&zero, budget)? == Ordering::Greater
        && claim.half_pi[1].compare(&claim.half_pi[0], budget)? != Ordering::Less;
    let coefficient_count = usize::try_from(claim.degree).map_err(|_| invalid())? + 1;
    let row_valid = claim.radius.compare(&zero, budget)? == Ordering::Greater
        && claim.radius.compare(&one, budget)? == Ordering::Less
        && claim.tail.compare(&zero, budget)? != Ordering::Less
        && claim.proposed_width.compare(&zero, budget)? == Ordering::Greater
        && claim.target.compare(&claim.proposed_width, budget)? != Ordering::Less
        && claim.coefficient_imports.len() == coefficient_count;
    if !pi_valid || !row_valid {
        return Err(invalid());
    }
    for value in claim.inputs.iter().chain(&claim.discrepancies) {
        if value.compare(&zero, budget)? == Ordering::Less {
            return Err(invalid());
        }
    }
    for value in claim.denominator_floors.iter().chain(&claim.root_floors) {
        if value.compare(&zero, budget)? != Ordering::Greater {
            return Err(invalid());
        }
    }
    // Both imports enclose the same rational Pi theorem interval.
    let two = Rational::from_ratio(2, 1, budget)?;
    if claim.half_pi[0].compare(&claim.pi_source[0].div(&two, budget)?, budget)?
        == Ordering::Greater
        || claim.half_pi[1].compare(&claim.pi_source[1].div(&two, budget)?, budget)?
            == Ordering::Less
    {
        return Err(invalid());
    }
    for (index, imported) in claim.coefficient_imports.iter().enumerate() {
        if imported[0].compare(&imported[1], budget)? == Ordering::Greater {
            return Err(invalid());
        }
        let divisor = i64::try_from(2 * index + 1).map_err(|_| invalid())?;
        let exact = Rational::from_ratio(
            if index % 2 == 0 { 1 } else { -1 },
            u64::try_from(divisor).map_err(|_| invalid())?,
            budget,
        )?;
        if imported[0].compare(&exact, budget)? == Ordering::Greater
            || imported[1].compare(&exact, budget)? == Ordering::Less
        {
            return Err(invalid());
        }
    }
    check_phase_atan(
        PhaseAtanClaim {
            ratio_bound: claim.ratio_bound.clone(),
            radius: claim.radius.clone(),
            degree: claim.degree,
            tail: claim.tail.clone(),
        },
        budget,
    )?;
    Ok(())
}

/// Apply one half-angle reduction to the same shared exact transfer builder.
fn half_angle(
    replay: &mut Replay<'_>,
    value: usize,
    floor: &Rational,
    root_floor: &Rational,
    root_factor: &Rational,
    root_magnitude: &Rational,
) -> Result<usize, Fault> {
    let one = replay.exact(Rational::one())?;
    let square = replay.square(value)?;
    let radicand = replay.add(one, square)?;
    let root = replay.positive_root(radicand, root_floor, root_factor, root_magnitude)?;
    let denominator = replay.add(one, root)?;
    replay.quotient(value, denominator, floor)
}

/// Magnitude of one decoded signed native endpoint.
fn absolute(value: &Rational, budget: &mut Budget) -> Result<Rational, Fault> {
    if value.compare(&Rational::zero(), budget)? == Ordering::Less {
        value.negated(budget)
    } else {
        Ok(value.clone())
    }
}

/// Bind one imported signed coefficient to its independent replay checkpoint.
fn check_coefficient_import(
    replay: &mut Replay<'_>,
    slot: usize,
    imported: &[Rational; 2],
) -> Result<(), Fault> {
    let checkpoint = &replay.rows[slot];
    let lower_magnitude = absolute(&imported[0], replay.budget)?;
    let upper_magnitude = absolute(&imported[1], replay.budget)?;
    let magnitude = if lower_magnitude.compare(&upper_magnitude, replay.budget)? == Ordering::Less {
        upper_magnitude
    } else {
        lower_magnitude
    };
    let diameter = imported[1].sub(&imported[0], replay.budget)?;
    if checkpoint.magnitude.compare(&magnitude, replay.budget)? == Ordering::Less
        || checkpoint.diameter.compare(&diameter, replay.budget)? == Ordering::Less
    {
        return Err(invalid());
    }
    Ok(())
}

/// Independently reconstruct every native stage of one selected row.
///
/// The decoded denominator floors and root bounds remain premises from the
/// actual outward intermediate enclosures. The original source, chart, Pi
/// theorem, coefficient imports, and native endpoint correspondence must be
/// checked separately before this conditional result certifies a phase.
/// # Errors
/// Refuses malformed bounds, an inward analytic tail or output target, or
/// exhausted exact resources.
pub fn check_phase_native_width(
    claim: PhaseWidthClaim,
    budget: &mut Budget,
) -> Result<CheckedPhaseWidth, Fault> {
    validate(&claim, budget)?;
    let format = match claim.format {
        PhaseBinaryFormat::Binary32 => SincosBinaryFormat::Binary32,
        PhaseBinaryFormat::Binary64 => SincosBinaryFormat::Binary64,
    };
    let mut replay = Replay::for_phase(format, 128, budget)?;
    let pi_diameter = claim.pi[1].sub(&claim.pi[0], replay.budget)?;
    let pi = replay.push(claim.pi[1].clone(), pi_diameter)?;
    let half_diameter = claim.half_pi[1].sub(&claim.half_pi[0], replay.budget)?;
    let half_pi = replay.push(claim.half_pi[1].clone(), half_diameter)?;
    let result = match claim.recipe {
        PhaseWidthRecipe::PositiveRealAxis => replay.exact(Rational::zero())?,
        PhaseWidthRecipe::NegativeRealAxis => pi,
        PhaseWidthRecipe::PositiveImaginaryAxis | PhaseWidthRecipe::NegativeImaginaryAxis => {
            half_pi
        }
        PhaseWidthRecipe::ADenominator
        | PhaseWidthRecipe::ADenominatorPi
        | PhaseWidthRecipe::BDenominatorHalfPi => {
            let first = replay.push(claim.inputs[0].clone(), claim.discrepancies[0].clone())?;
            let second = replay.push(claim.inputs[1].clone(), claim.discrepancies[1].clone())?;
            let (numerator, denominator) = match claim.recipe {
                PhaseWidthRecipe::BDenominatorHalfPi => (first, second),
                _ => (second, first),
            };
            let ratio = replay.quotient(numerator, denominator, &claim.denominator_floors[0])?;
            let first_reduction = half_angle(
                &mut replay,
                ratio,
                &claim.denominator_floors[1],
                &claim.root_floors[0],
                &claim.root_factors[0],
                &claim.root_magnitudes[0],
            )?;
            let reduced = half_angle(
                &mut replay,
                first_reduction,
                &claim.denominator_floors[2],
                &claim.root_floors[1],
                &claim.root_factors[1],
                &claim.root_magnitudes[1],
            )?;
            let squared = replay.square(reduced)?;
            let one = replay.exact(Rational::one())?;
            let degree = usize::try_from(claim.degree).map_err(|_| invalid())?;
            let mut coefficients = [0_usize; 32];
            for (index, slot) in coefficients.iter_mut().enumerate().take(degree + 1) {
                let divisor = i64::try_from(2 * index + 1).map_err(|_| invalid())?;
                *slot = replay.div(one, divisor)?;
                check_coefficient_import(&mut replay, *slot, &claim.coefficient_imports[index])?;
            }
            let mut polynomial = coefficients[degree];
            for index in (0..degree).rev() {
                polynomial = replay.fma(polynomial, squared, coefficients[index])?;
            }
            let core = replay.mul(polynomial, reduced)?;
            let widened = replay.widen(core, &claim.tail)?;
            let four_value = Rational::from_ratio(4, 1, replay.budget)?;
            let four = replay.exact(four_value)?;
            let angle = replay.mul(widened, four)?;
            match claim.recipe {
                PhaseWidthRecipe::ADenominator => angle,
                PhaseWidthRecipe::ADenominatorPi => replay.add(angle, pi)?,
                PhaseWidthRecipe::BDenominatorHalfPi => replay.add(half_pi, angle)?,
                _ => return Err(invalid()),
            }
        }
    };
    let width = replay.rows[result].diameter.clone();
    let checked_width = width.add(
        &eta(&width, &replay.unit, &replay.least, replay.budget)?,
        replay.budget,
    )?;
    if claim
        .proposed_width
        .compare(&checked_width, replay.budget)?
        == Ordering::Less
    {
        return Err(invalid());
    }
    Ok(CheckedPhaseWidth {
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

    /// Both formats replay every reduction and refuse an inward target or root.
    /// ´test:unit:phase-native-width-replay´
    #[test]
    fn phase_native_width_replay() -> Result<(), Box<dyn std::error::Error>> {
        fn rational(n: i64, d: u64) -> Result<Rational, Fault> {
            Rational::from_ratio(n, d, &mut Budget::new(Limits::default())?)
        }
        let limits = Limits {
            work: 100_000_000_000,
            arithmetic_steps: 10_000_000,
            component_bits: 32_768,
            intermediate_bits: 65_536,
            output_bytes: 65_536,
            ..Limits::default()
        };
        let claim = PhaseWidthClaim {
            format: PhaseBinaryFormat::Binary32,
            recipe: PhaseWidthRecipe::ADenominatorPi,
            degree: 1,
            ratio_bound: rational(2, 1)?,
            radius: rational(1, 3)?,
            pi: [rational(3, 1)?, rational(4, 1)?],
            half_pi: [rational(1, 1)?, rational(2, 1)?],
            pi_source: [rational(3, 1)?, rational(4, 1)?],
            coefficient_imports: vec![
                [rational(1, 1)?, rational(1, 1)?],
                [rational(-1, 3)?, rational(-1, 3)?],
            ],
            inputs: [rational(1, 1)?, rational(1, 1)?],
            discrepancies: [Rational::zero(), Rational::zero()],
            denominator_floors: [rational(1, 1)?, rational(2, 1)?, rational(2, 1)?],
            root_floors: [rational(1, 2)?, rational(1, 2)?],
            root_factors: [rational(1, 1)?, rational(1, 1)?],
            root_magnitudes: [rational(2, 1)?, rational(2, 1)?],
            tail: rational(1, 5)?,
            proposed_width: rational(100, 1)?,
            target: rational(100, 1)?,
        };
        for format in [PhaseBinaryFormat::Binary32, PhaseBinaryFormat::Binary64] {
            let mut selected = claim.clone();
            selected.format = format;
            let checked =
                check_phase_native_width(selected.clone(), &mut Budget::new(limits.clone())?)?;
            let mut exact = selected.clone();
            exact.proposed_width = checked.checked_width().clone();
            check_phase_native_width(exact, &mut Budget::new(limits.clone())?)?;
            let mut inward = selected.clone();
            inward.proposed_width = checked
                .checked_width()
                .sub(&rational(1, 1_000_000)?, &mut Budget::new(limits.clone())?)?;
            assert_eq!(
                check_phase_native_width(inward, &mut Budget::new(limits.clone())?)
                    .expect_err("inward width")
                    .kind,
                FaultKind::Invalid(InvalidCode::EndpointMismatch)
            );
            let mut wrong_root = selected;
            wrong_root.root_factors[0] = Rational::zero();
            assert_eq!(
                check_phase_native_width(wrong_root, &mut Budget::new(limits.clone())?)
                    .expect_err("short root transfer")
                    .kind,
                FaultKind::Invalid(InvalidCode::EndpointMismatch)
            );
            let mut changed_pi = claim.clone();
            changed_pi.format = format;
            changed_pi.pi_source[0] = rational(2, 1)?;
            assert!(
                check_phase_native_width(changed_pi, &mut Budget::new(limits.clone())?).is_err()
            );
            let mut changed_coefficient = claim.clone();
            changed_coefficient.format = format;
            changed_coefficient.coefficient_imports[1] = [rational(1, 3)?, rational(1, 3)?];
            assert!(
                check_phase_native_width(changed_coefficient, &mut Budget::new(limits.clone())?)
                    .is_err()
            );
        }
        Ok(())
    }
}
