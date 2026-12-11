// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional native schedule for one sealed guarded phase chart row.
//!
//! The row's original chart, source and coefficient authority belong to its
//! preparing owner. This program only encloses a pair already assigned to that
//! row. It cannot select a chart or provide a general two-argument arctangent.

use crate::{
    ArithmeticContext, ArithmeticFailure, Enclosure, Finite, PiBudget, PiEnclosure, PiError, Scalar,
};

mod search;
pub use search::{PhaseCandidate, PhaseSearch};

/// A fixed chart reconstruction, selected by an original guarded cover.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseRecipe {
    /// `a>0, b=0`: exact zero.
    PositiveRealAxis,
    /// `a<0, b=0`: the owned positive-pi cut value.
    NegativeRealAxis,
    /// `a=0, b>0`: positive half pi.
    PositiveImaginaryAxis,
    /// `a=0, b<0`: negative half pi.
    NegativeImaginaryAxis,
    /// `atan(b/a)` with a chart-specific full-pi reconstruction.
    ADenominator(PhaseShift),
    /// `sign(b)*pi/2-atan(a/b)` on a proved one-sign b row.
    BDenominator {
        /// Checked sign of the b denominator on this row.
        positive_b: bool,
    },
}

/// Exact chart shift after the principal arctangent approximation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseShift {
    /// Positive-real chart needs no shift.
    None,
    /// Upper left chart adds pi.
    PositivePi,
    /// Lower left chart subtracts pi.
    NegativePi,
}

/// Frozen numerical guards and target for one borrowed chart row.
#[derive(Clone, Copy, Debug)]
pub struct PhaseRow<P: Scalar> {
    /// Original chart's selected numerical recipe.
    pub recipe: PhaseRecipe,
    /// Positive exact power-of-two scaling factor for both coordinates.
    pub scale: P,
    /// Positive represented lower guard on the scaled denominator magnitude.
    pub denominator_floor: P,
    /// Upward represented bound on the exact ratio magnitude, at most two.
    pub ratio_cap: P,
    /// Represented threshold at most the checked rational radius. The native
    /// guard admits only residuals the analytic tail covers.
    pub reduced_cap: P,
    /// Numerator of the checked rational reduced radius.
    pub radius_numerator: u8,
    /// Positive denominator of the checked rational reduced radius.
    pub radius_denominator: u8,
    /// Representable ceiling for one corner's numerical endpoint width.
    pub endpoint_error: P,
    /// Positive absolute radian target for that corner.
    pub target: P,
}

/// A numerical refusal that never manufactures a chart or phase.
#[derive(Debug, thiserror::Error)]
pub enum PhaseFailure {
    /// Frozen inventory, guards or target are unsupported by this schedule.
    #[error("phase schedule limit")]
    ScheduleLimit,
    /// The caller's cumulative request-derived native Work is exhausted.
    #[error("phase preparation Work limit")]
    Work,
    /// One candidate's fixed logical payload exceeds caller storage.
    #[error("phase candidate storage limit")]
    Storage,
    /// The arithmetic revision changed after preparation.
    #[error("phase arithmetic environment changed")]
    Environment,
    /// The pair does not satisfy this row's numerical guard.
    #[error("phase pair outside prepared row")]
    OutsideRow,
    /// An exact axis or denominator guard is numerically unresolved.
    #[error("phase row guard unresolved")]
    UnresolvedGuard,
    /// The outward result exceeds the prepared absolute radian allowance.
    #[error("phase numerical target not certified")]
    Target,
    /// The authenticated rational pi import refused.
    #[error("phase pi import: {0}")]
    Pi(#[from] PiError),
    /// A finite outward arithmetic stage refused.
    #[error("phase arithmetic: {0}")]
    Arithmetic(#[from] ArithmeticFailure),
}

/// Fixed outward imports of the alternating arctangent coefficients.
///
/// The denominator of coefficient j is exactly `2*j+1`; construction uses
/// one outward division per coefficient and no caller-provided coefficient.
#[derive(Debug)]
pub struct PhaseCoefficients<P: Scalar> {
    /// Fixed storage, of which the inclusive degree selects the active prefix.
    values: [Enclosure<P>; 32],
    /// Active coefficient count.
    len: usize,
}

impl<P: Scalar> PhaseCoefficients<P> {
    /// Import degrees zero through the requested inclusive degree.
    ///
    /// The caller charges each constructed record and retains this array while
    /// the borrowed chart program may execute. Each denominator is an exact
    /// byte-sized integer in both formats.
    /// # Errors
    /// Refuses degree above this fixed inventory or unavailable outward division.
    pub fn new(degree: usize, context: &ArithmeticContext) -> Result<Self, PhaseFailure> {
        if degree >= 32 {
            return Err(PhaseFailure::ScheduleLimit);
        }
        let one = Enclosure::singleton(Finite::new(P::ONE)?);
        let mut values = [Enclosure::singleton(Finite::ZERO); 32];
        for (index, slot) in values.iter_mut().enumerate().take(degree + 1) {
            let denominator =
                P::from_u8(u8::try_from(2 * index + 1).map_err(|_| PhaseFailure::ScheduleLimit)?);
            let reciprocal = one.div(Enclosure::singleton(Finite::new(denominator)?), context)?;
            *slot = if index % 2 == 0 {
                reciprocal
            } else {
                reciprocal.negated()
            };
        }
        Ok(Self {
            values,
            len: degree + 1,
        })
    }

    /// Borrow the frozen active prefix in ascending degree order.
    #[must_use]
    pub fn as_slice(&self) -> &[Enclosure<P>] {
        &self.values[..self.len]
    }
}

/// Borrowed fixed polynomial and chart row, with both authenticated pi imports.
#[derive(Debug)]
pub struct PhaseChartProgram<'a, P: Scalar> {
    /// Borrowed selected row, whose original guard is held by the owner.
    row: &'a PhaseRow<P>,
    /// Frozen outward coefficient imports in ascending degree order.
    coefficients: &'a PhaseCoefficients<P>,
    /// Outward derived absolute arctangent tail before multiplication by four.
    tail: P,
    /// Direct import of the authenticated rational pi bounds.
    pi: Enclosure<P>,
    /// Direct import of the same rational numerators over twice the denominator.
    half_pi: Enclosure<P>,
    /// Admitted native arithmetic environment revision.
    revision: u32,
}

/// Native stages produced by the same evaluation that returns a phase interval.
///
/// These values are numerical evidence only. An exact checker must decode their
/// endpoints and bind the selected row to the original chart before admission.
#[derive(Clone, Copy, Debug)]
pub struct PhaseNativeTrace<P: Scalar> {
    /// Scaled source enclosures in original coordinate order.
    scaled: [Enclosure<P>; 2],
    /// Ratio stages, absent for exact-axis recipes.
    ratio: Option<PhaseRatioStages<P>>,
}

impl<P: Scalar> PhaseNativeTrace<P> {
    /// Actual scaled coordinate imports in original a, b order.
    #[must_use]
    pub const fn scaled(&self) -> [Enclosure<P>; 2] {
        self.scaled
    }

    /// Actual ratio and the stages of both half-angle reductions, if used.
    #[must_use]
    pub const fn ratio_stages(&self) -> Option<PhaseRatioStages<P>> {
        self.ratio
    }
}

/// Native ratio and reduction stages in their fixed evaluation order.
#[derive(Clone, Copy, Debug)]
pub struct PhaseRatioStages<P: Scalar> {
    /// Initial outward quotient.
    ratio: Enclosure<P>,
    /// Initial and reduced division denominators.
    denominators: [Enclosure<P>; 3],
    /// Actual outward positive-root inputs.
    radicands: [Enclosure<P>; 2],
    /// Actual outward positive-root outputs.
    roots: [Enclosure<P>; 2],
    /// Final twice-reduced quotient.
    reduced: Enclosure<P>,
}

/// One native half-angle quotient and the stages that produced it.
struct HalfAngleStages<P: Scalar> {
    /// Reduced outward quotient.
    quotient: Enclosure<P>,
    /// Actual outward positive-root input.
    radicand: Enclosure<P>,
    /// Actual outward positive-root output.
    root: Enclosure<P>,
    /// Actual outward quotient denominator.
    denominator: Enclosure<P>,
}

impl<P: Scalar> PhaseRatioStages<P> {
    /// Division result before reduction.
    #[must_use]
    pub const fn ratio(&self) -> Enclosure<P> {
        self.ratio
    }
    /// Actual division denominators, beginning with the scaled coordinate.
    #[must_use]
    pub const fn denominators(&self) -> [Enclosure<P>; 3] {
        self.denominators
    }
    /// Actual outward root inputs.
    #[must_use]
    pub const fn radicands(&self) -> [Enclosure<P>; 2] {
        self.radicands
    }
    /// Actual outward positive-root results.
    #[must_use]
    pub const fn roots(&self) -> [Enclosure<P>; 2] {
        self.roots
    }
    /// Actual residual after two reductions.
    #[must_use]
    pub const fn reduced(&self) -> Enclosure<P> {
        self.reduced
    }
}

/// One evaluated interval and its inseparable native-stage trace.
#[derive(Clone, Copy, Debug)]
pub struct PhaseNativeEvaluation<P: Scalar> {
    /// Outward returned interval.
    value: Enclosure<P>,
    /// Actual stages of this same evaluation.
    trace: PhaseNativeTrace<P>,
}

impl<P: Scalar> PhaseNativeEvaluation<P> {
    /// Evaluated outward phase interval.
    #[must_use]
    pub const fn value(&self) -> Enclosure<P> {
        self.value
    }

    /// Native stages used for this very evaluation.
    #[must_use]
    pub const fn trace(&self) -> PhaseNativeTrace<P> {
        self.trace
    }
}

impl<'a, P: Scalar> PhaseChartProgram<'a, P> {
    /// Frozen row used by this program.
    #[must_use]
    pub const fn row(&self) -> &PhaseRow<P> {
        self.row
    }

    /// Frozen signed coefficient imports used by this program.
    #[must_use]
    pub const fn coefficients(&self) -> &PhaseCoefficients<P> {
        self.coefficients
    }

    /// Direct native import of the checked Pi enclosure.
    #[must_use]
    pub const fn pi_import(&self) -> Enclosure<P> {
        self.pi
    }

    /// Direct native import of the checked half-Pi enclosure.
    #[must_use]
    pub const fn half_pi_import(&self) -> Enclosure<P> {
        self.half_pi
    }

    /// Freeze one finite row and derive the reduced polynomial tail outward.
    ///
    /// The caller checks the exact coefficient imports, row bound and
    /// original chart before exposing a result. The copied pi value retains its
    /// certified rational owner at the caller.
    /// # Errors
    /// Refuses malformed guards, unsupported revisions or exhausted pi import.
    pub fn new(
        row: &'a PhaseRow<P>,
        coefficients: &'a PhaseCoefficients<P>,
        pi: PiEnclosure<P>,
        context: &ArithmeticContext,
        pi_budget: &mut PiBudget,
    ) -> Result<Self, PhaseFailure> {
        let valid_schedule = row.scale.is_finite()
            && row.scale > P::ZERO
            && row.scale.power_of_two_scale().same_bits(row.scale)
            && row.denominator_floor.is_finite()
            && row.denominator_floor > P::ZERO
            && row.ratio_cap.is_finite()
            && row.ratio_cap >= P::ZERO
            && row.ratio_cap <= P::from_u8(2)
            && row.reduced_cap.is_finite()
            && row.reduced_cap >= P::ZERO
            && row.reduced_cap < P::ONE
            && row.radius_denominator != 0
            && row.radius_numerator < row.radius_denominator
            && row.endpoint_error.is_finite()
            && row.endpoint_error > P::ZERO
            && row.target.is_finite()
            && row.target > P::ZERO
            && row.endpoint_error <= row.target;
        if !valid_schedule {
            return Err(PhaseFailure::ScheduleLimit);
        }
        if context.revision() != 1 || pi.revision() != 1 {
            return Err(PhaseFailure::Environment);
        }
        let numerator = Enclosure::singleton(Finite::new(P::from_u8(row.radius_numerator))?);
        let denominator = Enclosure::singleton(Finite::new(P::from_u8(row.radius_denominator))?);
        let checked_radius = numerator.div(denominator, context)?;
        if row.reduced_cap > checked_radius.lower().get() {
            return Err(PhaseFailure::ScheduleLimit);
        }
        let exponent = coefficients
            .len
            .checked_mul(2)
            .and_then(|value| value.checked_add(1))
            .ok_or(PhaseFailure::ScheduleLimit)?;
        let denominator =
            P::from_u8(u8::try_from(exponent).map_err(|_| PhaseFailure::ScheduleLimit)?);
        // The guard uses the lower import; the tail uses the upper import of
        // the same exact rational radius checked by the analytic owner.
        let rho = Enclosure::singleton(checked_radius.upper());
        let mut power = rho;
        for _ in 1..exponent {
            power = power.mul(rho, context)?;
        }
        let tail = power
            .div(Enclosure::singleton(Finite::new(denominator)?), context)?
            .upper()
            .get();
        let half_pi = pi.half_enclosure(pi_budget)?;
        Ok(Self {
            row,
            coefficients,
            tail,
            pi: pi.enclosure(),
            half_pi,
            revision: context.revision(),
        })
    }

    /// Outward native radius used for the once-widened reduced arctangent.
    #[must_use]
    pub const fn tail_radius(&self) -> P {
        self.tail
    }

    /// Enclose one guarded original pair, or one sealed closure endpoint.
    ///
    /// Each coordinate enclosure retains its import discrepancy upstream.
    /// This conditional result has no original source or physical angle kind.
    /// # Errors
    /// Refuses unresolved guards, scaling loss, range, arithmetic or target.
    pub fn evaluate(
        &self,
        a: Enclosure<P>,
        b: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<Enclosure<P>, PhaseFailure> {
        Ok(self.evaluate_with_role(a, b, context, false)?.value)
    }

    /// Evaluate one actual point and retain its native ratio and root stages.
    ///
    /// The trace and value arise from the same execution. They remain
    /// conditional until an exact owner checks their bounds and original chart.
    /// # Errors
    /// Refuses the same numerical guards and target as [`Self::evaluate`].
    pub fn evaluate_traced(
        &self,
        a: Enclosure<P>,
        b: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<PhaseNativeEvaluation<P>, PhaseFailure> {
        self.evaluate_with_role(a, b, context, false)
    }

    /// Evaluate an actual point or a sealed chart-closure corner.
    fn evaluate_with_role(
        &self,
        a: Enclosure<P>,
        b: Enclosure<P>,
        context: &ArithmeticContext,
        closure_corner: bool,
    ) -> Result<PhaseNativeEvaluation<P>, PhaseFailure> {
        if context.revision() != self.revision {
            return Err(PhaseFailure::Environment);
        }
        let a = self.scale_exact(a)?;
        let b = self.scale_exact(b)?;
        let mut trace = PhaseNativeTrace {
            scaled: [a, b],
            ratio: None,
        };
        let zero = Finite::ZERO;
        let result = match self.row.recipe {
            PhaseRecipe::PositiveRealAxis => {
                if a.lower() <= zero || b.lower() != zero || b.upper() != zero {
                    return Err(PhaseFailure::UnresolvedGuard);
                }
                Enclosure::singleton(zero)
            }
            PhaseRecipe::NegativeRealAxis => {
                if a.upper() >= zero || b.lower() != zero || b.upper() != zero {
                    return Err(PhaseFailure::UnresolvedGuard);
                }
                self.pi
            }
            PhaseRecipe::PositiveImaginaryAxis => {
                if b.lower() <= zero || a.lower() != zero || a.upper() != zero {
                    return Err(PhaseFailure::UnresolvedGuard);
                }
                self.half_pi
            }
            PhaseRecipe::NegativeImaginaryAxis => {
                if b.upper() >= zero || a.lower() != zero || a.upper() != zero {
                    return Err(PhaseFailure::UnresolvedGuard);
                }
                self.half_pi.negated()
            }
            PhaseRecipe::ADenominator(shift) => {
                let admitted = match shift {
                    PhaseShift::None => a.lower() > zero,
                    PhaseShift::PositivePi => a.upper() < zero && b.lower() >= zero,
                    PhaseShift::NegativePi => {
                        a.upper() < zero
                            && if closure_corner {
                                b.upper() <= zero
                            } else {
                                b.upper() < zero
                            }
                    }
                };
                if !admitted {
                    return Err(PhaseFailure::UnresolvedGuard);
                }
                let (angle, stages) = self.atan_ratio(b, a, context)?;
                trace.ratio = Some(stages);
                match shift {
                    PhaseShift::None => angle,
                    PhaseShift::PositivePi => angle.add(self.pi, context)?,
                    PhaseShift::NegativePi => angle.sub(self.pi, context)?,
                }
            }
            PhaseRecipe::BDenominator { positive_b } => {
                if (positive_b && b.lower() <= zero) || (!positive_b && b.upper() >= zero) {
                    return Err(PhaseFailure::UnresolvedGuard);
                }
                let (angle, stages) = self.atan_ratio(a, b, context)?;
                trace.ratio = Some(stages);
                let shift = if positive_b {
                    self.half_pi
                } else {
                    self.half_pi.negated()
                };
                shift.sub(angle, context)?
            }
        };
        let width = Enclosure::singleton(result.upper())
            .sub(Enclosure::singleton(result.lower()), context)?
            .upper()
            .get();
        if width > self.row.endpoint_error {
            return Err(PhaseFailure::Target);
        }
        Ok(PhaseNativeEvaluation {
            value: result,
            trace,
        })
    }

    /// Enclose the closure image of one already guarded rectangular chart row.
    ///
    /// Each coordinate array contains its lower and upper original closure
    /// corners, with their own outward import discrepancies. The preparing
    /// owner proves the rectangle belongs to this one continuous chart lift;
    /// this method neither crosses a cut nor asserts that an open face is
    /// attained. Each corner has its own numerical endpoint allowance. The
    /// physical width of the rectangle is not compared with that allowance.
    ///
    /// # Errors
    /// Refuses if any corner fails its sealed guard, arithmetic or target.
    pub fn evaluate_rectangle(
        &self,
        a: [Enclosure<P>; 2],
        b: [Enclosure<P>; 2],
        context: &ArithmeticContext,
    ) -> Result<Enclosure<P>, PhaseFailure> {
        let first = self.evaluate_with_role(a[0], b[0], context, true)?.value;
        let mut lower = first.lower();
        let mut upper = first.upper();
        for (a_corner, b_corner) in [(a[0], b[1]), (a[1], b[0]), (a[1], b[1])] {
            let corner = self
                .evaluate_with_role(a_corner, b_corner, context, true)?
                .value;
            if corner.lower() < lower {
                lower = corner.lower();
            }
            if corner.upper() > upper {
                upper = corner.upper();
            }
        }
        Ok(Enclosure::new(lower.get(), upper.get())?)
    }

    /// Scale both endpoints without a rounded or lost representable bit.
    fn scale_exact(&self, value: Enclosure<P>) -> Result<Enclosure<P>, PhaseFailure> {
        let scale = self.row.scale;
        let lower = value.lower().get() * scale;
        let upper = value.upper().get() * scale;
        let exact_lower = lower.is_finite() && (lower / scale).same_bits(value.lower().get());
        let exact_upper = upper.is_finite() && (upper / scale).same_bits(value.upper().get());
        if !exact_lower || !exact_upper {
            return Err(PhaseFailure::OutsideRow);
        }
        Ok(Enclosure::new(lower, upper)?)
    }

    /// Enclose one guarded principal arctangent from its ratio and frozen tail.
    fn atan_ratio(
        &self,
        numerator: Enclosure<P>,
        denominator: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<(Enclosure<P>, PhaseRatioStages<P>), PhaseFailure> {
        if denominator.abs().lower().get() < self.row.denominator_floor {
            return Err(PhaseFailure::UnresolvedGuard);
        }
        let t = numerator.div(denominator, context)?;
        if t.abs().upper().get() > self.row.ratio_cap {
            return Err(PhaseFailure::OutsideRow);
        }
        let first = Self::half_angle(t, context)?;
        let second = Self::half_angle(first.quotient, context)?;
        let u = second.quotient;
        self.check_reduced(u)?;
        let square = u.square(context)?;
        let coefficients = self.coefficients.as_slice();
        let mut polynomial = coefficients[coefficients.len() - 1];
        for &coefficient in coefficients[..coefficients.len() - 1].iter().rev() {
            polynomial = polynomial.mul_add(square, coefficient, context)?;
        }
        let core = polynomial.mul(u, context)?;
        let widened = core.add(Enclosure::new(-self.tail, self.tail)?, context)?;
        let four = Enclosure::singleton(Finite::new(P::from_u8(4))?);
        let angle = widened.mul(four, context)?;
        Ok((
            angle,
            PhaseRatioStages {
                ratio: t,
                denominators: [denominator, first.denominator, second.denominator],
                radicands: [first.radicand, second.radicand],
                roots: [first.root, second.root],
                reduced: u,
            },
        ))
    }

    /// Apply one outward positive-root half-angle reduction.
    fn half_angle(
        value: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<HalfAngleStages<P>, ArithmeticFailure> {
        let one = Enclosure::singleton(Finite::new(P::ONE)?);
        let radicand = one.add(value.square(context)?, context)?;
        let root = radicand.sqrt(context)?;
        let denominator = one.add(root, context)?;
        Ok(HalfAngleStages {
            quotient: value.div(denominator, context)?,
            radicand,
            root,
            denominator,
        })
    }

    /// The checked downward threshold is the sole native tail-domain guard.
    fn check_reduced(&self, u: Enclosure<P>) -> Result<(), PhaseFailure> {
        if u.abs().upper().get() > self.row.reduced_cap {
            return Err(PhaseFailure::OutsideRow);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PiLimits;

    /// One-below output storage refuses the directly imported half-pi interval.
    fn check_half_budget<P: Scalar>(pi: PiEnclosure<P>) {
        let mut short_half = PiBudget::new(PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: core::mem::size_of::<Enclosure<P>>() - 1,
        });
        assert!(matches!(
            pi.half_enclosure(&mut short_half),
            Err(PiError::OutputBytesLimit)
        ));
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the format fixture tests all fixed recipes"
    )]
    fn check_format<P: Scalar>(tolerance: P) -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let mut pi_budget = PiBudget::new(PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: 4096,
        });
        let pi = PiEnclosure::new(Finite::new(tolerance)?, &context, &mut pi_budget)?;
        check_half_budget(pi);
        let coefficients = PhaseCoefficients::new(2, &context)?;
        let mut row = PhaseRow {
            recipe: PhaseRecipe::ADenominator(PhaseShift::None),
            scale: P::ONE,
            denominator_floor: P::parse_nearest("0.01").ok_or("floor literal")?,
            ratio_cap: P::from_u8(2),
            reduced_cap: P::parse_nearest("0.34").ok_or("rho literal")?.next_down(),
            radius_numerator: 17,
            radius_denominator: 50,
            endpoint_error: P::parse_nearest("0.01").ok_or("error literal")?,
            target: P::parse_nearest("0.01").ok_or("target literal")?,
        };
        let quarter = P::ONE / P::from_u8(4);
        let cases = [
            (
                PhaseRecipe::ADenominator(PhaseShift::None),
                P::ONE,
                P::from_u8(2),
            ),
            (
                PhaseRecipe::ADenominator(PhaseShift::PositivePi),
                -P::ONE,
                P::ONE,
            ),
            (
                PhaseRecipe::ADenominator(PhaseShift::NegativePi),
                -P::ONE,
                -P::ONE,
            ),
            (
                PhaseRecipe::BDenominator { positive_b: true },
                quarter,
                P::ONE,
            ),
            (
                PhaseRecipe::BDenominator { positive_b: false },
                quarter,
                -P::ONE,
            ),
            (PhaseRecipe::PositiveRealAxis, P::ONE, P::ZERO),
            (PhaseRecipe::NegativeRealAxis, -P::ONE, P::ZERO),
            (PhaseRecipe::PositiveImaginaryAxis, P::ZERO, P::ONE),
            (PhaseRecipe::NegativeImaginaryAxis, P::ZERO, -P::ONE),
        ];
        for (recipe, a, b) in cases {
            row.recipe = recipe;
            let program =
                PhaseChartProgram::new(&row, &coefficients, pi, &context, &mut pi_budget)?;
            assert!(program.tail_radius().to_f64() >= 0.000_07);
            assert!(program.tail_radius().to_f64() < 0.000_08);
            let output = program.evaluate(
                Enclosure::singleton(Finite::new(a)?),
                Enclosure::singleton(Finite::new(b)?),
                &context,
            )?;
            let traced = program.evaluate_traced(
                Enclosure::singleton(Finite::new(a)?),
                Enclosure::singleton(Finite::new(b)?),
                &context,
            )?;
            assert_eq!(traced.value(), output);
            if matches!(
                recipe,
                PhaseRecipe::ADenominator(_) | PhaseRecipe::BDenominator { .. }
            ) {
                let stages = traced
                    .trace()
                    .ratio_stages()
                    .ok_or("missing ratio stages")?;
                assert!(
                    stages
                        .radicands()
                        .iter()
                        .all(|value| value.lower().get() > P::ZERO)
                );
                assert!(
                    stages
                        .roots()
                        .iter()
                        .all(|value| value.lower().get() > P::ZERO)
                );
            } else {
                assert!(traced.trace().ratio_stages().is_none());
            }
            let expected = b.to_f64().atan2(a.to_f64());
            assert!(
                output.lower().get().to_f64() <= expected,
                "{recipe:?} lower"
            );
            assert!(
                expected <= output.upper().get().to_f64(),
                "{recipe:?} upper"
            );
        }
        row.recipe = PhaseRecipe::ADenominator(PhaseShift::None);
        let program = PhaseChartProgram::new(&row, &coefficients, pi, &context, &mut pi_budget)?;
        assert!(matches!(
            program.evaluate(
                Enclosure::singleton(Finite::new(P::ONE)?),
                Enclosure::singleton(Finite::new(P::from_u8(3))?),
                &context,
            ),
            Err(PhaseFailure::OutsideRow)
        ));
        assert!(matches!(
            program.evaluate(
                Enclosure::singleton(Finite::ZERO),
                Enclosure::singleton(Finite::ZERO),
                &context,
            ),
            Err(PhaseFailure::UnresolvedGuard)
        ));
        check_rectangle(&program, &row, &context)?;
        check_scaling(row, &coefficients, pi, &context, &mut pi_budget)?;
        check_chart_refusals(row, &coefficients, pi, &context, &mut pi_budget)?;
        check_radius_refusal(row, &coefficients, pi, &context, &mut pi_budget)?;
        Ok(())
    }

    /// Wrong-sign and straddling native boxes cannot enter a principal recipe.
    fn check_chart_refusals<P: Scalar>(
        row: PhaseRow<P>,
        coefficients: &PhaseCoefficients<P>,
        pi: PiEnclosure<P>,
        context: &ArithmeticContext,
        pi_budget: &mut PiBudget,
    ) -> Result<(), Box<dyn std::error::Error>> {
        for (recipe, a, b) in [
            (PhaseRecipe::ADenominator(PhaseShift::None), -P::ONE, P::ONE),
            (
                PhaseRecipe::ADenominator(PhaseShift::PositivePi),
                P::ONE,
                P::ONE,
            ),
            (
                PhaseRecipe::ADenominator(PhaseShift::NegativePi),
                -P::ONE,
                P::ZERO,
            ),
        ] {
            let guarded_row = PhaseRow { recipe, ..row };
            let guarded =
                PhaseChartProgram::new(&guarded_row, coefficients, pi, context, pi_budget)?;
            assert!(matches!(
                guarded.evaluate(
                    Enclosure::singleton(Finite::new(a)?),
                    Enclosure::singleton(Finite::new(b)?),
                    context,
                ),
                Err(PhaseFailure::UnresolvedGuard)
            ));
        }
        let straddling_row = PhaseRow {
            recipe: PhaseRecipe::ADenominator(PhaseShift::PositivePi),
            ..row
        };
        let straddling =
            PhaseChartProgram::new(&straddling_row, coefficients, pi, context, pi_budget)?;
        assert!(matches!(
            straddling.evaluate(
                Enclosure::singleton(Finite::new(-P::ONE)?),
                Enclosure::new(-P::ONE, P::ONE)?,
                context,
            ),
            Err(PhaseFailure::UnresolvedGuard)
        ));
        Ok(())
    }

    /// The upward import of one third is outside its checked tail domain.
    fn check_radius_refusal<P: Scalar>(
        mut row: PhaseRow<P>,
        coefficients: &PhaseCoefficients<P>,
        pi: PiEnclosure<P>,
        context: &ArithmeticContext,
        pi_budget: &mut PiBudget,
    ) -> Result<(), Box<dyn std::error::Error>> {
        row.radius_numerator = 1;
        row.radius_denominator = 3;
        let upper_import = P::parse_nearest("0.3333333333333333333333333333333333333")
            .ok_or("third literal")?
            .next_up();
        row.reduced_cap = upper_import.next_down().next_down();
        let guarded = PhaseChartProgram::new(&row, coefficients, pi, context, pi_budget)?;
        assert!(matches!(
            guarded.check_reduced(Enclosure::singleton(Finite::new(upper_import)?)),
            Err(PhaseFailure::OutsideRow)
        ));
        row.reduced_cap = upper_import;
        assert!(matches!(
            PhaseChartProgram::new(&row, coefficients, pi, context, pi_budget),
            Err(PhaseFailure::ScheduleLimit)
        ));
        Ok(())
    }

    /// The physical image can be wide while every original corner meets its target.
    fn check_rectangle<P: Scalar>(
        program: &PhaseChartProgram<'_, P>,
        row: &PhaseRow<P>,
        context: &ArithmeticContext,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let rectangle = program.evaluate_rectangle(
            [
                Enclosure::singleton(Finite::new(P::ONE)?),
                Enclosure::singleton(Finite::new(P::from_u8(2))?),
            ],
            [
                Enclosure::singleton(Finite::ZERO),
                Enclosure::singleton(Finite::new(P::ONE)?),
            ],
            context,
        )?;
        assert!(rectangle.lower().get().to_f64() <= 0.0);
        assert!(std::f64::consts::FRAC_PI_4 <= rectangle.upper().get().to_f64());
        assert!(rectangle.upper().get().to_f64() < std::f64::consts::FRAC_PI_2);
        assert!(
            rectangle.upper().get().to_f64() - rectangle.lower().get().to_f64()
                > row.target.to_f64()
        );
        Ok(())
    }

    /// Exercise exact subnormal scaling and refuse one lost endpoint bit.
    fn check_scaling<P: Scalar>(
        mut row: PhaseRow<P>,
        coefficients: &PhaseCoefficients<P>,
        pi: PiEnclosure<P>,
        context: &ArithmeticContext,
        pi_budget: &mut PiBudget,
    ) -> Result<(), Box<dyn std::error::Error>> {
        row.scale = P::from_u8(2);
        row.denominator_floor = P::min_positive_normal();
        let small = P::min_positive_normal() / P::from_u8(2);
        let program = PhaseChartProgram::new(&row, coefficients, pi, context, pi_budget)?;
        let tiny_pair = program.evaluate(
            Enclosure::singleton(Finite::new(small)?),
            Enclosure::singleton(Finite::new(small)?),
            context,
        )?;
        assert!(tiny_pair.lower().get().to_f64() <= std::f64::consts::FRAC_PI_4);
        assert!(std::f64::consts::FRAC_PI_4 <= tiny_pair.upper().get().to_f64());
        row.scale = P::ONE / P::from_u8(2);
        let program = PhaseChartProgram::new(&row, coefficients, pi, context, pi_budget)?;
        let least = P::ZERO.next_up();
        assert!(matches!(
            program.evaluate(
                Enclosure::singleton(Finite::new(least)?),
                Enclosure::singleton(Finite::new(least)?),
                context,
            ),
            Err(PhaseFailure::OutsideRow)
        ));
        Ok(())
    }

    /// Two reductions, chart shifts, exact axes and rectangle corners in binary32.
    /// # Panics
    /// Panics if a guarded row excludes its independent reference or accepts ratio three.
    /// ´claim:scalar:phase-chart-f32´
    /// ´test:unit:phase-chart-f32´
    #[test]
    fn phase_chart_f32() -> Result<(), Box<dyn std::error::Error>> {
        check_format(0.000_000_3_f32)
    }

    /// Two reductions, chart shifts, exact axes and rectangle corners in binary64.
    /// # Panics
    /// Panics if a guarded row excludes its independent reference or accepts ratio three.
    /// ´claim:scalar:phase-chart-f64´
    /// ´test:unit:phase-chart-f64´
    #[test]
    fn phase_chart_f64() -> Result<(), Box<dyn std::error::Error>> {
        check_format(5e-16_f64)
    }
}
