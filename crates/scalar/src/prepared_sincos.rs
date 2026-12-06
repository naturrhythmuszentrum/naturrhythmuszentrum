// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional native sine/cosine program for a bounded argument stratum.
//!
//! The program uses a checked pi enclosure, enumerates integer quadrants,
//! reduces with outward arithmetic and evaluates both Taylor polynomials with
//! the same squared residual. It grants no original-expression authority.
//! Its owner must retain the pi theorem, original argument and target binding.

use crate::{
    ArithmeticContext, ArithmeticFailure, Enclosure, Finite, PiEnclosure, Precision, Scalar,
};

/// Native refusal; no mathematical emptiness follows from a refusal.
#[derive(Clone, Copy, Debug, PartialEq, Eq, thiserror::Error)]
pub enum SincosFailure {
    /// Degree or requested target exceeds this finite schedule's capacity.
    #[error("sine/cosine schedule limit")]
    ScheduleLimit,
    /// The arithmetic revision no longer matches the admitted environment.
    #[error("unsupported sine/cosine arithmetic environment")]
    Environment,
    /// The represented argument lies outside the proved reduction range.
    #[error("sine/cosine argument outside guarded reduction range")]
    OutsideReductionRange,
    /// Quadrant guards cannot certify a complete bounded candidate cover.
    #[error("unresolved sine/cosine reduction")]
    UnresolvedReduction,
    /// The finite enclosure cannot meet the requested component target.
    #[error("sine/cosine target not certifiable")]
    TargetNotCertifiable,
    /// Checked outward arithmetic refused.
    #[error("sine/cosine arithmetic: {0}")]
    Arithmetic(#[from] ArithmeticFailure),
}

/// One integer quadrant with its residual and joint component projections.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SincosAlternative<P: Scalar> {
    /// Exact integer quadrant selected by interval guards.
    pub quadrant: i8,
    /// Outer residual for the exact identity x = quadrant*pi/2 + residual.
    pub residual: Enclosure<P>,
    /// Sine projection for this guarded alternative.
    pub sine: Enclosure<P>,
    /// Cosine projection for this guarded alternative.
    pub cosine: Enclosure<P>,
}

/// Conditional same-argument numerical result with all guarded alternatives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SincosOutput<P: Scalar> {
    /// Outer marginal sine enclosure over every retained alternative.
    pub sine: Enclosure<P>,
    /// Outer marginal cosine enclosure over every retained alternative.
    pub cosine: Enclosure<P>,
    /// One or two adjacent quadrant alternatives, never a feasibility rectangle.
    pub alternatives: [Option<SincosAlternative<P>>; 2],
}

/// Fixed native schedule; a later owner proves its original correspondence.
#[derive(Clone, Copy, Debug)]
pub struct SincosProgram<P: Scalar> {
    /// Checked same-format pi evidence retained by the conditional program.
    pi: PiEnclosure<P>,
    /// Inclusive Taylor degree, bounded by the fixed candidate inventory.
    degree: usize,
    /// Absolute target exponent for each dimensionless component.
    bits: u32,
    /// Admitted arithmetic revision, rechecked before evaluation.
    revision: u32,
}

impl<P: Scalar> SincosProgram<P> {
    /// Select the least admitted degree whose worst-case analytic tails fit the target.
    ///
    /// The caller's `max_degree` is a resource ceiling, not a mathematical
    /// cutoff. The final reduction, arithmetic and export errors are checked
    /// against the same target at each application.
    ///
    /// # Errors
    /// Refuses a finite ceiling that cannot supply an analytic tail bound.
    pub fn prepare(
        pi: PiEnclosure<P>,
        max_degree: usize,
        bits: u32,
        context: &ArithmeticContext,
    ) -> Result<Self, SincosFailure> {
        let mut program = Self::new(pi, max_degree, bits, context)?;
        let target = program.target();
        for degree in 0..=max_degree {
            let sine = Self::tail(P::ONE, 2 * degree + 3, context)?;
            let cosine = Self::tail(P::ONE, 2 * degree + 2, context)?;
            if sine <= target && cosine <= target {
                program.degree = degree;
                return Ok(program);
            }
        }
        Err(SincosFailure::ScheduleLimit)
    }

    /// Admit a finite Taylor degree and an already certified pi enclosure.
    ///
    /// The caller retains the checked pi evidence and binds the argument,
    /// format and target to the original operation. No exact Work is charged
    /// here; construction is bounded by the fixed degree ceiling.
    ///
    /// # Errors
    /// Refuses a degree or target beyond this candidate, or changed arithmetic.
    pub const fn new(
        pi: PiEnclosure<P>,
        degree: usize,
        bits: u32,
        context: &ArithmeticContext,
    ) -> Result<Self, SincosFailure> {
        let target_ceiling = match P::PRECISION {
            Precision::F32 => 12,
            Precision::F64 => 40,
        };
        if degree > 12 || bits > target_ceiling {
            return Err(SincosFailure::ScheduleLimit);
        }
        if context.revision() != 1 {
            return Err(SincosFailure::Environment);
        }
        Ok(Self {
            pi,
            degree,
            bits,
            revision: context.revision(),
        })
    }

    /// Degree fixed in this finite program and retained in an owner's key.
    #[must_use]
    pub const fn degree(&self) -> usize {
        self.degree
    }

    /// Evaluate a represented exact point in the guarded argument range.
    ///
    /// Every possible integer quadrant is retained before the target check.
    /// The output is conditional numerical evidence for the original argument;
    /// a matrix owner must check and retain that correspondence separately.
    ///
    /// # Errors
    /// Refuses outside-range or unresolved reduction, unavailable arithmetic,
    /// or a target that the finite schedule cannot certify.
    pub fn evaluate(
        &self,
        argument: P,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, SincosFailure> {
        let _span =
            tracing::trace_span!("nrz.kernel", family = "prepared-sincos", revision = 1_u64)
                .entered();
        if context.revision() != self.revision {
            return Err(SincosFailure::Environment);
        }
        if !argument.is_finite() || argument.abs() > P::from_u8(16) {
            return Err(SincosFailure::OutsideReductionRange);
        }
        if argument == P::ZERO {
            return Ok(SincosOutput {
                sine: Self::exact(P::ZERO)?,
                cosine: Self::exact(P::ONE)?,
                alternatives: [
                    Some(SincosAlternative {
                        quadrant: 0,
                        residual: Self::exact(P::ZERO)?,
                        sine: Self::exact(P::ZERO)?,
                        cosine: Self::exact(P::ONE)?,
                    }),
                    None,
                ],
            });
        }
        let half_pi = self
            .pi
            .enclosure()
            .div(Self::exact(P::from_u8(2))?, context)?;
        let quarter_pi = half_pi.div(Self::exact(P::from_u8(2))?, context)?;
        // 201/128 is exact in both formats; k times it is exact for |k|<=12.
        // The small low interval retains every bit omitted by that high part.
        let high = P::from_u8(201) / P::from_u8(128);
        let low = half_pi.sub(Self::exact(high)?, context)?;
        let x = Self::exact(argument)?;
        let mut alternatives = [None, None];
        let mut count = 0;
        for quadrant in -12_i8..=12 {
            let residual = if quadrant == 0 {
                x
            } else {
                let factor = P::from_u8(quadrant.unsigned_abs());
                let high_multiple = Self::exact(factor * high)?;
                let low_multiple = low.mul(Self::exact(factor)?, context)?;
                let (high_multiple, low_multiple) = if quadrant < 0 {
                    (high_multiple.negated(), low_multiple.negated())
                } else {
                    (high_multiple, low_multiple)
                };
                x.sub(high_multiple, context)?.sub(low_multiple, context)?
            };
            // These guards use outward pi bounds; ambiguity retains both sides.
            let intersects = residual.lower() <= quarter_pi.upper()
                && residual.upper() >= quarter_pi.upper().negated();
            if !intersects {
                continue;
            }
            if count == alternatives.len() {
                return Err(SincosFailure::UnresolvedReduction);
            }
            let (sine, cosine) = self.polynomials(residual, context)?;
            let (sine, cosine) = match quadrant.rem_euclid(4) {
                0 => (sine, cosine),
                1 => (cosine, sine.negated()),
                2 => (sine.negated(), cosine.negated()),
                _ => (cosine.negated(), sine),
            };
            alternatives[count] = Some(SincosAlternative {
                quadrant,
                residual,
                sine,
                cosine,
            });
            count += 1;
        }
        let Some(first) = alternatives[0] else {
            return Err(SincosFailure::UnresolvedReduction);
        };
        let (sine, cosine) = if let Some(second) = alternatives[1] {
            (
                Self::hull(first.sine, second.sine)?,
                Self::hull(first.cosine, second.cosine)?,
            )
        } else {
            (first.sine, first.cosine)
        };
        let target = self.target();
        for projection in [sine, cosine] {
            let width = projection.upper().get() - projection.lower().get();
            // A width test is sufficient for both outward endpoint errors.
            if !width.is_finite() || width.next_up() > target {
                return Err(SincosFailure::TargetNotCertifiable);
            }
        }
        Ok(SincosOutput {
            sine,
            cosine,
            alternatives,
        })
    }

    /// Evaluate both enclosed Taylor polynomials and their analytic tails.
    fn polynomials(
        &self,
        residual: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<(Enclosure<P>, Enclosure<P>), SincosFailure> {
        let rho = residual.abs().upper().get();
        if rho >= P::ONE {
            return Err(SincosFailure::UnresolvedReduction);
        }
        let one = Self::exact(P::ONE)?;
        let z = residual.square(context)?;
        let mut sin_coefficients = [one; 13];
        let mut cos_coefficients = [one; 13];
        for j in 1..=self.degree {
            let two_j = u8::try_from(2 * j).map_err(|_| SincosFailure::ScheduleLimit)?;
            let odd = P::from_u8(two_j - 1);
            let even = P::from_u8(two_j);
            let next_odd = P::from_u8(two_j + 1);
            sin_coefficients[j] = sin_coefficients[j - 1]
                .div(Self::exact(even)?, context)?
                .div(Self::exact(next_odd)?, context)?
                .negated();
            cos_coefficients[j] = cos_coefficients[j - 1]
                .div(Self::exact(odd)?, context)?
                .div(Self::exact(even)?, context)?
                .negated();
        }
        let mut sine = sin_coefficients[self.degree];
        let mut cosine = cos_coefficients[self.degree];
        for j in (0..self.degree).rev() {
            sine = sine.mul_add(z, sin_coefficients[j], context)?;
            cosine = cosine.mul_add(z, cos_coefficients[j], context)?;
        }
        sine = sine.mul(residual, context)?;
        let sin_tail = Self::tail(rho, 2 * self.degree + 3, context)?;
        let cos_tail = Self::tail(rho, 2 * self.degree + 2, context)?;
        Ok((
            sine.add(Self::radius(sin_tail)?, context)?,
            cosine.add(Self::radius(cos_tail)?, context)?,
        ))
    }

    /// Bound a positive next term using outward integer divisions.
    fn tail(rho: P, power: usize, context: &ArithmeticContext) -> Result<P, SincosFailure> {
        let mut term = Self::exact(P::ONE)?;
        for factor in 1..=power {
            let divisor =
                P::from_u8(u8::try_from(factor).map_err(|_| SincosFailure::ScheduleLimit)?);
            term = term.mul(Self::exact(rho)?, context)?;
            term = term.div(Self::exact(divisor)?, context)?;
        }
        Ok(term.upper().get())
    }

    /// Construct a representable binary power-of-two target exactly.
    fn target(&self) -> P {
        let mut target = P::ONE;
        for _ in 0..self.bits {
            target = target / P::from_u8(2);
        }
        target
    }

    /// Wrap one represented point without numerical widening.
    fn exact(value: P) -> Result<Enclosure<P>, ArithmeticFailure> {
        Ok(Enclosure::singleton(Finite::new(value)?))
    }

    /// Construct a signed interval from an outward nonnegative radius.
    fn radius(value: P) -> Result<Enclosure<P>, ArithmeticFailure> {
        Enclosure::new(-value, value)
    }

    /// Hull two projections while retaining their separate guarded records.
    fn hull(left: Enclosure<P>, right: Enclosure<P>) -> Result<Enclosure<P>, ArithmeticFailure> {
        Enclosure::new(
            if left.lower() < right.lower() {
                left.lower().get()
            } else {
                right.lower().get()
            },
            if left.upper() > right.upper() {
                left.upper().get()
            } else {
                right.upper().get()
            },
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PiBudget, PiLimits};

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

    /// Both formats enclose their ordinary finite point references on the guarded stratum.
    /// # Panics
    /// Panics if pi preparation or a native enclosure refuses the test's admitted inputs.
    /// ´claim:scalar:sincos-guarded-both-formats´
    /// ´test:unit:sincos-guarded-both-formats´
    #[test]
    fn sincos_guarded_both_formats() -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let f32_program = SincosProgram::new(pi(0.000_000_3_f32, &context), 8, 10, &context)?;
        for x in [0.0_f32, 0.1, -0.8, 1.0, 3.0, -7.0, -16.0, 16.0] {
            let result = f32_program.evaluate(x, &context)?;
            let (sine, cosine) = f64::from(x).sin_cos();
            assert!(f64::from(result.sine.lower().get()) <= sine);
            assert!(sine <= f64::from(result.sine.upper().get()));
            assert!(f64::from(result.cosine.lower().get()) <= cosine);
            assert!(cosine <= f64::from(result.cosine.upper().get()));
        }
        let f64_program = SincosProgram::new(pi(5e-16_f64, &context), 12, 35, &context)?;
        for x in [0.0_f64, 0.1, -0.8, 1.0, 3.0, -7.0, -16.0, 16.0] {
            let result = f64_program.evaluate(x, &context)?;
            let (sine, cosine) = x.sin_cos();
            assert!(result.sine.lower().get() <= sine);
            assert!(sine <= result.sine.upper().get());
            assert!(result.cosine.lower().get() <= cosine);
            assert!(cosine <= result.cosine.upper().get());
        }
        Ok(())
    }

    /// Structural, range and target failures remain distinct from zero's exact result.
    /// # Panics
    /// Panics if a malformed numerical schedule is accepted or an invalid input succeeds.
    /// ´claim:scalar:sincos-refusal-boundaries´
    /// ´test:unit:sincos-refusal-boundaries´
    #[test]
    fn sincos_refusal_boundaries() -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let evidence = pi(5e-16_f64, &context);
        assert_eq!(
            SincosProgram::new(evidence, 13, 35, &context).expect_err("degree"),
            SincosFailure::ScheduleLimit
        );
        assert_eq!(
            SincosProgram::new(evidence, 12, 41, &context).expect_err("target"),
            SincosFailure::ScheduleLimit
        );
        let program = SincosProgram::new(evidence, 12, 35, &context)?;
        let selected = SincosProgram::prepare(evidence, 12, 35, &context)?;
        assert!(selected.degree() > 0);
        assert_eq!(
            SincosProgram::prepare(evidence, selected.degree() - 1, 35, &context)
                .expect_err("one below selected degree"),
            SincosFailure::ScheduleLimit
        );
        for x in [
            16.0_f64.next_up(),
            (-16.0_f64).next_down(),
            f64::INFINITY,
            f64::NAN,
        ] {
            assert_eq!(
                program.evaluate(x, &context).expect_err("guard"),
                SincosFailure::OutsideReductionRange
            );
        }
        let f32_program = SincosProgram::new(pi(0.000_000_3_f32, &context), 8, 10, &context)?;
        for x in [16.0_f32.next_up(), (-16.0_f32).next_down(), f32::NAN] {
            assert_eq!(
                f32_program.evaluate(x, &context).expect_err("f32 guard"),
                SincosFailure::OutsideReductionRange
            );
        }
        let weak_pi = pi(10.0_f64, &context);
        assert_eq!(weak_pi.steps_used(), 0);
        assert_eq!(weak_pi.enclosure().lower().get(), 3.0);
        assert_eq!(weak_pi.enclosure().upper().get(), 4.0);
        let half_lower = weak_pi.enclosure().lower().get() / 2.0;
        let half_upper = weak_pi.enclosure().upper().get() / 2.0;
        let quarter_upper = half_upper / 2.0;
        // At x=1, k=0 has rho=1. Only k=0 and k=1 meet the guard:
        // negative k start above +pi/4, while k>=2 end below -pi/4.
        // Thus a refusal here cannot come from a third retained candidate.
        assert_eq!(quarter_upper, 1.0);
        assert!(1.0 + half_lower > quarter_upper);
        assert!(1.0_f64.mul_add(-half_upper, 1.0) <= quarter_upper);
        assert!(1.0_f64.mul_add(-half_lower, 1.0) >= -quarter_upper);
        assert!(2.0_f64.mul_add(-half_lower, 1.0) < -quarter_upper);
        let weak = SincosProgram::new(weak_pi, 8, 0, &context)?;
        assert_eq!(
            weak.evaluate(1.0, &context).expect_err("weak reduction"),
            SincosFailure::UnresolvedReduction
        );
        let exact = program.evaluate(-0.0, &context)?;
        assert_eq!(exact.sine.lower().get(), 0.0);
        assert_eq!(exact.cosine.upper().get(), 1.0);
        let mut changed_revision = program;
        changed_revision.revision = 2;
        assert_eq!(
            changed_revision
                .evaluate(0.0, &context)
                .expect_err("revision"),
            SincosFailure::Environment
        );
        let underresolved = SincosProgram::new(evidence, 0, 40, &context)?;
        assert_eq!(
            underresolved
                .evaluate(1.0, &context)
                .expect_err("finite degree cannot meet the target"),
            SincosFailure::TargetNotCertifiable
        );
        Ok(())
    }
}
