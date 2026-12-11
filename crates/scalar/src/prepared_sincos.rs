// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional native sine/cosine program for a bounded argument stratum.
//!
//! The program uses a checked pi enclosure, enumerates integer quadrants,
//! reduces with outward arithmetic and evaluates both Taylor polynomials with
//! the same squared residual. It grants no original-expression authority.
//! Its owner must retain the pi theorem, original argument and target binding.

use crate::{
    ArithmeticContext, ArithmeticFailure, Enclosure, Finite, PiBudget, PiEnclosure, PiError,
    PiUsage, Precision, Scalar,
};

mod allocation;
mod critical;

/// The first native sine/cosine schedule checks quarter-turns -12 through 12.
#[expect(
    clippy::redundant_pub_crate,
    reason = "the schedule bound is crate-scoped"
)]
pub(crate) const FIRST_SCHEDULE_QUADRANT: i8 = 12;

pub use critical::{SincosCriticalGuard, SincosCriticalStatus};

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
    /// Pi production or the shared preparation Work/storage ledger refused.
    #[error("sine/cosine preparation: {0}")]
    Pi(#[from] PiError),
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

/// Frozen native Taylor coefficients for one checked sine/cosine schedule.
#[derive(Clone, Copy, Debug)]
pub struct SincosCoefficients<P: Scalar> {
    /// Outward sine coefficient intervals from the admitted native divisions.
    sine: [Enclosure<P>; 13],
    /// Outward cosine coefficient intervals from the same division schedule.
    cosine: [Enclosure<P>; 13],
    /// Inclusive Taylor degree paired with these arrays.
    degree: usize,
    /// Frozen schedule identity for the coefficient construction.
    schedule_revision: u32,
    /// Arithmetic environment revision used for every outward division.
    arithmetic_revision: u32,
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
    /// Candidate schedule revision, independent of the arithmetic environment.
    schedule_revision: u32,
    /// Uniform residual and tail radii when an allocation owner freezes the schedule.
    frozen: Option<FrozenSincos<P>>,
    /// Pointwise native input contract retained by the allocation candidate.
    input: Option<NativeInput<P>>,
    /// Ordered admitted native strata; the caller retains each source-domain map.
    strata: [Option<NativeInput<P>>; 16],
    /// Number of occupied stratum slots.
    stratum_count: usize,
    /// Independently requested sine and cosine endpoint-width targets.
    component_targets: Option<(Option<P>, Option<P>)>,
    /// Full native width proposal checked during conditional selection.
    allocation_width: Option<f64>,
    /// Attempt delta of the complete selected search, including failed pi goals.
    search_usage: Option<PiUsage>,
}

/// A pointwise enclosure constructor's admitted native magnitude and diameter.
#[derive(Clone, Copy, Debug)]
struct NativeInput<P: Scalar> {
    /// Maximum absolute represented endpoint over the original argument stratum.
    magnitude: P,
    /// Maximum native input enclosure diameter for one exact original point.
    diameter: P,
}

/// Native input bounds for one source-domain stratum and one original point at a time.
#[derive(Clone, Copy, Debug)]
pub struct SincosInputStratum<P: Scalar> {
    /// Bound on every represented input endpoint's absolute value.
    pub magnitude: P,
    /// Bound on the input enclosure diameter for one exact original point.
    pub diameter: P,
}

/// Native radii retained for one candidate; original and tail authority remain external.
#[derive(Clone, Copy, Debug)]
struct FrozenSincos<P: Scalar> {
    /// Maximum absolute residual endpoint for every admitted alternative.
    rho: P,
    /// Upward imported absolute sine Taylor tail.
    sine_tail: P,
    /// Upward imported absolute cosine Taylor tail.
    cosine_tail: P,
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
            schedule_revision: 1,
            frozen: None,
            input: None,
            strata: [None; 16],
            stratum_count: 0,
            component_targets: None,
            allocation_width: None,
            search_usage: None,
        })
    }

    /// Search a finite ordered pi-goal and degree list for a conditional native width bound.
    ///
    /// The caller still owes CAS tail replay and original/input-map authentication;
    /// this scalar result alone is not a prepared original-function authority.
    /// All pi attempts and wrapper transfer stages use the same cumulative ledger.
    ///
    /// # Errors
    /// Refuses malformed goals, unsupported finite range, unavailable pi resolution,
    /// spent Work/storage, or a full native width that exceeds the component target.
    pub fn prepare_allocated(
        pi_goals: &[P],
        max_degree: usize,
        bits: u32,
        input_magnitude: P,
        input_diameter: P,
        context: &ArithmeticContext,
        budget: &mut PiBudget,
    ) -> Result<Self, SincosFailure> {
        let target = Self::binary_target(bits)?;
        Self::prepare_allocated_strata(
            pi_goals,
            max_degree,
            &[SincosInputStratum {
                magnitude: input_magnitude,
                diameter: input_diameter,
            }],
            Some(target),
            Some(target),
            budget,
            context,
        )
        .map(|mut program| {
            program.bits = bits;
            program
        })
    }

    /// Select one shared pi, degree and frozen tail schedule for every admitted stratum.
    ///
    /// A target is requested independently for each component; at least one is required.
    /// The caller retains the original-domain and input-construction correspondence.
    /// # Errors
    /// Refuses unsupported bounds, exhausted finite search, Work or storage.
    #[expect(
        clippy::too_many_lines,
        reason = "finite selection and its one publication retain a single cumulative ledger"
    )]
    pub fn prepare_allocated_strata(
        pi_goals: &[P],
        max_degree: usize,
        strata: &[SincosInputStratum<P>],
        sine_target: Option<P>,
        cosine_target: Option<P>,
        budget: &mut PiBudget,
        context: &ArithmeticContext,
    ) -> Result<Self, SincosFailure> {
        let initial_usage = budget.usage();
        let inputs = Self::check_strata_request(
            pi_goals,
            max_degree,
            strata,
            sine_target,
            cosine_target,
            budget,
        )?;
        let mut unresolved = false;
        let mut exceeded_target = false;
        for &goal in pi_goals {
            let pi = PiEnclosure::new(Finite::new(goal)?, context, budget)?;
            let mut goal_unresolved = false;
            for degree in 0..=max_degree {
                budget.work(1)?;
                let degree_count = u64::try_from(degree).map_err(|_| PiError::WorkLimit)?;
                let pass_stages = 14_u64
                    .checked_add(6_u64.checked_mul(degree_count).ok_or(PiError::WorkLimit)?)
                    .ok_or(PiError::WorkLimit)?;
                let mut rho = 0.0_f64;
                for input in inputs.iter().take(strata.len()).flatten() {
                    budget.work(pass_stages)?;
                    let provisional = allocation::candidate(
                        pi,
                        degree,
                        input.magnitude.to_f64(),
                        input.diameter.to_f64(),
                        None,
                        P::ZERO,
                        P::ZERO,
                        context,
                    );
                    match provisional {
                        Ok(width) => rho = rho.max(width.rho),
                        Err(SincosFailure::UnresolvedReduction) => {
                            unresolved = true;
                            goal_unresolved = true;
                            break;
                        }
                        Err(error) => return Err(error),
                    }
                }
                if goal_unresolved {
                    break;
                }
                let mut native_rho = P::from_f64_nearest(rho);
                if native_rho.to_f64() < rho {
                    native_rho = native_rho.next_up();
                }
                if !native_rho.is_finite() || native_rho >= P::ONE {
                    unresolved = true;
                    break;
                }
                let freeze_stages = 10_u64
                    .checked_add(8_u64.checked_mul(degree_count).ok_or(PiError::WorkLimit)?)
                    .ok_or(PiError::WorkLimit)?;
                budget.work(freeze_stages)?;
                let mut program = Self::new(pi, degree, 0, context)?.freeze(native_rho, context)?;
                let frozen = program.frozen.ok_or(SincosFailure::ScheduleLimit)?;
                let mut maximum_width = 0.0_f64;
                for input in inputs.iter().take(strata.len()).flatten() {
                    budget.work(pass_stages)?;
                    let width = allocation::candidate(
                        pi,
                        degree,
                        input.magnitude.to_f64(),
                        input.diameter.to_f64(),
                        Some(frozen.rho.to_f64()),
                        frozen.sine_tail,
                        frozen.cosine_tail,
                        context,
                    )?;
                    maximum_width = maximum_width.max(width.sine.max(width.cosine));
                }
                let sine_fits = sine_target.is_none_or(|target| maximum_width <= target.to_f64());
                let cosine_fits =
                    cosine_target.is_none_or(|target| maximum_width <= target.to_f64());
                if sine_fits && cosine_fits {
                    budget.work(
                        2 + 2 * u64::try_from(strata.len()).map_err(|_| PiError::WorkLimit)?,
                    )?;
                    // Preflight reserved headroom for this result and every possible pi child.
                    let storage = budget.storage(size_of::<Self>(), size_of::<Self>())?;
                    program.input = inputs[0];
                    program.strata = inputs;
                    program.stratum_count = strata.len();
                    program.component_targets = Some((sine_target, cosine_target));
                    program.allocation_width = Some(maximum_width);
                    budget.publish(storage);
                    let final_usage = budget.usage();
                    program.search_usage = Some(PiUsage {
                        work: final_usage.work - initial_usage.work,
                        steps: final_usage.steps - initial_usage.steps,
                        staged_bytes: final_usage.staged_bytes,
                        output_bytes: final_usage.output_bytes - initial_usage.output_bytes,
                    });
                    return Ok(program);
                }
                exceeded_target = true;
            }
        }
        if unresolved && !exceeded_target {
            Err(SincosFailure::UnresolvedReduction)
        } else if max_degree < 12 {
            Err(SincosFailure::ScheduleLimit)
        } else {
            Err(SincosFailure::TargetNotCertifiable)
        }
    }

    /// Construct the old binary target before entering the shared request checker.
    fn binary_target(bits: u32) -> Result<P, SincosFailure> {
        if bits > Self::target_ceiling() {
            return Err(SincosFailure::ScheduleLimit);
        }
        let mut target = P::ONE;
        for _ in 0..bits {
            target = target / P::from_u8(2);
        }
        Ok(target)
    }

    /// Prepay and validate every request record before the finite search.
    fn check_strata_request(
        pi_goals: &[P],
        max_degree: usize,
        strata: &[SincosInputStratum<P>],
        sine_target: Option<P>,
        cosine_target: Option<P>,
        budget: &mut PiBudget,
    ) -> Result<[Option<NativeInput<P>>; 16], SincosFailure> {
        budget.work(1)?;
        let stratum_count = u64::try_from(strata.len()).map_err(|_| PiError::WorkLimit)?;
        budget.work(4_u64.checked_add(stratum_count).ok_or(PiError::WorkLimit)?)?;
        let goals = u64::try_from(pi_goals.len()).map_err(|_| PiError::WorkLimit)?;
        let goal_bytes = u64::try_from(size_of::<P>()).map_err(|_| PiError::WorkLimit)?;
        let stratum_bytes = stratum_count
            .checked_mul(
                u64::try_from(size_of::<SincosInputStratum<P>>())
                    .map_err(|_| PiError::WorkLimit)?,
            )
            .ok_or(PiError::WorkLimit)?;
        let payload = stratum_bytes
            .checked_add(2_u64.checked_mul(goal_bytes).ok_or(PiError::WorkLimit)?)
            .and_then(|value| value.checked_add(12))
            .ok_or(PiError::WorkLimit)?;
        budget.work(
            goals
                .checked_mul(goal_bytes + 1)
                .and_then(|value| value.checked_add(payload))
                .ok_or(PiError::WorkLimit)?,
        )?;
        if pi_goals.is_empty() || max_degree > 12 || strata.is_empty() || strata.len() > 16 {
            return Err(SincosFailure::ScheduleLimit);
        }
        if sine_target.is_none() && cosine_target.is_none() {
            return Err(SincosFailure::ScheduleLimit);
        }
        for target in [sine_target, cosine_target].into_iter().flatten() {
            if !target.is_finite() || target <= P::ZERO {
                return Err(SincosFailure::ScheduleLimit);
            }
        }
        let mut inputs = [None; 16];
        for (index, stratum) in strata.iter().enumerate() {
            let invalid_magnitude = !stratum.magnitude.is_finite()
                || stratum.magnitude < P::ZERO
                || stratum.magnitude > P::from_u8(16);
            let invalid_diameter = !stratum.diameter.is_finite()
                || stratum.diameter < P::ZERO
                || stratum.diameter > P::from_u8(32);
            if invalid_magnitude || invalid_diameter {
                return Err(SincosFailure::OutsideReductionRange);
            }
            inputs[index] = Some(NativeInput {
                magnitude: stratum.magnitude,
                diameter: stratum.diameter,
            });
        }
        let mut previous = None;
        for &goal in pi_goals {
            if !goal.is_finite()
                || goal <= P::ZERO
                || previous.is_some_and(|earlier| goal >= earlier)
            {
                return Err(SincosFailure::ScheduleLimit);
            }
            previous = Some(goal);
        }
        let future_output = usize::try_from(goals)
            .map_err(|_| PiError::OutputBytesLimit)?
            .checked_mul(size_of::<PiEnclosure<P>>())
            .ok_or(PiError::OutputBytesLimit)?;
        budget.storage_with_future_output(size_of::<Self>(), size_of::<Self>(), future_output)?;
        Ok(inputs)
    }

    /// Maximum supported target exponent for this binary format.
    const fn target_ceiling() -> u32 {
        match P::PRECISION {
            Precision::F32 => 12,
            Precision::F64 => 40,
        }
    }

    /// Freeze one uniform reduced radius and the two outward native tail radii.
    ///
    /// This private candidate retains no original, Work or exact CAS authority.
    /// The allocation owner must verify the whole-program width before it publishes
    /// a prepared result.
    fn freeze(mut self, rho: P, context: &ArithmeticContext) -> Result<Self, SincosFailure> {
        if !rho.is_finite() || rho < P::ZERO || rho >= P::ONE {
            return Err(SincosFailure::UnresolvedReduction);
        }
        self.frozen = Some(FrozenSincos {
            rho,
            sine_tail: Self::tail(rho, 2 * self.degree + 3, context)?,
            cosine_tail: Self::tail(rho, 2 * self.degree + 2, context)?,
        });
        self.schedule_revision = 2;
        Ok(self)
    }

    /// Degree fixed in this finite program and retained in an owner's key.
    #[must_use]
    pub const fn degree(&self) -> usize {
        self.degree
    }

    /// Binary target exponent for `prepare_allocated`; explicit-strata selection
    /// leaves this at zero and stores its actual targets in `component_targets`.
    /// Zero is also a valid binary exponent, so it is not a route discriminator.
    #[must_use]
    pub const fn target_bits(&self) -> u32 {
        self.bits
    }

    /// Candidate schedule revision, distinct from the checked arithmetic revision.
    #[must_use]
    pub const fn schedule_revision(&self) -> u32 {
        self.schedule_revision
    }

    /// Retained uniform residual and tail radii, when a native allocation was selected.
    #[must_use]
    pub fn allocation_radii(&self) -> Option<(P, P, P)> {
        self.frozen
            .map(|frozen| (frozen.rho, frozen.sine_tail, frozen.cosine_tail))
    }

    /// Retained pointwise native input bounds, without original-domain authority.
    #[must_use]
    pub fn input_bounds(&self) -> Option<(P, P)> {
        self.input.map(|input| (input.magnitude, input.diameter))
    }

    /// Ordered native stratum count retained by the frozen allocation.
    #[must_use]
    pub const fn stratum_count(&self) -> usize {
        self.stratum_count
    }

    /// Bounds for one admitted native stratum.
    #[must_use]
    pub fn stratum_bounds(&self, index: usize) -> Option<SincosInputStratum<P>> {
        self.strata
            .get(index)
            .copied()
            .flatten()
            .map(|input| SincosInputStratum {
                magnitude: input.magnitude,
                diameter: input.diameter,
            })
    }

    /// Independent requested component targets of the allocated candidate.
    #[must_use]
    pub const fn component_targets(&self) -> Option<(Option<P>, Option<P>)> {
        self.component_targets
    }

    /// Arithmetic environment revision retained by the native program.
    #[must_use]
    pub const fn arithmetic_revision(&self) -> u32 {
        self.revision
    }

    /// Imported pi theorem retained by this numeric schedule.
    #[must_use]
    pub const fn pi_evidence(&self) -> PiEnclosure<P> {
        self.pi
    }

    /// Complete pointwise native width proposal before exact external replay.
    #[must_use]
    pub const fn allocation_width(&self) -> Option<f64> {
        self.allocation_width
    }

    /// Complete successful search attempt delta for an authority owner to retain.
    #[must_use]
    pub const fn search_usage(&self) -> Option<PiUsage> {
        self.search_usage
    }

    /// Actual upper guard endpoint generated by the frozen native reduction schedule.
    /// # Errors
    /// Refuses a change in the admitted arithmetic environment or outward division.
    pub fn quarter_guard_upper(&self, context: &ArithmeticContext) -> Result<P, SincosFailure> {
        if context.revision() != self.revision {
            return Err(SincosFailure::Environment);
        }
        let half = self
            .pi
            .enclosure()
            .div(Self::exact(P::from_u8(2))?, context)?;
        Ok(half
            .div(Self::exact(P::from_u8(2))?, context)?
            .upper()
            .get())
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
        if !argument.is_finite() {
            return Err(SincosFailure::OutsideReductionRange);
        }
        self.evaluate_enclosure(Self::exact(argument)?, context)
    }

    /// Evaluate one native enclosure that contains its exact original point.
    ///
    /// The original-point inclusion is an obligation of the owner; the retained
    /// native magnitude and pointwise diameter are checked before reduction.
    /// # Errors
    /// Refuses an input beyond the frozen native stratum or any original runtime refusal.
    pub fn evaluate_enclosure(
        &self,
        argument: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, SincosFailure> {
        self.evaluate_stratum(0, argument, context)
    }

    /// Evaluate only the frozen schedule for the named admitted stratum.
    /// # Errors
    /// Refuses a foreign stratum, input enclosure, environment, reduction or target.
    pub fn evaluate_stratum(
        &self,
        stratum_index: usize,
        argument: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, SincosFailure> {
        self.evaluate_with_coefficients(stratum_index, argument, None, context)
    }

    /// Freeze the native coefficient divisions once in the admitted environment.
    /// # Errors
    /// Refuses a foreign schedule, arithmetic revision or nonfinite division.
    pub fn prepared_coefficients(
        &self,
        context: &ArithmeticContext,
    ) -> Result<SincosCoefficients<P>, SincosFailure> {
        if self.schedule_revision != 2 || self.revision != context.revision() || self.degree > 12 {
            return Err(SincosFailure::ScheduleLimit);
        }
        self.build_coefficients(context)
    }

    /// Execute the fixed coefficient divisions for either conditional schedule.
    fn build_coefficients(
        &self,
        context: &ArithmeticContext,
    ) -> Result<SincosCoefficients<P>, SincosFailure> {
        let one = Self::exact(P::ONE)?;
        let mut sine = [one; 13];
        let mut cosine = [one; 13];
        for j in 1..=self.degree {
            let two_j = u8::try_from(2 * j).map_err(|_| SincosFailure::ScheduleLimit)?;
            let odd = P::from_u8(two_j - 1);
            let even = P::from_u8(two_j);
            let next_odd = P::from_u8(two_j + 1);
            sine[j] = sine[j - 1]
                .div(Self::exact(even)?, context)?
                .div(Self::exact(next_odd)?, context)?
                .negated();
            cosine[j] = cosine[j - 1]
                .div(Self::exact(odd)?, context)?
                .div(Self::exact(even)?, context)?
                .negated();
        }
        Ok(SincosCoefficients {
            sine,
            cosine,
            degree: self.degree,
            schedule_revision: self.schedule_revision,
            arithmetic_revision: self.revision,
        })
    }

    /// Evaluate only the frozen schedule and its identical prepared coefficient bits.
    /// # Errors
    /// Refuses altered coefficient identity, input guards, reduction, arithmetic or target.
    pub fn evaluate_stratum_prepared(
        &self,
        stratum_index: usize,
        argument: Enclosure<P>,
        coefficients: &SincosCoefficients<P>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, SincosFailure> {
        let same_degree = coefficients.degree == self.degree;
        let same_schedule = coefficients.schedule_revision == self.schedule_revision;
        let same_arithmetic = coefficients.arithmetic_revision == self.revision;
        if !(same_degree && same_schedule && same_arithmetic) {
            return Err(SincosFailure::ScheduleLimit);
        }
        self.evaluate_with_coefficients(stratum_index, argument, Some(coefficients), context)
    }

    /// Run one guarded point schedule with prepared or locally constructed coefficients.
    fn evaluate_with_coefficients(
        &self,
        stratum_index: usize,
        argument: Enclosure<P>,
        coefficients: Option<&SincosCoefficients<P>>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, SincosFailure> {
        let _span =
            tracing::trace_span!("nrz.kernel", family = "prepared-sincos", revision = 1_u64)
                .entered();
        self.check_runtime_input(stratum_index, argument, context)?;
        if argument.lower().get() == P::ZERO && argument.upper().get() == P::ZERO {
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
        let x = argument;
        let mut alternatives = [None, None];
        let mut count = 0;
        for quadrant in -FIRST_SCHEDULE_QUADRANT..=FIRST_SCHEDULE_QUADRANT {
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
            let (sine, cosine) = self.polynomials(residual, coefficients, context)?;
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
        let targets = self
            .component_targets
            .unwrap_or_else(|| (Some(self.target()), Some(self.target())));
        for (projection, target) in [(sine, targets.0), (cosine, targets.1)] {
            let Some(target) = target else { continue };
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

    /// Apply the same native input predicate that evaluation uses before reduction.
    /// # Errors
    /// Refuses a foreign arithmetic context, stratum or input enclosure.
    pub fn admits_input(
        &self,
        stratum_index: usize,
        argument: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<(), SincosFailure> {
        self.check_runtime_input(stratum_index, argument, context)
    }

    /// Authenticate the environment and native stratum before any reduction stage.
    fn check_runtime_input(
        &self,
        stratum_index: usize,
        argument: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<(), SincosFailure> {
        if context.revision() != self.revision
            || (self.schedule_revision != 1 && self.schedule_revision != 2)
        {
            return Err(SincosFailure::Environment);
        }
        if argument.abs().upper().get() > P::from_u8(16) {
            return Err(SincosFailure::OutsideReductionRange);
        }
        if self.stratum_count > 0 && stratum_index >= self.stratum_count {
            return Err(SincosFailure::OutsideReductionRange);
        }
        if let Some(input) = self.strata.get(stratum_index).copied().flatten() {
            let difference = argument.upper().get().to_f64() - argument.lower().get().to_f64();
            let diameter = if difference == 0.0 {
                0.0
            } else {
                difference.next_up()
            };
            if argument.abs().upper().get() > input.magnitude || diameter > input.diameter.to_f64()
            {
                return Err(SincosFailure::OutsideReductionRange);
            }
        }
        Ok(())
    }

    /// Evaluate both enclosed Taylor polynomials and their analytic tails.
    fn polynomials(
        &self,
        residual: Enclosure<P>,
        prepared: Option<&SincosCoefficients<P>>,
        context: &ArithmeticContext,
    ) -> Result<(Enclosure<P>, Enclosure<P>), SincosFailure> {
        let rho = residual.abs().upper().get();
        let outside_radius = self.frozen.map_or(rho >= P::ONE, |frozen| rho > frozen.rho);
        if outside_radius {
            return Err(SincosFailure::UnresolvedReduction);
        }
        let z = residual.square(context)?;
        let owned;
        let coefficients = if let Some(prepared) = prepared {
            prepared
        } else {
            owned = self.build_coefficients(context)?;
            &owned
        };
        let mut sine = coefficients.sine[self.degree];
        let mut cosine = coefficients.cosine[self.degree];
        for j in (0..self.degree).rev() {
            sine = sine.mul_add(z, coefficients.sine[j], context)?;
            cosine = cosine.mul_add(z, coefficients.cosine[j], context)?;
        }
        sine = sine.mul(residual, context)?;
        let (sin_tail, cos_tail) = self.frozen.map_or_else(
            || {
                Ok::<_, SincosFailure>((
                    Self::tail(rho, 2 * self.degree + 3, context)?,
                    Self::tail(rho, 2 * self.degree + 2, context)?,
                ))
            },
            |frozen| Ok((frozen.sine_tail, frozen.cosine_tail)),
        )?;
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

    /// Full native width selection retains one schedule and charges failed attempts.
    /// # Panics
    /// Panics if a selected radius, full-width refusal or Work boundary changes.
    /// ´claim:scalar:sincos-conditional-allocation-selection´
    /// ´test:unit:sincos-conditional-allocation-selection´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "both binary formats share the selection, resource and Work controls"
    )]
    fn sincos_conditional_allocation_selection() -> Result<(), Box<dyn std::error::Error>> {
        fn run<P: Scalar>(goal: P, bits: u32) -> Result<(), Box<dyn std::error::Error>> {
            let context = ArithmeticContext::new()?;
            let limits = PiLimits {
                work: 1_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            };
            let mut budget = PiBudget::new(limits);
            let program = SincosProgram::prepare_allocated(
                &[goal],
                12,
                bits,
                P::from_u8(16),
                P::ZERO,
                &context,
                &mut budget,
            )?;
            assert_eq!(program.schedule_revision, 2);
            assert!(program.frozen.is_some());
            let coefficients = program.prepared_coefficients(&context)?;
            for value in [P::ZERO, P::ZERO.next_up(), P::from_u8(1), P::from_u8(16)] {
                let ordinary = program.evaluate(value, &context)?;
                let prepared = program.evaluate_stratum_prepared(
                    0,
                    Enclosure::singleton(Finite::new(value)?),
                    &coefficients,
                    &context,
                )?;
                assert_eq!(prepared, ordinary);
            }
            let mut changed = coefficients;
            changed.sine[0] = Enclosure::singleton(Finite::new(P::from_u8(2))?);
            assert_ne!(
                program.evaluate_stratum_prepared(
                    0,
                    Enclosure::singleton(Finite::new(P::ONE)?),
                    &changed,
                    &context,
                ),
                Ok(program.evaluate(P::ONE, &context)?)
            );
            let total_work = budget.usage().work;
            let preflight = 1
                + (4 + 1)
                + (size_of::<P>() + 1)
                + size_of::<SincosInputStratum<P>>()
                + 2 * size_of::<P>()
                + 12;
            let attempted = u64::try_from(program.degree() + 1)?;
            let expected = u64::try_from(preflight)?
                + program.pi_evidence().work_used()
                + attempted * 39
                + 10 * (attempted - 1) * attempted
                + 4;
            assert_eq!(total_work, expected);
            let pinned = match P::PRECISION {
                Precision::F32 => 987,
                Precision::F64 => 2_810,
            };
            assert_eq!(total_work, pinned);
            assert_eq!(
                budget.usage().output_bytes,
                size_of::<PiEnclosure<P>>() + size_of::<SincosProgram<P>>()
            );
            let output_pin = match P::PRECISION {
                Precision::F32 => 448,
                Precision::F64 => 720,
            };
            assert_eq!(budget.usage().output_bytes, output_pin);
            assert_eq!(program.search_usage().expect("search receipt").work, pinned);
            let mut one_below_output = PiBudget::new(PiLimits {
                output_bytes: output_pin - 1,
                ..limits
            });
            assert_eq!(
                SincosProgram::prepare_allocated(
                    &[goal],
                    12,
                    bits,
                    P::from_u8(16),
                    P::ZERO,
                    &context,
                    &mut one_below_output,
                )
                .expect_err("one-below preparation output"),
                SincosFailure::Pi(PiError::OutputBytesLimit)
            );
            assert_eq!(one_below_output.usage().work, u64::try_from(preflight)?);
            assert_eq!(one_below_output.usage().steps, 0);
            let mut no_output = PiBudget::new(PiLimits {
                output_bytes: size_of::<PiEnclosure<P>>(),
                ..limits
            });
            assert_eq!(
                SincosProgram::prepare_allocated(
                    &[goal],
                    12,
                    bits,
                    P::from_u8(16),
                    P::ZERO,
                    &context,
                    &mut no_output,
                )
                .expect_err("output reservation precedes pi refinement"),
                SincosFailure::Pi(PiError::OutputBytesLimit)
            );
            assert_eq!(no_output.usage().work, u64::try_from(preflight)?);
            assert_eq!(no_output.usage().steps, 0);
            let mut no_child_headroom = PiBudget::new(PiLimits {
                output_bytes: size_of::<SincosProgram<P>>(),
                ..limits
            });
            assert_eq!(
                SincosProgram::prepare_allocated(
                    &[goal],
                    12,
                    bits,
                    P::from_u8(16),
                    P::ZERO,
                    &context,
                    &mut no_child_headroom,
                )
                .expect_err("pi-child headroom precedes refinement"),
                SincosFailure::Pi(PiError::OutputBytesLimit)
            );
            assert_eq!(no_child_headroom.usage().work, u64::try_from(preflight)?);
            assert_eq!(no_child_headroom.usage().steps, 0);
            let mut one_below = PiBudget::new(PiLimits {
                work: pinned - 1,
                ..limits
            });
            assert_eq!(
                SincosProgram::prepare_allocated(
                    &[goal],
                    12,
                    bits,
                    P::from_u8(16),
                    P::ZERO,
                    &context,
                    &mut one_below,
                )
                .expect_err("one-below preparation Work"),
                SincosFailure::Pi(PiError::WorkLimit)
            );
            let mut low_degree = PiBudget::new(limits);
            assert_eq!(
                SincosProgram::prepare_allocated(
                    &[goal],
                    0,
                    bits,
                    P::from_u8(16),
                    P::ZERO,
                    &context,
                    &mut low_degree,
                )
                .expect_err("tail alone exceeds target"),
                SincosFailure::ScheduleLimit
            );
            let mut narrowed = program;
            narrowed.frozen.as_mut().expect("frozen schedule").rho = P::ZERO;
            assert_eq!(
                narrowed
                    .evaluate(P::ONE, &context)
                    .expect_err("runtime rho"),
                SincosFailure::UnresolvedReduction
            );
            Ok(())
        }
        run(0.000_000_3_f32, 10)?;
        run(5e-16_f64, 35)?;
        let context = ArithmeticContext::new()?;
        let mut budget = PiBudget::new(PiLimits {
            work: 1_000_000,
            steps: 100,
            staged_bytes: 4096,
            output_bytes: 8192,
        });
        assert_eq!(
            SincosProgram::prepare_allocated(&[10.0_f64], 12, 0, 16.0, 0.0, &context, &mut budget,)
                .expect_err("weak pi rho"),
            SincosFailure::UnresolvedReduction
        );
        let mut failed_pi = PiBudget::new(PiLimits {
            steps: 0,
            ..budget.limits()
        });
        let mut provider = PiBudget::new(failed_pi.limits());
        assert_eq!(
            PiEnclosure::new(Finite::new(5e-16_f64)?, &context, &mut provider)
                .expect_err("failed provider refinement"),
            PiError::StepLimit
        );
        assert_eq!(provider.usage().work, 151);
        assert_eq!(
            SincosProgram::prepare_allocated(
                &[5e-16_f64],
                12,
                35,
                16.0,
                0.0,
                &context,
                &mut failed_pi,
            )
            .expect_err("failed pi refinement"),
            SincosFailure::Pi(PiError::StepLimit)
        );
        assert_eq!(failed_pi.usage().work, 59 + provider.usage().work);
        Ok(())
    }

    /// One frozen degree covers every admitted stratum and the two distinct targets.
    /// # Panics
    /// Panics if a stratum or component target is dropped from selection or application.
    /// ´claim:scalar:sincos-allocation-strata-targets´
    /// ´test:unit:sincos-allocation-strata-targets´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "both binary formats share the stratum and target controls"
    )]
    fn sincos_allocation_strata_targets() -> Result<(), Box<dyn std::error::Error>> {
        fn run<P: Scalar>(goal: P) -> Result<(), Box<dyn std::error::Error>> {
            let context = ArithmeticContext::new()?;
            let limits = PiLimits {
                work: 2_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            };
            let strata = [
                SincosInputStratum {
                    magnitude: P::ONE,
                    diameter: P::ZERO,
                },
                SincosInputStratum {
                    magnitude: P::from_u8(16),
                    diameter: P::ZERO,
                },
            ];
            let sine_target = P::ONE;
            let cosine_target = P::ONE / P::from_u8(2);
            let program = SincosProgram::prepare_allocated_strata(
                &[goal],
                12,
                &strata,
                Some(sine_target),
                Some(cosine_target),
                &mut PiBudget::new(limits),
                &context,
            )?;
            assert_eq!(program.stratum_count(), 2);
            assert_eq!(
                program.component_targets(),
                Some((Some(sine_target), Some(cosine_target)))
            );
            assert_eq!(
                program.stratum_bounds(1).expect("second stratum").magnitude,
                P::from_u8(16)
            );
            program.evaluate_stratum(0, SincosProgram::exact(P::ONE)?, &context)?;
            program.evaluate_stratum(1, SincosProgram::exact(P::from_u8(16))?, &context)?;
            assert_eq!(
                program
                    .evaluate_stratum(2, SincosProgram::exact(P::ONE)?, &context)
                    .expect_err("foreign stratum"),
                SincosFailure::OutsideReductionRange
            );
            assert_eq!(
                program
                    .evaluate_stratum(0, SincosProgram::exact(P::from_u8(16))?, &context)
                    .expect_err("wrong stratum"),
                SincosFailure::OutsideReductionRange
            );
            for targets in [
                (Some(P::ZERO.next_up()), Some(P::ONE)),
                (Some(P::ONE), Some(P::ZERO.next_up())),
            ] {
                assert_eq!(
                    SincosProgram::prepare_allocated_strata(
                        &[goal],
                        12,
                        &strata,
                        targets.0,
                        targets.1,
                        &mut PiBudget::new(limits),
                        &context,
                    )
                    .expect_err("independent target must bind the full width"),
                    SincosFailure::TargetNotCertifiable
                );
            }
            let wide_second = [
                strata[0],
                SincosInputStratum {
                    magnitude: P::from_u8(16),
                    diameter: P::ONE / P::from_u8(10),
                },
            ];
            let discriminating_target = P::ONE / P::from_u8(5);
            SincosProgram::prepare_allocated_strata(
                &[goal],
                12,
                &strata[..1],
                Some(discriminating_target),
                Some(discriminating_target),
                &mut PiBudget::new(limits),
                &context,
            )?;
            assert_eq!(
                SincosProgram::prepare_allocated_strata(
                    &[goal],
                    12,
                    &wide_second,
                    Some(discriminating_target),
                    Some(discriminating_target),
                    &mut PiBudget::new(limits),
                    &context,
                )
                .expect_err("second stratum must enter selection"),
                SincosFailure::TargetNotCertifiable
            );
            Ok(())
        }
        run(0.000_000_3_f32)?;
        run(5e-16_f64)?;
        Ok(())
    }

    /// Analytic tails can fit while the complete pointwise native width cannot.
    /// # Panics
    /// Panics if degree selection admits an input-width budget it cannot meet.
    /// ´claim:scalar:sincos-full-width-refuses-tail-fit´
    /// ´test:unit:sincos-full-width-refuses-tail-fit´
    #[test]
    fn sincos_full_width_refuses_tail_fit() -> Result<(), Box<dyn std::error::Error>> {
        fn run<P: Scalar>(goal: P, bits: u32) -> Result<(), Box<dyn std::error::Error>> {
            let context = ArithmeticContext::new()?;
            let limits = PiLimits {
                work: 1_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            };
            let mut tail_budget = PiBudget::new(limits);
            let tail_program = SincosProgram::prepare_allocated(
                &[goal],
                12,
                bits,
                P::from_u8(16),
                P::ZERO,
                &context,
                &mut tail_budget,
            )?;
            let (_, sine_tail, cosine_tail) =
                tail_program.allocation_radii().expect("frozen tails");
            let target = SincosProgram::<P>::binary_target(bits)?;
            assert!(sine_tail <= target && cosine_tail <= target);
            let mut budget = PiBudget::new(limits);
            let result = SincosProgram::prepare_allocated(
                &[goal],
                12,
                bits,
                P::from_u8(16),
                P::ONE / P::from_u8(10),
                &context,
                &mut budget,
            );
            assert_eq!(
                result.expect_err("complete input width exceeds target"),
                SincosFailure::TargetNotCertifiable
            );
            Ok(())
        }
        run(0.000_000_3_f32, 10)?;
        run(5e-16_f64, 35)?;
        Ok(())
    }

    /// A frozen schedule preserves both adjacent quadrant alternatives at the boundary.
    /// # Panics
    /// Panics if one guarded alternative is lost after allocation.
    /// ´claim:scalar:sincos-allocation-adjacent-quadrants´
    /// ´test:unit:sincos-allocation-adjacent-quadrants´
    #[test]
    fn sincos_allocation_adjacent_quadrants() -> Result<(), Box<dyn std::error::Error>> {
        fn run<P: Scalar>() -> Result<(), Box<dyn std::error::Error>> {
            let context = ArithmeticContext::new()?;
            let mut budget = PiBudget::new(PiLimits {
                work: 1_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let program = SincosProgram::prepare_allocated(
                &[P::from_f64_nearest(0.01)],
                12,
                0,
                P::from_u8(16),
                P::ZERO,
                &context,
                &mut budget,
            )?;
            let boundary = P::from_f64_nearest(std::f64::consts::FRAC_PI_4);
            let result = program.evaluate(boundary, &context)?;
            assert_eq!(result.alternatives[0].expect("left").quadrant, 0);
            assert_eq!(result.alternatives[1].expect("right").quadrant, 1);
            Ok(())
        }
        run::<f32>()?;
        run::<f64>()?;
        Ok(())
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

    /// Native critical-row inclusion, exclusion, ambiguity and face ownership in both formats.
    /// ´claim:scalar:sincos-critical-native-guards´
    /// ´test:unit:sincos-critical-native-guards´
    #[test]
    fn sincos_critical_native_guards() -> Result<(), Box<dyn std::error::Error>> {
        critical::tests::check::<f32>()?;
        critical::tests::check::<f64>()?;
        Ok(())
    }
}
