// SPDX-License-Identifier: AGPL-3.0-only
//! Finite, metered candidate order for guarded phase preparation.
//!
//! A candidate is numerical material, not a checked phase statement. Its
//! consumer must independently check the whole row bound and original source
//! before admitting it. This module never chooses a chart from float signs.

use crate::{ArithmeticContext, Finite, KernelBudget, PiBudget, PiEnclosure, PiLimits, Scalar};

use super::{PhaseCoefficients, PhaseFailure};

/// One prepared Pi goal and inclusive polynomial degree, without phase authority.
#[derive(Debug)]
pub struct PhaseCandidate<P: Scalar> {
    /// Index of the goal that produced this material.
    goal_index: usize,
    /// Inclusive polynomial degree.
    degree: usize,
    /// Rational Pi theorem and native import.
    pi: PiEnclosure<P>,
    /// Outward imports of the exact rational coefficients.
    coefficients: PhaseCoefficients<P>,
}

impl<P: Scalar> PhaseCandidate<P> {
    /// Index into the caller's frozen, strictly decreasing Pi goals.
    #[must_use]
    pub const fn goal_index(&self) -> usize {
        self.goal_index
    }

    /// Inclusive polynomial degree, starting at zero for each Pi goal.
    #[must_use]
    pub const fn degree(&self) -> usize {
        self.degree
    }

    /// Certified rational Pi source and its outward import.
    #[must_use]
    pub const fn pi(&self) -> PiEnclosure<P> {
        self.pi
    }

    /// Frozen outward coefficient imports for this degree.
    #[must_use]
    pub const fn coefficients(&self) -> &PhaseCoefficients<P> {
        &self.coefficients
    }
}

/// Request-bounded enumeration in Pi-goal order, then ascending degree.
///
/// The caller owns the ledger and checks every candidate against all rows.
/// The wrapper prepays inspection and candidate-stage Work. A Pi provider's
/// actual child Work, including a failed refinement, is transferred into that
/// same ledger. The fixed row-stage entitlement reserves candidate construction;
/// it does not pay the separate CAS owner's exact row-bound reconstruction or
/// original chart checks. That owner charges its actual visits on its own
/// cumulative ledger before accepting a candidate. `next` never retries a
/// refused candidate.
#[derive(Debug)]
pub struct PhaseSearch<'a, P: Scalar> {
    /// Borrowed strictly decreasing goals.
    goals: &'a [P],
    /// Last inclusive degree for each goal.
    max_degree: usize,
    /// Explicit row count used in the fixed transfer entitlement.
    rows: u64,
    /// Per-goal provider resource policy.
    pi_limits: PiLimits,
    /// Next goal index.
    goal_index: usize,
    /// Next degree within the goal.
    degree: usize,
    /// Pi evidence shared across degrees of one goal.
    pi: Option<PiEnclosure<P>>,
    /// A refused attempt ends this finite search.
    done: bool,
}

impl<'a, P: Scalar> PhaseSearch<'a, P> {
    /// Freeze a finite ordered inventory and reserve one candidate payload.
    ///
    /// The caller retains its row and checkpoint arrays separately. The byte
    /// limit here covers the one scalar candidate payload, not those arrays.
    /// # Errors
    /// Refuses empty or unordered goals, unsupported degree, zero rows,
    /// insufficient payload storage or exhausted inspection Work.
    pub fn new(
        goals: &'a [P],
        max_degree: usize,
        rows: usize,
        pi_limits: PiLimits,
        candidate_bytes: usize,
        budget: &mut KernelBudget,
    ) -> Result<Self, PhaseFailure> {
        budget.charge(1).map_err(|_| PhaseFailure::Work)?;
        if goals.is_empty() || max_degree >= 32 || rows == 0 {
            return Err(PhaseFailure::ScheduleLimit);
        }
        let rows = u64::try_from(rows).map_err(|_| PhaseFailure::ScheduleLimit)?;
        let inspected = u64::try_from(goals.len())
            .ok()
            .and_then(|count| count.checked_mul(1 + size_of::<P>() as u64))
            .and_then(|count| count.checked_add(rows))
            .ok_or(PhaseFailure::ScheduleLimit)?;
        budget.charge(inspected).map_err(|_| PhaseFailure::Work)?;
        if candidate_bytes < size_of::<PhaseCandidate<P>>() {
            return Err(PhaseFailure::Storage);
        }
        let mut previous = None;
        for &goal in goals {
            if !goal.is_finite() || goal <= P::ZERO || previous.is_some_and(|last| goal >= last) {
                return Err(PhaseFailure::ScheduleLimit);
            }
            previous = Some(goal);
        }
        Ok(Self {
            goals,
            max_degree,
            rows,
            pi_limits,
            goal_index: 0,
            degree: 0,
            pi: None,
            done: false,
        })
    }

    /// Materialize the next candidate, charging its fixed row-stage entitlement.
    ///
    /// There are at most `goals.len() * (max_degree+1)` calls returning a
    /// candidate. The planned group has fourteen ratio/reduction stages, one
    /// square, `degree` Horner stages, and four tail/reconstruction stages per
    /// row. Axis rows can use fewer stages; the unused entitlement is still
    /// spent by this fixed candidate attempt. Coefficient imports cost one
    /// record each. The provider is invoked once per goal.
    /// # Errors
    /// Refuses depleted cumulative Work, Pi resources, coefficient import or
    /// an unsupported environment. A refusal terminates this search.
    pub fn next(
        &mut self,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<Option<PhaseCandidate<P>>, PhaseFailure> {
        if self.done || self.goal_index == self.goals.len() {
            return Ok(None);
        }
        let result = self.materialize(context, budget);
        if result.is_err() {
            self.done = true;
        }
        result.map(Some)
    }

    /// Return the first candidate accepted by every explicitly indexed row.
    ///
    /// The callback is a separate proof owner and must check the complete
    /// bound for the named row on its own cumulative ledger. `false` rejects
    /// this candidate without concluding that the target is impossible. A
    /// callback error terminates the search and retains all attempted Work.
    /// The returned candidate is still conditional numerical material.
    /// # Errors
    /// Refuses a resource, environment, callback or construction failure.
    pub fn first_accepted<F>(
        &mut self,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
        mut check_row: F,
    ) -> Result<Option<PhaseCandidate<P>>, PhaseFailure>
    where
        F: FnMut(&PhaseCandidate<P>, usize) -> Result<bool, PhaseFailure>,
    {
        while let Some(candidate) = self.next(context, budget)? {
            let mut accepted = true;
            for index in 0..self.rows {
                let row = usize::try_from(index).map_err(|_| PhaseFailure::ScheduleLimit)?;
                let result = check_row(&candidate, row);
                let passed = match result {
                    Ok(passed) => passed,
                    Err(error) => {
                        self.done = true;
                        return Err(error);
                    }
                };
                if !passed {
                    accepted = false;
                    break;
                }
            }
            if accepted {
                return Ok(Some(candidate));
            }
        }
        Ok(None)
    }

    /// Prepay and materialize the one currently indexed candidate.
    fn materialize(
        &mut self,
        context: &ArithmeticContext,
        budget: &mut KernelBudget,
    ) -> Result<PhaseCandidate<P>, PhaseFailure> {
        let degree = self.degree;
        let count = u64::try_from(degree + 1).map_err(|_| PhaseFailure::ScheduleLimit)?;
        let row_stages = 19_u64
            .checked_add(u64::try_from(degree).map_err(|_| PhaseFailure::ScheduleLimit)?)
            .and_then(|stages| stages.checked_mul(self.rows))
            .ok_or(PhaseFailure::ScheduleLimit)?;
        let work = 1_u64
            .checked_add(count)
            .and_then(|value| value.checked_add(row_stages))
            .ok_or(PhaseFailure::ScheduleLimit)?;
        budget.charge(work).map_err(|_| PhaseFailure::Work)?;
        let pi = if let Some(pi) = self.pi {
            pi
        } else {
            let remaining = budget.limit() - budget.usage().work;
            let mut limits = self.pi_limits;
            let parent_capped = remaining < limits.work;
            limits.work = limits.work.min(remaining);
            let mut child = PiBudget::new(limits);
            let attempted = Finite::new(self.goals[self.goal_index])
                .map_err(|_| PhaseFailure::ScheduleLimit)
                .and_then(|goal| PiEnclosure::new(goal, context, &mut child).map_err(Into::into));
            budget
                .charge(child.usage().work)
                .map_err(|_| PhaseFailure::Work)?;
            let pi = match attempted {
                Err(PhaseFailure::Pi(crate::PiError::WorkLimit)) if parent_capped => {
                    return Err(PhaseFailure::Work);
                }
                value => value?,
            };
            self.pi = Some(pi);
            pi
        };
        let coefficients = PhaseCoefficients::new(degree, context)?;
        let candidate = PhaseCandidate {
            goal_index: self.goal_index,
            degree,
            pi,
            coefficients,
        };
        if degree == self.max_degree {
            self.goal_index += 1;
            self.degree = 0;
            self.pi = None;
        } else {
            self.degree += 1;
        }
        Ok(candidate)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::PiError;

    fn limits() -> PiLimits {
        PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: 4096,
        }
    }

    fn check_format<P: Scalar>() -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let goals = [
            P::parse_nearest("0.001").ok_or("first goal")?,
            P::parse_nearest("0.0001").ok_or("second goal")?,
        ];
        let bytes = size_of::<PhaseCandidate<P>>();
        let mut budget = KernelBudget::new(100_000);
        let mut search = PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut budget)?;
        let inspection = budget.usage().work;
        let first = search
            .next(&context, &mut budget)?
            .ok_or("first candidate")?;
        assert_eq!((first.goal_index(), first.degree()), (0, 0));
        assert_eq!(first.coefficients().as_slice().len(), 1);
        assert_eq!(
            budget.usage().work,
            inspection + 1 + 1 + 2 * 19 + first.pi().work_used()
        );
        let work_after_first = budget.usage().work;
        let mut short_provider = KernelBudget::new(work_after_first - 1);
        let mut short_search =
            PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut short_provider)?;
        assert!(matches!(
            short_search.next(&context, &mut short_provider),
            Err(PhaseFailure::Work)
        ));
        let second = search
            .next(&context, &mut budget)?
            .ok_or("second candidate")?;
        assert_eq!((second.goal_index(), second.degree()), (0, 1));
        assert_eq!(budget.usage().work - work_after_first, 1 + 2 + 2 * 20);
        let third = search
            .next(&context, &mut budget)?
            .ok_or("third candidate")?;
        assert_eq!((third.goal_index(), third.degree()), (0, 2));
        let fourth = search
            .next(&context, &mut budget)?
            .ok_or("fourth candidate")?;
        assert_eq!((fourth.goal_index(), fourth.degree()), (1, 0));
        search
            .next(&context, &mut budget)?
            .ok_or("fifth candidate")?;
        search
            .next(&context, &mut budget)?
            .ok_or("sixth candidate")?;
        assert!(search.next(&context, &mut budget)?.is_none());

        let mut short_storage = KernelBudget::new(100_000);
        assert!(matches!(
            PhaseSearch::new(&goals, 2, 2, limits(), bytes - 1, &mut short_storage),
            Err(PhaseFailure::Storage)
        ));
        let mut short_inspection = KernelBudget::new(inspection - 1);
        assert!(matches!(
            PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut short_inspection),
            Err(PhaseFailure::Work)
        ));
        let mut short_start = KernelBudget::new(inspection + 1 + 1 + 2 * 19 - 1);
        let mut refused = PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut short_start)?;
        assert!(matches!(
            refused.next(&context, &mut short_start),
            Err(PhaseFailure::Work)
        ));
        assert!(refused.next(&context, &mut short_start)?.is_none());

        let mut failing_pi = limits();
        failing_pi.work = 6;
        let mut failed_budget = KernelBudget::new(100_000);
        let mut failed = PhaseSearch::new(&goals, 2, 2, failing_pi, bytes, &mut failed_budget)?;
        let before = failed_budget.usage().work;
        assert!(matches!(
            failed.next(&context, &mut failed_budget),
            Err(PhaseFailure::Pi(PiError::WorkLimit))
        ));
        assert!(failed_budget.usage().work > before + 1 + 1 + 2 * 19);
        assert!(failed.next(&context, &mut failed_budget)?.is_none());

        let mut selected_budget = KernelBudget::new(100_000);
        let mut selected_search =
            PhaseSearch::new(&goals, 2, 2, limits(), bytes, &mut selected_budget)?;
        let mut checked_rows = Vec::new();
        let selected = selected_search
            .first_accepted(&context, &mut selected_budget, |candidate, row| {
                checked_rows.push((candidate.goal_index(), candidate.degree(), row));
                Ok(candidate.degree() == 1)
            })?
            .ok_or("accepted candidate")?;
        assert_eq!((selected.goal_index(), selected.degree()), (0, 1));
        assert_eq!(checked_rows, [(0, 0, 0), (0, 1, 0), (0, 1, 1)]);
        Ok(())
    }

    /// Ordered finite candidates and cumulative failed-child Work in binary32.
    /// # Panics
    /// Panics if degree order, one-below limits or transferred Pi spend changes.
    /// ´claim:scalar:phase-search-binary32´
    /// ´test:unit:phase-search-binary32´
    #[test]
    fn phase_search_binary32() -> Result<(), Box<dyn std::error::Error>> {
        check_format::<f32>()
    }

    /// Ordered finite candidates and cumulative failed-child Work in binary64.
    /// # Panics
    /// Panics if degree order, one-below limits or transferred Pi spend changes.
    /// ´claim:scalar:phase-search-binary64´
    /// ´test:unit:phase-search-binary64´
    #[test]
    fn phase_search_binary64() -> Result<(), Box<dyn std::error::Error>> {
        check_format::<f64>()
    }
}
