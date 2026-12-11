// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional native comparisons for a separately checked critical row.

use super::{FIRST_SCHEDULE_QUADRANT, SincosFailure};
use crate::{Enclosure, Scalar};

/// Native classification of one exact critical argument against one support component.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SincosCriticalStatus {
    /// The critical argument is inside the supplied support component.
    Included,
    /// The critical argument is outside the supplied support component.
    Excluded,
    /// Neither inclusion nor exclusion follows from the frozen bounds.
    Unresolved,
}

/// Outward native image of one CAS checked critical row.
///
/// This conditional record grants no original support or Pi authority. Its owner
/// must verify outward import of the exact rational bounds. Every nonzero
/// quarter-turn is irrational and thus unrepresentable in a binary format.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SincosCriticalGuard<P: Scalar> {
    /// Checked exact integer quadrant in the first native schedule.
    quadrant: i8,
    /// Outward native enclosure of the exact critical argument.
    argument: Enclosure<P>,
    /// Absence of the nonzero exact quarter-turn from this binary format.
    unrepresentable: bool,
}

impl<P: Scalar> SincosCriticalGuard<P> {
    /// Freeze one bounded quadrant and its outward critical-argument image.
    ///
    /// A zero quadrant must import as the singleton zero; a nonzero quadrant
    /// must have nondegenerate outward bounds on its irrational argument.
    /// # Errors
    /// Returns `ScheduleLimit` for a quadrant outside the first native schedule
    /// or for bounds inconsistent with the exact quarter-turn identity.
    pub fn new(quadrant: i8, argument: Enclosure<P>) -> Result<Self, SincosFailure> {
        if !(-FIRST_SCHEDULE_QUADRANT..=FIRST_SCHEDULE_QUADRANT).contains(&quadrant) {
            return Err(SincosFailure::ScheduleLimit);
        }
        let lower = argument.lower().get();
        let upper = argument.upper().get();
        if (quadrant == 0 && (lower != P::ZERO || upper != P::ZERO))
            || (quadrant != 0 && lower == upper)
        {
            return Err(SincosFailure::ScheduleLimit);
        }
        Ok(Self {
            quadrant,
            argument,
            unrepresentable: quadrant != 0,
        })
    }

    /// Exact integer quadrant frozen with this conditional native guard.
    #[must_use]
    pub const fn quadrant(&self) -> i8 {
        self.quadrant
    }

    /// Native critical argument bounds, imported outward by a later owner.
    #[must_use]
    pub const fn argument(&self) -> Enclosure<P> {
        self.argument
    }

    /// Whether a checked nonrepresentability premise permits equality on exclusion.
    #[must_use]
    pub const fn unrepresentable(&self) -> bool {
        self.unrepresentable
    }

    /// Classify one closed or open support component without exact runtime replay.
    ///
    /// `lower` and `upper` enclose the original endpoints separately. The owner
    /// authenticates their source and face ownership before this comparison.
    #[must_use]
    pub fn classify(
        &self,
        lower: Enclosure<P>,
        upper: Enclosure<P>,
        lower_closed: bool,
        upper_closed: bool,
    ) -> SincosCriticalStatus {
        let critical_lower = self.argument.lower().get();
        let critical_upper = self.argument.upper().get();
        let lower_exact_contact = !lower_closed
            && lower.lower().get() == critical_lower
            && lower.upper().get() == critical_upper
            && critical_lower == critical_upper;
        let upper_exact_contact = !upper_closed
            && upper.lower().get() == critical_lower
            && upper.upper().get() == critical_upper
            && critical_lower == critical_upper;
        if lower_exact_contact || upper_exact_contact {
            return SincosCriticalStatus::Excluded;
        }
        let before_lower = if self.unrepresentable {
            critical_upper <= lower.lower().get()
        } else {
            critical_upper < lower.lower().get()
        };
        let after_upper = if self.unrepresentable {
            upper.upper().get() <= critical_lower
        } else {
            upper.upper().get() < critical_lower
        };
        if before_lower || after_upper {
            return SincosCriticalStatus::Excluded;
        }
        let lower_inside = lower.upper().get() < critical_lower
            || (lower_closed && lower.upper().get() == critical_lower);
        let upper_inside = critical_upper < upper.lower().get()
            || (upper_closed && critical_upper == upper.lower().get());
        if lower_inside && upper_inside {
            SincosCriticalStatus::Included
        } else {
            SincosCriticalStatus::Unresolved
        }
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::{SincosCriticalGuard, SincosCriticalStatus};
    use crate::{Enclosure, Scalar};

    fn point<P: Scalar>(value: f64) -> Result<Enclosure<P>, Box<dyn std::error::Error>> {
        Ok(Enclosure::new(
            P::from_f64_nearest(value),
            P::from_f64_nearest(value),
        )?)
    }

    pub(in crate::prepared_sincos) fn check<P: Scalar>() -> Result<(), Box<dyn std::error::Error>> {
        let critical = SincosCriticalGuard::new(
            1,
            Enclosure::new(P::from_f64_nearest(1.5), P::from_f64_nearest(1.6))?,
        )?;
        assert!(critical.unrepresentable());
        assert_eq!(
            critical.classify(point(0.0)?, point(2.0)?, true, true),
            SincosCriticalStatus::Included
        );
        assert_eq!(
            critical.classify(point(0.0)?, point(1.4)?, true, true),
            SincosCriticalStatus::Excluded
        );
        assert_eq!(
            critical.classify(point(0.0)?, point(1.5)?, true, true),
            SincosCriticalStatus::Excluded
        );
        assert_eq!(
            critical.classify(point(0.0)?, point(1.55)?, true, true),
            SincosCriticalStatus::Unresolved
        );
        assert_eq!(
            critical.classify(point(1.7)?, point(2.0)?, true, true),
            SincosCriticalStatus::Excluded
        );
        assert_eq!(
            critical.classify(point(1.6)?, point(2.0)?, true, true),
            SincosCriticalStatus::Excluded
        );
        let zero = SincosCriticalGuard::new(0, point::<P>(0.0)?)?;
        assert!(!zero.unrepresentable());
        assert_eq!(
            zero.classify(point(0.0)?, point(1.0)?, true, true),
            SincosCriticalStatus::Included
        );
        assert_eq!(
            zero.classify(point(0.0)?, point(1.0)?, false, true),
            SincosCriticalStatus::Excluded
        );
        assert_eq!(
            zero.classify(point(-1.0)?, point(0.0)?, true, false),
            SincosCriticalStatus::Excluded
        );
        assert_eq!(
            SincosCriticalGuard::new(0, critical.argument()),
            Err(super::SincosFailure::ScheduleLimit)
        );
        assert_eq!(
            SincosCriticalGuard::new(1, point::<P>(1.5)?),
            Err(super::SincosFailure::ScheduleLimit)
        );
        Ok(())
    }
}
