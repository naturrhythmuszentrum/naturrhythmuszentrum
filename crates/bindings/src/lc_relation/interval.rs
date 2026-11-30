// SPDX-License-Identifier: AGPL-3.0-only
//! Exact finite or unbounded deterministic support; no floating infinity or probability.

use super::{AT, LcRelationError, ordered, storage};
use crate::{Budget, ExactConstant};

/// Closed exact support, intersected with the relation's original physical domain.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LcInterval {
    /// Included finite lower bound, or a mathematical negative unbounded endpoint.
    lower: Option<ExactConstant>,
    /// Included finite upper bound, or a mathematical positive unbounded endpoint.
    upper: Option<ExactConstant>,
}

impl LcInterval {
    /// Admit ordered exact endpoints; absent bounds remain absent.
    /// # Errors
    /// Refuses false or unproved finite endpoint order and exhausted caller resources.
    pub fn new(
        lower: Option<ExactConstant>,
        upper: Option<ExactConstant>,
        budget: &mut Budget,
    ) -> Result<Self, LcRelationError> {
        budget.work(1, AT)?;
        Self::new_prepaid(lower, upper, budget)
    }

    /// Finish a constructor whose entry unit was paid before cloning an exact value.
    fn new_prepaid(
        lower: Option<ExactConstant>,
        upper: Option<ExactConstant>,
        budget: &mut Budget,
    ) -> Result<Self, LcRelationError> {
        let result = Self { lower, upper };
        storage::retained(result.bytes(), budget)?;
        if let Some((lower, upper)) = result.lower.as_ref().zip(result.upper.as_ref())
            && !ordered(lower, upper, budget)?
        {
            return Err(LcRelationError::UnprovedOrder);
        }
        Ok(result)
    }

    /// An exact value is a singleton support, including exact irrational constants.
    /// # Errors
    /// Refuses exhausted caller resources.
    pub fn exact(value: ExactConstant, budget: &mut Budget) -> Result<Self, LcRelationError> {
        budget.work(1, AT)?;
        Self::new_prepaid(Some(value.clone()), Some(value), budget)
    }

    /// No declared deterministic bounds; the relation's physical domain still applies.
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            lower: None,
            upper: None,
        }
    }

    /// Included lower endpoint; `None` is a mathematical unbounded endpoint.
    #[must_use]
    pub const fn lower(&self) -> Option<&ExactConstant> {
        self.lower.as_ref()
    }

    /// Included upper endpoint; `None` is a mathematical unbounded endpoint.
    #[must_use]
    pub const fn upper(&self) -> Option<&ExactConstant> {
        self.upper.as_ref()
    }

    /// Check a proposed exact coordinate without interpreting a failed check as emptiness.
    pub(super) fn contains(
        &self,
        value: &ExactConstant,
        budget: &mut Budget,
    ) -> Result<bool, LcRelationError> {
        budget.work(1, AT)?;
        if let Some(lower) = &self.lower
            && !ordered(lower, value, budget)?
        {
            return Ok(false);
        }
        if let Some(upper) = &self.upper
            && !ordered(value, upper, budget)?
        {
            return Ok(false);
        }
        Ok(true)
    }

    /// Conservative exact endpoint ownership, including shared constant graph envelopes.
    pub(super) fn bytes(&self) -> u64 {
        self.lower
            .iter()
            .chain(&self.upper)
            .fold(128_u64, |bytes, value| {
                bytes.saturating_add(storage::constant(value))
            })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use nrz_cas::{FaultKind, Rational, limits::Limits};

    /// Zero-Work refusal and late spend for the exact interval constructor.
    /// ´test:unit:lc-interval-exact-entry-work´
    #[test]
    fn lc_interval_exact_entry_work() -> Result<(), Box<dyn std::error::Error>> {
        let value = ExactConstant::from(Rational::from_ratio(
            1,
            3,
            &mut Budget::new(Limits::default())?,
        )?);
        let mut zero = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        let fault = LcInterval::exact(value.clone(), &mut zero).expect_err("entry Work");
        assert!(matches!(
            fault,
            LcRelationError::Algebra(nrz_cas::Fault {
                kind: FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::Work,
                    ..
                },
                ..
            })
        ));
        assert_eq!(zero.usage().work, 0);
        let mut late = Budget::new(Limits {
            work: 1,
            output_bytes: 0,
            ..Limits::default()
        })?;
        let fault = LcInterval::exact(value, &mut late).expect_err("output refusal");
        assert!(matches!(
            fault,
            LcRelationError::Algebra(nrz_cas::Fault {
                kind: FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::OutputBytes,
                    ..
                },
                ..
            })
        ));
        assert_eq!(late.usage().work, 1);
        Ok(())
    }
}
