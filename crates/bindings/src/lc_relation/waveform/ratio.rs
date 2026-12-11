// SPDX-License-Identifier: AGPL-3.0-only
//! Exact element ratio uses the same original L and C as the retained root.

use super::{AT, LcWaveformDeclaration, LcWaveformRole};
use crate::{AdmissionError, ExactConstant, LcQuantity};
use nrz_cas::limits::Budget;

/// A checked fragment of the R=sqrt(L/C) law, never whole-question feasibility.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LcWaveformRatioCheck {
    /// Exact root-supplied L and C derive this positive R; every supplied R constraint agrees.
    Exact(ExactConstant),
    /// The exact root-derived R is excluded by a supplied R constraint or positive domain.
    Empty,
    /// An element or supplied R remains uncertain; its original equality is retained.
    Unresolved,
}

impl LcWaveformDeclaration {
    /// Check the exact element-ratio fragment against retained original constraints.
    ///
    /// This does not materialize a numerical R leaf or decide other LC constraints.
    /// A derived leaf still needs its checked result binding and live source evidence.
    /// # Errors
    /// Preserves exact arithmetic and conversion refusals on the caller ledger.
    pub fn check_element_ratio(
        &self,
        budget: &mut Budget,
    ) -> Result<LcWaveformRatioCheck, AdmissionError> {
        budget.work(1, AT)?;
        let l = exact_root(self, LcQuantity::Inductance, budget)?;
        let c = exact_root(self, LcQuantity::Capacitance, budget)?;
        let (l, c) = match (l, c) {
            (RootValue::Exact(l), RootValue::Exact(c)) => (l, c),
            (RootValue::Empty, _) | (_, RootValue::Empty) => {
                return Ok(LcWaveformRatioCheck::Empty);
            }
            _ => return Ok(LcWaveformRatioCheck::Unresolved),
        };
        if l.is_zero()
            || c.is_zero()
            || l.negated(budget)?.positive().is_some()
            || c.negated(budget)?.positive().is_some()
        {
            return Ok(LcWaveformRatioCheck::Empty);
        }
        if l.positive().is_none() || c.positive().is_none() {
            return Ok(LcWaveformRatioCheck::Unresolved);
        }
        let quotient = l.div(&c, budget)?;
        let Some(positive) = quotient.positive() else {
            return Ok(LcWaveformRatioCheck::Unresolved);
        };
        let derived = positive.sqrt(budget)?;
        let mut uncertain = false;
        for occurrence in self.occurrences() {
            budget.work(1, AT)?;
            let position = self
                .positions()
                .get(occurrence.position)
                .ok_or(AdmissionError::ValueMismatch)?;
            if position.role() != LcWaveformRole::ElementRatio {
                continue;
            }
            let coherent = LcQuantity::AmplitudeRatio.descriptor()?;
            let source_coordinate = coherent
                .conversion_to(position.descriptor())?
                .apply_exact(&derived)?;
            let lower = occurrence.support.lower();
            let upper = occurrence.support.upper();
            if lower.is_none() || upper.is_none() {
                uncertain = true;
            }
            if let Some(lower) = lower {
                let delta = source_coordinate.sub(lower, budget)?;
                if !delta.is_zero() && delta.positive().is_none() {
                    if delta.negated(budget)?.positive().is_some() {
                        return Ok(LcWaveformRatioCheck::Empty);
                    }
                    uncertain = true;
                }
            }
            if let Some(upper) = upper {
                let delta = upper.sub(&source_coordinate, budget)?;
                if !delta.is_zero() && delta.positive().is_none() {
                    if delta.negated(budget)?.positive().is_some() {
                        return Ok(LcWaveformRatioCheck::Empty);
                    }
                    uncertain = true;
                }
            }
            if let Some((lower, upper)) = lower.zip(upper) {
                let exact = lower.structurally_equal(upper, budget)?;
                uncertain |= !exact;
            }
        }
        Ok(if uncertain {
            LcWaveformRatioCheck::Unresolved
        } else {
            LcWaveformRatioCheck::Exact(derived)
        })
    }
}

/// An exact original coordinate, a checked conflict, or an unresolved support.
enum RootValue {
    /// One exact value agreed by every supplied occurrence.
    Exact(ExactConstant),
    /// Contradictory exact supplied occurrences.
    Empty,
    /// No exact supplied value or at least one non-exact support.
    Unresolved,
}

/// Read all root occurrences of one quantity without selecting a convenient marginal.
fn exact_root(
    declaration: &LcWaveformDeclaration,
    quantity: LcQuantity,
    budget: &mut Budget,
) -> Result<RootValue, AdmissionError> {
    let mut exact: Option<ExactConstant> = None;
    let mut uncertain = false;
    for input in declaration.root().inputs() {
        budget.work(1, AT)?;
        if input.quantity() != quantity {
            continue;
        }
        let Some((lower, upper)) = input.interval().lower().zip(input.interval().upper()) else {
            uncertain = true;
            continue;
        };
        if !lower.structurally_equal(upper, budget)? {
            uncertain = true;
            continue;
        }
        if let Some(previous) = &exact {
            let difference = previous.sub(lower, budget)?;
            if !difference.is_zero() {
                let proved_difference = difference.positive().is_some()
                    || difference.negated(budget)?.positive().is_some();
                if proved_difference {
                    return Ok(RootValue::Empty);
                }
                uncertain = true;
            }
        } else {
            exact = Some(lower.clone());
        }
    }
    Ok(match (exact, uncertain) {
        (Some(value), false) => RootValue::Exact(value),
        _ => RootValue::Unresolved,
    })
}
