// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded measures for the supplied joint replay and portable transcript.
#![expect(dead_code, reason = "joint replay intake awaits the tariff switch")]

use super::{AT, Authority, Form, Question};
use crate::budget::{Budget, BudgetKind};
use crate::{Cas, Fault};
use std::mem::size_of;

/// Convert a supplied slot count to the ledger width.
fn number(value: usize) -> Result<u64, Fault> {
    u64::try_from(value).map_err(|_| Fault::capacity(BudgetKind::Work, AT))
}

/// Add supplied symbolic extents with Work overflow refusal.
fn sum(left: u64, right: u64) -> Result<u64, Fault> {
    left.checked_add(right)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
}

/// Check one supplied collection against its structural ceiling.
fn length(budget: &Budget, kind: BudgetKind, value: usize) -> Result<u64, Fault> {
    let count = number(value)?;
    budget.check(kind, count, AT)?;
    Ok(count)
}

/// Supplied logical quantities, excluding generated relation and storage bytes.
pub(super) struct JointMeasure {
    /// Original question handle occurrences.
    pub(super) q: u64,
    /// Supplied authority occurrences.
    pub(super) a: u64,
    /// Supplied composition forms.
    pub(super) f: u64,
    /// Logical form index and reference slots.
    pub(super) i: u64,
    /// Supplied premise and authenticated authority transcript bytes.
    pub(super) b: u64,
}

impl JointMeasure {
    /// Checked Work remaining after the entry unit and charged authentication.
    pub(super) fn remainder(&self) -> Result<u64, Fault> {
        [self.q, self.a, self.f, self.i, self.b]
            .into_iter()
            .try_fold(0, sum)
    }

    /// Debit the complete remaining tariff atomically.
    pub(super) fn debit_remainder(&self, budget: &mut Budget) -> Result<(), Fault> {
        budget.work(self.remainder()?, AT)
    }
}

/// Pay entry, then bound and measure supplied joint input without replay.
#[expect(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    reason = "the five tariff symbols follow the settled formula"
)]
pub(super) fn typed(
    cas: &Cas,
    question: &Question,
    authorities: &[Authority<'_>],
    forms: &[Form],
    budget: &mut Budget,
) -> Result<JointMeasure, Fault> {
    budget.work(1, AT)?;
    let f = length(budget, BudgetKind::ProofNodes, forms.len())?;
    let a = length(budget, BudgetKind::ProofNodes, authorities.len())?;
    let mut q = 1_u64;
    for count in [
        question.variables.len(),
        question.constraints.len(),
        question.predicates.len(),
        question.denominators.len(),
        question.queries.len(),
    ] {
        q = sum(q, length(budget, BudgetKind::MatrixEntries, count)?)?;
    }
    q = sum(q, u64::from(question.solve_problem.is_some()))?;
    q = sum(q, u64::from(question.solve_domain.is_some()))?;
    budget.check(BudgetKind::ProofNodes, q, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        size_of::<JointMeasure>() as u64,
        AT,
    )?;
    let mut i = 0_u64;
    let mut b = 0_u64;
    for authority in authorities {
        let bytes = match authority {
            Authority::SourceSubstitution(receipt) => {
                receipt.authenticated_transcript_byte_len(cas, budget)?
            }
            Authority::ScaleBand { root, .. } => {
                root.authenticated_transcript_byte_len(cas, budget)?
            }
            Authority::ScaleInterval { source, .. } => {
                source.authenticated_transcript_byte_len(cas, budget)?
            }
            Authority::SolveTransport { witness, .. }
            | Authority::FamilyCoverage { witness, .. }
            | Authority::SolveMembership { witness, .. }
            | Authority::EmptyCoverage(witness) => {
                cas.checked(witness.proof(), budget)?;
                number(witness.exported_byte_len())?
            }
        };
        budget.check(BudgetKind::WitnessBytes, bytes, AT)?;
        b = sum(b, bytes)?;
    }
    for (ordinal, form) in forms.iter().enumerate() {
        let before = number(ordinal)?;
        let child = |index: u32| -> Result<(), Fault> {
            if u64::from(index) >= before {
                return Err(super::invalid());
            }
            Ok(())
        };
        let authority = |index: u32| -> Result<(), Fault> {
            if u64::from(index) >= a {
                return Err(super::invalid());
            }
            Ok(())
        };
        match form {
            Form::Leaf {
                authority: cited,
                premise,
                variables,
                constraints,
                ..
            } => {
                authority(*cited)?;
                let v = length(budget, BudgetKind::MatrixEntries, variables.len())?;
                let c = length(budget, BudgetKind::MatrixEntries, constraints.len())?;
                i = sum(i, sum(1, sum(v, c)?)?)?;
                let bytes = length(budget, BudgetKind::WitnessBytes, premise.len())?;
                b = sum(b, bytes)?;
            }
            Form::Restriction { child: cited, .. } => {
                child(*cited)?;
                i = sum(i, 2)?;
            }
            Form::ChangeOfCoordinates {
                child: cited,
                forward,
                reverse,
                theorem,
                ..
            } => {
                child(*cited)?;
                if let Some(index) = theorem {
                    authority(*index)?;
                }
                let fw = length(budget, BudgetKind::MatrixEntries, forward.len())?;
                let rv = length(budget, BudgetKind::MatrixEntries, reverse.len())?;
                i = sum(i, sum(1 + u64::from(theorem.is_some()), sum(fw, rv)?)?)?;
            }
            Form::CoveredUnion {
                children, coverage, ..
            } => {
                let n = length(budget, BudgetKind::MatrixEntries, children.len())?;
                for cited in children {
                    child(*cited)?;
                }
                if let Some(index) = coverage {
                    authority(*index)?;
                }
                i = sum(i, sum(n, u64::from(coverage.is_some()))?)?;
            }
            Form::Join {
                left,
                right,
                omitted,
                residuals,
                shared,
                ..
            } => {
                child(*left)?;
                child(*right)?;
                let o = length(budget, BudgetKind::MatrixEntries, omitted.len())?;
                let r = length(budget, BudgetKind::MatrixEntries, residuals.len())?;
                let s = length(budget, BudgetKind::MatrixEntries, shared.len())?;
                i = sum(
                    i,
                    sum(
                        2,
                        sum(
                            sum(o, r)?,
                            s.checked_mul(2)
                                .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
                        )?,
                    )?,
                )?;
            }
        }
    }
    Ok(JointMeasure { q, a, f, i, b })
}

/// Pay the portable entry and its checked supplied byte count before decoding.
pub(super) fn portable(certificate: &[u8], budget: &mut Budget) -> Result<u64, Fault> {
    budget.work(1, AT)?;
    let w = length(budget, BudgetKind::WitnessBytes, certificate.len())?;
    let _total = sum(1, w)?;
    budget.work(w, AT)?;
    Ok(w)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;

    /// Checked symbolic slots preserve repeated input occurrences.
    #[test]
    fn joint_remainder_counts_every_supplied_slot() {
        let measure = JointMeasure {
            q: 8,
            a: 2,
            f: 3,
            i: 9,
            b: 12,
        };
        assert_eq!(measure.remainder(), Ok(34));
        let overflow = JointMeasure {
            q: u64::MAX,
            a: 1,
            f: 0,
            i: 0,
            b: 0,
        };
        assert!(overflow.remainder().is_err());
    }

    /// An oversized supplied header refuses under its own ceiling.
    #[test]
    fn oversized_header_names_its_ceiling() -> Result<(), Fault> {
        let budget = Budget::new(Limits {
            proof_nodes: 1,
            ..Limits::default()
        })?;
        assert!(
            length(&budget, BudgetKind::ProofNodes, 2).is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::ProofNodes,
                    ..
                }
            ))
        );
        Ok(())
    }

    /// Portable intake pays its entry and bytes without inspecting contents.
    #[test]
    fn portable_intake_has_exact_and_one_below_work() -> Result<(), Fault> {
        let input = [0_u8; 3];
        let mut measured = Budget::new(Limits::default())?;
        measured.work(7, AT)?;
        assert_eq!(portable(&input, &mut measured)?, 3);
        let exact = measured.usage().work;
        let mut at_limit = Budget::new(Limits {
            work: exact,
            ..Limits::default()
        })?;
        at_limit.work(7, AT)?;
        assert_eq!(portable(&input, &mut at_limit)?, 3);
        let mut below = Budget::new(Limits {
            work: exact - 1,
            ..Limits::default()
        })?;
        below.work(7, AT)?;
        assert!(portable(&input, &mut below).is_err());
        Ok(())
    }
}
