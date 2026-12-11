// SPDX-License-Identifier: AGPL-3.0-only
//! Sealed comparison of an independently held waveform source inventory.

use super::{AT, LcWaveformBinding, LcWaveformDeclaration, LcWaveformRole, WaveformData};
use crate::{AdmissionError, CheckedExpression};
use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::{Cas, syntax::Operator};
use std::rc::Rc;

/// Physical declaration identity and conditional source bindings, without symbol access.
///
/// This token certifies comparison with the declaration's retained bindings. It
/// does not certify source feasibility, a waveform equation, or a live input.
///
/// ```compile_fail,E0599
/// use nrz_bindings::LcWaveformDeclarationToken;
/// fn escape(token: LcWaveformDeclarationToken) { let _ = token.symbols(); }
/// ```
///
/// ```compile_fail,E0423
/// use nrz_bindings::LcWaveformDeclarationToken;
/// fn forge() { let _ = LcWaveformDeclarationToken(0); }
/// ```
#[derive(Debug)]
pub struct LcWaveformDeclarationToken(Rc<WaveformData>);

impl LcWaveformDeclarationToken {
    /// Check the three original initial-state leaves against one waveform instance.
    ///
    /// This compares physical positions and exact declaration keys. It does not
    /// establish the LC initial-state equation or a live numerical reading.
    /// # Errors
    /// Refuses another declaration, missing or ambiguous bound positions, changed
    /// original expressions, or exhausted request-derived Work.
    pub fn check_phase_pair(
        &self,
        declaration: &LcWaveformDeclaration,
        cas: &Cas,
        voltage: &CheckedExpression,
        ratio: &CheckedExpression,
        current: &CheckedExpression,
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        let count =
            u64::try_from(self.0.positions.len()).map_err(|_| AdmissionError::ResourceLimit)?;
        let rows =
            u64::try_from(self.0.bindings.len()).map_err(|_| AdmissionError::ResourceLimit)?;
        let work = 1_u64
            .checked_add(count)
            .and_then(|n| n.checked_add(rows.checked_mul(3)?))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(work, AT)?;
        if !Rc::ptr_eq(&self.0, &declaration.0) {
            return Err(AdmissionError::ValueMismatch);
        }
        let requested = [
            (LcWaveformRole::InitialVoltage, voltage),
            (LcWaveformRole::ElementRatio, ratio),
            (LcWaveformRole::InitialCurrent, current),
        ];
        let mut instance = None;
        for (role, expression) in requested {
            let (operator, _) = cas.expression(&expression.original().syntax, budget)?;
            let Operator::Free(key) = operator else {
                return Err(AdmissionError::ValueMismatch);
            };
            let mut found = None;
            for binding in &self.0.bindings {
                let occurrence = &self.0.occurrences[binding.occurrence];
                let position = &self.0.positions[occurrence.position];
                if position.role != role {
                    continue;
                }
                let matches = binding.original_key.as_deref() == Some(key.as_str())
                    && binding.snapshot.as_ref() == Some(expression.snapshot_id())
                    && position.descriptor == *expression.descriptor()
                    && position.source == Some(occurrence.source);
                if !matches || found.replace(position.instance).is_some() {
                    return Err(AdmissionError::ValueMismatch);
                }
            }
            let matched = found.ok_or(AdmissionError::ValueMismatch)?;
            if instance.is_some_and(|prior| prior != matched) {
                return Err(AdmissionError::ValueMismatch);
            }
            instance = Some(matched);
        }
        Ok(())
    }

    /// Compare borrowed source rows against the original question and retain its owner.
    /// # Errors
    /// Refuses a substituted, reordered or incomplete source inventory or exhausted Work.
    pub fn admit(
        declaration: &LcWaveformDeclaration,
        expected: &[LcWaveformBinding],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        compare(&declaration.0, expected, budget)?;
        budget.check(BudgetKind::OutputBytes, size_of::<Self>() as u64, AT)?;
        Ok(Self(Rc::clone(&declaration.0)))
    }

    /// Compare a separately retained original question and complete bound inventory.
    /// # Errors
    /// Refuses another declaration allocation, changed source or exhausted Work.
    pub fn check_originals(
        &self,
        expected_declaration: &LcWaveformDeclaration,
        expected: &[LcWaveformBinding],
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        if !Rc::ptr_eq(&self.0, &expected_declaration.0) {
            budget.work(1, AT)?;
            return Err(AdmissionError::ValueMismatch);
        }
        compare(&self.0, expected, budget)
    }

    /// Check one independently supplied position row without exporting retained symbols.
    /// # Errors
    /// Refuses a foreign declaration, missing row or different exact source/companion.
    pub fn check_binding(
        &self,
        expected_declaration: &LcWaveformDeclaration,
        expected: &LcWaveformBinding,
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        let work = 1_u64
            .checked_add(
                u64::try_from(self.0.bindings.len()).map_err(|_| AdmissionError::ResourceLimit)?,
            )
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(work, AT)?;
        if !Rc::ptr_eq(&self.0, &expected_declaration.0) {
            return Err(AdmissionError::ValueMismatch);
        }
        let index = self
            .0
            .bindings
            .binary_search_by_key(&expected.occurrence, |row| row.occurrence)
            .map_err(|_| AdmissionError::ValueMismatch)?;
        same_binding(&self.0.bindings[index], expected)
    }

    /// Share the immutable owner through a funded retention/release edge.
    /// # Errors
    /// Refuses exhausted caller Work or output bytes.
    pub fn share(&self, budget: &mut Budget) -> Result<Self, AdmissionError> {
        budget.work(3, AT)?;
        budget.check(BudgetKind::OutputBytes, size_of::<Self>() as u64, AT)?;
        Ok(Self(Rc::clone(&self.0)))
    }

    /// Check exact owner identity, never structural equality of questions.
    /// # Errors
    /// Refuses a different declaration or exhausted Work.
    pub fn check_same(&self, expected: &Self, budget: &mut Budget) -> Result<(), AdmissionError> {
        budget.work(1, AT)?;
        if Rc::ptr_eq(&self.0, &expected.0) {
            Ok(())
        } else {
            Err(AdmissionError::ValueMismatch)
        }
    }
}

/// One full request-local comparison tariff and exact ordered source check.
fn compare(
    original: &WaveformData,
    expected: &[LcWaveformBinding],
    budget: &mut Budget,
) -> Result<(), AdmissionError> {
    let counts = [
        original.positions.len(),
        original.occurrences.len(),
        original.embeddings.len(),
        expected.len(),
    ];
    for count in counts {
        budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
    }
    // Comparison retains no new rows or owner edges.
    let work = counts
        .into_iter()
        .try_fold(1_u64, |sum, count| {
            sum.checked_add(u64::try_from(count).ok()?)
        })
        .and_then(|sum| sum.checked_add(super::key_bytes(expected).ok()?))
        .ok_or(AdmissionError::ResourceLimit)?;
    budget.work(work, AT)?;
    if original.bindings.len() != expected.len() {
        return Err(AdmissionError::ValueMismatch);
    }
    for (retained, offered) in original.bindings.iter().zip(expected) {
        same_binding(retained, offered)?;
    }
    Ok(())
}

/// Compare all physical and exact symbol edges without numerical-value matching.
fn same_binding(
    retained: &LcWaveformBinding,
    expected: &LcWaveformBinding,
) -> Result<(), AdmissionError> {
    let identity = retained.occurrence == expected.occurrence
        && retained.selection == expected.selection
        && retained.snapshot == expected.snapshot
        && retained.original_key == expected.original_key
        && retained.conversion == expected.conversion;
    if !identity || retained.symbols.value() != expected.symbols.value() {
        return Err(AdmissionError::ValueMismatch);
    }
    if retained.symbols.bound() != expected.symbols.bound()
        || retained.symbols.error() != expected.symbols.error()
    {
        return Err(AdmissionError::CompanionMismatch);
    }
    Ok(())
}
