// SPDX-License-Identifier: AGPL-3.0-only
//! Exact equation, metrics and all stored source copies precede numerical access.

use super::super::{AT, PhasorError, PhasorOperand};
use crate::{Heap, HeapError, LcImpedancePublication, PublishedLcImpedance};
use nrz_bindings::{
    Budget,
    readings::{PhasorResidualTransfer, PhasorSolveDefinition, algebra::limits::BudgetKind},
};
use nrz_scalar::{LiteralLimits, Scalar};
use std::rc::Rc;

/// Complete prescribed LC solve, including both physical metrics and all source versions.
#[derive(Clone, Debug)]
pub struct PhasorSolve<P: Scalar>(Rc<Plan<P>>);

/// Checked current equation whose original impedance output has not been published yet.
#[derive(Clone, Debug)]
pub struct PhasorSolveDeclaration<P: Scalar>(Rc<Declared<P>>);

/// Original current inputs and producer edge retained before impedance publication.
#[derive(Debug)]
struct Declared<P: Scalar> {
    /// The one impedance producer accepted during attachment.
    impedance: LcImpedancePublication<P>,
    /// Prescribed current equation and residual transport.
    transfer: PhasorResidualTransfer,
    /// Original voltage whole reading and all stored copies.
    voltage: PhasorOperand<P>,
    /// Bounded literal import for the later numerical solve.
    literals: LiteralLimits,
    /// Scoped retained declaration allowance.
    bytes: u64,
}

impl<P: Scalar> PhasorSolveDeclaration<P> {
    /// Check the original equation and voltage before its impedance value exists.
    /// # Errors
    /// Refuses a foreign impedance equation, voltage meaning or caller allowance.
    pub fn new(
        impedance: LcImpedancePublication<P>,
        transfer: PhasorResidualTransfer,
        voltage: PhasorOperand<P>,
        literals: LiteralLimits,
        budget: &mut Budget,
    ) -> Result<Self, PhasorError> {
        budget.work(1, AT)?;
        if !transfer
            .definition()
            .shares_allocation(impedance.definition().impedance().equation())
        {
            return Err(PhasorError::Identity);
        }
        let expected = transfer.definition().voltage();
        let actual = voltage.whole().adapter().representation();
        crate::binding::adapters::reading_work(actual.reading(), budget)
            .map_err(crate::LiveBindingError::from)?;
        if actual.reading() != expected.reading()
            || actual.reconstruction() != expected.reconstruction()
        {
            return Err(PhasorError::Identity);
        }
        let bytes =
            u64::try_from(size_of::<Declared<P>>()).map_err(|_| HeapError::ExtentOverflow)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self(Rc::new(Declared {
            impedance,
            transfer,
            voltage,
            literals,
            bytes,
        })))
    }

    /// Original exact equation and complete current output meaning.
    #[must_use]
    pub fn definition(&self) -> &PhasorSolveDefinition {
        self.0.transfer.definition()
    }

    /// Original impedance producer whose output alone can attach.
    #[must_use]
    pub fn impedance(&self) -> &LcImpedancePublication<P> {
        &self.0.impedance
    }

    /// Original live voltage and all of its stored copies.
    #[must_use]
    pub fn voltage(&self) -> &PhasorOperand<P> {
        &self.0.voltage
    }

    /// Scoped retained declaration shell.
    #[must_use]
    pub fn retained_payload_bytes(&self) -> u64 {
        self.0.bytes
    }

    /// Attach only the output of the declared original-expression impedance producer.
    /// # Errors
    /// Refuses a substituted or incomplete output group and preserves caller Work.
    pub fn attach(
        &self,
        produced: &PublishedLcImpedance<P>,
        budget: &mut Budget,
    ) -> Result<PhasorSolve<P>, PhasorError> {
        budget.work(1, AT)?;
        if !produced.declared_by(&self.0.impedance) {
            return Err(PhasorError::Identity);
        }
        let readings = produced.readings().bindings();
        let [whole, first, second, third, fourth] = readings else {
            return Err(PhasorError::Identity);
        };
        let impedance = PhasorOperand::new(
            whole.clone(),
            [first.clone(), second.clone(), third.clone(), fourth.clone()],
            budget,
        )?;
        PhasorSolve::new(
            self.0.transfer.clone(),
            [impedance, self.0.voltage.clone()],
            self.0.literals,
            budget,
        )
    }
}

/// Shared immutable execution inventory.
#[derive(Debug)]
struct Plan<P: Scalar> {
    /// Original equation and exact residual transport.
    transfer: PhasorResidualTransfer,
    /// Impedance then declared voltage, each with all four stored copies.
    operands: [PhasorOperand<P>; 2],
    /// Bounded exact reference import policy.
    literals: LiteralLimits,
    /// Retained evidence allowance beside numerical scratch.
    bytes: u64,
}

impl<P: Scalar> PhasorSolve<P> {
    /// Match both actual source representations against the prescribed original equation.
    /// # Errors
    /// Refuses substituted selections, contexts, operands and exhausted cumulative resources.
    pub fn new(
        transfer: PhasorResidualTransfer,
        operands: [PhasorOperand<P>; 2],
        literals: LiteralLimits,
        budget: &mut Budget,
    ) -> Result<Self, PhasorError> {
        let definition = transfer.definition();
        for (operand, expected) in operands
            .iter()
            .zip([definition.impedance(), definition.voltage()])
        {
            let actual = operand.whole().adapter().representation();
            crate::binding::adapters::reading_work(actual.reading(), budget)
                .map_err(crate::LiveBindingError::from)?;
            let reading = actual.reading() == expected.reading();
            let reconstruction = actual.reconstruction() == expected.reconstruction();
            if !reading || !reconstruction {
                return Err(PhasorError::Identity);
            }
        }
        let mut bytes = transfer
            .retained_payload_bytes()
            .checked_add(4096)
            .ok_or(HeapError::ExtentOverflow)?;
        for operand in &operands {
            for copy in operand.copies() {
                budget.work(1, AT)?;
                let proof = u64::try_from(
                    copy.adapter()
                        .representation()
                        .witness()
                        .exported_byte_len(),
                )
                .map_err(|_| HeapError::ExtentOverflow)?;
                bytes = bytes
                    .checked_add(proof.checked_mul(8).ok_or(HeapError::ExtentOverflow)?)
                    .ok_or(HeapError::ExtentOverflow)?;
            }
        }
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self(Rc::new(Plan {
            transfer,
            operands,
            literals,
            bytes,
        })))
    }
    /// Original exact equation and complete current result slot.
    #[must_use]
    pub fn definition(&self) -> &PhasorSolveDefinition {
        self.0.transfer.definition()
    }
    /// The named residual metric and both immutable reference definitions.
    #[must_use]
    pub fn transfer(&self) -> &PhasorResidualTransfer {
        &self.0.transfer
    }
    /// All original impedance and voltage copies, with their independent numerical errors.
    #[must_use]
    pub fn operands(&self) -> &[PhasorOperand<P>; 2] {
        &self.0.operands
    }
    /// Complete retained metadata allowance charged beside every execution.
    #[must_use]
    pub fn retained_payload_bytes(&self) -> u64 {
        self.0.bytes
    }
    /// Bounded scalar import policy.
    pub(super) fn literals(&self) -> LiteralLimits {
        self.0.literals
    }
}

impl<P: Scalar + 'static> PhasorSolve<P> {
    /// Revalidate every whole family, copy and companion, including equal-value mutations.
    pub(super) fn validate(&self, heap: &Heap) -> Result<(), PhasorError> {
        for operand in self.operands() {
            heap.validate_reading(operand.whole())?;
            for copy in operand.copies() {
                heap.validate_reading(copy)?;
            }
        }
        Ok(())
    }
}
