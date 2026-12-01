// SPDX-License-Identifier: AGPL-3.0-only
//! Sealed local proof identity retains the complete canonical map key and all original guards.

use super::{NativeRecipe, OperationError};
use crate::{CheckedOperation, RegionContract};
use nrz_scalar::LiteralLimits;
use std::rc::Rc;

/// The closed recipe's conservative numerical phase charge includes all coefficient imports.
pub(super) fn work(operation: &CheckedOperation) -> Result<u64, OperationError> {
    let NativeRecipe::Reciprocal { kernel, .. } = &operation.recipe else {
        return Err(crate::HeapError::MissingBinding.into());
    };
    u64::try_from(kernel.work).map_err(|_| OperationError::ResourceLimit)
}

/// Immutable proof handles authenticate the canonical key without rescanning its retained bytes.
pub(super) fn same_operation(
    left: &CheckedOperation,
    right: &CheckedOperation,
) -> Result<bool, OperationError> {
    let (Some(first), Some(second)) = (left.reciprocal_map(), right.reciprocal_map()) else {
        return Ok(false);
    };
    if left.revision() != right.revision()
        || literals(left)? != literals(right)?
        || first.witness().proof() != second.witness().proof()
        || first.original().expression() != second.original().expression()
        || first.image().expression() != second.image().expression()
    {
        return Ok(false);
    }
    Ok(contracts(&left.inputs, &right.inputs) && contracts(&left.outputs, &right.outputs))
}

/// Import policy is an explicit part of the arithmetic model, even when decoded bits agree.
fn literals(operation: &CheckedOperation) -> Result<LiteralLimits, OperationError> {
    let NativeRecipe::Reciprocal { kernel, .. } = &operation.recipe else {
        return Err(crate::KernelError::Contract.into());
    };
    let crate::kernels::contract::Recipe::PositiveReciprocal(schedule) = &kernel.recipe else {
        return Err(crate::KernelError::Contract.into());
    };
    Ok(schedule.literals)
}

/// Shared frozen contracts compare in constant time; independent snapshots compare every entry.
fn contracts(left: &Rc<[RegionContract]>, right: &Rc<[RegionContract]>) -> bool {
    if Rc::ptr_eq(left, right) {
        return true;
    }
    if left.len() != right.len() {
        return false;
    }
    for (left, right) in left.iter().zip(right.iter()) {
        let first = left.shape();
        let second = right.shape();
        if left.descriptor() != right.descriptor()
            || first.declarations().id() != second.declarations().id()
            || first.domain() != second.domain()
            || first.codomain() != second.codomain()
            || first.extent() != second.extent()
            || !entries(first.entries(), second.entries())
            || first.structure_scope() != second.structure_scope()
            || first.recipe() != second.recipe()
        {
            return false;
        }
    }
    true
}

/// Original syntax and its frozen semantic snapshot determine each sealed entry interpretation.
fn entries(left: &[crate::EntryContract], right: &[crate::EntryContract]) -> bool {
    left.len() == right.len()
        && left.iter().zip(right).all(|(left, right)| {
            let evidence = match (left.checked_expression(), right.checked_expression()) {
                (Some(first), Some(second)) => {
                    first.snapshot_id() == second.snapshot_id()
                        && first.original().syntax == second.original().syntax
                        && first.original().root == second.original().root
                }
                (None, None) => true,
                _ => false,
            };
            evidence
                && left.pairing() == right.pairing()
                && left.scalar_descriptor() == right.scalar_descriptor()
                && left.conversion() == right.conversion()
                && left.is_zero() == right.is_zero()
                && left.original() == right.original()
        })
}

#[cfg(test)]
mod tests {
    use super::same_operation;
    use crate::{ExecutionLimits, Extent, reading_testing::TestResult};

    /// A retained candidate with the same sealed map cannot pass a changed contract extent.
    /// ´test:unit:invariant-key-rejects-contract-extent´
    #[test]
    fn invariant_key_rejects_contract_extent() -> TestResult {
        let (prepared, map) = crate::reciprocal_testing::proved()?;
        let operation =
            crate::reciprocal_testing::draft(&prepared, &map)?.check(ExecutionLimits::default())?;
        let mut candidate = operation.clone();
        let mut inputs = candidate.inputs.to_vec();
        inputs[0].shape.extent = Extent::new(1, 2)?;
        candidate.inputs = inputs.into();
        assert!(!same_operation(&operation, &candidate)?);
        Ok(())
    }
}
