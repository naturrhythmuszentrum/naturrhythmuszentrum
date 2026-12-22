// SPDX-License-Identifier: AGPL-3.0-only
//! Bindings supplies replayed native derivative identities; heap numbers never enter the graph.

use super::StatisticsError;
use crate::{CheckedOperation, Elementwise, OperationError, binding::NativeRecipe};
use nrz_bindings::{
    CheckedSensitivity, Context, Declaration, Descriptor, Evidence, LocalUnaryMember,
    SensitivityError, SensitivityRecipe,
};
use std::rc::Rc;

/// Build one schema-level native proof reused over every homogeneous logical entry.
pub(crate) fn check(
    operation: &CheckedOperation,
) -> Result<Option<Rc<CheckedSensitivity>>, OperationError> {
    if let NativeRecipe::Solve(contract) = &operation.recipe {
        return crate::solve::sensitivity::check(contract).map(Some);
    }
    let NativeRecipe::Kernel(contract) = &operation.recipe else {
        return Ok(None);
    };
    if matches!(
        contract.recipe,
        crate::kernels::contract::Recipe::Quantity(_)
    ) {
        return Err(super::StatisticsError::NonlinearStatistics.into());
    }
    let crate::kernels::contract::Recipe::Elementwise(function) = &contract.recipe else {
        return Ok(None);
    };
    let function = *function;
    let input = operation
        .inputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let output = operation
        .outputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let keys: &[&str] = if function == Elementwise::SquareRoot {
        &["x", "t"]
    } else {
        &["x"]
    };
    let mut builder = Context::with_real_symbols(
        input.shape().declarations().registry().clone(),
        nrz_bindings::Limits::default(),
        keys,
    )
    .map_err(|cause| refusal(SensitivityError::Algebra(cause)))?;
    builder
        .declare(
            "x".into(),
            Declaration::Input {
                descriptor: input.descriptor().clone(),
                nonzero: false,
                evidence: Evidence::default(),
            },
        )
        .map_err(|cause| refusal(cause.into()))?;
    if function == Elementwise::SquareRoot {
        builder
            .declare(
                "t".into(),
                Declaration::Input {
                    descriptor: output.descriptor().clone(),
                    nonzero: false,
                    evidence: Evidence::default(),
                },
            )
            .map_err(|cause| refusal(cause.into()))?;
    }
    let original = builder
        .parse(
            "matrix native derivative",
            match function {
                Elementwise::Square => "x^2",
                Elementwise::Reciprocal => "1/x",
                Elementwise::SquareRoot => "sqrt(x)",
            },
        )
        .map_err(|cause| refusal(cause.into()))?;
    let coordinates = [String::from("x")];
    let limits = nrz_bindings::LimitsOverride::default();
    let checked = match function {
        Elementwise::Square | Elementwise::Reciprocal => builder.check_sensitivity(
            if function == Elementwise::Square {
                SensitivityRecipe::Square
            } else {
                SensitivityRecipe::Reciprocal
            },
            std::slice::from_ref(&original),
            &coordinates,
            &limits,
        ),
        Elementwise::SquareRoot => builder.check_root_sensitivity(
            std::slice::from_ref(&original),
            &coordinates,
            &[String::from("t")],
            &limits,
        ),
    }
    .map_err(refusal)?;
    if checked.inputs() != std::slice::from_ref(input.descriptor())
        || checked.outputs() != std::slice::from_ref(output.descriptor())
    {
        return Err(StatisticsError::Contract.into());
    }
    Ok(Some(Rc::new(checked)))
}
/// Retain the complete bindings/CAS cause without requiring its non-cloneable witness to clone.
fn refusal(cause: SensitivityError) -> OperationError {
    StatisticsError::Sensitivity(Rc::new(cause)).into()
}

/// Build one checked seed for the selected native unary law.
/// # Errors
/// Refuses a mismatched operation or invalid original coordinate context.
pub(crate) fn check_unary_pair(
    operation: &CheckedOperation,
    coordinate: &Descriptor,
    identity_seed: bool,
    member: LocalUnaryMember,
    coordinate_name: &str,
) -> Result<CheckedSensitivity, OperationError> {
    let function = match member {
        LocalUnaryMember::Square => Elementwise::Square,
        LocalUnaryMember::Reciprocal => Elementwise::Reciprocal,
    };
    if !matches!(&operation.recipe, NativeRecipe::Kernel(contract)
        if matches!(&contract.recipe, crate::kernels::contract::Recipe::Elementwise(found) if *found == function))
    {
        return Err(StatisticsError::Contract.into());
    }
    // The existing Square identity entry has its own checked proof path and charges.
    if member == LocalUnaryMember::Square && identity_seed {
        return Rc::try_unwrap(check(operation)?.ok_or(StatisticsError::Contract)?)
            .map_err(|_| StatisticsError::Contract.into());
    }
    let output = operation
        .outputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let builder = unary_pair_context(operation, coordinate, identity_seed)?;
    let (label, syntax, recipe) = match member {
        LocalUnaryMember::Square => ("matrix Square pair", "x^2", SensitivityRecipe::Square),
        LocalUnaryMember::Reciprocal => (
            "matrix Reciprocal pair",
            "1/x",
            SensitivityRecipe::Reciprocal,
        ),
    };
    let original = builder
        .parse(label, syntax)
        .map_err(|cause| refusal(cause.into()))?;
    let proof = builder
        .check_unary_pair(
            recipe,
            &original,
            coordinate_name,
            &nrz_bindings::LimitsOverride::default(),
        )
        .map_err(refusal)?;
    if proof.inputs() != std::slice::from_ref(coordinate)
        || proof.outputs() != std::slice::from_ref(output.descriptor())
    {
        return Err(StatisticsError::Contract.into());
    }
    Ok(proof)
}

/// Build the identical checked declaration context used by the local-chain root.
/// # Errors
/// Refuses an incomplete operation or an invalid source declaration.
pub(crate) fn unary_pair_context(
    operation: &CheckedOperation,
    coordinate: &Descriptor,
    identity_seed: bool,
) -> Result<Context, OperationError> {
    let input = operation
        .inputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let keys: &[&str] = if identity_seed { &["x"] } else { &["x", "s"] };
    let mut builder = Context::with_real_symbols(
        input.shape().declarations().registry().clone(),
        nrz_bindings::Limits::default(),
        keys,
    )
    .map_err(|cause| refusal(SensitivityError::Algebra(cause)))?;
    for (key, descriptor) in [("x", input.descriptor()), ("s", coordinate)]
        .into_iter()
        .take(keys.len())
    {
        builder
            .declare(
                key.into(),
                Declaration::Input {
                    descriptor: descriptor.clone(),
                    nonzero: false,
                    evidence: Evidence::default(),
                },
            )
            .map_err(|cause| refusal(cause.into()))?;
    }
    Ok(builder)
}
