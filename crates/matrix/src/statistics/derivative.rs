// SPDX-License-Identifier: AGPL-3.0-only
//! Bindings supplies replayed native derivative identities; heap numbers never enter the graph.

use super::StatisticsError;
use crate::{CheckedOperation, Elementwise, OperationError, binding::NativeRecipe};
use nrz_bindings::{
    CheckedSensitivity, Context, Declaration, Descriptor, Evidence, SensitivityError,
    SensitivityRecipe,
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

/// Build the host Square pair's checked seed from its checked member operation.
/// # Errors
/// Refuses a non-Square operation or an invalid original fixed-coordinate proof.
pub(crate) fn check_square_pair(
    operation: &CheckedOperation,
    coordinate: &Descriptor,
    identity_seed: bool,
) -> Result<Rc<CheckedSensitivity>, OperationError> {
    if !matches!(&operation.recipe, NativeRecipe::Kernel(contract)
        if matches!(&contract.recipe, crate::kernels::contract::Recipe::Elementwise(Elementwise::Square)))
    {
        return Err(StatisticsError::Contract.into());
    }
    if identity_seed {
        return check(operation)?.ok_or_else(|| StatisticsError::Contract.into());
    }
    let input = operation
        .inputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let output = operation
        .outputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let mut builder = Context::with_real_symbols(
        input.shape().declarations().registry().clone(),
        nrz_bindings::Limits::default(),
        &["x", "s"],
    )
    .map_err(|cause| refusal(SensitivityError::Algebra(cause)))?;
    for (key, descriptor) in [("x", input.descriptor()), ("s", coordinate)] {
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
    let original = builder
        .parse("matrix Square pair", "x^2")
        .map_err(|cause| refusal(cause.into()))?;
    let proof = builder
        .check_square_pair(&original, "s", &nrz_bindings::LimitsOverride::default())
        .map_err(refusal)?;
    if proof.inputs() != std::slice::from_ref(coordinate)
        || proof.outputs() != std::slice::from_ref(output.descriptor())
    {
        return Err(StatisticsError::Contract.into());
    }
    Ok(Rc::new(proof))
}

/// Prove the complete original power behind one more checked unary Square.
/// # Errors
/// Refuses a substituted member, original descriptor or unfinished exact proof.
pub(crate) fn check_square_power(
    operation: &CheckedOperation,
    original: &nrz_bindings::QuantitySymbol,
    coordinate: &nrz_bindings::QuantitySymbol,
    power: i64,
) -> Result<Rc<CheckedSensitivity>, OperationError> {
    if !matches!(&operation.recipe, NativeRecipe::Kernel(contract)
        if matches!(&contract.recipe, crate::kernels::contract::Recipe::Elementwise(Elementwise::Square)))
    {
        return Err(StatisticsError::Contract.into());
    }
    let input = operation
        .inputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let output = operation
        .outputs()
        .first()
        .ok_or(StatisticsError::Contract)?;
    let keys: &[&str] = if original == coordinate {
        &["x"]
    } else {
        &["x", "s"]
    };
    let mut builder = Context::with_real_symbols(
        input.shape().declarations().registry().clone(),
        nrz_bindings::Limits::default(),
        keys,
    )
    .map_err(|cause| refusal(SensitivityError::Algebra(cause)))?;
    for (key, descriptor) in [("x", original.descriptor()), ("s", coordinate.descriptor())]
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
    let expression = builder
        .parse("matrix continued Square pair", &format!("x^({power})"))
        .map_err(|cause| refusal(cause.into()))?;
    let checked = builder
        .check_square_power(
            &expression,
            if original == coordinate { "x" } else { "s" },
            power,
            &nrz_bindings::LimitsOverride::default(),
        )
        .map_err(refusal)?;
    if checked.inputs() != std::slice::from_ref(coordinate.descriptor())
        || checked.outputs() != std::slice::from_ref(output.descriptor())
    {
        return Err(StatisticsError::Contract.into());
    }
    Ok(Rc::new(checked))
}
