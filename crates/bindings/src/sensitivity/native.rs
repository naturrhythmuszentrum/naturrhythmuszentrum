// SPDX-License-Identifier: AGPL-3.0-only
//! Native original admission and coefficient identities; this is not another algebra.

use std::collections::{BTreeMap, BTreeSet};

use nrz_cas::limits::LimitsOverride;
use nrz_cas::source::OriginalForm;
use nrz_cas::syntax::Operator;
use nrz_cas::{Handle, Rational};

use super::graph::Graph;
use super::{
    CheckedSensitivity, JacobianEntry, JacobianEvidence, SensitivityEntry, SensitivityError,
    SensitivityKernel, SensitivityObligation, SensitivityRecipe,
};
use crate::{CheckedDeclarations, CheckedExpression, Context, Declaration, PairingWitness};

impl Context {
    /// Check native square or reciprocal originals and consume their semantic owner.
    ///
    /// Rows follow `originals`; columns follow distinct `coordinates`. Every original
    /// must be a square, negative first power or literal-one quotient of one listed
    /// input. All declarations are checked first, including unused bodies. Input
    /// measures are retained; coherent output derivatives include their exact scales.
    /// Reciprocal premises remain unresolved numerical obligations even if an input
    /// declaration already claims to be nonzero.
    ///
    /// # Errors
    /// Refuses invalid originals, missing/duplicate/discrete coordinates, other recipes,
    /// conditional or unfinished CAS outcomes, mismatched witnesses and finite limits.
    pub fn check_sensitivity(
        self,
        recipe: SensitivityRecipe,
        originals: &[OriginalForm],
        coordinates: &[String],
        limits: &LimitsOverride,
    ) -> Result<CheckedSensitivity, SensitivityError> {
        let checks = self.check_all()?;
        if !matches!(
            recipe,
            SensitivityRecipe::Square | SensitivityRecipe::Reciprocal
        ) {
            return Err(SensitivityError::UnsupportedRecipe);
        }
        let inputs = coordinate_checks(&self, &checks, coordinates)?;
        let checked = originals
            .iter()
            .map(|original| self.check(original))
            .collect::<Result<Vec<_>, _>>()?;
        let lowered = lower(&self, recipe, checked, coordinates, &inputs, limits, false)?;
        Ok(assemble(
            self,
            checks,
            recipe,
            coordinates,
            &inputs,
            lowered,
        ))
    }

    /// Check one Square of the differentiated coordinate or of an independent fixed input.
    /// # Errors
    /// Refuses other original operators, invalid coordinate declarations and unfinished proof.
    pub fn check_square_pair(
        self,
        original: &OriginalForm,
        coordinate: &str,
        limits: &LimitsOverride,
    ) -> Result<CheckedSensitivity, SensitivityError> {
        let checks = self.check_all()?;
        let coordinates = [coordinate.to_owned()];
        let inputs = coordinate_checks(&self, &checks, &coordinates)?;
        let checked = vec![self.check(original)?];
        let lowered = lower(
            &self,
            SensitivityRecipe::Square,
            checked,
            &coordinates,
            &inputs,
            limits,
            true,
        )?;
        Ok(assemble(
            self,
            checks,
            SensitivityRecipe::Square,
            &coordinates,
            &inputs,
            lowered,
        ))
    }

    /// Check the exact original power produced by repeated unary Squares.
    ///
    /// The caller still authenticates every published intermediate occupation;
    /// this witness proves the complete derivative at the original coordinate.
    /// # Errors
    /// Refuses another expression, coordinate, descriptor or unfinished graph proof.
    pub fn check_square_power(
        self,
        original: &OriginalForm,
        coordinate: &str,
        exponent: i64,
        limits: &LimitsOverride,
    ) -> Result<CheckedSensitivity, SensitivityError> {
        if exponent < 4 || exponent & (exponent - 1) != 0 {
            return Err(SensitivityError::UnsupportedRecipe);
        }
        let checks = self.check_all()?;
        let coordinates = [coordinate.to_owned()];
        let inputs = coordinate_checks(&self, &checks, &coordinates)?;
        let checked = self.check(original)?;
        let mut graph = Graph::new(&self, limits)?;
        graph.extent(1, 1)?;
        let syntax = &checked.original().syntax;
        let operands = graph.cas.operands(syntax, &mut graph.budget)?;
        let (operator, _) = graph.cas.expression(syntax, &mut graph.budget)?;
        let [operand] = operands.as_slice() else {
            return Err(SensitivityError::UnsupportedRecipe);
        };
        if operator != &Operator::IntegerPower(exponent) {
            return Err(SensitivityError::UnsupportedRecipe);
        }
        let (Operator::Free(key), _) = graph.cas.expression(operand, &mut graph.budget)? else {
            return Err(SensitivityError::UnsupportedRecipe);
        };
        let active = key == coordinate;
        if !active && !matches!(self.declarations.get(key), Some(Declaration::Input { .. })) {
            return Err(SensitivityError::Coordinates);
        }
        let witness = graph.jacobian(std::slice::from_ref(&checked), &coordinates)?;
        let cells = super::replay::jacobian_cells(
            &mut graph,
            &witness,
            std::slice::from_ref(&checked),
            &coordinates,
        )?;
        let expected = if active {
            let value = Rational::from_ratio(exponent, 1, &mut graph.budget)?;
            let factor = graph.constant(value)?;
            let power = graph.term(
                Operator::IntegerPower(exponent - 1),
                std::slice::from_ref(operand),
            )?;
            let derivative = graph.term(Operator::Mul, &[factor, power])?;
            let scale =
                graph.constant(inputs[0].descriptor().measure().rational_scale()?.clone())?;
            graph.term(Operator::Mul, &[derivative, scale])?
        } else {
            graph.constant(Rational::zero())?
        };
        let expression = cells.first().ok_or(SensitivityError::WitnessMismatch)?;
        let identity = graph.equal(expression, &expected)?;
        let pairing =
            PairingWitness::sensitivity(&checked.descriptor().coherent(), inputs[0].descriptor())?;
        let entry = SensitivityEntry {
            pairing: pairing.clone(),
            kernel: if active {
                SensitivityKernel::QuantityIntegerPower { exponent }
            } else {
                SensitivityKernel::Zero
            },
        };
        let proof = (
            JacobianEvidence {
                originals: vec![checked],
                coordinates: coordinates.to_vec(),
                witnesses: vec![witness],
                work: graph.work,
                entries: vec![JacobianEntry {
                    expression: expression.clone(),
                    witness_index: 0,
                    pairing,
                    identity,
                }],
            },
            vec![entry],
            Vec::new(),
        );
        drop(graph);
        Ok(assemble(
            self,
            checks,
            SensitivityRecipe::QuantityIntegerPower { exponent },
            &coordinates,
            &inputs,
            proof,
        ))
    }
}

/// Keep the native Square and general sensitivity result assembly in one place.
fn assemble(
    context: Context,
    checks: BTreeMap<String, CheckedExpression>,
    recipe: SensitivityRecipe,
    coordinates: &[String],
    inputs: &[CheckedExpression],
    (jacobian, entries, obligations): (
        JacobianEvidence,
        Vec<SensitivityEntry>,
        Vec<SensitivityObligation>,
    ),
) -> CheckedSensitivity {
    let outputs = jacobian
        .originals
        .iter()
        .map(|original| original.descriptor().coherent())
        .collect();
    CheckedSensitivity {
        declarations: CheckedDeclarations::new(context, checks),
        recipe,
        coordinates: coordinates.to_vec(),
        originals: jacobian.originals.clone(),
        auxiliary: Vec::new(),
        inputs: inputs
            .iter()
            .map(|input| input.descriptor().clone())
            .collect(),
        outputs,
        jacobian,
        entries,
        obligations,
    }
}

/// Only independent continuous inputs can name differential coordinates.
pub(crate) fn coordinate_checks(
    builder: &Context,
    checks: &BTreeMap<String, CheckedExpression>,
    coordinates: &[String],
) -> Result<Vec<CheckedExpression>, SensitivityError> {
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for name in coordinates {
        if !seen.insert(name)
            || !matches!(
                builder.declarations.get(name),
                Some(Declaration::Input { .. })
            )
        {
            return Err(SensitivityError::Coordinates);
        }
        let checked = checks.get(name).ok_or(SensitivityError::Coordinates)?;
        PairingWitness::sensitivity(checked.descriptor(), checked.descriptor())?;
        result.push(checked.clone());
    }
    if result.is_empty() {
        return Err(SensitivityError::Coordinates);
    }
    Ok(result)
}

/// Construct and inspect the symbolic Jacobian before selecting any final kernel cells.
fn lower(
    builder: &Context,
    recipe: SensitivityRecipe,
    originals: Vec<CheckedExpression>,
    coordinates: &[String],
    inputs: &[CheckedExpression],
    limits: &LimitsOverride,
    allow_fixed: bool,
) -> Result<
    (
        JacobianEvidence,
        Vec<SensitivityEntry>,
        Vec<SensitivityObligation>,
    ),
    SensitivityError,
> {
    let mut graph = Graph::new(builder, limits)?;
    graph.extent(originals.len(), coordinates.len())?;
    let selected = originals
        .iter()
        .map(|original| {
            select(
                &mut graph,
                builder,
                recipe,
                original,
                coordinates,
                allow_fixed,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let obligations = premises(&mut graph, recipe, &selected, inputs)?;
    let witness = graph.jacobian(&originals, coordinates)?;
    let cells = super::replay::jacobian_cells(&mut graph, &witness, &originals, coordinates)?;
    let (derivatives, entries) =
        lower_entries(&mut graph, recipe, &originals, inputs, &selected, &cells)?;
    Ok((
        JacobianEvidence {
            originals,
            coordinates: coordinates.to_vec(),
            witnesses: vec![witness],
            work: graph.work,
            entries: derivatives,
        },
        entries,
        obligations,
    ))
}

/// Bind every coefficient identity and formal descriptor to its exact row and column.
fn lower_entries(
    graph: &mut Graph<'_>,
    recipe: SensitivityRecipe,
    originals: &[CheckedExpression],
    inputs: &[CheckedExpression],
    selected: &[Option<usize>],
    cells: &[Handle],
) -> Result<(Vec<JacobianEntry>, Vec<SensitivityEntry>), SensitivityError> {
    let mut entries = Vec::new();
    let mut derivatives = Vec::new();
    for (column, input) in inputs.iter().enumerate() {
        for (row, original) in originals.iter().enumerate() {
            let active = selected.get(row).copied().flatten() == Some(column);
            let expected = coefficient(graph, recipe, input, active)?;
            let cell = cells
                .get(derivatives.len())
                .ok_or(SensitivityError::WitnessMismatch)?;
            let identity = graph.equal(cell, &expected)?;
            let pairing =
                PairingWitness::sensitivity(&original.descriptor().coherent(), input.descriptor())?;
            derivatives.push(JacobianEntry {
                expression: cell.clone(),
                witness_index: 0,
                pairing: pairing.clone(),
                identity,
            });
            entries.push(SensitivityEntry {
                pairing,
                kernel: kernel(recipe, column, active)?,
            });
        }
    }
    Ok((derivatives, entries))
}

/// Inspect exactly the original native syntax, never a cancellation or normalized substitute.
fn select(
    graph: &mut Graph<'_>,
    builder: &Context,
    recipe: SensitivityRecipe,
    original: &CheckedExpression,
    coordinates: &[String],
    allow_fixed: bool,
) -> Result<Option<usize>, SensitivityError> {
    let syntax = &original.original().syntax;
    let operands = graph.cas.operands(syntax, &mut graph.budget)?;
    let (operator, _) = graph.cas.expression(syntax, &mut graph.budget)?;
    let operand = match (recipe, operator, operands.as_slice()) {
        (SensitivityRecipe::Square, Operator::IntegerPower(2), [input])
        | (SensitivityRecipe::Reciprocal, Operator::IntegerPower(-1), [input]) => input,
        (SensitivityRecipe::Reciprocal, Operator::Div, [numerator, input])
            if graph.cas.expression(numerator, &mut graph.budget)?.0
                == &Operator::Rational(Rational::one()) =>
        {
            input
        }
        _ => return Err(SensitivityError::UnsupportedRecipe),
    };
    let (Operator::Free(key), _) = graph.cas.expression(operand, &mut graph.budget)? else {
        return Err(SensitivityError::UnsupportedRecipe);
    };
    match coordinates.iter().position(|coordinate| coordinate == key) {
        Some(index) => Ok(Some(index)),
        None if allow_fixed
            && recipe == SensitivityRecipe::Square
            && matches!(
                builder.declarations.get(key),
                Some(Declaration::Input { .. })
            ) =>
        {
            Ok(None)
        }
        None => Err(SensitivityError::Coordinates),
    }
}

/// Symbolic nonzero hypotheses are independent of caller-supplied physical input claims.
fn premises(
    graph: &mut Graph<'_>,
    recipe: SensitivityRecipe,
    selected: &[Option<usize>],
    inputs: &[CheckedExpression],
) -> Result<Vec<SensitivityObligation>, SensitivityError> {
    if recipe == SensitivityRecipe::Square {
        return Ok(Vec::new());
    }
    let unique = selected.iter().copied().flatten().collect::<BTreeSet<_>>();
    let mut terms = Vec::new();
    let mut obligations = Vec::new();
    for coordinate in unique {
        let input = inputs
            .get(coordinate)
            .ok_or(SensitivityError::Coordinates)?;
        terms.push((coordinate, input.original().syntax.clone()));
        obligations.push(SensitivityObligation::Nonzero { coordinate });
    }
    graph.nonzero_context(&terms)?;
    Ok(obligations)
}

/// The fixed derivative formula includes the input measure's exact chain-rule factor.
pub(crate) fn coefficient(
    graph: &mut Graph<'_>,
    recipe: SensitivityRecipe,
    input: &CheckedExpression,
    active: bool,
) -> Result<Handle, SensitivityError> {
    if !active {
        return graph.constant(Rational::zero());
    }
    let scale = graph.constant(input.descriptor().measure().rational_scale()?.clone())?;
    let coherent = input.coordinates.clone();
    match recipe {
        SensitivityRecipe::Square => {
            let two = graph.constant(crate::exact::ratio(2, 1)?)?;
            let doubled = graph.term(Operator::Mul, &[two, coherent])?;
            graph.term(Operator::Mul, &[doubled, scale])
        }
        SensitivityRecipe::PositiveRoot
        | SensitivityRecipe::QuantityProduct
        | SensitivityRecipe::QuantityQuotient
        | SensitivityRecipe::QuantityIntegerPower { .. }
        | SensitivityRecipe::QuantityPositiveRoot
        | SensitivityRecipe::Solve { .. } => Err(SensitivityError::UnsupportedRecipe),
        SensitivityRecipe::Reciprocal => {
            let square = graph.term(Operator::Mul, &[coherent.clone(), coherent])?;
            let negative = graph.term(Operator::Neg, &[scale])?;
            graph.term(Operator::Div, &[negative, square])
        }
    }
}

/// Associate the tested formula with its closed numerical instruction.
const fn kernel(
    recipe: SensitivityRecipe,
    coordinate: usize,
    active: bool,
) -> Result<SensitivityKernel, SensitivityError> {
    if !active {
        return Ok(SensitivityKernel::Zero);
    }
    match recipe {
        SensitivityRecipe::Square => Ok(SensitivityKernel::Square { coordinate }),
        SensitivityRecipe::Reciprocal => Ok(SensitivityKernel::Reciprocal { coordinate }),
        SensitivityRecipe::PositiveRoot
        | SensitivityRecipe::QuantityProduct
        | SensitivityRecipe::QuantityQuotient
        | SensitivityRecipe::QuantityIntegerPower { .. }
        | SensitivityRecipe::QuantityPositiveRoot
        | SensitivityRecipe::Solve { .. } => Err(SensitivityError::UnsupportedRecipe),
    }
}
