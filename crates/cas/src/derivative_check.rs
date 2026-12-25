// SPDX-License-Identifier: AGPL-3.0-only
//! Scalar derivative and ordered Jacobian schemas, independent of a producer.

use std::collections::BTreeSet;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, State, size};
use crate::model::{AtomicSort, Branch, Field, Operator, Sort};
use crate::rule::Primitive;
use crate::rule_check::{TermReader, binary_in, literal_in, mismatch, premise, scalar, unary_in};
use crate::scalar_model::{CheckedStep, ProofStep, Relation};

/// One already checked ordered premise, addressed without fixing its storage form.
pub(crate) struct DerivativePremise<'a, N> {
    /// Checked relation of this premise.
    pub(crate) relation: &'a Relation,
    /// Original operand node.
    pub(crate) left: &'a N,
    /// Derivative node.
    pub(crate) right: &'a N,
}

/// Read ordered premises in their checked order.
pub(crate) trait DerivativePremises<N> {
    /// Number of cited premises.
    fn len(&self) -> usize;
    /// One checked premise, or a refusal for an invalid citation.
    fn get(&self, position: usize) -> Result<DerivativePremise<'_, N>, Fault>;
}

/// Existing ordered proof indices and their already checked predecessors.
struct IndexedPremises<'a> {
    /// Application whose premise order is being checked.
    step: &'a ProofStep,
    /// Strictly earlier checked applications.
    earlier: &'a [CheckedStep],
}

impl DerivativePremises<LogicalId> for IndexedPremises<'_> {
    fn len(&self) -> usize {
        self.step.premises.len()
    }

    fn get(&self, position: usize) -> Result<DerivativePremise<'_, LogicalId>, Fault> {
        let previous = premise(self.step, self.earlier, position)?;
        Ok(DerivativePremise {
            relation: &previous.relation,
            left: &previous.left,
            right: &previous.right,
        })
    }
}

/// Match each cited derivative to its corresponding operand.
pub(crate) fn ordered_derivatives<R: TermReader, P: DerivativePremises<R::Node>>(
    reader: &R,
    left: R::Node,
    relation: &Relation,
    premises: &P,
    budget: &mut Budget,
) -> Result<Vec<R::Node>, Fault> {
    let term = reader.term(left, budget)?;
    if premises.len() != term.operands.len() {
        return Err(mismatch());
    }
    let mut derivatives = Vec::new();
    derivatives
        .try_reserve_exact(term.operands.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (position, child) in term.operands.iter().enumerate() {
        let previous = premises.get(position)?;
        if previous.relation != relation || previous.left != child {
            return Err(mismatch());
        }
        derivatives.push(previous.right.clone());
    }
    Ok(derivatives)
}

/// Derivative-checking location.
const AT: Location = Location::new("derivative schema");

/// Validate a declared real scalar variable before accepting derivative relations.
pub(crate) fn variable(
    state: &State,
    context: LogicalId,
    key: &str,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let environment = &state.context(context, budget)?.environment;
    let selected = crate::header::declaration_index(&environment.declarations, key, budget, AT)?
        .and_then(|index| environment.declarations.get(index));
    if environment.field != Field::Real
        || selected.is_none_or(|declaration| {
            declaration.sort != Sort::Value(AtomicSort::Scalar(Field::Real))
        })
    {
        return Err(Fault::invalid(InvalidCode::UnsupportedFragment, AT));
    }
    Ok(())
}

/// Check derivative endpoints and all ordered child premises.
pub(crate) fn check(
    cas: &Cas,
    step: &ProofStep,
    earlier: &[CheckedStep],
    context: LogicalId,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let left = cas.checked(&step.left, budget)?;
    let right = cas.checked(&step.right, budget)?;
    if step.primitive == Primitive::Jacobian {
        return jacobian(&cas.state, step, earlier, context, left, right, budget);
    }
    let Relation::Derivative { variable: key } = &step.relation else {
        return Err(mismatch());
    };
    variable(&cas.state, context, key, budget)?;
    scalar(&cas.state, context, left, budget)?;
    if !cas.state.expression(left, budget)?.scope.is_empty() {
        return Err(mismatch());
    }
    let valid = if step.primitive == Primitive::DerivativeTransport {
        if step.premises.len() != 2 {
            return Err(mismatch());
        }
        let derivative = premise(step, earlier, 0)?;
        let equality = premise(step, earlier, 1)?;
        derivative.relation == step.relation
            && equality.relation == Relation::EqualOnDomain
            && derivative.left == left
            && derivative.right == equality.left
            && equality.right == right
    } else {
        let derivatives = ordered_derivatives(
            &cas.state,
            left,
            &step.relation,
            &IndexedPremises { step, earlier },
            budget,
        )?;
        formula(
            &cas.state,
            step.primitive,
            &left,
            right,
            key,
            &derivatives,
            budget,
        )?
    };
    if valid { Ok(()) } else { Err(mismatch()) }
}

/// Reconstruct the exact right-hand-side shape of one elementary derivative.
pub(crate) fn formula<R: TermReader>(
    state: &R,
    primitive: Primitive,
    left: &R::Node,
    right: R::Node,
    variable: &str,
    derivatives: &[R::Node],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let term = state.term((*left).clone(), budget)?;
    let derivative = |position: usize| derivatives.get(position).cloned().ok_or_else(mismatch);
    let operand = |position: usize| term.operands.get(position).cloned().ok_or_else(mismatch);
    match (primitive, term.operator) {
        (Primitive::DifferentiateConstant, Operator::Rational(_) | Operator::Constant(_)) => {
            literal_in(state, right, 0, budget)
        }
        (Primitive::DifferentiateVariable, Operator::Free(key)) => {
            literal_in(state, right, i64::from(key == variable), budget)
        }
        (Primitive::DifferentiateNeg, Operator::Neg) => {
            Ok(unary_in(state, right, &Operator::Neg, budget)? == derivative(0)?)
        }
        (Primitive::DifferentiateAdd, Operator::Add)
        | (Primitive::DifferentiateSub, Operator::Sub) => {
            Ok(binary_in(state, right, term.operator, budget)? == (derivative(0)?, derivative(1)?))
        }
        (Primitive::DifferentiateProduct, Operator::Mul) => {
            let (a, b) = binary_in(state, right, &Operator::Add, budget)?;
            Ok(
                binary_in(state, a, &Operator::Mul, budget)? == (derivative(0)?, operand(1)?)
                    && binary_in(state, b, &Operator::Mul, budget)?
                        == (operand(0)?, derivative(1)?),
            )
        }
        (Primitive::DifferentiateQuotient, Operator::Div) => {
            let (numerator, denominator) = binary_in(state, right, &Operator::Div, budget)?;
            let (a, b) = binary_in(state, numerator, &Operator::Sub, budget)?;
            Ok(
                binary_in(state, a, &Operator::Mul, budget)? == (derivative(0)?, operand(1)?)
                    && binary_in(state, b, &Operator::Mul, budget)?
                        == (operand(0)?, derivative(1)?)
                    && unary_in(state, denominator, &Operator::IntegerPower(2), budget)?
                        == operand(1)?,
            )
        }
        (Primitive::ChainStep, Operator::Div) => {
            if !literal_in(state, operand(0)?, 1, budget)?
                || !literal_in(state, derivative(0)?, 0, budget)?
            {
                return Ok(false);
            }
            let (local, incoming) = binary_in(state, right, &Operator::Mul, budget)?;
            if incoming != derivative(1)? {
                return Ok(false);
            }
            let square = unary_in(state, local, &Operator::Neg, budget)?;
            Ok(&unary_in(state, square, &Operator::IntegerPower(2), budget)? == left)
        }
        (Primitive::DifferentiatePower, Operator::IntegerPower(exponent)) => power(
            state,
            &operand(0)?,
            &derivative(0)?,
            right,
            *exponent,
            budget,
        ),
        (Primitive::DifferentiateSquareRoot, Operator::GeneralPower(Branch::StrictReal)) => {
            let exponent = operand(1)?;
            let exponent_term = state.term(exponent, budget)?;
            if !matches!(exponent_term.operator, Operator::Rational(value) if value.is_half())
                || !literal_in(state, derivative(1)?, 0, budget)?
            {
                return Ok(false);
            }
            let (partial, incoming) = binary_in(state, right, &Operator::Mul, budget)?;
            let (one, twice) = binary_in(state, partial, &Operator::Div, budget)?;
            let (two, root) = binary_in(state, twice, &Operator::Mul, budget)?;
            Ok(literal_in(state, one, 1, budget)?
                && literal_in(state, two, 2, budget)?
                && root == *left
                && incoming == derivative(0)?)
        }
        _ => Err(mismatch()),
    }
}

/// The zero and one cases preserve strict domains without manufacturing a zero power.
fn power<R: TermReader>(
    state: &R,
    base: &R::Node,
    derivative: &R::Node,
    right: R::Node,
    exponent: i64,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    match exponent {
        0 => literal_in(state, right, 0, budget),
        1 => Ok(&right == derivative),
        _ => {
            let previous = exponent
                .checked_sub(1)
                .ok_or_else(|| Fault::capacity(BudgetKind::DecimalExponent, AT))?;
            let (coefficient_power, actual_derivative) =
                binary_in(state, right, &Operator::Mul, budget)?;
            let (coefficient, power) = binary_in(state, coefficient_power, &Operator::Mul, budget)?;
            Ok(&actual_derivative == derivative
                && literal_in(state, coefficient, exponent, budget)?
                && &unary_in(state, power, &Operator::IntegerPower(previous), budget)? == base)
        }
    }
}

/// Assemble a row-major Jacobian from one independent derivative proof per cell.
fn jacobian(
    state: &State,
    step: &ProofStep,
    earlier: &[CheckedStep],
    context: LogicalId,
    left: LogicalId,
    right: LogicalId,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let Relation::Jacobian { variables } = &step.relation else {
        return Err(mismatch());
    };
    let input = state.expression(left, budget)?;
    let output = state.expression(right, budget)?;
    if state.context(context, budget)?.environment.field != Field::Real
        || !matches!(
            input.sort,
            Sort::Value(AtomicSort::Matrix {
                field: Field::Real,
                ..
            })
        )
        || !matches!(
            output.sort,
            Sort::Value(AtomicSort::Matrix {
                field: Field::Real,
                ..
            })
        )
    {
        return Err(mismatch());
    }
    let Operator::Matrix { rows, columns: 1 } = input.operator else {
        return Err(mismatch());
    };
    let columns = u32::try_from(variables.len()).map_err(|_| mismatch())?;
    if output.operator != (Operator::Matrix { rows, columns }) {
        return Err(mismatch());
    }
    let entries = u64::from(rows)
        .checked_mul(u64::from(columns))
        .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
    budget.check(BudgetKind::MatrixEntries, entries, AT)?;
    if size(step.premises.len(), AT)? != entries {
        return Err(mismatch());
    }
    let mut unique = BTreeSet::new();
    for key in variables {
        variable(state, context, key, budget)?;
        let name_bytes = budget.limits().name_bytes;
        budget.work_lazy(
            || {
                size(unique.len(), AT)?
                    .checked_add(1)
                    .and_then(|n| n.checked_mul(name_bytes))
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
            },
            AT,
        )?;
        if !unique.insert(key) {
            return Err(mismatch());
        }
    }
    for (row, input) in input.operands.iter().enumerate() {
        for (column, key) in variables.iter().enumerate() {
            budget.work_lazy(
                || {
                    size(key.len(), AT)?
                        .checked_add(1)
                        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
                },
                AT,
            )?;
            let position = row
                .checked_mul(variables.len())
                .and_then(|n| n.checked_add(column))
                .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
            let previous = premise(step, earlier, position)?;
            if previous.relation
                != (Relation::Derivative {
                    variable: key.clone(),
                })
                || previous.left != *input
                || Some(&previous.right) != output.operands.get(position)
            {
                return Err(mismatch());
            }
        }
    }
    Ok(())
}
