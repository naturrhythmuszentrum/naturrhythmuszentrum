// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded derivative production; all formulas remain untrusted until kernel replay.
//!
//! # Generated derivatives and Jacobians
//!
//! Differentiation uses an explicit postorder stack and memoizes by expression, context and ordered variable key. It proposes constant, variable, negation, sum, difference, product, quotient, fixed-integer-power, strict-real half-power, sine, cosine, exponential, positive logarithm, sigmoid and tanh formulas. Formulas in the finite coefficient fragment use checked simplification and derivative transport; any formula containing a root stays raw and retains its guards. Composite denominators retain factored syntax when coefficient expansion would introduce additional unknown guards. Zero and negative powers retain nonzero conditions; exponent one avoids a new zero power. Regular opaque calls use the qualified first partial. Ineligible calls and other unimplemented forms produce an unresolved blocker naming the pending logical expression. No whole Jacobian is emitted until all ordered partials check. Shared expressions reuse proof work while the requested row and variable order remain explicit.
//!
//! The three-output pendulum fixture checks a three-by-eight Jacobian, the shared final two columns and exact nominal coefficients. Its simultaneous operating-point substitutions are also applied to original domain judgments with the equality-instantiation schema. Independent hand formulas give the nonzero cells pi², -(621/625)pi² and -(1242/625)pi². Neither those symbolic derivatives nor their substitutions infer a covariance model or physical validity.

use std::collections::BTreeMap;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, FaultKind, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, size};
use crate::model::{AtomicSort, Branch, Extent, Field, Operator, Sort};
use crate::producer::{Plan, integer, step, term};
use crate::rule::Primitive;
use crate::scalar_model::Relation;

/// Automatic calculus location.
const AT: Location = Location::new("derivative generation");

/// Shared, context-sensitive partial derivatives with their untrusted proof positions.
#[derive(Default)]
pub(crate) struct Deriver {
    /// Steps are pruned to the final requested relation before checking.
    pub(crate) plan: Plan,
    /// Complete context, term and variable identities; syntax alone carries no assumptions.
    memo: BTreeMap<(LogicalId, LogicalId, String), (LogicalId, u32)>,
}

impl Deriver {
    /// Build a scalar derivative by an explicit postorder traversal.
    pub(crate) fn derive(
        &mut self,
        cas: &mut Cas,
        context: LogicalId,
        root: LogicalId,
        variable: &str,
        budget: &mut Budget,
    ) -> Result<(LogicalId, u32), Fault> {
        crate::derivative_check::variable(&cas.state, context, variable, budget)?;
        let mut pending = vec![(root, false)];
        while let Some((id, expanded)) = pending.pop() {
            self.charge(variable, budget)?;
            let key = (context, id, variable.to_owned());
            if self.memo.contains_key(&key) {
                continue;
            }
            let expression = cas.state.expression(id, budget)?;
            crate::rule_check::scalar(&cas.state, context, id, budget)?;
            let primitive = primitive(&expression.operator).map_err(|mut fault| {
                fault.location.logical_id = Some(id.serial);
                fault
            })?;
            budget.check(BudgetKind::Depth, expression.depth, AT)?;
            if primitive == Primitive::DifferentiateOpaque {
                let (output, proof) = self.opaque(cas, context, id, variable, budget)?;
                self.memo.insert(key, (output, proof));
                continue;
            }
            if !expanded {
                pending
                    .try_reserve(
                        expression
                            .operands
                            .len()
                            .checked_add(1)
                            .ok_or_else(|| Fault::capacity(BudgetKind::Vertices, AT))?,
                    )
                    .map_err(|_| Fault::allocation(AT))?;
                pending.push((id, true));
                pending.extend(
                    expression
                        .operands
                        .iter()
                        .rev()
                        .map(|child| (*child, false)),
                );
                continue;
            }
            let children = expression.operands.clone();
            let mut derivatives = Vec::new();
            let mut premises = Vec::new();
            derivatives
                .try_reserve_exact(children.len())
                .map_err(|_| Fault::allocation(AT))?;
            premises
                .try_reserve_exact(children.len())
                .map_err(|_| Fault::allocation(AT))?;
            for child in children {
                self.charge(variable, budget)?;
                let (value, proof) = self
                    .memo
                    .get(&(context, child, variable.to_owned()))
                    .copied()
                    .ok_or_else(pending_derivative)?;
                derivatives.push(value);
                premises.push(proof);
            }
            let raw = proposed_formula(cas, id, variable, &derivatives, budget)?;
            let relation = Relation::Derivative {
                variable: variable.to_owned(),
            };
            if primitive.unary_chain() {
                premises = projections(&premises)?;
            }
            let scale = primitive == Primitive::DifferentiateProduct
                && is_scaled_call(&self.plan, &premises, cas, &derivatives, budget)?;
            let proposal = step(cas, primitive, relation.clone(), id, raw, premises);
            let proof = self.plan.push(proposal, budget)?;
            if scale {
                let reduced = crate::opaque::scaled(cas, &mut self.plan, proof, raw, budget)?;
                self.memo.insert(key, reduced);
                continue;
            }
            // A standalone rational equality cannot cite the native positive
            // projection. Keep the reciprocal attached to its checked sign.
            if primitive == Primitive::DifferentiateLog {
                self.memo.insert(key, (raw, proof));
                continue;
            }
            let (result, proof) = match crate::polynomial::normalize_derivative(cas, raw, budget) {
                Ok(result) => (
                    result,
                    self.transport(cas, result, relation, proof, budget)?,
                ),
                // A root lies outside the coefficient fragment; its checked raw formula stays.
                Err(Fault {
                    kind: FaultKind::Invalid(InvalidCode::UnsupportedFragment),
                    ..
                }) => (raw, proof),
                Err(fault) => return Err(fault),
            };
            self.memo.insert(key, (result, proof));
        }
        self.charge(variable, budget)?;
        self.memo
            .get(&(context, root, variable.to_owned()))
            .copied()
            .ok_or_else(pending_derivative)
    }

    /// Keep a regular call atomic even when its argument tuple is shared.
    fn opaque(
        &mut self,
        cas: &mut Cas,
        context: LogicalId,
        id: LogicalId,
        variable: &str,
        budget: &mut Budget,
    ) -> Result<(LogicalId, u32), Fault> {
        match crate::opaque::assumption(cas, &cas.handle(context), id, variable, budget) {
            Ok(Some(_)) => {}
            Ok(None)
            | Err(Fault {
                kind: FaultKind::Invalid(InvalidCode::Rule),
                ..
            }) => {
                let mut fault = pending_derivative();
                fault.location.logical_id = Some(id.serial);
                return Err(fault);
            }
            Err(fault) => return Err(fault),
        }
        let relation = Relation::Derivative {
            variable: variable.to_owned(),
        };
        let request = Operator::Derivative(variable.to_owned());
        let output = term(cas, id, request, &[id], budget)?;
        let rule = Primitive::DifferentiateOpaque;
        let proposal = step(cas, rule, relation, id, output, Vec::new());
        let proof = self.plan.push(proposal, budget)?;
        Ok((output, proof))
    }

    /// Account for bounded key comparisons and retained memo/plan payload before each access.
    fn charge(&self, variable: &str, budget: &mut Budget) -> Result<(), Fault> {
        let count = size(self.memo.len(), AT)?
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::Vertices, AT))?;
        let width = size(variable.len(), AT)?
            .checked_add(128)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let bytes = count
            .checked_mul(width)
            .and_then(|n| n.checked_add(size(self.plan.steps.len(), AT).ok()?.checked_mul(1024)?))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.work_lazy(
            || {
                count
                    .checked_mul(width)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
            },
            AT,
        )
    }

    /// Simplify only by proposing and then transporting an exact rational identity.
    fn transport(
        &mut self,
        cas: &Cas,
        result: LogicalId,
        relation: Relation,
        proof: u32,
        budget: &mut Budget,
    ) -> Result<u32, Fault> {
        let previous = self.plan.get(proof)?;
        let input = cas.checked(&previous.left, budget)?;
        let raw = cas.checked(&previous.right, budget)?;
        if result == raw {
            return Ok(proof);
        }
        let equality = self.plan.push(
            step(
                cas,
                Primitive::RationalIdentity,
                Relation::EqualOnDomain,
                raw,
                result,
                Vec::new(),
            ),
            budget,
        )?;
        self.plan.push(
            step(
                cas,
                Primitive::DerivativeTransport,
                relation,
                input,
                result,
                vec![proof, equality],
            ),
            budget,
        )
    }

    /// Build every requested cell and a single row-major matrix assembly proposal.
    pub(crate) fn jacobian(
        &mut self,
        cas: &mut Cas,
        context: LogicalId,
        inputs: &[LogicalId],
        variables: &[String],
        budget: &mut Budget,
    ) -> Result<u32, Fault> {
        let entries = size(inputs.len(), AT)?
            .checked_mul(size(variables.len(), AT)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
        budget.check(BudgetKind::MatrixEntries, entries, AT)?;
        let capacity =
            usize::try_from(entries).map_err(|_| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
        let mut cells = Vec::new();
        let mut premises = Vec::new();
        cells
            .try_reserve_exact(capacity)
            .map_err(|_| Fault::allocation(AT))?;
        premises
            .try_reserve_exact(capacity)
            .map_err(|_| Fault::allocation(AT))?;
        for input in inputs {
            for variable in variables {
                let (cell, proof) = self.derive(cas, context, *input, variable, budget)?;
                cells.push(cell);
                premises.push(proof);
            }
        }
        let rows = u32::try_from(inputs.len())
            .map_err(|_| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
        let columns = u32::try_from(variables.len())
            .map_err(|_| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
        let source = matrix(cas, context, rows, 1, inputs, budget)?;
        let output = matrix(cas, context, rows, columns, &cells, budget)?;
        self.plan.push(
            step(
                cas,
                Primitive::Jacobian,
                Relation::Jacobian {
                    variables: variables.to_vec(),
                },
                source,
                output,
                premises,
            ),
            budget,
        )
    }
}

/// Preserve the original unresolved subject when the formula itself is unavailable.
fn proposed_formula(
    cas: &mut Cas,
    id: LogicalId,
    variable: &str,
    derivatives: &[LogicalId],
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    formula(cas, id, variable, derivatives, budget).map_err(|mut fault| {
        if fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedFragment) {
            fault.location.logical_id = Some(id.serial);
        }
        fault
    })
}

/// Cite one child derivative in every semantic slot until native expansion.
fn projections(premises: &[u32]) -> Result<Vec<u32>, Fault> {
    let [child] = premises else {
        return Err(pending_derivative());
    };
    Ok(vec![
        *child;
        crate::scalar_model::ScalarPremise::CHAIN.len()
    ])
}

/// Limit field transport to the ordered zero-times-call product.
fn is_scaled_call(
    plan: &Plan,
    premises: &[u32],
    cas: &Cas,
    derivatives: &[LogicalId],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let ([_, source], [zero, _]) = (premises, derivatives) else {
        return Err(pending_derivative());
    };
    if plan.get(*source)?.primitive != Primitive::DifferentiateOpaque {
        return Ok(false);
    }
    let factor = cas.state.expression(*zero, budget)?;
    Ok(matches!(&factor.operator, Operator::Rational(n) if n.is_zero()))
}

/// Missing symbolic derivative grammar is an explicit pending task.
const fn pending_derivative() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedFragment, AT)
}

/// Select only the admitted scalar derivative family.
const fn primitive(operator: &Operator) -> Result<Primitive, Fault> {
    match operator {
        Operator::Rational(_) | Operator::Constant(_) => Ok(Primitive::DifferentiateConstant),
        Operator::Call(_) => Ok(Primitive::DifferentiateOpaque),
        Operator::Free(_) => Ok(Primitive::DifferentiateVariable),
        Operator::Exponential => Ok(Primitive::DifferentiateExp),
        Operator::NaturalLog => Ok(Primitive::DifferentiateLog),
        Operator::Sigmoid => Ok(Primitive::DifferentiateSigmoid),
        Operator::Tanh => Ok(Primitive::DifferentiateTanh),
        Operator::Sine => Ok(Primitive::DifferentiateSin),
        Operator::Cosine => Ok(Primitive::DifferentiateCos),
        Operator::Neg => Ok(Primitive::DifferentiateNeg),
        Operator::Add => Ok(Primitive::DifferentiateAdd),
        Operator::Sub => Ok(Primitive::DifferentiateSub),
        Operator::Mul => Ok(Primitive::DifferentiateProduct),
        Operator::Div => Ok(Primitive::DifferentiateQuotient),
        Operator::IntegerPower(_) => Ok(Primitive::DifferentiatePower),
        Operator::GeneralPower(Branch::StrictReal) => Ok(Primitive::DifferentiateSquareRoot),
        _ => Err(pending_derivative()),
    }
}

/// Generate the exact formula shape expected by the independent derivative schema.
fn formula(
    cas: &mut Cas,
    input: LogicalId,
    variable: &str,
    derivatives: &[LogicalId],
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    let expression = cas.state.expression(input, budget)?;
    let operator = expression.operator.clone();
    let operands = expression.operands.clone();
    let operand = |position| {
        operands
            .get(position)
            .copied()
            .ok_or_else(pending_derivative)
    };
    let derivative = |position| {
        derivatives
            .get(position)
            .copied()
            .ok_or_else(pending_derivative)
    };
    match operator {
        Operator::Rational(_) | Operator::Constant(_) => integer(cas, input, 0, budget),
        Operator::Free(key) => integer(cas, input, i64::from(key == variable), budget),
        Operator::Exponential | Operator::NaturalLog | Operator::Sigmoid | Operator::Tanh => {
            crate::exp_log::product(cas, input, operand(0)?, derivative(0)?, budget)
        }
        Operator::Sine | Operator::Cosine => {
            let factor = if operator == Operator::Sine {
                term(cas, input, Operator::Cosine, &[operand(0)?], budget)?
            } else {
                let sine = term(cas, input, Operator::Sine, &[operand(0)?], budget)?;
                term(cas, input, Operator::Neg, &[sine], budget)?
            };
            term(cas, input, Operator::Mul, &[factor, derivative(0)?], budget)
        }
        Operator::Neg | Operator::Add | Operator::Sub => {
            term(cas, input, operator, derivatives, budget)
        }
        Operator::Mul | Operator::Div => {
            let first = term(
                cas,
                input,
                Operator::Mul,
                &[derivative(0)?, operand(1)?],
                budget,
            )?;
            let second = term(
                cas,
                input,
                Operator::Mul,
                &[operand(0)?, derivative(1)?],
                budget,
            )?;
            if operator == Operator::Mul {
                term(cas, input, Operator::Add, &[first, second], budget)
            } else {
                let numerator = term(cas, input, Operator::Sub, &[first, second], budget)?;
                let denominator = term(
                    cas,
                    input,
                    Operator::IntegerPower(2),
                    &[operand(1)?],
                    budget,
                )?;
                term(cas, input, Operator::Div, &[numerator, denominator], budget)
            }
        }
        Operator::IntegerPower(exponent) => {
            power(cas, input, exponent, operand(0)?, derivative(0)?, budget)
        }
        Operator::GeneralPower(Branch::StrictReal) => {
            let exponent = cas.state.expression(operand(1)?, budget)?;
            if !matches!(&exponent.operator, Operator::Rational(value) if value.is_half()) {
                return Err(pending_derivative());
            }
            let one = integer(cas, input, 1, budget)?;
            let two = integer(cas, input, 2, budget)?;
            let twice = term(cas, input, Operator::Mul, &[two, input], budget)?;
            let partial = term(cas, input, Operator::Div, &[one, twice], budget)?;
            term(
                cas,
                input,
                Operator::Mul,
                &[partial, derivative(0)?],
                budget,
            )
        }
        _ => Err(pending_derivative()),
    }
}

/// Avoid introducing a zero power in the identity-exponent derivative.
fn power(
    cas: &mut Cas,
    input: LogicalId,
    exponent: i64,
    base: LogicalId,
    derivative: LogicalId,
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    budget.check(BudgetKind::IntegerExponent, exponent.unsigned_abs(), AT)?;
    match exponent {
        0 => integer(cas, input, 0, budget),
        1 => Ok(derivative),
        _ => {
            let previous = exponent
                .checked_sub(1)
                .ok_or_else(|| Fault::capacity(BudgetKind::IntegerExponent, AT))?;
            let coefficient = integer(cas, input, exponent, budget)?;
            let raised = term(
                cas,
                input,
                Operator::IntegerPower(previous),
                &[base],
                budget,
            )?;
            let product = term(cas, input, Operator::Mul, &[coefficient, raised], budget)?;
            term(cas, input, Operator::Mul, &[product, derivative], budget)
        }
    }
}

/// Construct a real row-major matrix after entry-count validation.
fn matrix(
    cas: &mut Cas,
    context: LogicalId,
    rows: u32,
    columns: u32,
    entries: &[LogicalId],
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    cas.generated(
        context,
        Operator::Matrix { rows, columns },
        Sort::Value(AtomicSort::Matrix {
            field: Field::Real,
            rows: Extent::Literal(rows),
            columns: Extent::Literal(columns),
        }),
        entries,
        budget,
    )
}
