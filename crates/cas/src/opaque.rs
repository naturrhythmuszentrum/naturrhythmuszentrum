// SPDX-License-Identifier: AGPL-3.0-only
//! Checked first partials of uninterpreted Real calls.

use crate::budget::Budget;
use crate::domain_model::{AmbientDomain, RegionExpr};
use crate::error::{Fault, Location};
use crate::graph::{Cas, Condition, Handle, LogicalId, Vertex, size};
use crate::model::{AtomicSort, Field, Operator, PredicateKind, Sort};
use crate::proof_model::{ApplicationDraft, CheckedApplication, Statement};
use crate::rule_check::mismatch;
use crate::scalar_model::CheckedStep;

/// Shared admission and replay location.
const AT: Location = Location::new("opaque derivative");

/// Reuse admission's metered signature resolution before inspecting coordinates.
fn subject(
    state: &crate::graph::State,
    context: LogicalId,
    function: LogicalId,
    coordinate: &str,
    budget: &mut Budget,
) -> Result<LogicalId, Fault> {
    let frame = state.context(context, budget)?;
    let region = state.region(frame.admissible, budget)?;
    let call = state.expression(function, budget)?;
    crate::rule_check::prepay_shape(call, budget)?;
    let Operator::Call(key) = &call.operator else {
        return Err(mismatch());
    };
    let real = AtomicSort::Scalar(Field::Real);
    let Some(Sort::Function { inputs, output }) =
        crate::validation::indexed_sort(&frame.environment, key, budget)?
    else {
        return Err(mismatch());
    };
    if call.header != frame.header_id
        || !call.scope.is_empty()
        || call.space.is_some()
        || call.domain.is_some()
        || call.sort != Sort::Value(real.clone())
        || *output != real
        || inputs.len() != call.operands.len()
        || region.header != frame.header_id
        || !region.scope.is_empty()
        || region.expression != RegionExpr::Ambient
        || !(region.ambient == AmbientDomain::Assignments
            || matches!(&region.ambient, AmbientDomain::Real(x) if x == coordinate && inputs.len() == 1))
    {
        return Err(mismatch());
    }
    let mut selected = None;
    for (index, (&id, sort)) in call.operands.iter().zip(inputs).enumerate() {
        budget.work(size(index, AT)?.saturating_add(1), AT)?;
        let value = state.expression(id, budget)?;
        let Operator::Free(name) = &value.operator else {
            return Err(mismatch());
        };
        crate::rule_check::prepay_shape(value, budget)?;
        if *sort != real
            || value.header != call.header
            || !value.scope.is_empty()
            || value.sort != call.sort
            || value.space != call.space
            || value.layer != call.layer
            || call.operands[..index].contains(&id)
        {
            return Err(mismatch());
        }
        if name == coordinate {
            selected = Some(id);
        }
    }
    selected.ok_or_else(mismatch)
}

/// Generic predicate admission permits other orders and operand counts.
fn regularity(
    state: &crate::graph::State,
    fact: &Condition,
    function: LogicalId,
    coordinate: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let [subject, axis, order] = fact.arguments.as_slice() else {
        return Ok(false);
    };
    if fact.kind != PredicateKind::Differentiable || *subject != function || *axis != coordinate {
        return Ok(false);
    }
    let literal = state.expression(*order, budget)?;
    let original = state.expression(function, budget)?;
    crate::rule_check::prepay_shape(literal, budget)?;
    Ok(fact.header == original.header
        && fact.scope.is_empty()
        && literal.scope.is_empty()
        && literal.sort == original.sort
        && matches!(&literal.operator, Operator::Rational(n) if *n == crate::number::Rational::one()))
}

/// Scalar field steps can consume the two exact domain consequences of a
/// regularity slot. Their ordinary obligation owner keeps the introducing key.
pub(crate) fn defined(
    state: &crate::graph::State,
    context: LogicalId,
    fact: &Condition,
    term: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let [function, axis, _] = fact.arguments.as_slice() else {
        return Ok(false);
    };
    if fact.kind != PredicateKind::Differentiable {
        return Ok(false);
    }
    let value = state.expression(term, budget)?;
    let argument = state.expression(*axis, budget)?;
    let Operator::Free(name) = &argument.operator else {
        return Ok(false);
    };
    if term != *function
        && !(value.operands == [*function]
            && matches!(&value.operator, Operator::Derivative(key) if key == name))
    {
        return Ok(false);
    }
    if !regularity(state, fact, *function, *axis, budget)? {
        return Ok(false);
    }
    // The source is the root assumption inventory. Only its exact home
    // must be open; restricting a defined value preserves definedness.
    let mut origin = context;
    while let Some(parent) = state.context(origin, budget)?.parent {
        budget.condition(1, AT)?;
        origin = parent;
    }
    match subject(state, origin, *function, name, budget) {
        Ok(actual) => Ok(actual == *axis),
        Err(Fault {
            kind: crate::FaultKind::Invalid(_),
            ..
        }) => Ok(false),
        Err(error) => Err(error),
    }
}

/// Locate a qualified assumption without extending the caller's context.
pub(crate) fn assumption(
    cas: &Cas,
    context: &Handle,
    function: LogicalId,
    coordinate: &str,
    budget: &mut Budget,
) -> Result<Option<ApplicationDraft>, Fault> {
    let axis = subject(
        &cas.state,
        cas.checked(context, budget)?,
        function,
        coordinate,
        budget,
    )?;
    crate::exp_log::defined::matching_assumption(cas, context, budget, |fact, ledger| {
        regularity(&cas.state, fact, function, axis, ledger)
    })
}

/// Consume an earlier native fact before exposing scalar endpoints to parent rules.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<CheckedStep, Fault> {
    crate::statement::no_payload(draft, crate::error::InvalidCode::Rule, AT)?;
    let [source] = premises else {
        return Err(mismatch());
    };
    let Statement::PredicateFact { region, predicate } = &source.judgment.statement else {
        return Err(mismatch());
    };
    let Statement::DerivativeOn {
        function,
        derivative,
        coordinate,
        domain,
    } = &draft.conclusion
    else {
        return Err(mismatch());
    };
    let context = cas.checked(&draft.context, budget)?;
    let left = cas.checked(function, budget)?;
    let right = cas.checked(derivative, budget)?;
    let axis = subject(&cas.state, context, left, coordinate, budget)?;
    let Vertex::Condition(fact) = cas.state.node(cas.checked(predicate, budget)?, budget)? else {
        return Err(mismatch());
    };
    let output = cas.state.expression(right, budget)?;
    let input = cas.state.expression(left, budget)?;
    crate::rule_check::prepay_shape(output, budget)?;
    if source.judgment.context != draft.context
        || region != domain
        || *domain != cas.admissible_region(&draft.context, budget)?
        || !regularity(&cas.state, fact, left, axis, budget)?
        || !matches!(&output.operator, Operator::Derivative(key) if key == coordinate)
        || output.operands != [left]
        || output.header != input.header
        || output.layer != input.layer
        || output.sort != input.sort
        || output.space != input.space
        || !output.scope.is_empty()
    {
        return Err(mismatch());
    }
    let mut conditions = crate::conditions::Conditions::default();
    conditions.retain_total(left, budget)?;
    conditions.retain_total(right, budget)?;
    Ok(CheckedStep {
        primitive: draft.rule,
        relation: crate::scalar_model::Relation::Derivative {
            variable: coordinate.clone(),
        },
        context,
        left,
        right,
        premises: Vec::new(),
        path: Vec::new(),
        substitutions: Vec::new(),
        certificate: None,
        conditions,
        depth: source.depth.checked_add(1).ok_or_else(mismatch)?,
        cost: draft.rule.specification().weight,
    })
}

/// Remove the zero contribution of a constant multiplier using field steps.
/// The original product proof remains a dependency of the transported partial.
pub(crate) fn scaled(
    cas: &mut Cas,
    plan: &mut crate::producer::Plan,
    proof: u32,
    raw: LogicalId,
    budget: &mut Budget,
) -> Result<(LogicalId, u32), Fault> {
    use crate::producer::{step, term};
    use crate::rule::Primitive;
    use crate::scalar_model::Relation;

    let [first, result] = cas.state.expression(raw, budget)?.operands.as_slice() else {
        return Err(mismatch());
    };
    let (first, result) = (*first, *result);
    let [zero, call] = cas.state.expression(first, budget)?.operands.as_slice() else {
        return Err(mismatch());
    };
    let (zero, call) = (*zero, *call);
    let product = term(cas, raw, Operator::Mul, &[call, zero], budget)?;
    let swapped = term(cas, raw, Operator::Add, &[result, first], budget)?;
    let sum = term(cas, raw, Operator::Add, &[result, zero], budget)?;
    let mut field = |rule, left, right, premises| {
        plan.push(
            step(cas, rule, Relation::EqualOnDomain, left, right, premises),
            budget,
        )
    };
    let reverse = field(Primitive::MulCommute, first, product, vec![])?;
    let vanish = field(Primitive::MulZero, product, zero, vec![])?;
    let simplified = field(Primitive::Transitivity, first, zero, vec![reverse, vanish])?;
    let commute = field(Primitive::AddCommute, raw, swapped, vec![])?;
    let mut rewrite = step(
        cas,
        Primitive::Congruence,
        Relation::EqualOnDomain,
        swapped,
        sum,
        vec![simplified],
    );
    rewrite.path.push(1);
    let rewrite = plan.push(rewrite, budget)?;
    let finish = plan.push(
        step(
            cas,
            Primitive::AddZero,
            Relation::EqualOnDomain,
            sum,
            result,
            vec![],
        ),
        budget,
    )?;
    let mut compose = |left, right, a, b| {
        plan.push(
            step(
                cas,
                Primitive::Transitivity,
                Relation::EqualOnDomain,
                left,
                right,
                vec![a, b],
            ),
            budget,
        )
    };
    let tail = compose(swapped, result, rewrite, finish)?;
    let equality = compose(raw, result, commute, tail)?;
    let previous = plan.get(proof)?;
    let input = cas.checked(&previous.left, budget)?;
    let relation = previous.relation.clone();
    let transport = step(
        cas,
        Primitive::DerivativeTransport,
        relation,
        input,
        result,
        vec![proof, equality],
    );
    Ok((result, plan.push(transport, budget)?))
}
