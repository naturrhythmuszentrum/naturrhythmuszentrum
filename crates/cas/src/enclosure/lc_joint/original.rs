// SPDX-License-Identifier: AGPL-3.0-only
//! Authenticate the independently expected original joint question.
#![expect(
    clippy::redundant_pub_crate,
    reason = "the sibling graph owner retains the exact expected question"
)]

use super::{AT, invalid, visit};
use crate::budget::{Budget, BudgetKind};
use crate::graph::Vertex;
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::{Cas, Fault, Handle};

/// Complete original scope; child positions never substitute for this inventory.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Question {
    /// Original context and conditional admissible region.
    pub context: Handle,
    /// Ordered original variables, including coordinates reached by neither child.
    pub variables: Vec<Handle>,
    /// Ordered original constraint occurrences, including repeats.
    pub constraints: Vec<Handle>,
    /// Original Boolean predicates available to finite guard partitions.
    pub predicates: Vec<Handle>,
    /// Ordered original nonzero obligations retained even after algebraic cancellation.
    pub denominators: Vec<Handle>,
    /// Ordered supplied or queried target expressions.
    pub queries: Vec<Handle>,
    /// Independently expected solve relation, when a checked solver theorem is cited.
    pub solve_problem: Option<Handle>,
    /// Independently expected original unknown domain of that relation.
    pub solve_domain: Option<Handle>,
}

impl Question {
    /// Heap storage for the five owned handle vectors, excluding inline handles.
    pub(crate) fn heap_bytes(&self) -> u64 {
        [
            self.variables.capacity(),
            self.constraints.capacity(),
            self.predicates.capacity(),
            self.denominators.capacity(),
            self.queries.capacity(),
        ]
        .into_iter()
        .fold(0_u64, |sum, capacity| {
            sum.saturating_add(
                (capacity as u64).saturating_mul(std::mem::size_of::<Handle>() as u64),
            )
        })
    }

    /// Every retained original reference in canonical positional order.
    pub(crate) fn handles(&self) -> impl Iterator<Item = &Handle> {
        std::iter::once(&self.context)
            .chain(&self.variables)
            .chain(&self.constraints)
            .chain(&self.predicates)
            .chain(&self.denominators)
            .chain(&self.queries)
            .chain(self.solve_problem.as_ref())
            .chain(self.solve_domain.as_ref())
    }
}

/// Check original store identity, header, sorts, binder and occurrence inventory.
pub(super) fn authenticate(
    cas: &Cas,
    question: &Question,
    budget: &mut Budget,
) -> Result<(), Fault> {
    visit(budget)?;
    let counts = [
        question.variables.len(),
        question.constraints.len(),
        question.predicates.len(),
        question.denominators.len(),
        question.queries.len(),
    ];
    for count in counts {
        budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
    }
    if !question.predicates.starts_with(&question.constraints) {
        return Err(invalid());
    }
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    if !cas
        .state
        .region(context.admissible, budget)?
        .scope
        .is_empty()
    {
        return Err(invalid());
    }
    let header = context.header_id;
    for (index, variable) in question.variables.iter().enumerate() {
        budget.work(index as u64 + 1, AT)?;
        let expression = cas
            .state
            .expression(cas.checked(variable, budget)?, budget)?;
        let valid_sort = matches!(
            expression.sort,
            Sort::Value(AtomicSort::Scalar(_) | AtomicSort::Integer)
        );
        if expression.header != header
            || !expression.scope.is_empty()
            || !valid_sort
            || !matches!(expression.operator, Operator::Free(_))
            || question.variables[..index].contains(variable)
        {
            return Err(invalid());
        }
    }
    for predicate in &question.predicates {
        visit(budget)?;
        let expression = cas
            .state
            .expression(cas.checked(predicate, budget)?, budget)?;
        if expression.header != header
            || !expression.scope.is_empty()
            || expression.sort != Sort::Value(AtomicSort::Boolean)
        {
            return Err(invalid());
        }
    }
    for denominator in &question.denominators {
        visit(budget)?;
        let expression = cas
            .state
            .expression(cas.checked(denominator, budget)?, budget)?;
        if expression.header != header
            || !expression.scope.is_empty()
            || !matches!(expression.sort, Sort::Value(AtomicSort::Scalar(_)))
        {
            return Err(invalid());
        }
    }
    for target in &question.queries {
        visit(budget)?;
        let expression = cas.state.expression(cas.checked(target, budget)?, budget)?;
        if expression.header != header || !expression.scope.is_empty() {
            return Err(invalid());
        }
    }
    if question.solve_problem.is_some() != question.solve_domain.is_some() {
        return Err(invalid());
    }
    Ok(())
}

/// A conditional expression is defined on the expected tuple and its retained nonzero guards.
#[expect(
    clippy::too_many_lines,
    reason = "the original support walk checks coordinate keys and every conditional operator"
)]
pub(super) fn expression_support(
    cas: &Cas,
    question: &Question,
    root: &Handle,
    allow_coefficients: bool,
    forbidden: &[crate::LogicalId],
    budget: &mut Budget,
) -> Result<(), Fault> {
    visit(budget)?;
    let mut stack = Vec::new();
    budget.work(2, AT)?;
    stack
        .try_reserve_exact(1)
        .map_err(|_| Fault::allocation(AT))?;
    stack.push(cas.checked(root, budget)?);
    let mut visited = 0_u64;
    while let Some(node) = stack.pop() {
        visited = visited.checked_add(1).ok_or_else(invalid)?;
        budget.check(BudgetKind::ProofNodes, visited, AT)?;
        visit(budget)?;
        budget.work(forbidden.len() as u64, AT)?;
        if forbidden.contains(&node) {
            return Err(invalid());
        }
        let expression = cas.state.expression(node, budget)?;
        if !expression.scope.is_empty() {
            return Err(invalid());
        }
        if matches!(expression.operator, Operator::Free(_)) {
            budget.work(question.variables.len() as u64, AT)?;
            let original_variable = question
                .variables
                .iter()
                .any(|variable| variable.logical_id() == node);
            if !original_variable && allow_coefficients {
                let source = question.solve_problem.as_ref().ok_or_else(invalid)?;
                let problem = crate::solving::elementary::proof::problem(cas, source, budget)?;
                let coefficients = crate::solving::elementary::proof::coordinates(
                    cas,
                    &problem.coefficients,
                    budget,
                )?;
                budget.work(coefficients.coordinates.len() as u64, AT)?;
                let Operator::Free(key) = &expression.operator else {
                    return Err(invalid());
                };
                if !coefficients.coordinates.iter().any(|coordinate| {
                    coordinate.key == *key
                        && expression.sort
                            == Sort::Value(AtomicSort::Scalar(coordinate.field.clone()))
                }) {
                    return Err(invalid());
                }
            } else if !original_variable {
                return Err(invalid());
            }
        }
        match &expression.operator {
            Operator::Free(_)
            | Operator::Rational(_)
            | Operator::Constant(_)
            | Operator::Neg
            | Operator::Add
            | Operator::Sub
            | Operator::Mul
            | Operator::Sine
            | Operator::Cosine
            | Operator::Arctangent
            | Operator::Exponential
            | Operator::Sigmoid
            | Operator::Tanh
            | Operator::ClampFloor
            | Operator::Predicate(_)
            | Operator::IntegerPower(0..) => {}
            Operator::Div => {
                let denominator = *expression.operands.get(1).ok_or_else(invalid)?;
                budget.work(question.denominators.len() as u64, AT)?;
                if !question
                    .denominators
                    .iter()
                    .any(|guard| guard.logical_id() == denominator)
                {
                    return Err(invalid());
                }
            }
            Operator::IntegerPower(..0) => {
                let base = *expression.operands.first().ok_or_else(invalid)?;
                budget.work(question.denominators.len() as u64, AT)?;
                if !question
                    .denominators
                    .iter()
                    .any(|guard| guard.logical_id() == base)
                {
                    return Err(invalid());
                }
            }
            _ => return Err(invalid()),
        }
        budget.work((expression.operands.len() as u64).saturating_add(2), AT)?;
        let next = stack
            .len()
            .checked_add(expression.operands.len())
            .ok_or_else(invalid)?;
        budget.check(BudgetKind::MatrixEntries, next as u64, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (next as u64).saturating_mul(size_of::<crate::LogicalId>() as u64),
            AT,
        )?;
        stack
            .try_reserve(expression.operands.len())
            .map_err(|_| Fault::allocation(AT))?;
        stack.extend_from_slice(&expression.operands);
    }
    Ok(())
}

/// Pull back one original predicate through a complete checked reconstruction tuple.
pub(super) fn predicate_support(
    cas: &Cas,
    question: &Question,
    index: u32,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let predicate = question
        .predicates
        .get(index as usize)
        .ok_or_else(invalid)?;
    expression_support(cas, question, predicate, true, &[], budget)
}

/// A conditional energy endpoint cannot depend on energy or its amplitudes.
pub(super) fn independent_endpoint(
    cas: &Cas,
    question: &Question,
    endpoint: &Handle,
    coordinates: [&Handle; 3],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let forbidden = coordinates.map(Handle::logical_id);
    expression_support(cas, question, endpoint, true, &forbidden, budget)
}

/// Embed a checked solver relation into the independently expected closed LC root.
///
/// The restricted bridge admits only a literal original conjunction and identity
/// query tuple. Other embeddings need their own checked transport, never shape
/// similarity or a producer-declared equivalence.
pub(super) fn solve_embedding(
    cas: &Cas,
    question: &Question,
    source: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    visit(budget)?;
    if question.solve_problem.as_ref() != Some(source) {
        return Err(invalid());
    }
    let problem = crate::solving::elementary::proof::problem(cas, source, budget)?;
    let domain = question.solve_domain.as_ref().ok_or_else(invalid)?;
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    let same_root = problem.header.logical_id() == context.header_id
        && problem.region.logical_id() == context.admissible
        && &problem.domain == domain
        && problem.scope.is_empty()
        && problem.denominators == question.denominators;
    if !same_root {
        return Err(invalid());
    }
    for denominator in &question.denominators {
        expression_support(cas, question, denominator, false, &[], budget)?;
    }
    for query in &question.queries {
        expression_support(cas, question, query, false, &[], budget)?;
    }
    let coordinates =
        crate::solving::elementary::proof::coordinates(cas, &problem.unknowns, budget)?;
    if coordinates.coordinates.len() != question.variables.len() {
        return Err(invalid());
    }
    for (coordinate, variable) in coordinates.coordinates.iter().zip(&question.variables) {
        visit(budget)?;
        let expression = cas
            .state
            .expression(cas.checked(variable, budget)?, budget)?;
        if expression.operator != Operator::Free(coordinate.key.clone())
            || expression.sort != Sort::Value(AtomicSort::Scalar(coordinate.field.clone()))
        {
            return Err(invalid());
        }
    }
    let Vertex::Condition(condition) = cas
        .state
        .node(cas.checked(&problem.predicate, budget)?, budget)?
    else {
        return Err(invalid());
    };
    if condition.header != context.header_id || !condition.scope.is_empty() {
        return Err(invalid());
    }
    if condition.kind == PredicateKind::And {
        if condition.arguments.len() != question.constraints.len() {
            return Err(invalid());
        }
        for (argument, expected) in condition.arguments.iter().zip(&question.constraints) {
            visit(budget)?;
            if *argument != cas.checked(expected, budget)? {
                return Err(invalid());
            }
        }
    } else {
        let [expected] = question.constraints.as_slice() else {
            return Err(invalid());
        };
        let expression = cas
            .state
            .expression(cas.checked(expected, budget)?, budget)?;
        if expression.operator != Operator::Predicate(condition.kind.clone())
            || expression.operands != condition.arguments
        {
            return Err(invalid());
        }
    }
    Ok(())
}
