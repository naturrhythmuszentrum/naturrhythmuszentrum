// SPDX-License-Identifier: AGPL-3.0-only
//! Closed integer membership from one checked leaf turn equality.

use super::{AT, invalid};
use crate::budget::Budget;
use crate::graph::{LogicalId, Vertex};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::{Cas, Fault, Handle};
use std::cmp::Ordering;

/// Prove that the selected integer belongs to both original and child ranges.
/// The supplied handles remain the exact source occurrences in both scopes.
pub(super) fn check(
    cas: &Cas,
    equality: &Handle,
    child_range: &Handle,
    root_range: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let header = closed_header(cas, equality, budget)?;
    if closed_header(cas, child_range, budget)? != header
        || closed_header(cas, root_range, budget)? != header
    {
        return Err(invalid());
    }
    let equality_args = crate::region_check::selector_predicate_arguments(
        cas,
        cas.checked(equality, budget)?,
        &PredicateKind::Equal,
        budget,
    )?;
    let [coordinate, value] = equality_args else {
        return Err(invalid());
    };
    if cas.state.expression(*coordinate, budget)?.sort != Sort::Value(AtomicSort::Integer) {
        return Err(invalid());
    }
    let value = crate::integer::literal(cas, &cas.handle(*value), budget)?.ok_or_else(invalid)?;
    if !value.is_integer() {
        return Err(invalid());
    }
    for range in [child_range, root_range] {
        if !check_range(cas, *coordinate, &value, range, budget)? {
            return Err(invalid());
        }
    }
    Ok(())
}

/// A leaf equality proves one closed range only on its own Integer coordinate.
/// Unrelated predicates return false so their ordinary source path remains due.
pub(super) fn applies(
    cas: &Cas,
    equality: &Handle,
    range: &Handle,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    if closed_header(cas, equality, budget)? != closed_header(cas, range, budget)? {
        return Err(invalid());
    }
    let args = crate::region_check::selector_predicate_arguments(
        cas,
        cas.checked(equality, budget)?,
        &PredicateKind::Equal,
        budget,
    )?;
    let [coordinate, value] = args else {
        return Err(invalid());
    };
    let value = crate::integer::literal(cas, &cas.handle(*value), budget)?.ok_or_else(invalid)?;
    if !value.is_integer() {
        return Err(invalid());
    }
    check_range(cas, *coordinate, &value, range, budget)
}

/// Verify one Integer range on the selected coordinate and literal value.
fn check_range(
    cas: &Cas,
    coordinate: LogicalId,
    value: &crate::number::Rational,
    range: &Handle,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    budget.work(1, AT)?;
    let id = cas.checked(range, budget)?;
    let is_range = match cas.state.node(id, budget)? {
        Vertex::Condition(condition) => condition.kind == PredicateKind::IntegerRange,
        Vertex::Expression(expression) => {
            expression.sort == Sort::Value(AtomicSort::Boolean)
                && expression.operator == Operator::Predicate(PredicateKind::IntegerRange)
        }
        _ => false,
    };
    if !is_range {
        return Ok(false);
    }
    let args = crate::region_check::selector_predicate_arguments(
        cas,
        id,
        &PredicateKind::IntegerRange,
        budget,
    )?;
    let [range_coordinate, lower, upper] = args else {
        return Err(invalid());
    };
    if *range_coordinate != coordinate {
        return Ok(false);
    }
    let lower = crate::integer::literal(cas, &cas.handle(*lower), budget)?.ok_or_else(invalid)?;
    let upper = crate::integer::literal(cas, &cas.handle(*upper), budget)?.ok_or_else(invalid)?;
    if !lower.is_integer()
        || !upper.is_integer()
        || value.compare(&lower, budget)? == Ordering::Less
        || value.compare(&upper, budget)? != Ordering::Less
    {
        return Err(invalid());
    }
    Ok(true)
}

/// Require a closed Boolean occurrence and return its original graph header.
fn closed_header(cas: &Cas, predicate: &Handle, budget: &mut Budget) -> Result<LogicalId, Fault> {
    match cas.state.node(cas.checked(predicate, budget)?, budget)? {
        Vertex::Condition(value) if value.scope.is_empty() => Ok(value.header),
        Vertex::Expression(value)
            if value.scope.is_empty() && value.sort == Sort::Value(AtomicSort::Boolean) =>
        {
            Ok(value.header)
        }
        _ => Err(invalid()),
    }
}
