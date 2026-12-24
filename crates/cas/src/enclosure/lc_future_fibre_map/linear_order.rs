// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded exact order combinations for restricted initial endpoints.

#![allow(
    dead_code,
    reason = "the restricted bridge consumes endpoint derivations"
)]

use super::steps::{Implication, Step, check as check_step, comparison};
use super::{AT, invalid};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{AmbientDomain, RegionExpr};
use crate::graph::{LogicalId, Vertex};
use crate::model::{AtomicSort, Constant, Field, Operator, PredicateKind, Sort};
use crate::pi_bounds::PiBoundCertificate;
use crate::proof_model::VerifiedWitness;
use crate::{Cas, Fault, Handle, Rational};
use std::cmp::Ordering;
use std::collections::BTreeMap;

/// One root true-face premise, optionally multiplied by the checked rate.
pub(super) struct Premise<'a> {
    /// Exact occurrence on the guarded root, preserving repetition.
    pub predicate: &'a Handle,
    /// Guard ordinal counted from the complete root toward Ambient.
    pub ordinal: u32,
    /// Nonnegative exact multiplier in the final combination.
    pub multiplier: &'a Rational,
    /// A separately checked positive scaling of this premise.
    pub scaled: Option<(&'a Handle, &'a VerifiedWitness)>,
}

/// One Integer turn fixed by its exact true-face equality occurrence.
pub(super) struct Turn<'a> {
    /// Original Integer fibre coordinate.
    pub coordinate: &'a Handle,
    /// Signed Integer literal from the equality.
    pub literal: &'a Rational,
    /// Exact supplied equality occurrence on a true guard face.
    pub equality: &'a Handle,
    /// Equality guard ordinal counted toward Ambient.
    pub ordinal: u32,
}

/// Only the bounded monomials allowed by the closed order fragment.
#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Monomial {
    /// Exact rational constant.
    One,
    /// Mathematical pi with an exact rational coefficient.
    Pi,
    /// One original Real coordinate.
    Coordinate(LogicalId),
    /// Physical rate multiplied by exactly one other coordinate.
    RateProduct(LogicalId),
}

/// Sparse exact expansion with no generic polynomial decision procedure.
#[derive(Default)]
struct Form(BTreeMap<Monomial, Rational>);

impl Form {
    /// Create one exact monomial.
    fn atom(monomial: Monomial, value: Rational) -> Self {
        Self(BTreeMap::from([(monomial, value)]))
    }

    /// Add one coefficient, canceling an exact zero.
    fn add_term(
        &mut self,
        monomial: Monomial,
        coefficient: &Rational,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(1, AT)?;
        let current = self
            .0
            .get(&monomial)
            .cloned()
            .unwrap_or_else(Rational::zero);
        let updated = current.add(coefficient, budget)?;
        if updated.is_zero() {
            self.0.remove(&monomial);
        } else {
            budget.check(BudgetKind::PolynomialTerms, self.0.len() as u64 + 1, AT)?;
            self.0.insert(monomial, updated);
        }
        Ok(())
    }

    /// Accumulate an exact non-symbolic rational scaling.
    fn add_scaled(
        &mut self,
        other: &Self,
        scale: &Rational,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        for (&monomial, coefficient) in &other.0 {
            self.add_term(monomial, &coefficient.mul(scale, budget)?, budget)?;
        }
        Ok(())
    }

    /// Multiply only inside the named rate-coordinate fragment.
    fn product(&self, other: &Self, rate: LogicalId, budget: &mut Budget) -> Result<Self, Fault> {
        let mut result = Self::default();
        for (&left, a) in &self.0 {
            for (&right, b) in &other.0 {
                let monomial = match (left, right) {
                    (Monomial::One, value) | (value, Monomial::One) => value,
                    (Monomial::Coordinate(first), Monomial::Coordinate(second))
                        if first == rate && second != rate =>
                    {
                        Monomial::RateProduct(second)
                    }
                    (Monomial::Coordinate(first), Monomial::Coordinate(second))
                        if second == rate && first != rate =>
                    {
                        Monomial::RateProduct(first)
                    }
                    _ => return Err(invalid()),
                };
                result.add_term(monomial, &a.mul(b, budget)?, budget)?;
            }
        }
        Ok(result)
    }
}

/// Read only constants, coordinates, pi and one rate-coordinate product.
#[expect(
    clippy::too_many_arguments,
    reason = "the exact graph frame, selected turn and bounded recursion are distinct authorities"
)]
#[expect(
    clippy::too_many_lines,
    reason = "bounded exact expression expansion keeps every accepted operator in one closed match"
)]
fn expand(
    cas: &Cas,
    expression: LogicalId,
    header: LogicalId,
    rate: LogicalId,
    coordinates: &[Handle],
    turn: Option<&Turn<'_>>,
    depth: u32,
    budget: &mut Budget,
) -> Result<Form, Fault> {
    budget.check(BudgetKind::ProofNodes, u64::from(depth) + 1, AT)?;
    budget.work(1, AT)?;
    if depth >= 64 {
        return Err(invalid());
    }
    let Vertex::Expression(node) = cas.state.node(expression, budget)? else {
        return Err(invalid());
    };
    if node.header != header || !node.scope.is_empty() {
        return Err(invalid());
    }
    if turn.is_some_and(|item| item.coordinate.logical_id() == expression) {
        if node.sort != Sort::Value(AtomicSort::Integer) {
            return Err(invalid());
        }
        return Ok(Form::atom(
            Monomial::One,
            turn.ok_or_else(invalid)?.literal.clone(),
        ));
    }
    if node.sort != Sort::Value(AtomicSort::Scalar(Field::Real)) {
        return Err(invalid());
    }
    match (&node.operator, node.operands.as_slice()) {
        (Operator::Rational(value), []) => Ok(Form::atom(Monomial::One, value.clone())),
        (Operator::Constant(Constant::Pi), []) => Ok(Form::atom(Monomial::Pi, Rational::one())),
        (Operator::IntegerEmbed, [child])
            if turn.is_some_and(|selected| selected.coordinate.logical_id() == *child) =>
        {
            expand(
                cas,
                *child,
                header,
                rate,
                coordinates,
                turn,
                depth + 1,
                budget,
            )
        }
        (Operator::Free(_), [])
            if coordinates
                .iter()
                .any(|item| item.logical_id() == expression) =>
        {
            Ok(Form::atom(
                Monomial::Coordinate(expression),
                Rational::one(),
            ))
        }
        (Operator::Neg, [child]) => {
            let source = expand(
                cas,
                *child,
                header,
                rate,
                coordinates,
                turn,
                depth + 1,
                budget,
            )?;
            let mut result = Form::default();
            result.add_scaled(&source, &Rational::one().negated(budget)?, budget)?;
            Ok(result)
        }
        (Operator::Add | Operator::Sub, [left, right]) => {
            let mut result = expand(
                cas,
                *left,
                header,
                rate,
                coordinates,
                turn,
                depth + 1,
                budget,
            )?;
            let second = expand(
                cas,
                *right,
                header,
                rate,
                coordinates,
                turn,
                depth + 1,
                budget,
            )?;
            let scale = if node.operator == Operator::Add {
                Rational::one()
            } else {
                Rational::one().negated(budget)?
            };
            result.add_scaled(&second, &scale, budget)?;
            Ok(result)
        }
        (Operator::Mul, [left, right]) => {
            let first = expand(
                cas,
                *left,
                header,
                rate,
                coordinates,
                turn,
                depth + 1,
                budget,
            )?;
            let second = expand(
                cas,
                *right,
                header,
                rate,
                coordinates,
                turn,
                depth + 1,
                budget,
            )?;
            first.product(&second, rate, budget)
        }
        _ => Err(invalid()),
    }
}

/// Require an exact predicate occurrence on a true guard face at one ordinal.
fn true_face(
    cas: &Cas,
    domain: &Handle,
    predicate: &Handle,
    ordinal: u32,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let header = cas
        .state
        .region(cas.checked(domain, budget)?, budget)?
        .header;
    let mut current = domain.logical_id();
    let mut position = 0_u32;
    loop {
        budget.work(1, AT)?;
        let region = cas.state.region(current, budget)?;
        if region.header != header
            || !region.scope.is_empty()
            || region.ambient != AmbientDomain::Assignments
        {
            return Err(invalid());
        }
        match &region.expression {
            RegionExpr::GuardTrue {
                base,
                predicate: found,
            } => {
                if position == ordinal {
                    return if *found == predicate.logical_id() {
                        Ok(())
                    } else {
                        Err(invalid())
                    };
                }
                current = *base;
            }
            RegionExpr::GuardFalse { base, .. } => {
                if position == ordinal {
                    return Err(invalid());
                }
                current = *base;
            }
            _ => return Err(invalid()),
        }
        position = position.checked_add(1).ok_or_else(invalid)?;
        budget.check(BudgetKind::ProofNodes, u64::from(position), AT)?;
    }
}

/// Keep every order predicate in the exact checked Real graph frame.
fn predicate_frame(
    cas: &Cas,
    predicate: &Handle,
    header: LogicalId,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let Vertex::Expression(node) = cas.state.node(cas.checked(predicate, budget)?, budget)? else {
        return Err(invalid());
    };
    if node.header != header
        || !node.scope.is_empty()
        || node.sort != Sort::Value(AtomicSort::Boolean)
    {
        return Err(invalid());
    }
    Ok(())
}

/// Compare the checked residual rational-plus-pi lower bound with zero.
fn residual_nonnegative(
    residual: &Form,
    pi: Option<&PiBoundCertificate>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    if residual
        .0
        .keys()
        .any(|key| !matches!(key, Monomial::One | Monomial::Pi))
    {
        return Err(invalid());
    }
    let base = residual
        .0
        .get(&Monomial::One)
        .cloned()
        .unwrap_or_else(Rational::zero);
    let coefficient = residual
        .0
        .get(&Monomial::Pi)
        .cloned()
        .unwrap_or_else(Rational::zero);
    let lower = if coefficient.is_zero() {
        base
    } else {
        let checked = pi.ok_or_else(invalid)?.check(budget)?;
        let bound = if coefficient.is_negative() {
            &checked.contract().upper
        } else {
            &checked.contract().lower
        };
        base.add(&coefficient.mul(bound, budget)?, budget)?
    };
    if lower.compare(&Rational::zero(), budget)? == Ordering::Less {
        return Err(invalid());
    }
    Ok(())
}

/// Check a bounded nonnegative combination on one exact guarded domain.
#[expect(
    clippy::too_many_arguments,
    reason = "the target, rate, coordinate frame, turn and pi certificate have separate authorities"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the order step checks each premise before its exact coefficient expansion"
)]
pub(super) fn check_combination(
    cas: &mut Cas,
    domain: &Handle,
    target: &Handle,
    rate: &Handle,
    coordinates: &[Handle],
    turn: Option<&Turn<'_>>,
    premises: &[Premise<'_>],
    pi: Option<&PiBoundCertificate>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.check(BudgetKind::ProofNodes, premises.len() as u64 + 1, AT)?;
    budget.work(premises.len() as u64 + 1, AT)?;
    let header = cas
        .state
        .region(cas.checked(domain, budget)?, budget)?
        .header;
    if !coordinates.iter().any(|item| item == rate) {
        return Err(invalid());
    }
    if let Some(selected) = turn {
        true_face(cas, domain, selected.equality, selected.ordinal, budget)?;
        let equality = cas
            .state
            .node(cas.checked(selected.equality, budget)?, budget)?;
        match equality {
            Vertex::Condition(value) if value.header == header && value.scope.is_empty() => {}
            Vertex::Expression(value)
                if value.header == header
                    && value.scope.is_empty()
                    && value.sort == Sort::Value(AtomicSort::Boolean) => {}
            _ => return Err(invalid()),
        }
        let arguments = crate::region_check::selector_predicate_arguments(
            cas,
            selected.equality.logical_id(),
            &PredicateKind::Equal,
            budget,
        )?;
        let [coordinate, literal] = arguments else {
            return Err(invalid());
        };
        let Vertex::Expression(value) = cas.state.node(*literal, budget)? else {
            return Err(invalid());
        };
        if value.header != header
            || !value.scope.is_empty()
            || value.sort != Sort::Value(AtomicSort::Integer)
            || !value.operands.is_empty()
            || *coordinate != selected.coordinate.logical_id()
            || !matches!(&value.operator, Operator::Rational(number) if number == selected.literal)
            || !selected.literal.is_integer()
        {
            return Err(invalid());
        }
        let Vertex::Expression(turn_coordinate) = cas.state.node(*coordinate, budget)? else {
            return Err(invalid());
        };
        if turn_coordinate.header != header
            || !turn_coordinate.scope.is_empty()
            || turn_coordinate.sort != Sort::Value(AtomicSort::Integer)
            || !matches!(&turn_coordinate.operator, Operator::Free(_))
        {
            return Err(invalid());
        }
    }
    predicate_frame(cas, target, header, budget)?;
    let (target_kind, target_left, target_right, _) = comparison(cas, target, budget)?;
    let left = expand(
        cas,
        target_left,
        header,
        rate.logical_id(),
        coordinates,
        turn,
        0,
        budget,
    )?;
    let right = expand(
        cas,
        target_right,
        header,
        rate.logical_id(),
        coordinates,
        turn,
        0,
        budget,
    )?;
    let mut residual = Form::default();
    residual.add_scaled(&left, &Rational::one(), budget)?;
    residual.add_scaled(&right, &Rational::one().negated(budget)?, budget)?;
    let mut strict = false;
    for premise in premises {
        premise.multiplier.check(budget, AT)?;
        if premise.multiplier.is_negative() {
            return Err(invalid());
        }
        true_face(cas, domain, premise.predicate, premise.ordinal, budget)?;
        predicate_frame(cas, premise.predicate, header, budget)?;
        let header_handle = cas.handle(header);
        super::domain::guard_inclusion_for_targets(
            cas,
            &header_handle,
            domain,
            std::slice::from_ref(premise.predicate),
            budget,
        )?;
        let predicate = if let Some((scaled, positive)) = premise.scaled {
            predicate_frame(cas, scaled, header, budget)?;
            check_step(
                cas,
                &Implication {
                    source: premise.predicate.clone(),
                    target: scaled.clone(),
                    domain: domain.clone(),
                },
                Step::PositiveScale { rate, positive },
                budget,
            )?;
            scaled
        } else {
            premise.predicate
        };
        let (kind, left, right, _) = comparison(cas, predicate, budget)?;
        strict |= kind == PredicateKind::Positive && !premise.multiplier.is_zero();
        let left = expand(
            cas,
            left,
            header,
            rate.logical_id(),
            coordinates,
            turn,
            0,
            budget,
        )?;
        let right = expand(
            cas,
            right,
            header,
            rate.logical_id(),
            coordinates,
            turn,
            0,
            budget,
        )?;
        residual.add_scaled(&left, &premise.multiplier.negated(budget)?, budget)?;
        residual.add_scaled(&right, premise.multiplier, budget)?;
    }
    if target_kind == PredicateKind::Positive && !strict {
        return Err(invalid());
    }
    residual_nonnegative(&residual, pi, budget)
}
