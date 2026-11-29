// SPDX-License-Identifier: AGPL-3.0-only
//! Exact ordered-premise joins for registered symbolic Integer schemas.
#![expect(
    clippy::redundant_pub_crate,
    reason = "the registered Integer checker is internal to the CAS"
)]

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::error::{Fault, FaultKind, InvalidCode, Location};
use crate::graph::{Cas, Handle, Vertex};
use crate::integer::{AffineMode, Claim, Frame, LeSource};
use crate::model::{Operator, PredicateKind};
use crate::number::Rational;
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, ScopedConditions, Statement,
};

/// Location of symbolic Integer proof checks.
const AT: Location = Location::new("symbolic Integer proof");

/// Refuse a malformed Integer premise or conclusion.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// Read a checked Integer claim in the exact expected frame.
fn claim<'a>(
    proof: &'a CheckedApplication,
    frame: &Frame,
    budget: &mut Budget,
) -> Result<&'a Claim, Fault> {
    let Statement::Integer(statement) = &proof.judgment.statement else {
        return Err(invalid());
    };
    budget.work(
        u64::try_from(frame.binders.len())
            .map_err(|_| invalid())?
            .checked_add(2)
            .ok_or_else(invalid)?,
        AT,
    )?;
    if statement.frame != *frame || proof.judgment.context != frame.context {
        return Err(invalid());
    }
    Ok(&statement.claim)
}

/// The admitted Euclidean node pair receives the theorem only from Defined(k).
pub(crate) fn division(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::Integer(statement) = &draft.conclusion else {
        return Err(invalid());
    };
    let Claim::EuclideanDivision { k, .. } = &statement.claim else {
        return Err(invalid());
    };
    let [source] = premises else {
        return Err(invalid());
    };
    crate::statement::no_payload(draft, InvalidCode::Rule, AT)?;
    crate::integer::validate(cas, statement, budget)?;
    defined(source, &statement.frame, k, budget)?;
    crate::statement::premise_conditions(cas, premises, budget)
}

/// Require an exact Integer literal at a witness endpoint.
fn literal(
    cas: &Cas,
    term: &Handle,
    expected: &Rational,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let actual = crate::integer::literal(cas, term, budget)?;
    budget.work(1, AT)?;
    if actual.as_ref() != Some(expected) {
        return Err(invalid());
    }
    Ok(())
}

/// A theorem projection retains the same proof, frame and inherited conditions.
pub(crate) fn defined(
    proof: &CheckedApplication,
    frame: &Frame,
    term: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let valid = match claim(proof, frame, budget)? {
        Claim::Defined(value) => value == term,
        Claim::EuclideanDivision {
            k,
            quotient,
            remainder,
            ..
        }
        | Claim::ResidueWitness {
            k,
            quotient,
            remainder,
            ..
        } => term == k || term == quotient || term == remainder,
        Claim::ResidueCover { k, .. } => term == k,
        _ => false,
    };
    if valid { Ok(()) } else { Err(invalid()) }
}

/// Compare a checked `IntegerEquality` to the exact witness equation.
#[expect(
    clippy::too_many_arguments,
    reason = "all witness roles are checked explicitly"
)]
fn equation(
    cas: &Cas,
    proof: &CheckedApplication,
    frame: &Frame,
    k: &Handle,
    modulus: &Rational,
    quotient: &Handle,
    remainder: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(4, AT)?;
    match claim(proof, frame, budget)? {
        Claim::Equality { left, right } if left == k => {
            witness_equation(cas, right, modulus, quotient, remainder, budget)
        }
        Claim::EuclideanDivision {
            k: source,
            modulus: m,
            quotient: q,
            remainder: r,
        } if source == k && m == modulus && q == quotient && r == remainder => Ok(()),
        _ => Err(invalid()),
    }
}

/// Compare a checked inclusive bound to one Euclidean remainder endpoint.
fn bound(
    cas: &Cas,
    proof: &CheckedApplication,
    frame: &Frame,
    remainder: &Handle,
    modulus: &Rational,
    lower: bool,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(3, AT)?;
    let valid = match claim(proof, frame, budget)? {
        Claim::Le { left, right } if lower && right == remainder => {
            literal(cas, left, &Rational::zero(), budget)?;
            true
        }
        Claim::Le { left, right } if !lower && left == remainder => {
            literal(cas, right, &modulus.sub(&Rational::one(), budget)?, budget)?;
            true
        }
        Claim::EuclideanDivision {
            modulus: m,
            remainder: r,
            ..
        } => m == modulus && r == remainder,
        _ => false,
    };
    if valid { Ok(()) } else { Err(invalid()) }
}

/// The displayed equality must retain the exact source, quotient and remainder.
fn witness_equation(
    cas: &Cas,
    right: &Handle,
    modulus: &Rational,
    quotient: &Handle,
    remainder: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let sum = cas.state.expression(cas.checked(right, budget)?, budget)?;
    budget.work(1, AT)?;
    if sum.operator != Operator::Add || sum.operands.len() != 2 {
        return Err(invalid());
    }
    if sum.operands[1] != cas.checked(remainder, budget)? {
        return Err(invalid());
    }
    let product = cas.state.expression(sum.operands[0], budget)?;
    budget.work(1, AT)?;
    if product.operator != Operator::Mul
        || product.operands.len() != 2
        || product.operands[1] != cas.checked(quotient, budget)?
    {
        return Err(invalid());
    }
    literal(cas, &cas.handle(product.operands[0]), modulus, budget)
}

/// The F witness checks all six separately proved slots in the stated order.
pub(crate) fn witness(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::Integer(statement) = &draft.conclusion else {
        return Err(invalid());
    };
    let Claim::ResidueWitness {
        k,
        modulus,
        quotient,
        remainder,
    } = &statement.claim
    else {
        return Err(invalid());
    };
    let [
        defined_k,
        defined_q,
        defined_r,
        equation_proof,
        lower,
        upper,
    ] = premises
    else {
        return Err(invalid());
    };
    crate::statement::no_payload(draft, InvalidCode::Rule, AT)?;
    crate::integer::validate(cas, statement, budget)?;
    for (proof, term) in [
        (defined_k, k),
        (defined_q, quotient),
        (defined_r, remainder),
    ] {
        defined(proof, &statement.frame, term, budget)?;
    }
    equation(
        cas,
        equation_proof,
        &statement.frame,
        k,
        modulus,
        quotient,
        remainder,
        budget,
    )?;
    bound(
        cas,
        lower,
        &statement.frame,
        remainder,
        modulus,
        true,
        budget,
    )?;
    bound(
        cas,
        upper,
        &statement.frame,
        remainder,
        modulus,
        false,
        budget,
    )?;
    crate::statement::premise_conditions(cas, premises, budget)
}

/// The T cover reconstructs every guard in the finite Euclidean interval.
pub(crate) fn cover(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::Integer(statement) = &draft.conclusion else {
        return Err(invalid());
    };
    let Claim::ResidueCover { k, modulus, edges } = &statement.claim else {
        return Err(invalid());
    };
    let [source] = premises else {
        return Err(invalid());
    };
    crate::statement::no_payload(draft, InvalidCode::Rule, AT)?;
    crate::integer::validate(cas, statement, budget)?;
    let Claim::EuclideanDivision {
        k: source_k,
        modulus: source_modulus,
        quotient,
        remainder,
    } = claim(source, &statement.frame, budget)?
    else {
        return Err(invalid());
    };
    if source_k != k || source_modulus != modulus {
        return Err(invalid());
    }
    budget.check(
        BudgetKind::ProofNodes,
        u64::try_from(edges.len()).map_err(|_| invalid())?,
        AT,
    )?;
    if Rational::from_ratio(
        i64::try_from(edges.len()).map_err(|_| invalid())?,
        1,
        budget,
    )? != *modulus
    {
        return Err(invalid());
    }
    for (index, edge) in edges.iter().enumerate() {
        budget.work(1, AT)?;
        let residue =
            Rational::from_ratio(i64::try_from(index).map_err(|_| invalid())?, 1, budget)?;
        budget.work(2, AT)?;
        if edge.residue != residue || edge.quotient != *quotient {
            return Err(invalid());
        }
        let region = cas
            .state
            .region(cas.checked(&edge.guard, budget)?, budget)?;
        let RegionExpr::GuardTrue { base, predicate } = &region.expression else {
            return Err(invalid());
        };
        if *base != cas.checked(&statement.frame.domain, budget)? {
            return Err(invalid());
        }
        let Vertex::Condition(condition) = cas.state.node(*predicate, budget)? else {
            return Err(invalid());
        };
        if condition.kind != PredicateKind::Equal
            || condition.arguments.len() != 2
            || condition.arguments[0] != cas.checked(remainder, budget)?
        {
            return Err(invalid());
        }
        literal(cas, &cas.handle(condition.arguments[1]), &residue, budget)?;
    }
    crate::statement::premise_conditions(cas, premises, budget)
}

/// Check the finite affine modes that construct definedness, equality and order.
#[expect(
    clippy::too_many_lines,
    reason = "the closed affine mode inventory is checked together"
)]
pub(crate) fn affine(
    cas: &mut Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::Integer(statement) = &draft.conclusion else {
        return Err(invalid());
    };
    let Certificate::IntegerAffine(mode) = &draft.certificate else {
        return Err(invalid());
    };
    if !matches!(mode.as_ref(), AffineMode::Substitute) && !draft.substitutions.is_empty() {
        return Err(invalid());
    }
    crate::integer::validate(cas, statement, budget)?;
    let mut substituted_conditions = None;
    match (mode.as_ref(), &statement.claim) {
        (AffineMode::DefinedLeaf, Claim::Defined(term)) => {
            if !premises.is_empty() {
                return Err(invalid());
            }
            let expression = cas.state.expression(cas.checked(term, budget)?, budget)?;
            let valid = match &expression.operator {
                Operator::Rational(value) => value.is_integer() && expression.operands.is_empty(),
                Operator::Free(_) => expression.operands.is_empty(),
                _ => false,
            };
            if !valid {
                return Err(invalid());
            }
        }
        (AffineMode::DefinedSum, Claim::Defined(term)) => {
            let [left, right] = premises else {
                return Err(invalid());
            };
            let expression = cas.state.expression(cas.checked(term, budget)?, budget)?;
            if expression.operator != Operator::Add || expression.operands.len() != 2 {
                return Err(invalid());
            }
            defined(
                left,
                &statement.frame,
                &cas.handle(expression.operands[0]),
                budget,
            )?;
            defined(
                right,
                &statement.frame,
                &cas.handle(expression.operands[1]),
                budget,
            )?;
        }
        (AffineMode::DefinedMultiple, Claim::Defined(term)) => {
            let [child] = premises else {
                return Err(invalid());
            };
            let expression = cas.state.expression(cas.checked(term, budget)?, budget)?;
            if expression.operator == Operator::Neg && expression.operands.len() == 1 {
                defined(
                    child,
                    &statement.frame,
                    &cas.handle(expression.operands[0]),
                    budget,
                )?;
            } else if expression.operator == Operator::Mul && expression.operands.len() == 2 {
                let left = cas.handle(expression.operands[0]);
                let right = cas.handle(expression.operands[1]);
                let coefficient_left = crate::integer::literal(cas, &left, budget)?;
                let coefficient_right = crate::integer::literal(cas, &right, budget)?;
                match (coefficient_left, coefficient_right) {
                    (Some(_), _) => defined(child, &statement.frame, &right, budget)?,
                    (None, Some(_)) => defined(child, &statement.frame, &left, budget)?,
                    _ => return Err(invalid()),
                }
            } else {
                return Err(invalid());
            }
        }
        (AffineMode::Equality, Claim::Equality { left, right }) => {
            let [defined_left, defined_right, atoms @ ..] = premises else {
                return Err(invalid());
            };
            defined(defined_left, &statement.frame, left, budget)?;
            defined(defined_right, &statement.frame, right, budget)?;
            let left_map = crate::integer_affine::read(cas, left, budget)?;
            let right_map = crate::integer_affine::read(cas, right, budget)?;
            let all = left_map.plus(&right_map, budget)?;
            if atoms.len() != all.atoms.len() {
                return Err(invalid());
            }
            for (proof, atom) in atoms.iter().zip(&all.atoms) {
                defined(proof, &statement.frame, &cas.handle(*atom), budget)?;
            }
            crate::integer_affine::equal(&left_map, &right_map)?;
        }
        (
            AffineMode::Le {
                views,
                weights,
                constant,
            },
            Claim::Le { left, right },
        ) => {
            let [defined_left, defined_right, inequalities @ ..] = premises else {
                return Err(invalid());
            };
            defined(defined_left, &statement.frame, left, budget)?;
            defined(defined_right, &statement.frame, right, budget)?;
            if inequalities.len() != weights.len() || views.len() != weights.len() {
                return Err(invalid());
            }
            nonnegative_integer(constant, budget)?;
            let mut sum = crate::integer_affine::Linear::constant(constant.clone());
            for ((proof, view), weight) in inequalities.iter().zip(views).zip(weights) {
                nonnegative_integer(weight, budget)?;
                let difference = match (view, claim(proof, &statement.frame, budget)?) {
                    (LeSource::Direct, Claim::Le { left: a, right: b }) => {
                        crate::integer_affine::read(cas, b, budget)?
                            .minus(&crate::integer_affine::read(cas, a, budget)?, budget)?
                    }
                    (LeSource::DivisionLower, Claim::EuclideanDivision { remainder, .. }) => {
                        crate::integer_affine::read(cas, remainder, budget)?
                    }
                    (
                        LeSource::DivisionUpper,
                        Claim::EuclideanDivision {
                            modulus, remainder, ..
                        },
                    ) => crate::integer_affine::Linear::constant(
                        modulus.sub(&Rational::one(), budget)?,
                    )
                    .minus(
                        &crate::integer_affine::read(cas, remainder, budget)?,
                        budget,
                    )?,
                    _ => return Err(invalid()),
                };
                sum = sum.plus(&difference.scaled(weight, budget)?, budget)?;
            }
            let difference = crate::integer_affine::read(cas, right, budget)?
                .minus(&crate::integer_affine::read(cas, left, budget)?, budget)?;
            crate::integer_affine::equal(&difference, &sum)?;
        }
        (AffineMode::EqualityTransport { paths }, _) => {
            let [source, equality] = premises else {
                return Err(invalid());
            };
            let source_claim = claim(source, &statement.frame, budget)?;
            match &equality.judgment.statement {
                Statement::Integer(proof)
                    if proof.frame == statement.frame
                        && matches!(&proof.claim, Claim::Equality { .. }) =>
                {
                    let Claim::Equality {
                        left: old,
                        right: new,
                    } = &proof.claim
                    else {
                        return Err(invalid());
                    };
                    transport(cas, source_claim, &statement.claim, old, new, paths, budget)?;
                }
                Statement::Integer(proof) if matches!(&proof.claim, Claim::ResidueCover { .. }) => {
                    let Claim::ResidueCover { k, .. } = &proof.claim else {
                        return Err(invalid());
                    };
                    if !matches!(source_claim, Claim::Equality { left, right } if left == k && right == k)
                        || !matches!(&statement.claim, Claim::Equality { left, .. } if left == k)
                        || paths.len() != 1
                        || paths[0].as_slice() != [1]
                    {
                        return Err(invalid());
                    }
                    let (old, new) = cover_replacement(
                        cas,
                        proof,
                        &statement.frame,
                        source_claim,
                        &statement.claim,
                        paths,
                        budget,
                    )?;
                    transport(
                        cas,
                        source_claim,
                        &statement.claim,
                        &old,
                        &new,
                        paths,
                        budget,
                    )?;
                }
                _ => return Err(invalid()),
            }
        }
        (AffineMode::Restrict, _) => {
            let [source, inclusion] = premises else {
                return Err(invalid());
            };
            let Statement::Integer(original) = &source.judgment.statement else {
                return Err(invalid());
            };
            let Statement::Subset { subset, superset } = &inclusion.judgment.statement else {
                return Err(invalid());
            };
            if subset != &statement.frame.domain
                || superset != &original.frame.domain
                || inclusion.judgment.context != statement.frame.context
                || original.frame.binders != statement.frame.binders
                || !crate::context_check::ancestor(
                    cas,
                    cas.checked(&original.frame.context, budget)?,
                    cas.checked(&statement.frame.context, budget)?,
                    budget,
                )?
            {
                return Err(invalid());
            }
            let projected = if let Claim::Defined(term) = &statement.claim {
                match defined(source, &original.frame, term, budget) {
                    Ok(()) => true,
                    Err(fault) if matches!(fault.kind, FaultKind::Exhausted { .. }) => {
                        return Err(fault);
                    }
                    Err(_) => false,
                }
            } else {
                false
            };
            if projected {
                // A source projection remains defined on every checked subdomain.
            } else {
                restricted(
                    cas,
                    &original.claim,
                    &statement.claim,
                    &statement.frame.domain,
                    budget,
                )?;
            }
        }
        (AffineMode::Substitute, _) => {
            let (source, rest) = premises.split_first().ok_or_else(invalid)?;
            let (implication, replacements) = rest.split_last().ok_or_else(invalid)?;
            let Statement::Integer(original) = &source.judgment.statement else {
                return Err(invalid());
            };
            if replacements.len() != original.frame.binders.len()
                || draft.substitutions.len() != replacements.len()
            {
                return Err(invalid());
            }
            for ((binder, replacement), proof) in original
                .frame
                .binders
                .iter()
                .zip(&draft.substitutions)
                .zip(replacements)
            {
                let expression = cas.state.expression(cas.checked(binder, budget)?, budget)?;
                let Operator::Free(key) = &expression.operator else {
                    return Err(invalid());
                };
                if replacement.key != *key {
                    return Err(invalid());
                }
                defined(proof, &statement.frame, &replacement.replacement, budget)?;
            }
            let transformed_domain =
                cas.substitute(&original.frame.domain, &draft.substitutions, budget)?;
            // Cover guards have base σ(D). A narrower destination E must use
            // the checked Restrict mode so every published guard meets E.
            if matches!(statement.claim, Claim::ResidueCover { .. })
                && statement.frame.domain != transformed_domain
            {
                return Err(invalid());
            }
            let Statement::Subset { subset, superset } = &implication.judgment.statement else {
                return Err(invalid());
            };
            if implication.judgment.context != statement.frame.context
                || subset != &statement.frame.domain
                || substituted_claim(cas, &original.claim, &draft.substitutions, budget)?
                    != statement.claim
            {
                return Err(invalid());
            }
            substituted_hypotheses(
                cas,
                source,
                &transformed_domain,
                superset,
                &draft.substitutions,
                budget,
            )?;
            substituted_conditions = Some(substitution_conditions(
                cas,
                source,
                &premises[1..],
                &statement.frame.context,
                &draft.substitutions,
                budget,
            )?);
        }
        _ => return Err(invalid()),
    }
    substituted_conditions.map_or_else(
        || crate::statement::premise_conditions(cas, premises, budget),
        Ok,
    )
}

/// Last checked inclusion contains the simultaneously substituted used assumptions.
fn substituted_hypotheses(
    cas: &mut Cas,
    source: &CheckedApplication,
    domain: &Handle,
    implied: &Handle,
    substitutions: &[crate::substitution::Substitution],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let mut current = cas.checked(implied, budget)?;
    for used in source.conditions.hypotheses.iter().rev() {
        if used.slot == 0 {
            continue;
        }
        let predicate = crate::context_check::predicate(cas, used, budget)?;
        let expected = cas.substitute(&predicate, substitutions, budget)?;
        let region = cas.state.region(current, budget)?;
        let RegionExpr::GuardTrue { base, predicate } = &region.expression else {
            return Err(invalid());
        };
        if *predicate != cas.checked(&expected, budget)? {
            return Err(invalid());
        }
        current = *base;
    }
    if current != cas.checked(domain, budget)? {
        return Err(invalid());
    }
    Ok(())
}

/// Preserve every original condition after capture-safe substitution.
fn substitution_conditions(
    cas: &mut Cas,
    source: &CheckedApplication,
    other: &[CheckedApplication],
    context: &Handle,
    substitutions: &[crate::substitution::Substitution],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let mut result = crate::statement::premise_conditions(cas, other, budget)?;
    let count = source
        .conditions
        .requirements
        .len()
        .checked_add(source.conditions.residuals.len())
        .ok_or_else(invalid)?;
    budget.check(
        BudgetKind::ConditionAtoms,
        u64::try_from(count).map_err(|_| invalid())?,
        AT,
    )?;
    result
        .requirements
        .try_reserve(count)
        .map_err(|_| Fault::allocation(AT))?;
    result
        .residuals
        .try_reserve(count)
        .map_err(|_| Fault::allocation(AT))?;
    for required in source
        .conditions
        .requirements
        .iter()
        .chain(&source.conditions.residuals)
    {
        budget.work(1, AT)?;
        let mut transformed = required.clone();
        transformed.home.clone_from(context);
        transformed.region = cas.substitute(&required.region, substitutions, budget)?;
        transformed.predicate = cas.substitute(&required.predicate, substitutions, budget)?;
        result.requirements.push(transformed.clone());
        result.residuals.push(transformed);
    }
    Ok(result)
}

/// Apply the already checked simultaneous binder map to every claim dependency.
fn substituted_claim(
    cas: &mut Cas,
    source: &Claim,
    substitutions: &[crate::substitution::Substitution],
    budget: &mut Budget,
) -> Result<Claim, Fault> {
    let roles = source.role_count()?;
    budget.check(
        BudgetKind::ProofNodes,
        u64::try_from(roles).map_err(|_| invalid())?,
        AT,
    )?;
    budget.work(u64::try_from(roles).map_err(|_| invalid())?, AT)?;
    let mut result = source.clone();
    let mut replace = |term: &mut Handle| -> Result<(), Fault> {
        *term = cas.substitute(term, substitutions, budget)?;
        Ok(())
    };
    match &mut result {
        Claim::Defined(term) => replace(term)?,
        Claim::Equality { left, right } | Claim::Le { left, right } => {
            replace(left)?;
            replace(right)?;
        }
        Claim::EuclideanDivision {
            k,
            quotient,
            remainder,
            ..
        }
        | Claim::ResidueWitness {
            k,
            quotient,
            remainder,
            ..
        } => {
            replace(k)?;
            replace(quotient)?;
            replace(remainder)?;
        }
        Claim::ResidueCover { k, edges, .. } => {
            replace(k)?;
            for edge in edges {
                replace(&mut edge.guard)?;
                replace(&mut edge.quotient)?;
            }
        }
    }
    Ok(result)
}

/// Restriction preserves an exact claim or intersects every guarded cover edge.
fn restricted(
    cas: &Cas,
    source: &Claim,
    target: &Claim,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    if source == target && !matches!(source, Claim::ResidueCover { .. }) {
        return Ok(());
    }
    let (
        Claim::ResidueCover {
            k: source_k,
            modulus: source_m,
            edges: source_edges,
        },
        Claim::ResidueCover {
            k: target_k,
            modulus: target_m,
            edges: target_edges,
        },
    ) = (source, target)
    else {
        return Err(invalid());
    };
    if source_k != target_k || source_m != target_m || source_edges.len() != target_edges.len() {
        return Err(invalid());
    }
    for (left, right) in source_edges.iter().zip(target_edges) {
        budget.work(1, AT)?;
        if left.residue != right.residue || left.quotient != right.quotient {
            return Err(invalid());
        }
        let region = cas
            .state
            .region(cas.checked(&right.guard, budget)?, budget)?;
        let RegionExpr::Meet(parts) = &region.expression else {
            return Err(invalid());
        };
        if parts.len() != 2
            || !parts.contains(&cas.checked(&left.guard, budget)?)
            || !parts.contains(&cas.checked(domain, budget)?)
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Require a nonnegative exact Integer coefficient.
fn nonnegative_integer(value: &Rational, budget: &Budget) -> Result<(), Fault> {
    value.check(budget, AT)?;
    if !value.is_integer() || value.is_negative() {
        return Err(invalid());
    }
    Ok(())
}

/// Exact term roots of two otherwise identical typed claims.
fn transport_roots<'a>(
    source: &'a Claim,
    target: &'a Claim,
) -> Result<Vec<(&'a Handle, &'a Handle)>, Fault> {
    let roots = match (source, target) {
        (Claim::Defined(a), Claim::Defined(b)) => vec![(a, b)],
        (
            Claim::Equality {
                left: source_left,
                right: source_right,
            }
            | Claim::Le {
                left: source_left,
                right: source_right,
            },
            Claim::Equality {
                left: target_left,
                right: target_right,
            }
            | Claim::Le {
                left: target_left,
                right: target_right,
            },
        ) if std::mem::discriminant(source) == std::mem::discriminant(target) => {
            vec![(source_left, target_left), (source_right, target_right)]
        }
        (
            Claim::EuclideanDivision {
                k: source_k,
                modulus: source_modulus,
                quotient: source_quotient,
                remainder: source_remainder,
            }
            | Claim::ResidueWitness {
                k: source_k,
                modulus: source_modulus,
                quotient: source_quotient,
                remainder: source_remainder,
            },
            Claim::EuclideanDivision {
                k: target_k,
                modulus: target_modulus,
                quotient: target_quotient,
                remainder: target_remainder,
            }
            | Claim::ResidueWitness {
                k: target_k,
                modulus: target_modulus,
                quotient: target_quotient,
                remainder: target_remainder,
            },
        ) if std::mem::discriminant(source) == std::mem::discriminant(target)
            && source_modulus == target_modulus =>
        {
            vec![
                (source_k, target_k),
                (source_quotient, target_quotient),
                (source_remainder, target_remainder),
            ]
        }
        (
            Claim::ResidueCover {
                k: source_k,
                modulus: source_modulus,
                edges: source_edges,
            },
            Claim::ResidueCover {
                k: target_k,
                modulus: target_modulus,
                edges: target_edges,
            },
        ) if source_modulus == target_modulus && source_edges.len() == target_edges.len() => {
            let mut roots = vec![(source_k, target_k)];
            for (left, right) in source_edges.iter().zip(target_edges) {
                if left.guard != right.guard || left.residue != right.residue {
                    return Err(invalid());
                }
                roots.push((&left.quotient, &right.quotient));
            }
            roots
        }
        _ => return Err(invalid()),
    };
    Ok(roots)
}

/// A guarded cover projects its exact quotient equation into one local frame.
fn cover_replacement(
    cas: &Cas,
    cover: &crate::integer::Statement,
    frame: &Frame,
    source: &Claim,
    target: &Claim,
    paths: &[Vec<u32>],
    budget: &mut Budget,
) -> Result<(Handle, Handle), Fault> {
    let Claim::ResidueCover { k, modulus, edges } = &cover.claim else {
        return Err(invalid());
    };
    let context = cas
        .state
        .context(cas.checked(&frame.context, budget)?, budget)?;
    if cover.frame.binders != frame.binders
        || context.parent != Some(cas.checked(&cover.frame.context, budget)?)
        || context.admissible != cas.checked(&frame.domain, budget)?
        || !context.frame.is_empty()
    {
        return Err(invalid());
    }
    let restriction = context.restriction.ok_or_else(invalid)?;
    let mut matching = None;
    for edge in edges {
        budget.work(1, AT)?;
        if edge.guard.logical_id() == restriction {
            matching = Some(edge);
            break;
        }
    }
    let edge = matching.ok_or_else(invalid)?;
    let first = paths.first().ok_or_else(invalid)?;
    let (roots, position) = (
        transport_roots(source, target)?,
        usize::try_from(*first.first().ok_or_else(invalid)?).map_err(|_| invalid())?,
    );
    let (_, new_root) = roots.get(position).ok_or_else(invalid)?;
    let mut replacement = (*new_root).clone();
    for index in first.iter().skip(1) {
        let node = cas
            .state
            .expression(cas.checked(&replacement, budget)?, budget)?;
        replacement = cas.handle(
            *node
                .operands
                .get(usize::try_from(*index).map_err(|_| invalid())?)
                .ok_or_else(invalid)?,
        );
    }
    let node = cas
        .state
        .expression(cas.checked(&replacement, budget)?, budget)?;
    if node.operator != Operator::Add || node.operands.len() != 2 {
        return Err(invalid());
    }
    let remainder = cas.handle(node.operands[1]);
    literal(cas, &remainder, &edge.residue, budget)?;
    witness_equation(
        cas,
        &replacement,
        modulus,
        &edge.quotient,
        &remainder,
        budget,
    )?;
    Ok((k.clone(), replacement))
}

/// Explicit root-prefixed paths account for every changed operand occurrence.
fn transport(
    cas: &Cas,
    source: &Claim,
    target: &Claim,
    old: &Handle,
    new: &Handle,
    paths: &[Vec<u32>],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let roots = transport_roots(source, target)?;
    let mut previous = None;
    for path in paths {
        budget.work(u64::try_from(path.len()).map_err(|_| invalid())?, AT)?;
        if path.is_empty() || previous.is_some_and(|prior: &Vec<u32>| prior >= path) {
            return Err(invalid());
        }
        if usize::try_from(path[0]).map_err(|_| invalid())? >= roots.len() {
            return Err(invalid());
        }
        previous = Some(path);
    }
    for (root, (left, right)) in roots.iter().enumerate() {
        budget.work(u64::try_from(paths.len()).map_err(|_| invalid())?, AT)?;
        let mut selected = Vec::new();
        selected
            .try_reserve(paths.len())
            .map_err(|_| Fault::allocation(AT))?;
        for path in paths {
            if usize::try_from(path[0]).ok() == Some(root) {
                selected.push(&path[1..]);
            }
        }
        compare_paths(cas, left, right, old, new, &selected, budget)?;
    }
    Ok(())
}

/// Recurse only through declared paths, requiring all siblings to be identical.
fn compare_paths(
    cas: &Cas,
    left: &Handle,
    right: &Handle,
    old: &Handle,
    new: &Handle,
    paths: &[&[u32]],
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    if paths.is_empty() {
        return if left == right {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    if paths.iter().any(|path| path.is_empty()) {
        return if paths.len() == 1 && left == old && right == new {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    let source = cas.state.expression(cas.checked(left, budget)?, budget)?;
    let target = cas.state.expression(cas.checked(right, budget)?, budget)?;
    if source.operator != target.operator
        || source.sort != target.sort
        || source.header != target.header
        || source.scope != target.scope
        || source.binding != target.binding
        || source.operands.len() != target.operands.len()
    {
        return Err(invalid());
    }
    for (index, (a, b)) in source.operands.iter().zip(&target.operands).enumerate() {
        budget.work(u64::try_from(paths.len()).map_err(|_| invalid())?, AT)?;
        let mut chosen = Vec::new();
        chosen
            .try_reserve(paths.len())
            .map_err(|_| Fault::allocation(AT))?;
        for path in paths {
            if path.first().copied() == u32::try_from(index).ok() {
                chosen.push(&path[1..]);
            }
        }
        compare_paths(
            cas,
            &cas.handle(*a),
            &cas.handle(*b),
            old,
            new,
            &chosen,
            budget,
        )?;
    }
    Ok(())
}
