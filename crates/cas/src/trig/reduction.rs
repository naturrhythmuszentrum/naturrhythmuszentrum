// SPDX-License-Identifier: AGPL-3.0-only
//! Exact concrete quadrant reconstruction with original equality evidence.

use super::{defined::operand, definedness, value_term};
use crate::budget::Budget;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle};
use crate::model::{AtomicSort, Field, Operator, Sort};
use crate::number::Rational;
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, DomainContract, ScopedConditions, Statement,
    VerifiedWitness,
};
use crate::rule::Primitive;

/// Location of concrete reduction guard failures.
const AT: Location = Location::new("trigonometric reduction");

/// Refuse a mismatched concrete reduction premise or conclusion.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::EndpointMismatch, AT)
}

/// Derive the exact Euclidean quotient and residue without narrowing `k`.
pub(crate) fn quadrant(k: &Rational, budget: &mut Budget) -> Result<(Rational, u8), Fault> {
    let (quotient, residue) = super::residue(k, budget)?;
    for candidate in 0_u8..4 {
        if residue == Rational::from_ratio(i64::from(candidate), 1, budget)? {
            return Ok((quotient, candidate));
        }
    }
    Err(invalid())
}

/// Check the two closed trigonometric nodes and the parity sign on the base.
pub(crate) fn function(
    cas: &Cas,
    left: &Handle,
    right: &Handle,
    residue: u8,
    base: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let left_value = cas.state.expression(cas.checked(left, budget)?, budget)?;
    let sine = match left_value.operator {
        Operator::Sine => true,
        Operator::Cosine => false,
        _ => return Err(invalid()),
    };
    let original = operand(cas, left, budget)?;
    let negative = (sine && residue >= 2) || (!sine && (residue == 1 || residue == 2));
    let swapped = residue % 2 == 1;
    let expected = if sine ^ swapped {
        Operator::Sine
    } else {
        Operator::Cosine
    };
    let right_id = cas.checked(right, budget)?;
    let inner = if negative {
        crate::rule_check::unary(&cas.state, right_id, &Operator::Neg, budget)?
    } else {
        right_id
    };
    let right_argument = crate::rule_check::unary(&cas.state, inner, &expected, budget)?;
    if cas.handle(right_argument) != *base {
        return Err(invalid());
    }
    let base_value = cas.state.expression(cas.checked(base, budget)?, budget)?;
    let right_value = cas.state.expression(right_id, budget)?;
    let real = Sort::Value(AtomicSort::Scalar(Field::Real));
    for value in [left_value, base_value, right_value] {
        crate::rule_check::prepay_shape(value, budget)?;
        if value.sort != real
            || value.header != left_value.header
            || value.scope != left_value.scope
            || value.ambient != left_value.ambient
            || value.space.is_some()
            || value.domain.is_some()
        {
            return Err(invalid());
        }
    }
    Ok(original)
}

/// The independent checker consumes original definedness, integer and equality evidence.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::Equality {
        left,
        right,
        domain,
        domain_contract: DomainContract::DefinedAndEqual,
    } = &draft.conclusion
    else {
        return Err(invalid());
    };
    let [guard, integer, equality] = premises else {
        return Err(invalid());
    };
    if draft.certificate != Certificate::None
        || !draft.substitutions.is_empty()
        || premises
            .iter()
            .any(|premise| premise.judgment.context != draft.context)
    {
        return Err(invalid());
    }
    let Statement::HalfPiWitness {
        u: shift,
        k,
        context,
        domain: integer_domain,
    } = &integer.judgment.statement
    else {
        return Err(invalid());
    };
    if context != &draft.context || integer_domain != domain {
        return Err(invalid());
    }
    let (_, residue) = quadrant(k, budget)?;
    let Statement::Equality {
        left: original_argument,
        right: sum,
        domain: equality_domain,
        domain_contract: DomainContract::DefinedAndEqual,
    } = &equality.judgment.statement
    else {
        return Err(invalid());
    };
    if equality_domain != domain {
        return Err(invalid());
    }
    let (base_id, shift_id) = crate::rule_check::binary(
        &cas.state,
        cas.checked(sum, budget)?,
        &Operator::Add,
        budget,
    )?;
    if cas.handle(shift_id) != *shift {
        return Err(invalid());
    }
    let base = cas.handle(base_id);
    let original = function(cas, left, right, residue, &base, budget)?;
    if original != *original_argument {
        return Err(invalid());
    }
    definedness(cas, &original, domain, &guard.judgment.statement, budget)?;
    let mut conditions = ScopedConditions::default();
    for premise in premises {
        crate::statement::merge(cas, &mut conditions, &premise.conditions, budget)?;
    }
    Ok(conditions)
}

impl Cas {
    /// Publish one concrete exact sine or cosine quadrant equality on the original domain.
    ///
    /// The ordered proofs are original definedness, a checked half-Pi integer witness
    /// for the shift, and equality of the original argument with `base + shift`.
    /// # Errors
    /// Refuses altered original operands, domains, integer evidence and resources.
    pub fn trig_reduction(
        &mut self,
        function: &Handle,
        base: &Handle,
        guard: &Handle,
        integer: &Handle,
        equality: &Handle,
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.proof_limits(budget, |cas, budget| {
            cas.transaction(budget, |cas, budget| {
                let operator = cas
                    .state
                    .expression(cas.checked(function, budget)?, budget)?
                    .operator
                    .clone();
                let sine = match operator {
                    Operator::Sine => true,
                    Operator::Cosine => false,
                    _ => return Err(invalid()),
                };
                let proofs = [guard, integer, equality];
                let mut premises = Vec::new();
                for proof in proofs {
                    premises.push(crate::proof_view::application(
                        cas,
                        cas.checked(proof, budget)?,
                        budget,
                    )?);
                }
                let Statement::HalfPiWitness { k, .. } = &premises[1].judgment.statement else {
                    return Err(invalid());
                };
                let (_, residue) = quadrant(k, budget)?;
                let negative = (sine && residue >= 2) || (!sine && (residue == 1 || residue == 2));
                let swapped = residue % 2 == 1;
                let inner = value_term(
                    cas,
                    function,
                    if sine ^ swapped {
                        Operator::Sine
                    } else {
                        Operator::Cosine
                    },
                    vec![base.clone()],
                    budget,
                )?;
                let right = if negative {
                    value_term(cas, function, Operator::Neg, vec![inner], budget)?
                } else {
                    inner
                };
                let domain = match &premises[0].judgment.statement {
                    Statement::PredicateFact { region, .. } => region.clone(),
                    Statement::DefinedDomain { domain, .. } => domain.clone(),
                    _ => return Err(invalid()),
                };
                let draft = ApplicationDraft {
                    rule: Primitive::TrigReduction,
                    context: premises[0].judgment.context.clone(),
                    conclusion: Statement::Equality {
                        left: function.clone(),
                        right,
                        domain,
                        domain_contract: DomainContract::DefinedAndEqual,
                    },
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::None,
                };
                let mut checked =
                    crate::scoped_check::check_application(cas, &draft, &premises, budget)?;
                checked
                    .premises
                    .extend(proofs.iter().map(|proof| proof.logical_id()));
                let result = cas.publish_scoped(checked, budget)?;
                cas.seal_scoped(&result, budget)
            })
        })
    }
}
