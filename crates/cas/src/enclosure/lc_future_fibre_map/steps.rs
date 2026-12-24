// SPDX-License-Identifier: AGPL-3.0-only
//! Closed local implications for the first original-to-future graph bridge.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the registered bridge consumes closed step records"
    )
)]

use super::{AT, domain, graph_term, invalid};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::ContextDraft;
use crate::graph::{Draft, LogicalId, Reference, Vertex};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::proof_model::{ConstructorLaw, DomainContract, Statement, VerifiedWitness};
use crate::substitution::Substitution;
use crate::{Cas, Fault, Handle, Rational};
use std::mem::size_of;

/// One local implication with its exact graph domain and ordered endpoints.
/// `RegionMeet` instead uses source and target as the two region endpoints.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Implication {
    /// Predicate established on the source cell.
    pub source: Handle,
    /// Predicate established on that same cell after one closed step.
    pub target: Handle,
    /// Exact guarded domain, including the original restrictions.
    pub domain: Handle,
}

/// The closed bridge vocabulary; each external fact is a checked proof, never
/// a producer assertion about its statement or direction.
#[derive(Clone, Copy)]
pub(super) enum Step<'a> {
    /// The very same original predicate occurrence after substitution.
    SameOccurrence,
    /// Inclusion in one conjunct of the checked domain meet.
    RegionMeet {
        /// Checked inclusion from source region into target region.
        subset: &'a VerifiedWitness,
    },
    /// Equality of one comparison operand on this exact domain.
    EqualityTransport {
        /// Checked equality of the changed operand.
        equality: &'a VerifiedWitness,
    },
    /// Strict comparison implies its inclusive form with the same operand.
    StrictWeakening,
    /// Multiply both comparison sides by the checked positive physical rate.
    PositiveScale {
        /// Physical rate used on both sides of the comparison.
        rate: &'a Handle,
        /// Exact-domain proof that the rate is positive.
        positive: &'a VerifiedWitness,
    },
    /// Divide both sides by the checked positive physical rate.
    PositiveDivide {
        /// Same exact rate on both denominator sides.
        rate: &'a Handle,
        /// Exact-domain proof that the rate is positive.
        positive: &'a VerifiedWitness,
    },
    /// Add or subtract the same defined Real term on both comparison sides.
    CommonTranslation {
        /// Checked equality and definedness of the translated differences.
        equality: &'a VerifiedWitness,
    },
    /// Replace a fixed Integer selector under its exact equality authority.
    FixedInteger {
        /// Integer coordinate being fixed.
        coordinate: &'a Handle,
        /// Exact checked Integer cell value.
        value: &'a Rational,
        /// Checked exact-domain fact or true-face guard path.
        authority: FixedIntegerAuthority<'a>,
    },
    /// Exact nonnegative combination of independently authenticated guards.
    LinearOrder {
        /// Physical rate allowed in one rate-coordinate product.
        rate: &'a Handle,
        /// Complete original frame admitted to the bounded expansion.
        coordinates: &'a [Handle],
        /// Optional exact true-face Integer turn substitution.
        turn: Option<&'a super::linear_order::Turn<'a>>,
        /// Guard premises, their exact ordinals and nonnegative multipliers.
        premises: &'a [super::linear_order::Premise<'a>],
        /// Optional checked mathematical pi bounds for the residual.
        pi: Option<&'a crate::pi_bounds::PiBoundCertificate>,
    },
}

/// Two closed ways to authenticate an Integer equality on the implication domain.
#[derive(Clone, Copy)]
pub(super) enum FixedIntegerAuthority<'a> {
    /// A separately checked predicate fact.
    Fact(&'a VerifiedWitness),
    /// The exact true-face occurrence and every checked inclusion edge to it.
    GuardPath {
        /// Equality predicate retained in the guarded region.
        equality: &'a Handle,
        /// Checked path over the precise implication domain.
        inclusion: &'a super::domain::GuardInclusion,
    },
}

/// One ordered edge of a finite local derivation. The first source must be a
/// predicate already authenticated in the whole source domain by its caller.
pub(super) struct Link<'a> {
    /// Exact source and target predicates of this step.
    pub implication: Implication,
    /// One closed step and its checked premise edges.
    pub step: Step<'a>,
}

/// Check a finite derivation without inventing a premise for its first node.
/// The caller still has to authenticate `source` as a whole-domain fact and
/// compare `target` with one exact substituted target occurrence.
pub(super) fn check_chain(
    cas: &mut Cas,
    domain: &Handle,
    source: &Handle,
    target: &Handle,
    links: &[Link<'_>],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let count = u64::try_from(links.len()).map_err(|_| invalid())?;
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    budget.work(count.checked_add(1).ok_or_else(invalid)?, AT)?;
    cas.checked(domain, budget)?;
    cas.checked(source, budget)?;
    cas.checked(target, budget)?;
    if links.is_empty() {
        return if source == target {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    let mut previous = source;
    for link in links {
        if link.implication.domain != *domain || link.implication.source != *previous {
            return Err(invalid());
        }
        check(cas, &link.implication, link.step, budget)?;
        previous = &link.implication.target;
    }
    if previous != target {
        return Err(invalid());
    }
    Ok(())
}

/// Reopen a checked proof edge and compare the final application with the
/// sealed witness; this never trusts the witness's public statement alone.
fn checked_application(
    cas: &Cas,
    witness: &VerifiedWitness,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<crate::proof_model::CheckedApplication, Fault> {
    if !witness.is_unconditional() {
        return Err(invalid());
    }
    let proof = cas.checked(witness.proof(), budget)?;
    let application = crate::proof_view::application(cas, proof, budget)?;
    if application.judgment != *witness.judgment() {
        return Err(invalid());
    }
    let context = cas
        .state
        .context(cas.checked(&application.judgment.context, budget)?, budget)?;
    let region = cas.state.region(cas.checked(domain, budget)?, budget)?;
    if context.admissible != domain.logical_id() || context.header_id != region.header {
        return Err(invalid());
    }
    Ok(application)
}

/// Discharge only the two closed obligations that rational affine transport
/// can retain: a rate guard already in the complete cell, and structural
/// definedness checked again on the obligation's exact region.
#[expect(
    clippy::too_many_lines,
    reason = "each distinct scoped hypothesis and residual receives its own closed check"
)]
fn guarded_equality_application(
    cas: &mut Cas,
    witness: &VerifiedWitness,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<crate::proof_model::CheckedApplication, Fault> {
    let conditions = witness
        .hypotheses()
        .len()
        .checked_add(witness.judgment().residuals.len())
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, conditions as u64, AT)?;
    budget.work(conditions as u64, AT)?;
    let proof = cas.checked(witness.proof(), budget)?;
    let application = crate::proof_view::application(cas, proof, budget)?;
    if application.judgment != *witness.judgment() {
        return Err(invalid());
    }
    let context = cas
        .state
        .context(cas.checked(&application.judgment.context, budget)?, budget)?;
    let region = cas.state.region(cas.checked(domain, budget)?, budget)?;
    // Checked graph admission already keeps a context and its region in one
    // header. Keep the comparison here so a later proof producer cannot
    // weaken the guarded equality path by supplying a cross-header context.
    if context.parent.is_some()
        || context.admissible != domain.logical_id()
        || context.header_id != region.header
    {
        return Err(invalid());
    }
    let used = witness.hypotheses().len();
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (used as u64)
            .checked_mul(size_of::<LogicalId>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(used as u64, AT)?;
    let mut assumptions = Vec::new();
    assumptions
        .try_reserve_exact(used)
        .map_err(|_| Fault::allocation(AT))?;
    for hypothesis in witness.hypotheses() {
        if hypothesis.context != application.judgment.context {
            return Err(invalid());
        }
        let (_, condition) = context
            .assumptions
            .get(usize::try_from(hypothesis.slot).map_err(|_| invalid())?)
            .ok_or_else(invalid)?;
        assumptions.push(*condition);
    }
    for condition in assumptions {
        let Vertex::Condition(fact) = cas.state.node(condition, budget)? else {
            return Err(invalid());
        };
        let [rate] = fact.arguments.as_slice() else {
            return Err(invalid());
        };
        if fact.kind != PredicateKind::Positive || !fact.scope.is_empty() {
            return Err(invalid());
        }
        let header = cas.handle(fact.header);
        let rate = cas.handle(*rate);
        domain::positive_chain(cas, &header, domain, &rate, budget)?;
    }
    for residual in &witness.judgment().residuals {
        if residual.home != application.judgment.context
            || !residual.scope.is_empty()
            || residual.space.is_some()
        {
            return Err(invalid());
        }
        let Vertex::Condition(fact) = cas
            .state
            .node(cas.checked(&residual.predicate, budget)?, budget)?
        else {
            return Err(invalid());
        };
        let [argument] = fact.arguments.as_slice() else {
            return Err(invalid());
        };
        let region = cas
            .state
            .region(cas.checked(&residual.region, budget)?, budget)?;
        if fact.header != region.header || !fact.scope.is_empty() {
            return Err(invalid());
        }
        let kind = fact.kind.clone();
        let header = cas.handle(fact.header);
        let argument = cas.handle(*argument);
        match kind {
            PredicateKind::NonZero => {
                domain::positive_chain(cas, &header, &residual.region, &argument, budget)?;
            }
            PredicateKind::Defined => {
                let context = cas
                    .admit(
                        &[Draft::Context(ContextDraft::Root {
                            header: Reference::Existing(header),
                            admissible: Reference::Existing(residual.region.clone()),
                            assumptions: Vec::new(),
                        })],
                        budget,
                    )?
                    .pop()
                    .ok_or_else(invalid)?;
                let defined = cas.defined_total(&argument, &context, budget)?;
                if !defined.is_unconditional()
                    || defined.judgment().statement
                        != (Statement::PredicateFact {
                            region: residual.region.clone(),
                            predicate: residual.predicate.clone(),
                        })
                {
                    return Err(invalid());
                }
            }
            _ => return Err(invalid()),
        }
    }
    Ok(application)
}

/// Read a unary strict or inclusive comparison as the ordered difference of
/// its two original Real operands. No algebraic rewrite is inferred here.
pub(super) fn comparison(
    cas: &Cas,
    predicate: &Handle,
    budget: &mut Budget,
) -> Result<(PredicateKind, LogicalId, LogicalId, Handle), Fault> {
    let Vertex::Expression(node) = cas.state.node(cas.checked(predicate, budget)?, budget)? else {
        return Err(invalid());
    };
    let Operator::Predicate(kind @ (PredicateKind::Positive | PredicateKind::NonNegative)) =
        &node.operator
    else {
        return Err(invalid());
    };
    let [difference] = node.operands.as_slice() else {
        return Err(invalid());
    };
    let Vertex::Expression(term) = cas.state.node(*difference, budget)? else {
        return Err(invalid());
    };
    if term.operator != Operator::Sub
        || term.sort != Sort::Value(AtomicSort::Scalar(crate::model::Field::Real))
    {
        return Err(invalid());
    }
    let [left, right] = term.operands.as_slice() else {
        return Err(invalid());
    };
    Ok((kind.clone(), *left, *right, cas.handle(*difference)))
}

/// Check one rate-positivity theorem on exactly this guarded domain.
fn positive_rate(
    cas: &mut Cas,
    domain: &Handle,
    rate: &Handle,
    witness: &VerifiedWitness,
    budget: &mut Budget,
) -> Result<(), Fault> {
    cas.checked(rate, budget)?;
    let application = checked_application(cas, witness, domain, budget)?;
    match application.judgment.statement {
        Statement::PredicateFact { region, predicate } => {
            let Vertex::Condition(fact) =
                cas.state.node(cas.checked(&predicate, budget)?, budget)?
            else {
                return Err(invalid());
            };
            if region != *domain
                || fact.kind != PredicateKind::Positive
                || fact.arguments != [rate.logical_id()]
            {
                return Err(invalid());
            }
            Ok(())
        }
        Statement::Constructor {
            region,
            law: ConstructorLaw::Membership,
        } => {
            let header = cas.handle(cas.state.expression(rate.logical_id(), budget)?.header);
            let chain = domain::positive_chain(cas, &header, domain, rate, budget)?;
            if chain.positive_region != region {
                return Err(invalid());
            }
            Ok(())
        }
        _ => Err(invalid()),
    }
}

/// Read an exact binary graph operation and its two child identities.
fn binary(
    cas: &Cas,
    value: LogicalId,
    operator: &Operator,
    budget: &mut Budget,
) -> Result<[LogicalId; 2], Fault> {
    let Vertex::Expression(node) = cas.state.node(value, budget)? else {
        return Err(invalid());
    };
    let [left, right] = node.operands.as_slice() else {
        return Err(invalid());
    };
    if node.operator != *operator
        || node.sort != Sort::Value(AtomicSort::Scalar(crate::model::Field::Real))
    {
        return Err(invalid());
    }
    Ok([*left, *right])
}

/// One exact inclusion, equality or closed order step. The result remains a
/// local implication until the enclosing map proves every target occurrence.
#[expect(
    clippy::too_many_lines,
    reason = "each disjoint closed order rule has its own premise shape"
)]
pub(super) fn check(
    cas: &mut Cas,
    implication: &Implication,
    step: Step<'_>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let source = cas.checked(&implication.source, budget)?;
    let target = cas.checked(&implication.target, budget)?;
    cas.checked(&implication.domain, budget)?;
    match step {
        Step::SameOccurrence => {
            if source != target {
                return Err(invalid());
            }
        }
        Step::RegionMeet { subset } => {
            let application = checked_application(cas, subset, &implication.domain, budget)?;
            let Statement::Subset {
                subset: smaller,
                superset,
            } = application.judgment.statement
            else {
                return Err(invalid());
            };
            if smaller != implication.source || superset != implication.target {
                return Err(invalid());
            }
        }
        Step::EqualityTransport { equality } => {
            let (left_kind, left_a, left_b, _) = comparison(cas, &implication.source, budget)?;
            let (right_kind, right_a, right_b, _) = comparison(cas, &implication.target, budget)?;
            let changed = if left_a == right_a && left_b != right_b {
                Some([left_b, right_b])
            } else if left_b == right_b && left_a != right_a {
                Some([left_a, right_a])
            } else {
                None
            };
            let application =
                guarded_equality_application(cas, equality, &implication.domain, budget)?;
            let Statement::Equality {
                left,
                right,
                domain,
                domain_contract,
            } = application.judgment.statement
            else {
                return Err(invalid());
            };
            if left_kind != right_kind
                || domain != implication.domain
                || domain_contract != DomainContract::DefinedAndEqual
                || !changed.is_some_and(|[source, target]| {
                    (left.logical_id() == source && right.logical_id() == target)
                        || (left.logical_id() == target && right.logical_id() == source)
                })
            {
                return Err(invalid());
            }
        }
        Step::StrictWeakening => {
            let (left_kind, left_a, left_b, _) = comparison(cas, &implication.source, budget)?;
            let (right_kind, right_a, right_b, _) = comparison(cas, &implication.target, budget)?;
            if left_kind != PredicateKind::Positive
                || right_kind != PredicateKind::NonNegative
                || left_a != right_a
                || left_b != right_b
            {
                return Err(invalid());
            }
        }
        Step::PositiveScale { rate, positive } => {
            positive_rate(cas, &implication.domain, rate, positive, budget)?;
            let (left_kind, left_a, left_b, _) = comparison(cas, &implication.source, budget)?;
            let (right_kind, right_a, right_b, _) = comparison(cas, &implication.target, budget)?;
            let left_scaled = binary(cas, right_a, &Operator::Mul, budget)?;
            let right_scaled = binary(cas, right_b, &Operator::Mul, budget)?;
            if left_kind != right_kind
                || left_scaled != [rate.logical_id(), left_a]
                || right_scaled != [rate.logical_id(), left_b]
            {
                return Err(invalid());
            }
        }
        Step::PositiveDivide { rate, positive } => {
            positive_rate(cas, &implication.domain, rate, positive, budget)?;
            let (left_kind, left_a, left_b, _) = comparison(cas, &implication.source, budget)?;
            let (right_kind, right_a, right_b, _) = comparison(cas, &implication.target, budget)?;
            let left_divided = binary(cas, right_a, &Operator::Div, budget)?;
            let right_divided = binary(cas, right_b, &Operator::Div, budget)?;
            if left_kind != right_kind
                || left_divided != [left_a, rate.logical_id()]
                || right_divided != [left_b, rate.logical_id()]
            {
                return Err(invalid());
            }
        }
        Step::CommonTranslation { equality } => {
            let (left_kind, left_a, left_b, left_operand) =
                comparison(cas, &implication.source, budget)?;
            let (right_kind, right_a, right_b, right_operand) =
                comparison(cas, &implication.target, budget)?;
            if left_kind != right_kind {
                return Err(invalid());
            }
            let addition = (
                binary(cas, right_a, &Operator::Add, budget),
                binary(cas, right_b, &Operator::Add, budget),
            );
            let subtraction = (
                binary(cas, right_a, &Operator::Sub, budget),
                binary(cas, right_b, &Operator::Sub, budget),
            );
            let common = match (addition, subtraction) {
                ((Ok([a, h1]), Ok([b, h2])), _) if a == left_a && b == left_b && h1 == h2 => true,
                (_, (Ok([a, h1]), Ok([b, h2]))) if a == left_a && b == left_b && h1 == h2 => true,
                _ => false,
            };
            if !common {
                return Err(invalid());
            }
            let application = checked_application(cas, equality, &implication.domain, budget)?;
            let Statement::Equality {
                left,
                right,
                domain,
                domain_contract,
            } = application.judgment.statement
            else {
                return Err(invalid());
            };
            if domain != implication.domain
                || domain_contract != DomainContract::DefinedAndEqual
                || !((left == left_operand && right == right_operand)
                    || (left == right_operand && right == left_operand))
            {
                return Err(invalid());
            }
        }
        Step::FixedInteger {
            coordinate,
            value,
            authority,
        } => {
            cas.checked(coordinate, budget)?;
            value.check(budget, AT)?;
            if !value.is_integer() {
                return Err(invalid());
            }
            let predicate = match authority {
                FixedIntegerAuthority::Fact(fact) => {
                    let application = checked_application(cas, fact, &implication.domain, budget)?;
                    let Statement::PredicateFact { region, predicate } =
                        application.judgment.statement
                    else {
                        return Err(invalid());
                    };
                    if region != implication.domain {
                        return Err(invalid());
                    }
                    predicate
                }
                FixedIntegerAuthority::GuardPath {
                    equality,
                    inclusion,
                } => {
                    let header = cas.handle(
                        cas.state
                            .region(cas.checked(&implication.domain, budget)?, budget)?
                            .header,
                    );
                    let checked = super::domain::guard_inclusion_for_targets(
                        cas,
                        &header,
                        &implication.domain,
                        std::slice::from_ref(equality),
                        budget,
                    )?;
                    if inclusion.domain != implication.domain
                        || inclusion.edges.len() != checked.edges.len()
                    {
                        return Err(invalid());
                    }
                    budget.work(checked.edges.len() as u64, AT)?;
                    if inclusion
                        .edges
                        .iter()
                        .zip(&checked.edges)
                        .any(|(left, right)| left.proof() != right.proof())
                    {
                        return Err(invalid());
                    }
                    (*equality).clone()
                }
            };
            let equal = crate::region_check::selector_predicate_arguments(
                cas,
                cas.checked(&predicate, budget)?,
                &PredicateKind::Equal,
                budget,
            )?;
            let [variable, constant] = equal else {
                return Err(invalid());
            };
            if *variable != coordinate.logical_id()
                || crate::integer::literal(cas, &cas.handle(*constant), budget)?.as_ref()
                    != Some(value)
            {
                return Err(invalid());
            }
            let name = match &cas
                .state
                .expression(cas.checked(coordinate, budget)?, budget)?
                .operator
            {
                Operator::Free(key) => key.clone(),
                _ => return Err(invalid()),
            };
            let header = cas.handle(cas.state.expression(source, budget)?.header);
            let replacement = graph_term(
                cas,
                &header,
                Operator::Rational(value.clone()),
                Sort::Value(AtomicSort::Integer),
                &[],
                budget,
            )?;
            let substituted = cas.substitute(
                &implication.source,
                &[Substitution {
                    key: name,
                    replacement,
                }],
                budget,
            )?;
            if substituted != implication.target {
                return Err(invalid());
            }
        }
        Step::LinearOrder {
            rate,
            coordinates,
            turn,
            premises,
            pi,
        } => {
            if source
                != premises
                    .first()
                    .map_or(target, |item| item.predicate.logical_id())
            {
                return Err(invalid());
            }
            super::linear_order::check_combination(
                cas,
                &implication.domain,
                &implication.target,
                rate,
                coordinates,
                turn,
                premises,
                pi,
                budget,
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
    use crate::graph::{Draft, ExpressionDraft, Reference};
    use crate::proof_model::{ApplicationDraft, Certificate};
    use crate::rule::Primitive;
    use crate::testing::common::TestResult;

    /// ´test:unit:lc-future-bridge-proof-chain-visit-limit´
    #[test]
    fn proof_chain_visit_limit_has_a_refusal_twin() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut setup = super::super::tests::budget()?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut setup,
            )?
            .pop()
            .ok_or("domain")?;
        let predicate = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &coordinates.rate,
            &mut setup,
        )?;
        let links: Vec<_> = (0..8)
            .map(|_| Link {
                implication: Implication {
                    source: predicate.clone(),
                    target: predicate.clone(),
                    domain: domain.clone(),
                },
                step: Step::SameOccurrence,
            })
            .collect();
        let mut exact = Budget::new(Limits {
            proof_nodes: 8,
            ..Limits::blind_cubic()
        })?;
        check_chain(
            &mut cas, &domain, &predicate, &predicate, &links, &mut exact,
        )?;
        let mut short = Budget::new(Limits {
            proof_nodes: 7,
            ..Limits::blind_cubic()
        })?;
        assert!(matches!(
            check_chain(
                &mut cas, &domain, &predicate, &predicate, &links, &mut short
            )
            .expect_err("one fewer allowed proof visit")
            .kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::ProofNodes,
                reason: crate::error::Exhaustion::Limit,
                limit: 7,
                needed: 8,
            }
        ));
        Ok(())
    }

    /// `test:unit:lc-future-bridge-guarded-equality-needs-rate-cell`.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the same rational equality is checked on a guarded and an unguarded cell"
    )]
    fn guarded_equality_needs_the_positive_cell() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let rate = coordinates.rate;
        let value = coordinates.initial;
        let positive = cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Positive,
                    arguments: vec![Reference::Existing(rate.clone())],
                }],
                &mut budget,
            )?
            .pop()
            .ok_or("positive")?;
        let ambient = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("ambient")?;
        let guard = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &rate,
            &mut budget,
        )?;
        let guarded = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(ambient.clone()),
                        predicate: Reference::Existing(guard),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("guarded")?;
        let product =
            super::super::binary(&mut cas, &header, Operator::Mul, &rate, &value, &mut budget)?;
        let divided = super::super::binary(
            &mut cas,
            &header,
            Operator::Div,
            &product,
            &rate,
            &mut budget,
        )?;
        let zero = super::super::scalar(&mut cas, &header, &Rational::zero(), &mut budget)?;
        let original =
            super::super::binary(&mut cas, &header, Operator::Sub, &value, &zero, &mut budget)?;
        let recovered = super::super::binary(
            &mut cas,
            &header,
            Operator::Sub,
            &divided,
            &zero,
            &mut budget,
        )?;
        let source = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &original,
            &mut budget,
        )?;
        let target = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &recovered,
            &mut budget,
        )?;
        for (domain, accepted) in [(guarded, true), (ambient, false)] {
            let context = cas
                .admit(
                    &[Draft::Context(ContextDraft::Root {
                        header: Reference::Existing(header.clone()),
                        admissible: Reference::Existing(domain.clone()),
                        assumptions: vec![crate::graph::AssumptionDraft {
                            key: "positive-rate".into(),
                            condition: Reference::Existing(positive.clone()),
                        }],
                    })],
                    &mut budget,
                )?
                .pop()
                .ok_or("context")?;
            let equality = cas.check_proof(
                &context,
                &[ApplicationDraft {
                    rule: Primitive::RationalIdentity,
                    context: context.clone(),
                    conclusion: Statement::Equality {
                        left: value.clone(),
                        right: divided.clone(),
                        domain: domain.clone(),
                        domain_contract: DomainContract::DefinedAndEqual,
                    },
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::None,
                }],
                &mut budget,
            )?;
            assert_ne!(equality.hypotheses(), []);
            let result = check(
                &mut cas,
                &Implication {
                    source: source.clone(),
                    target: target.clone(),
                    domain,
                },
                Step::EqualityTransport {
                    equality: &equality,
                },
                &mut budget,
            );
            assert_eq!(result.is_ok(), accepted);
        }
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-closed-strict-weakening´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the same guarded graph tests the strict rule and proof-chain continuity"
    )]
    fn strict_weakening_preserves_the_comparison() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("domain")?;
        let difference = cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    operator: Operator::Sub,
                    sort: Sort::Value(AtomicSort::Scalar(crate::model::Field::Real)),
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    binding: None,
                    operands: vec![
                        Reference::Existing(coordinates.rate.clone()),
                        Reference::Existing(coordinates.initial),
                    ],
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("difference")?;
        let make =
            |cas: &mut Cas, kind: PredicateKind, budget: &mut Budget| -> TestResult<Handle> {
                Ok(cas
                    .admit(
                        &[Draft::Expression(ExpressionDraft {
                            space: None,
                            operator: Operator::Predicate(kind),
                            sort: Sort::Value(AtomicSort::Boolean),
                            header: Reference::Existing(header.clone()),
                            scope: Vec::new(),
                            binding: None,
                            operands: vec![Reference::Existing(difference.clone())],
                        })],
                        budget,
                    )?
                    .pop()
                    .ok_or("predicate")?)
            };
        let source = make(&mut cas, PredicateKind::Positive, &mut budget)?;
        let target = make(&mut cas, PredicateKind::NonNegative, &mut budget)?;
        let implication = Implication {
            source: source.clone(),
            target: target.clone(),
            domain: domain.clone(),
        };
        check(&mut cas, &implication, Step::StrictWeakening, &mut budget)?;
        let same = Implication {
            source: source.clone(),
            target: source.clone(),
            domain: domain.clone(),
        };
        check(&mut cas, &same, Step::SameOccurrence, &mut budget)?;
        let links = [
            Link {
                implication: same,
                step: Step::SameOccurrence,
            },
            Link {
                implication: implication.clone(),
                step: Step::StrictWeakening,
            },
        ];
        check_chain(&mut cas, &domain, &source, &target, &links, &mut budget)?;
        let disconnected = [
            Link {
                implication: implication.clone(),
                step: Step::StrictWeakening,
            },
            Link {
                implication: implication.clone(),
                step: Step::StrictWeakening,
            },
        ];
        assert!(
            check_chain(
                &mut cas,
                &domain,
                &source,
                &target,
                &disconnected,
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        let reversed = Implication {
            source: target,
            target: implication.source,
            domain,
        };
        assert!(
            check(&mut cas, &reversed, Step::StrictWeakening, &mut budget)
                .is_err_and(|fault| fault.kind
                    == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-region-meet-exact-target´
    #[test]
    fn region_meet_binds_its_target() -> TestResult {
        let (mut cas, header, _, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let region =
            |cas: &mut Cas, expression: RegionExpr, budget: &mut Budget| -> TestResult<Handle> {
                Ok(cas
                    .admit(
                        &[Draft::Region(RegionDraft {
                            header: Reference::Existing(header.clone()),
                            scope: Vec::new(),
                            ambient: AmbientDomain::Assignments,
                            expression,
                        })],
                        budget,
                    )?
                    .pop()
                    .ok_or("region")?)
            };
        let ambient = region(&mut cas, RegionExpr::Ambient, &mut budget)?;
        let empty = region(&mut cas, RegionExpr::Empty, &mut budget)?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(ambient.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("context")?;
        let subset = cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: context.clone(),
                conclusion: Statement::Subset {
                    subset: ambient.clone(),
                    superset: ambient.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget,
        )?;
        let same = Implication {
            source: ambient.clone(),
            target: ambient.clone(),
            domain: ambient.clone(),
        };
        check(
            &mut cas,
            &same,
            Step::RegionMeet { subset: &subset },
            &mut budget,
        )?;
        let changed_target = Implication {
            source: ambient.clone(),
            target: empty,
            domain: ambient,
        };
        assert!(
            check(
                &mut cas,
                &changed_target,
                Step::RegionMeet { subset: &subset },
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-positive-scale-exact-rate´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the fixture admits the guarded positive-rate proof and both comparison graphs"
    )]
    fn positive_scale_needs_the_checked_rate() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let positive = cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Positive,
                    arguments: vec![Reference::Existing(coordinates.rate.clone())],
                }],
                &mut budget,
            )?
            .pop()
            .ok_or("positive")?;
        let ambient = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Real("a".into()),
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("ambient")?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Real("a".into()),
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(ambient),
                        predicate: Reference::Existing(positive.clone()),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("domain")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("context")?;
        let statement = Statement::PredicateFact {
            region: domain.clone(),
            predicate: positive,
        };
        let certificate = crate::region_check::evidence(&mut cas, &statement, &mut budget)?;
        let rate_proof = cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(certificate),
            }],
            &mut budget,
        )?;
        let make = |cas: &mut Cas,
                    left: &Handle,
                    right: &Handle,
                    budget: &mut Budget|
         -> TestResult<Handle> {
            let difference =
                super::super::binary(cas, &header, Operator::Sub, left, right, budget)?;
            Ok(super::super::predicate(
                cas,
                &header,
                PredicateKind::Positive,
                &difference,
                budget,
            )?)
        };
        let source = make(
            &mut cas,
            &coordinates.rate,
            &coordinates.initial,
            &mut budget,
        )?;
        let left = super::super::binary(
            &mut cas,
            &header,
            Operator::Mul,
            &coordinates.rate,
            &coordinates.rate,
            &mut budget,
        )?;
        let right = super::super::binary(
            &mut cas,
            &header,
            Operator::Mul,
            &coordinates.rate,
            &coordinates.initial,
            &mut budget,
        )?;
        let target = make(&mut cas, &left, &right, &mut budget)?;
        let implication = Implication {
            source: source.clone(),
            target,
            domain: domain.clone(),
        };
        check(
            &mut cas,
            &implication,
            Step::PositiveScale {
                rate: &coordinates.rate,
                positive: &rate_proof,
            },
            &mut budget,
        )?;
        let valid_scale = [Link {
            implication: implication.clone(),
            step: Step::PositiveScale {
                rate: &coordinates.rate,
                positive: &rate_proof,
            },
        }];
        super::super::direction::check_source_rate(&valid_scale, &coordinates.rate, &mut budget)?;
        assert_eq!(
            super::super::direction::check_source_rate(
                &valid_scale,
                &coordinates.initial,
                &mut budget
            )
            .expect_err("same checked scale under a foreign source rate")
            .kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let left_divided = super::super::binary(
            &mut cas,
            &header,
            Operator::Div,
            &coordinates.rate,
            &coordinates.rate,
            &mut budget,
        )?;
        let right_divided = super::super::binary(
            &mut cas,
            &header,
            Operator::Div,
            &coordinates.initial,
            &coordinates.rate,
            &mut budget,
        )?;
        let divided_target = make(&mut cas, &left_divided, &right_divided, &mut budget)?;
        let divided = Implication {
            source: source.clone(),
            target: divided_target,
            domain: domain.clone(),
        };
        check(
            &mut cas,
            &divided,
            Step::PositiveDivide {
                rate: &coordinates.rate,
                positive: &rate_proof,
            },
            &mut budget,
        )?;
        let other_left = super::super::binary(
            &mut cas,
            &header,
            Operator::Mul,
            &coordinates.initial,
            &coordinates.rate,
            &mut budget,
        )?;
        let other_right = super::super::binary(
            &mut cas,
            &header,
            Operator::Mul,
            &coordinates.initial,
            &coordinates.initial,
            &mut budget,
        )?;
        let other_target = make(&mut cas, &other_left, &other_right, &mut budget)?;
        let other_scale = Implication {
            source: source.clone(),
            target: other_target,
            domain: domain.clone(),
        };
        assert_eq!(
            check(
                &mut cas,
                &other_scale,
                Step::PositiveScale {
                    rate: &coordinates.initial,
                    positive: &rate_proof,
                },
                &mut budget
            )
            .expect_err("unproved same-store factor")
            .kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        assert_eq!(
            check(
                &mut cas,
                &divided,
                Step::PositiveDivide {
                    rate: &coordinates.initial,
                    positive: &rate_proof,
                },
                &mut budget,
            )
            .expect_err("same-store unproved divisor")
            .kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        assert_eq!(
            check(
                &mut cas,
                &implication,
                Step::PositiveScale {
                    rate: &coordinates.initial,
                    positive: &rate_proof
                },
                &mut budget,
            )
            .expect_err("same-store unproved factor")
            .kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let scaled_difference =
            super::super::binary(&mut cas, &header, Operator::Sub, &left, &right, &mut budget)?;
        let weakened_target = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::NonNegative,
            &scaled_difference,
            &mut budget,
        )?;
        let weakened = Implication {
            source: source.clone(),
            target: weakened_target,
            domain: domain.clone(),
        };
        assert!(
            check(
                &mut cas,
                &weakened,
                Step::PositiveScale {
                    rate: &coordinates.rate,
                    positive: &rate_proof
                },
                &mut budget,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        let foreign = coordinates.offset.as_ref().ok_or("offset")?;
        let wrong_left = super::super::binary(
            &mut cas,
            &header,
            Operator::Mul,
            foreign,
            &coordinates.rate,
            &mut budget,
        )?;
        let wrong_right = super::super::binary(
            &mut cas,
            &header,
            Operator::Mul,
            foreign,
            &coordinates.initial,
            &mut budget,
        )?;
        let wrong_target = make(&mut cas, &wrong_left, &wrong_right, &mut budget)?;
        let altered = Implication {
            source,
            target: wrong_target,
            domain,
        };
        assert!(
            check(
                &mut cas,
                &altered,
                Step::PositiveScale {
                    rate: &coordinates.rate,
                    positive: &rate_proof,
                },
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-fixed-turn-needs-cell-equality´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the fixture admits the exact Integer equality cell and its checked fact"
    )]
    fn fixed_turn_needs_its_cell_equality() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let turn = coordinates.observations[0].turn.clone();
        let zero = Rational::zero();
        let literal = graph_term(
            &mut cas,
            &header,
            Operator::Rational(zero.clone()),
            Sort::Value(AtomicSort::Integer),
            &[],
            &mut budget,
        )?;
        let equality = cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Equal,
                    arguments: vec![
                        Reference::Existing(turn.clone()),
                        Reference::Existing(literal.clone()),
                    ],
                }],
                &mut budget,
            )?
            .pop()
            .ok_or("equality")?;
        let ambient = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Integer("k".into()),
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("ambient")?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Integer("k".into()),
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(ambient.clone()),
                        predicate: Reference::Existing(equality.clone()),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("cell")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("context")?;
        let statement = Statement::PredicateFact {
            region: domain.clone(),
            predicate: equality.clone(),
        };
        let certificate = crate::region_check::evidence(&mut cas, &statement, &mut budget)?;
        let fact = cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(certificate),
            }],
            &mut budget,
        )?;
        let implication = Implication {
            source: turn.clone(),
            target: literal.clone(),
            domain,
        };
        check(
            &mut cas,
            &implication,
            Step::FixedInteger {
                coordinate: &turn,
                value: &zero,
                authority: FixedIntegerAuthority::Fact(&fact),
            },
            &mut budget,
        )?;
        let assignments = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("assignments")?;
        let guarded = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(assignments.clone()),
                        predicate: Reference::Existing(equality.clone()),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("guarded assignments")?;
        let inclusion = super::super::domain::guard_inclusion_for_targets(
            &mut cas,
            &header,
            &guarded,
            std::slice::from_ref(&equality),
            &mut budget,
        )?;
        let guarded_implication = Implication {
            domain: guarded.clone(),
            ..implication.clone()
        };
        check(
            &mut cas,
            &guarded_implication,
            Step::FixedInteger {
                coordinate: &turn,
                value: &zero,
                authority: FixedIntegerAuthority::GuardPath {
                    equality: &equality,
                    inclusion: &inclusion,
                },
            },
            &mut budget,
        )?;
        let wrong_inclusion = super::super::domain::GuardInclusion {
            domain: assignments.clone(),
            edges: inclusion.edges.clone(),
        };
        assert!(
            check(
                &mut cas,
                &guarded_implication,
                Step::FixedInteger {
                    coordinate: &turn,
                    value: &zero,
                    authority: FixedIntegerAuthority::GuardPath {
                        equality: &equality,
                        inclusion: &wrong_inclusion,
                    },
                },
                &mut budget,
            )
            .is_err()
        );
        let omitted = super::super::domain::GuardInclusion {
            domain: guarded,
            edges: Vec::new(),
        };
        assert!(
            check(
                &mut cas,
                &guarded_implication,
                Step::FixedInteger {
                    coordinate: &turn,
                    value: &zero,
                    authority: FixedIntegerAuthority::GuardPath {
                        equality: &equality,
                        inclusion: &omitted,
                    },
                },
                &mut budget,
            )
            .is_err()
        );
        let false_face = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: Reference::Existing(assignments),
                        predicate: Reference::Existing(equality.clone()),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("false face")?;
        assert!(
            super::super::domain::guard_inclusion_for_targets(
                &mut cas,
                &header,
                &false_face,
                std::slice::from_ref(&equality),
                &mut budget,
            )
            .is_err()
        );
        let one = Rational::one();
        let one_literal = graph_term(
            &mut cas,
            &header,
            Operator::Rational(one.clone()),
            Sort::Value(AtomicSort::Integer),
            &[],
            &mut budget,
        )?;
        let wrong_value = Implication {
            source: turn.clone(),
            target: one_literal,
            domain: implication.domain.clone(),
        };
        assert_eq!(
            check(
                &mut cas,
                &wrong_value,
                Step::FixedInteger {
                    coordinate: &turn,
                    value: &one,
                    authority: FixedIntegerAuthority::Fact(&fact),
                },
                &mut budget,
            )
            .expect_err("fact does not prove a different fixed value")
            .kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let unguarded = Implication {
            source: turn.clone(),
            target: literal,
            domain: ambient,
        };
        assert!(
            check(
                &mut cas,
                &unguarded,
                Step::FixedInteger {
                    coordinate: &turn,
                    value: &zero,
                    authority: FixedIntegerAuthority::Fact(&fact),
                },
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-common-translation-both-sides´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the fixture admits both checked graph comparisons"
    )]
    fn common_translation_requires_both_sides() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("domain")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("context")?;
        let h = coordinates.clock.as_ref().ok_or("clock")?;
        let other = coordinates.offset.as_ref().ok_or("offset")?;
        let source_difference = super::super::binary(
            &mut cas,
            &header,
            Operator::Sub,
            &coordinates.rate,
            &coordinates.initial,
            &mut budget,
        )?;
        let left = super::super::binary(
            &mut cas,
            &header,
            Operator::Add,
            &coordinates.rate,
            h,
            &mut budget,
        )?;
        let right = super::super::binary(
            &mut cas,
            &header,
            Operator::Add,
            &coordinates.initial,
            h,
            &mut budget,
        )?;
        let translated_difference =
            super::super::binary(&mut cas, &header, Operator::Sub, &left, &right, &mut budget)?;
        let source = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &source_difference,
            &mut budget,
        )?;
        let target = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &translated_difference,
            &mut budget,
        )?;
        let equality = super::super::prove_scalar_equal(
            &mut cas,
            &context,
            &domain,
            &source_difference,
            &translated_difference,
            &mut budget,
        )?;
        let implication = Implication {
            source: source.clone(),
            target,
            domain: domain.clone(),
        };
        check(
            &mut cas,
            &implication,
            Step::CommonTranslation {
                equality: &equality,
            },
            &mut budget,
        )?;
        assert_eq!(
            check(
                &mut cas,
                &implication,
                Step::EqualityTransport {
                    equality: &equality,
                },
                &mut budget,
            )
            .expect_err("whole-difference equality cannot translate both operands")
            .kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let zero = super::super::scalar(&mut cas, &header, &Rational::zero(), &mut budget)?;
        let equivalent_h =
            super::super::binary(&mut cas, &header, Operator::Add, h, &zero, &mut budget)?;
        let equivalent_right = super::super::binary(
            &mut cas,
            &header,
            Operator::Add,
            &coordinates.initial,
            &equivalent_h,
            &mut budget,
        )?;
        let equivalent_difference = super::super::binary(
            &mut cas,
            &header,
            Operator::Sub,
            &left,
            &equivalent_right,
            &mut budget,
        )?;
        let equivalent_target = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &equivalent_difference,
            &mut budget,
        )?;
        let equivalent_equality = super::super::prove_scalar_equal(
            &mut cas,
            &context,
            &domain,
            &source_difference,
            &equivalent_difference,
            &mut budget,
        )?;
        let differing_terms = Implication {
            source: source.clone(),
            target: equivalent_target,
            domain: domain.clone(),
        };
        assert!(
            check(
                &mut cas,
                &differing_terms,
                Step::CommonTranslation {
                    equality: &equivalent_equality
                },
                &mut budget,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        let changed_right = super::super::binary(
            &mut cas,
            &header,
            Operator::Add,
            &coordinates.initial,
            other,
            &mut budget,
        )?;
        let changed_difference = super::super::binary(
            &mut cas,
            &header,
            Operator::Sub,
            &left,
            &changed_right,
            &mut budget,
        )?;
        let changed_target = super::super::predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &changed_difference,
            &mut budget,
        )?;
        let altered = Implication {
            source,
            target: changed_target,
            domain,
        };
        assert!(
            check(
                &mut cas,
                &altered,
                Step::CommonTranslation {
                    equality: &equality
                },
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }
}
