// SPDX-License-Identifier: AGPL-3.0-only
//! Checked finite proof construction for the first periodic Integer families.

use crate::budget::Budget;
use crate::domain_model::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Draft, ExpressionDraft, Handle, Reference};
use crate::integer::{AffineMode, Claim, Frame, ResidueEdge, Statement};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::number::Rational;
use crate::proof_model::{ApplicationDraft, Certificate, VerifiedWitness};
use crate::rule::Primitive;

/// Location of checked parity proof construction.
const AT: Location = Location::new("Integer parity producer");

/// Refuse a malformed producer graph or exhausted index.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// Admit one graph draft and return its canonical handle.
fn admit(cas: &mut Cas, draft: Draft, budget: &mut Budget) -> Result<Handle, Fault> {
    cas.admit(&[draft], budget)?.pop().ok_or_else(invalid)
}

/// Build a closed Integer expression in the source header.
fn term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    children: &[Handle],
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    admit(
        cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            operator,
            sort: Sort::Value(AtomicSort::Integer),
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            binding: None,
            operands: children.iter().cloned().map(Reference::Existing).collect(),
        }),
        budget,
    )
}

/// Build an exact Integer literal expression.
fn literal(
    cas: &mut Cas,
    header: &Handle,
    value: i64,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let value = Rational::from_ratio(value, 1, budget)?;
    term(cas, header, Operator::Rational(value), &[], budget)
}

/// Append one registered Integer proof step.
fn step(
    steps: &mut Vec<ApplicationDraft>,
    frame: &Frame,
    rule: Primitive,
    claim: Claim,
    premises: &[u32],
    certificate: Certificate,
) -> Result<u32, Fault> {
    let index = u32::try_from(steps.len()).map_err(|_| invalid())?;
    steps.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
    steps.push(ApplicationDraft {
        rule,
        context: frame.context.clone(),
        conclusion: crate::proof_model::Statement::Integer(Box::new(Statement {
            frame: frame.clone(),
            claim,
        })),
        premises: premises.to_vec(),
        substitutions: Vec::new(),
        certificate,
    });
    Ok(index)
}

/// Append an Integer affine-mode proof step.
fn affine(
    steps: &mut Vec<ApplicationDraft>,
    frame: &Frame,
    claim: Claim,
    premises: &[u32],
    mode: AffineMode,
) -> Result<u32, Fault> {
    step(
        steps,
        frame,
        Primitive::IntegerAffine,
        claim,
        premises,
        Certificate::IntegerAffine(Box::new(mode)),
    )
}

/// Prove definedness for an Integer literal or declaration.
fn leaf(steps: &mut Vec<ApplicationDraft>, frame: &Frame, term: &Handle) -> Result<u32, Fault> {
    affine(
        steps,
        frame,
        Claim::Defined(term.clone()),
        &[],
        AffineMode::DefinedLeaf,
    )
}

/// Build one exact residue guard over the source domain.
fn guard(
    cas: &mut Cas,
    header: &Handle,
    domain: &Handle,
    source: &Handle,
    value: i64,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let residue = literal(cas, header, value, budget)?;
    let predicate = admit(
        cas,
        Draft::Condition {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Equal,
            arguments: vec![
                Reference::Existing(source.clone()),
                Reference::Existing(residue),
            ],
        },
        budget,
    )?;
    admit(
        cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(domain.clone()),
                predicate: Reference::Existing(predicate),
            },
        }),
        budget,
    )
}

/// Build the child frame restricted to one source guard.
fn local_frame(
    cas: &mut Cas,
    context: &Handle,
    n: &Handle,
    guard: &Handle,
    budget: &mut Budget,
) -> Result<Frame, Fault> {
    let local = admit(
        cas,
        Draft::Context(ContextDraft::Local {
            parent: Reference::Existing(context.clone()),
            region: Reference::Existing(guard.clone()),
            hypotheses: Vec::new(),
        }),
        budget,
    )?;
    let domain = cas.admissible_region(&local, budget)?;
    Ok(Frame {
        context: local,
        binders: vec![n.clone()],
        domain,
    })
}

/// Append checked inclusion of a child domain in its parent.
fn inclusion(
    steps: &mut Vec<ApplicationDraft>,
    local: &Frame,
    source: &Frame,
) -> Result<u32, Fault> {
    let index = u32::try_from(steps.len()).map_err(|_| invalid())?;
    steps.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
    steps.push(ApplicationDraft {
        rule: Primitive::RegionConstruct,
        context: local.context.clone(),
        conclusion: crate::proof_model::Statement::Subset {
            subset: local.domain.clone(),
            superset: source.domain.clone(),
        },
        premises: vec![],
        substitutions: vec![],
        certificate: Certificate::None,
    });
    Ok(index)
}

/// Build the complete checked-application DAG for `2*n` modulo four.
///
/// The source theorem uses modulus two for `n`; every local witness is guarded by
/// one source residue and the final graph has exactly residues zero and two.
/// This returns untrusted drafts for independent checking, not proof authority.
/// # Errors
/// Refuses malformed Integer declarations, domains or resource exhaustion.
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "every guarded proof node and its mathematical role are constructed explicitly"
)]
pub(crate) fn parity_steps(
    cas: &mut Cas,
    context: &Handle,
    n: &Handle,
    budget: &mut Budget,
) -> Result<Vec<ApplicationDraft>, Fault> {
    let header = cas.context_header(context, budget)?;
    let domain = cas.admissible_region(context, budget)?;
    let root = Frame {
        context: context.clone(),
        binders: vec![n.clone()],
        domain: domain.clone(),
    };
    let two = literal(cas, &header, 2, budget)?;
    let four = literal(cas, &header, 4, budget)?;
    let zero = literal(cas, &header, 0, budget)?;
    let three = literal(cas, &header, 3, budget)?;
    let a = term(
        cas,
        &header,
        Operator::IntegerEuclideanQuotient,
        &[n.clone(), two.clone()],
        budget,
    )?;
    let s = term(
        cas,
        &header,
        Operator::IntegerEuclideanRemainder,
        &[n.clone(), two.clone()],
        budget,
    )?;
    let guards = [
        guard(cas, &header, &domain, &s, 0, budget)?,
        guard(cas, &header, &domain, &s, 1, budget)?,
    ];
    let k = term(
        cas,
        &header,
        Operator::Mul,
        &[two.clone(), n.clone()],
        budget,
    )?;
    let mut steps = Vec::new();
    let defined_n = leaf(&mut steps, &root, n)?;
    let division = step(
        &mut steps,
        &root,
        Primitive::IntegerEuclideanDivision,
        Claim::EuclideanDivision {
            k: n.clone(),
            modulus: Rational::parse("2", budget)?,
            quotient: a.clone(),
            remainder: s,
        },
        &[defined_n],
        Certificate::None,
    )?;
    let source_cover = step(
        &mut steps,
        &root,
        Primitive::IntegerResidueCover,
        Claim::ResidueCover {
            k: n.clone(),
            modulus: Rational::parse("2", budget)?,
            edges: guards
                .iter()
                .enumerate()
                .map(|(value, guard)| -> Result<ResidueEdge, Fault> {
                    Ok(ResidueEdge {
                        guard: guard.clone(),
                        residue: Rational::parse(&value.to_string(), budget)?,
                        quotient: a.clone(),
                    })
                })
                .collect::<Result<Vec<_>, Fault>>()?,
        },
        &[division],
        Certificate::None,
    )?;
    let defined_k = affine(
        &mut steps,
        &root,
        Claim::Defined(k.clone()),
        &[defined_n],
        AffineMode::DefinedMultiple,
    )?;
    let mut witnesses = Vec::new();
    for (value, source_guard) in guards.iter().enumerate() {
        let value = i64::try_from(value).map_err(|_| invalid())?;
        let local = local_frame(cas, context, n, source_guard, budget)?;
        let subset = inclusion(&mut steps, &local, &root)?;
        let local_n = leaf(&mut steps, &local, n)?;
        let local_a = affine(
            &mut steps,
            &local,
            Claim::Defined(a.clone()),
            &[division, subset],
            AffineMode::Restrict,
        )?;
        let local_k = affine(
            &mut steps,
            &local,
            Claim::Defined(k.clone()),
            &[local_n],
            AffineMode::DefinedMultiple,
        )?;
        let j = literal(cas, &header, value, budget)?;
        let target_residue = literal(cas, &header, 2 * value, budget)?;
        let two_a = term(
            cas,
            &header,
            Operator::Mul,
            &[two.clone(), a.clone()],
            budget,
        )?;
        let source_equation = term(
            cas,
            &header,
            Operator::Add,
            &[two_a.clone(), j.clone()],
            budget,
        )?;
        let lifted = term(
            cas,
            &header,
            Operator::Mul,
            &[two.clone(), source_equation.clone()],
            budget,
        )?;
        let four_a = term(
            cas,
            &header,
            Operator::Mul,
            &[four.clone(), a.clone()],
            budget,
        )?;
        let target_equation = term(
            cas,
            &header,
            Operator::Add,
            &[four_a.clone(), target_residue.clone()],
            budget,
        )?;
        let defined_j = leaf(&mut steps, &local, &j)?;
        let defined_r = leaf(&mut steps, &local, &target_residue)?;
        let defined_zero = leaf(&mut steps, &local, &zero)?;
        let defined_three = leaf(&mut steps, &local, &three)?;
        let defined_two_a = affine(
            &mut steps,
            &local,
            Claim::Defined(two_a),
            &[local_a],
            AffineMode::DefinedMultiple,
        )?;
        let defined_source_equation = affine(
            &mut steps,
            &local,
            Claim::Defined(source_equation.clone()),
            &[defined_two_a, defined_j],
            AffineMode::DefinedSum,
        )?;
        let defined_lifted = affine(
            &mut steps,
            &local,
            Claim::Defined(lifted.clone()),
            &[defined_source_equation],
            AffineMode::DefinedMultiple,
        )?;
        let defined_four_a = affine(
            &mut steps,
            &local,
            Claim::Defined(four_a),
            &[local_a],
            AffineMode::DefinedMultiple,
        )?;
        let defined_target_equation = affine(
            &mut steps,
            &local,
            Claim::Defined(target_equation.clone()),
            &[defined_four_a, defined_r],
            AffineMode::DefinedSum,
        )?;
        let reflexive = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: k.clone(),
                right: k.clone(),
            },
            &[local_k, local_k, local_n],
            AffineMode::Equality,
        )?;
        let reflexive_n = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: n.clone(),
                right: n.clone(),
            },
            &[local_n, local_n, local_n],
            AffineMode::Equality,
        )?;
        let projected = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: n.clone(),
                right: source_equation,
            },
            &[reflexive_n, source_cover],
            AffineMode::EqualityTransport {
                paths: vec![vec![1]],
            },
        )?;
        let guarded = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: k.clone(),
                right: lifted.clone(),
            },
            &[reflexive, projected],
            AffineMode::EqualityTransport {
                paths: vec![vec![1, 1]],
            },
        )?;
        let arithmetic = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: lifted,
                right: target_equation.clone(),
            },
            &[defined_lifted, defined_target_equation, local_a],
            AffineMode::Equality,
        )?;
        let equation = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: k.clone(),
                right: target_equation,
            },
            &[guarded, arithmetic],
            AffineMode::EqualityTransport {
                paths: vec![vec![1]],
            },
        )?;
        let lower = affine(
            &mut steps,
            &local,
            Claim::Le {
                left: zero.clone(),
                right: target_residue.clone(),
            },
            &[defined_zero, defined_r],
            AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::parse(&(2 * value).to_string(), budget)?,
            },
        )?;
        let upper = affine(
            &mut steps,
            &local,
            Claim::Le {
                left: target_residue.clone(),
                right: three.clone(),
            },
            &[defined_r, defined_three],
            AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::parse(&(3 - 2 * value).to_string(), budget)?,
            },
        )?;
        let witness = step(
            &mut steps,
            &local,
            Primitive::IntegerResidueWitness,
            Claim::ResidueWitness {
                k: k.clone(),
                modulus: Rational::parse("4", budget)?,
                quotient: a.clone(),
                remainder: target_residue,
            },
            &[local_k, local_a, defined_r, equation, lower, upper],
            Certificate::None,
        )?;
        witnesses.push(witness);
    }
    step(
        &mut steps,
        &root,
        Primitive::IntegerResidueTransport,
        Claim::ResidueCover {
            k,
            modulus: Rational::parse("4", budget)?,
            edges: guards
                .iter()
                .enumerate()
                .map(|(value, guard)| -> Result<ResidueEdge, Fault> {
                    Ok(ResidueEdge {
                        guard: guard.clone(),
                        residue: Rational::parse(&(2 * value).to_string(), budget)?,
                        quotient: a.clone(),
                    })
                })
                .collect::<Result<Vec<_>, Fault>>()?,
        },
        &[source_cover, defined_k, witnesses[0], witnesses[1]],
        Certificate::None,
    )?;
    Ok(steps)
}

/// Produce a checked universal two-residue cover for `2*n` modulo four.
///
/// Every source guard and local witness is checked by the five registered
/// Integer primitives. The complete syntax and proof transaction is atomic.
/// # Errors
/// Refuses invalid Integer declarations or frames, unsupported evidence and
/// exhausted resources without publishing a partial cover.
pub fn parity_cover(
    cas: &mut Cas,
    context: &Handle,
    n: &Handle,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    cas.transaction(budget, |candidate, budget| {
        let steps = parity_steps(candidate, context, n, budget)?;
        candidate.check_proof(context, &steps, budget)
    })
}

/// Build the checked fixed-residue witness for `4*n+offset`, offset zero or one.
/// # Errors
/// Refuses unsupported offsets, malformed Integer declarations and exhausted resources.
#[expect(
    clippy::too_many_lines,
    reason = "the six witness premises are built explicitly"
)]
fn fixed_steps(
    cas: &mut Cas,
    context: &Handle,
    n: &Handle,
    offset: u8,
    budget: &mut Budget,
) -> Result<Vec<ApplicationDraft>, Fault> {
    if offset > 1 {
        return Err(invalid());
    }
    let header = cas.context_header(context, budget)?;
    let domain = cas.admissible_region(context, budget)?;
    let frame = Frame {
        context: context.clone(),
        binders: vec![n.clone()],
        domain,
    };
    let four = literal(cas, &header, 4, budget)?;
    let remainder = literal(cas, &header, i64::from(offset), budget)?;
    let zero = literal(cas, &header, 0, budget)?;
    let three = literal(cas, &header, 3, budget)?;
    let product = term(cas, &header, Operator::Mul, &[four, n.clone()], budget)?;
    let equation_right = term(
        cas,
        &header,
        Operator::Add,
        &[product.clone(), remainder.clone()],
        budget,
    )?;
    let k = if offset == 0 {
        product.clone()
    } else {
        equation_right.clone()
    };
    let mut steps = Vec::new();
    let defined_n = leaf(&mut steps, &frame, n)?;
    let defined_r = leaf(&mut steps, &frame, &remainder)?;
    let defined_zero = leaf(&mut steps, &frame, &zero)?;
    let defined_three = leaf(&mut steps, &frame, &three)?;
    let defined_product = affine(
        &mut steps,
        &frame,
        Claim::Defined(product),
        &[defined_n],
        AffineMode::DefinedMultiple,
    )?;
    let defined_sum = affine(
        &mut steps,
        &frame,
        Claim::Defined(equation_right.clone()),
        &[defined_product, defined_r],
        AffineMode::DefinedSum,
    )?;
    let defined_k = if offset == 0 {
        defined_product
    } else {
        defined_sum
    };
    let equality = affine(
        &mut steps,
        &frame,
        Claim::Equality {
            left: k.clone(),
            right: equation_right,
        },
        &[defined_k, defined_sum, defined_n],
        AffineMode::Equality,
    )?;
    let lower = affine(
        &mut steps,
        &frame,
        Claim::Le {
            left: zero,
            right: remainder.clone(),
        },
        &[defined_zero, defined_r],
        AffineMode::Le {
            views: vec![],
            weights: vec![],
            constant: Rational::from_ratio(i64::from(offset), 1, budget)?,
        },
    )?;
    let upper = affine(
        &mut steps,
        &frame,
        Claim::Le {
            left: remainder.clone(),
            right: three,
        },
        &[defined_r, defined_three],
        AffineMode::Le {
            views: vec![],
            weights: vec![],
            constant: Rational::from_ratio(3 - i64::from(offset), 1, budget)?,
        },
    )?;
    step(
        &mut steps,
        &frame,
        Primitive::IntegerResidueWitness,
        Claim::ResidueWitness {
            k,
            modulus: Rational::from_ratio(4, 1, budget)?,
            quotient: n.clone(),
            remainder,
        },
        &[defined_k, defined_n, defined_r, equality, lower, upper],
        Certificate::None,
    )?;
    Ok(steps)
}

/// Produce a checked fixed-residue witness for `4*n` or `4*n+1` modulo four.
/// # Errors
/// Refuses offsets other than zero or one, invalid Integer frames and exhausted
/// resources without publishing a partial witness.
pub fn fixed_residue(
    cas: &mut Cas,
    context: &Handle,
    n: &Handle,
    offset: u8,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    cas.transaction(budget, |candidate, budget| {
        let steps = fixed_steps(candidate, context, n, offset, budget)?;
        candidate.check_proof(context, &steps, budget)
    })
}
