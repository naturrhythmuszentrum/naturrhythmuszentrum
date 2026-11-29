// SPDX-License-Identifier: AGPL-3.0-only
//! Guarded parity transport from the two-residue Euclidean cover of n.

use super::{Fixture, admit, append_integer_step, default_budget, fixture, integer, term};
use crate::domain_model::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
use crate::graph::{Draft, Handle, Reference};
use crate::integer::{AffineMode, Claim, Frame, ResidueEdge};
use crate::model::{Operator, PredicateKind};
use crate::number::Rational;
use crate::proof_model::{ApplicationDraft, Certificate};
use crate::rule::Primitive;
use crate::testing::common::TestResult;

fn affine(
    steps: &mut Vec<ApplicationDraft>,
    frame: &Frame,
    claim: Claim,
    premises: &[u32],
    mode: AffineMode,
) -> TestResult<u32> {
    append_integer_step(
        steps,
        &frame.context,
        frame,
        Primitive::IntegerAffine,
        claim,
        premises,
        Certificate::IntegerAffine(Box::new(mode)),
    )
}

fn leaf(steps: &mut Vec<ApplicationDraft>, frame: &Frame, term: &Handle) -> TestResult<u32> {
    affine(
        steps,
        frame,
        Claim::Defined(term.clone()),
        &[],
        AffineMode::DefinedLeaf,
    )
}

fn guard(f: &mut Fixture, source: &Handle, value: i64) -> TestResult<Handle> {
    let literal = integer(&mut f.cas, &f.header, &value.to_string())?;
    let predicate = admit(
        &mut f.cas,
        Draft::Condition {
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Equal,
            arguments: vec![
                Reference::Existing(source.clone()),
                Reference::Existing(literal),
            ],
        },
    )?;
    admit(
        &mut f.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(f.domain.clone()),
                predicate: Reference::Existing(predicate),
            },
        }),
    )
}

fn local_frame(f: &mut Fixture, guard: &Handle) -> TestResult<Frame> {
    let context = admit(
        &mut f.cas,
        Draft::Context(ContextDraft::Local {
            parent: Reference::Existing(f.context.clone()),
            region: Reference::Existing(guard.clone()),
            hypotheses: Vec::new(),
        }),
    )?;
    let domain = f.cas.admissible_region(&context, &mut default_budget()?)?;
    Ok(Frame {
        context,
        binders: vec![f.n.clone()],
        domain,
    })
}

fn inclusion(steps: &mut Vec<ApplicationDraft>, local: &Frame, source: &Frame) -> TestResult<u32> {
    let index = u32::try_from(steps.len())?;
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

/// Build every source parity guard and its checked local quotient and target residue.
#[expect(
    clippy::too_many_lines,
    clippy::many_single_char_names,
    reason = "the complete ordered parity proof DAG and its original graph terms are explicit"
)]
fn parity_fixture() -> TestResult<(Fixture, Vec<ApplicationDraft>)> {
    let mut f = fixture()?;
    let root = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let two = integer(&mut f.cas, &f.header, "2")?;
    let four = integer(&mut f.cas, &f.header, "4")?;
    let zero = integer(&mut f.cas, &f.header, "0")?;
    let three = integer(&mut f.cas, &f.header, "3")?;
    let a = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanQuotient,
        &[f.n.clone(), two.clone()],
    )?;
    let s = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanRemainder,
        &[f.n.clone(), two.clone()],
    )?;
    let guards = [guard(&mut f, &s, 0)?, guard(&mut f, &s, 1)?];
    let k = term(
        &mut f.cas,
        &f.header,
        Operator::Mul,
        &[two.clone(), f.n.clone()],
    )?;
    let mut steps = Vec::new();
    let defined_n = leaf(&mut steps, &root, &f.n)?;
    let division = append_integer_step(
        &mut steps,
        &root.context,
        &root,
        Primitive::IntegerEuclideanDivision,
        Claim::EuclideanDivision {
            k: f.n.clone(),
            modulus: Rational::parse("2", &mut default_budget()?)?,
            quotient: a.clone(),
            remainder: s,
        },
        &[defined_n],
        Certificate::None,
    )?;
    let source_cover = append_integer_step(
        &mut steps,
        &root.context,
        &root,
        Primitive::IntegerResidueCover,
        Claim::ResidueCover {
            k: f.n.clone(),
            modulus: Rational::parse("2", &mut default_budget()?)?,
            edges: guards
                .iter()
                .enumerate()
                .map(|(value, guard)| -> TestResult<ResidueEdge> {
                    Ok(ResidueEdge {
                        guard: guard.clone(),
                        residue: Rational::parse(&value.to_string(), &mut default_budget()?)?,
                        quotient: a.clone(),
                    })
                })
                .collect::<TestResult<Vec<_>>>()?,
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
        let value = i64::try_from(value)?;
        let local = local_frame(&mut f, source_guard)?;
        let subset = inclusion(&mut steps, &local, &root)?;
        let local_n = leaf(&mut steps, &local, &f.n)?;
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
        let j = integer(&mut f.cas, &f.header, &value.to_string())?;
        let target_residue = integer(&mut f.cas, &f.header, &(2 * value).to_string())?;
        let two_a = term(
            &mut f.cas,
            &f.header,
            Operator::Mul,
            &[two.clone(), a.clone()],
        )?;
        let source_equation = term(
            &mut f.cas,
            &f.header,
            Operator::Add,
            &[two_a.clone(), j.clone()],
        )?;
        let lifted = term(
            &mut f.cas,
            &f.header,
            Operator::Mul,
            &[two.clone(), source_equation.clone()],
        )?;
        let four_a = term(
            &mut f.cas,
            &f.header,
            Operator::Mul,
            &[four.clone(), a.clone()],
        )?;
        let target_equation = term(
            &mut f.cas,
            &f.header,
            Operator::Add,
            &[four_a.clone(), target_residue.clone()],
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
                left: f.n.clone(),
                right: f.n.clone(),
            },
            &[local_n, local_n, local_n],
            AffineMode::Equality,
        )?;
        let projected = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: f.n.clone(),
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
                constant: Rational::parse(&(2 * value).to_string(), &mut default_budget()?)?,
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
                constant: Rational::parse(&(3 - 2 * value).to_string(), &mut default_budget()?)?,
            },
        )?;
        let witness = append_integer_step(
            &mut steps,
            &local.context,
            &local,
            Primitive::IntegerResidueWitness,
            Claim::ResidueWitness {
                k: k.clone(),
                modulus: Rational::parse("4", &mut default_budget()?)?,
                quotient: a.clone(),
                remainder: target_residue,
            },
            &[local_k, local_a, defined_r, equation, lower, upper],
            Certificate::None,
        )?;
        witnesses.push(witness);
    }
    append_integer_step(
        &mut steps,
        &root.context,
        &root,
        Primitive::IntegerResidueTransport,
        Claim::ResidueCover {
            k,
            modulus: Rational::parse("4", &mut default_budget()?)?,
            edges: guards
                .iter()
                .enumerate()
                .map(|(value, guard)| -> TestResult<ResidueEdge> {
                    Ok(ResidueEdge {
                        guard: guard.clone(),
                        residue: Rational::parse(&(2 * value).to_string(), &mut default_budget()?)?,
                        quotient: a.clone(),
                    })
                })
                .collect::<TestResult<Vec<_>>>()?,
        },
        &[source_cover, defined_k, witnesses[0], witnesses[1]],
        Certificate::None,
    )?;
    Ok((f, steps))
}

/// Every source parity guard yields a checked local target witness and a two-edge cover.
/// ´test:crate:integer-parity-transport-cover´
#[test]
fn integer_parity_transport_cover() -> TestResult {
    let (mut f, steps) = parity_fixture()?;
    let witness = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)?;
    let view = crate::integer::checked_view(&witness).ok_or("Integer view")?;
    assert!(matches!(view.claim, Claim::ResidueCover { edges, .. } if edges.len() == 2));
    let mut produced = fixture()?;
    let production = crate::integer_producer::parity_cover(
        &mut produced.cas,
        &produced.context,
        &produced.n,
        &mut default_budget()?,
    )?;
    assert!(matches!(
        crate::integer::checked_view(&production)
            .ok_or("produced Integer view")?
            .claim,
        Claim::ResidueCover { edges, .. } if edges.len() == 2
    ));
    Ok(())
}

/// Two distinct residue guards carry genuine local witnesses for one target residue.
/// ´test:crate:integer-grouped-transport-check´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the grouped local proof and joined target are explicit"
)]
fn integer_grouped_transport_check() -> TestResult {
    use crate::domain_model::{CaseArmDraft, CasesDraft};
    let (mut f, source_steps) = parity_fixture()?;
    let source = f
        .cas
        .check_proof(&f.context, &source_steps[..3], &mut default_budget()?)?;
    let source_statement = crate::integer::checked_view(&source).ok_or("source cover")?;
    let Claim::ResidueCover { edges, .. } = source_statement.claim else {
        return Err("source edges".into());
    };
    let source_edges = edges.clone();
    let two = integer(&mut f.cas, &f.header, "2")?;
    let zero = integer(&mut f.cas, &f.header, "0")?;
    let one = integer(&mut f.cas, &f.header, "1")?;
    let k = term(&mut f.cas, &f.header, Operator::Mul, &[two, f.n.clone()])?;
    let equation_right = term(
        &mut f.cas,
        &f.header,
        Operator::Add,
        &[k.clone(), zero.clone()],
    )?;
    let root = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let mut defined_steps = Vec::new();
    let defined_n = leaf(&mut defined_steps, &root, &f.n)?;
    affine(
        &mut defined_steps,
        &root,
        Claim::Defined(k.clone()),
        &[defined_n],
        AffineMode::DefinedMultiple,
    )?;
    let defined = f
        .cas
        .check_proof(&f.context, &defined_steps, &mut default_budget()?)?;
    let mut witnesses = Vec::new();
    for edge in &source_edges {
        let local = local_frame(&mut f, &edge.guard)?;
        let mut steps = Vec::new();
        let local_n = leaf(&mut steps, &local, &f.n)?;
        let local_zero = leaf(&mut steps, &local, &zero)?;
        let local_one = leaf(&mut steps, &local, &one)?;
        let local_k = affine(
            &mut steps,
            &local,
            Claim::Defined(k.clone()),
            &[local_n],
            AffineMode::DefinedMultiple,
        )?;
        let local_right = affine(
            &mut steps,
            &local,
            Claim::Defined(equation_right.clone()),
            &[local_k, local_zero],
            AffineMode::DefinedSum,
        )?;
        let equality = affine(
            &mut steps,
            &local,
            Claim::Equality {
                left: k.clone(),
                right: equation_right.clone(),
            },
            &[local_k, local_right, local_n],
            AffineMode::Equality,
        )?;
        let lower = affine(
            &mut steps,
            &local,
            Claim::Le {
                left: zero.clone(),
                right: zero.clone(),
            },
            &[local_zero, local_zero],
            AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::zero(),
            },
        )?;
        let upper = affine(
            &mut steps,
            &local,
            Claim::Le {
                left: zero.clone(),
                right: one.clone(),
            },
            &[local_zero, local_one],
            AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::one(),
            },
        )?;
        append_integer_step(
            &mut steps,
            &local.context,
            &local,
            Primitive::IntegerResidueWitness,
            Claim::ResidueWitness {
                k: k.clone(),
                modulus: Rational::parse("2", &mut default_budget()?)?,
                quotient: f.n.clone(),
                remainder: zero.clone(),
            },
            &[local_k, local_n, local_zero, equality, lower, upper],
            Certificate::None,
        )?;
        witnesses.push(
            f.cas
                .check_proof(&local.context, &steps, &mut default_budget()?)?,
        );
    }
    let union = admit(
        &mut f.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Union(
                source_edges
                    .iter()
                    .map(|edge| Reference::Existing(edge.guard.clone()))
                    .collect(),
            ),
        }),
    )?;
    let mut arms = Vec::new();
    for edge in &source_edges {
        arms.push(admit(
            &mut f.cas,
            Draft::CaseArm(CaseArmDraft {
                header: Reference::Existing(f.header.clone()),
                scope: Vec::new(),
                placements: Vec::new(),
                region: Reference::Existing(edge.guard.clone()),
                value: Reference::Existing(f.n.clone()),
            }),
        )?);
    }
    let cases = admit(
        &mut f.cas,
        Draft::Cases(CasesDraft {
            sort: crate::model::Sort::Value(crate::model::AtomicSort::Integer),
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            domain: Reference::Existing(union.clone()),
            arms: arms.into_iter().map(Reference::Existing).collect(),
        }),
    )?;
    let draft = ApplicationDraft {
        rule: Primitive::IntegerResidueTransport,
        context: f.context.clone(),
        conclusion: crate::proof_model::Statement::Integer(Box::new(crate::integer::Statement {
            frame: root,
            claim: Claim::ResidueCover {
                k,
                modulus: Rational::parse("2", &mut default_budget()?)?,
                edges: vec![ResidueEdge {
                    guard: union,
                    residue: Rational::zero(),
                    quotient: cases,
                }],
            },
        })),
        premises: vec![],
        substitutions: vec![],
        certificate: Certificate::None,
    };
    let mut premises = vec![
        crate::proof_view::application(
            &f.cas,
            f.cas.checked(source.proof(), &mut default_budget()?)?,
            &mut default_budget()?,
        )?,
        crate::proof_view::application(
            &f.cas,
            f.cas.checked(defined.proof(), &mut default_budget()?)?,
            &mut default_budget()?,
        )?,
    ];
    for witness in &witnesses {
        premises.push(crate::proof_view::application(
            &f.cas,
            f.cas.checked(witness.proof(), &mut default_budget()?)?,
            &mut default_budget()?,
        )?);
    }
    let checked =
        crate::integer_transport::check(&f.cas, &draft, &premises, &mut default_budget()?)?;
    assert_eq!(checked.residuals.len(), 0);
    Ok(())
}

fn checked_premises(
    cas: &crate::graph::Cas,
    proof: &Handle,
) -> TestResult<Vec<crate::proof_model::CheckedApplication>> {
    let application = crate::proof_view::application(
        cas,
        cas.checked(proof, &mut default_budget()?)?,
        &mut default_budget()?,
    )?;
    application
        .premises
        .iter()
        .map(|id| {
            Ok(crate::proof_view::application(
                cas,
                *id,
                &mut default_budget()?,
            )?)
        })
        .collect()
}

/// Changed associations and missing slots fail the checker that owns each role.
/// ´test:crate:integer-parity-mutation-twins´
#[expect(
    clippy::too_many_lines,
    reason = "the independent premise and bound twins share one checked parity fixture"
)]
#[test]
fn integer_parity_mutation_twins() -> TestResult {
    let (mut f, steps) = parity_fixture()?;
    let witness = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)?;
    let root_premises = checked_premises(&f.cas, &witness.proof)?;
    let mut truncated = steps.last().ok_or("transport root")?.clone();
    let crate::proof_model::Statement::Integer(truncated_claim) = &mut truncated.conclusion else {
        return Err("transport conclusion".into());
    };
    let Claim::ResidueCover { edges, .. } = &mut truncated_claim.claim else {
        return Err("transport cover".into());
    };
    edges.pop();
    truncated.premises.pop();
    let mut truncated_premises = root_premises.clone();
    truncated_premises.pop();
    let fault = crate::scoped_check::check_application(
        &mut f.cas,
        &truncated,
        &truncated_premises,
        &mut default_budget()?,
    )
    .err()
    .ok_or("transport accepted a missing local witness and target guard")?;
    assert_eq!(fault.location.operation, "Integer residue transport");
    let mut missing_group = steps.last().ok_or("transport root")?.clone();
    let crate::proof_model::Statement::Integer(statement) = &mut missing_group.conclusion else {
        return Err("transport conclusion".into());
    };
    let Claim::ResidueCover { edges, .. } = &mut statement.claim else {
        return Err("transport cover".into());
    };
    edges.pop();
    let fault = crate::scoped_check::check_application(
        &mut f.cas,
        &missing_group,
        &root_premises,
        &mut default_budget()?,
    )
    .err()
    .ok_or("non-exhaustive target cover accepted")?;
    assert_eq!(fault.location.operation, "Integer residue transport");
    let mut changed = steps.last().ok_or("transport root")?.clone();
    let crate::proof_model::Statement::Integer(statement) = &mut changed.conclusion else {
        return Err("Integer cover".into());
    };
    let Claim::ResidueCover { edges, .. } = &mut statement.claim else {
        return Err("residue cover".into());
    };
    edges[1].residue = Rational::one();
    let fault = crate::scoped_check::check_application(
        &mut f.cas,
        &changed,
        &root_premises,
        &mut default_budget()?,
    )
    .err()
    .ok_or("changed target residue accepted")?;
    assert_eq!(fault.location.operation, "Integer residue transport");

    let source_proof = f.cas.handle(witness.proof.logical_id());
    let source_id = crate::proof_view::application(
        &f.cas,
        f.cas.checked(&source_proof, &mut default_budget()?)?,
        &mut default_budget()?,
    )?
    .premises[0];
    let source_premises = checked_premises(&f.cas, &f.cas.handle(source_id))?;
    let mut dropped = steps[2].clone();
    let crate::proof_model::Statement::Integer(statement) = &mut dropped.conclusion else {
        return Err("source cover".into());
    };
    let Claim::ResidueCover { edges, .. } = &mut statement.claim else {
        return Err("source edges".into());
    };
    edges.pop();
    let fault = crate::scoped_check::check_application(
        &mut f.cas,
        &dropped,
        &source_premises,
        &mut default_budget()?,
    )
    .err()
    .ok_or("dropped source guard accepted")?;
    assert_eq!(fault.location.operation, "symbolic Integer proof");

    let local_witness_id = crate::proof_view::application(
        &f.cas,
        f.cas.checked(&witness.proof, &mut default_budget()?)?,
        &mut default_budget()?,
    )?
    .premises[2];
    let local_premises = checked_premises(&f.cas, &f.cas.handle(local_witness_id))?;
    let witness_index =
        usize::try_from(*steps.last().ok_or("root")?.premises.get(2).ok_or("slot")?)?;
    let (lower_left, lower_right) = match &local_premises[4].judgment.statement {
        crate::proof_model::Statement::Integer(statement) => match &statement.claim {
            Claim::Le { left, right } => (left.clone(), right.clone()),
            _ => return Err("lower claim".into()),
        },
        _ => return Err("lower theorem".into()),
    };
    let upper_right = match &local_premises[5].judgment.statement {
        crate::proof_model::Statement::Integer(statement) => match &statement.claim {
            Claim::Le { right, .. } => right.clone(),
            _ => return Err("upper claim".into()),
        },
        _ => return Err("upper theorem".into()),
    };
    let minus_one = integer(&mut f.cas, &f.header, "-1")?;
    let one = integer(&mut f.cas, &f.header, "1")?;
    let four = integer(&mut f.cas, &f.header, "4")?;
    for (name, slot, left, right) in [
        ("lower remainder role", 4, lower_left, upper_right.clone()),
        ("lower zero literal", 4, minus_one, lower_right.clone()),
        ("upper remainder role", 5, one, upper_right),
        ("upper modulus-minus-one literal", 5, lower_right, four),
    ] {
        let mut changed = local_premises.clone();
        let crate::proof_model::Statement::Integer(statement) =
            &mut changed[slot].judgment.statement
        else {
            return Err("bound theorem".into());
        };
        statement.claim = Claim::Le { left, right };
        let fault = crate::scoped_check::check_application(
            &mut f.cas,
            &steps[witness_index],
            &changed,
            &mut default_budget()?,
        )
        .err()
        .ok_or(name)?;
        assert_eq!(fault.location.operation, "symbolic Integer proof", "{name}");
    }
    for omitted in [3, 4] {
        let mut remaining = local_premises.clone();
        remaining.remove(omitted);
        let fault = crate::scoped_check::check_application(
            &mut f.cas,
            &steps[witness_index],
            &remaining,
            &mut default_budget()?,
        )
        .err()
        .ok_or("incomplete witness accepted")?;
        assert_eq!(fault.location.operation, "symbolic Integer proof");
    }
    Ok(())
}

/// A restricted cover keeps every source guard intersected with the child domain.
/// ´test:crate:integer-cover-restriction-meet´
#[test]
fn integer_cover_restriction_meet() -> TestResult {
    let (mut f, mut steps) = parity_fixture()?;
    let crate::proof_model::Statement::Integer(source) = &steps[2].conclusion else {
        return Err("source cover".into());
    };
    let Claim::ResidueCover { k, modulus, edges } = &source.claim else {
        return Err("source edges".into());
    };
    let source_frame = source.frame.clone();
    let k = k.clone();
    let modulus = modulus.clone();
    let source_edges = edges.clone();
    let n = f.n.clone();
    let restriction = guard(&mut f, &n, 0)?;
    let local = local_frame(&mut f, &restriction)?;
    let subset = inclusion(&mut steps, &local, &source_frame)?;
    let mut target_edges = Vec::new();
    for edge in &source_edges {
        let intersection = admit(
            &mut f.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(f.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Meet(vec![
                    Reference::Existing(edge.guard.clone()),
                    Reference::Existing(local.domain.clone()),
                ]),
            }),
        )?;
        target_edges.push(ResidueEdge {
            guard: intersection,
            residue: edge.residue.clone(),
            quotient: edge.quotient.clone(),
        });
    }
    let target = Claim::ResidueCover {
        k,
        modulus,
        edges: target_edges.clone(),
    };
    let step = affine(
        &mut steps,
        &local,
        target,
        &[2, subset],
        AffineMode::Restrict,
    )?;
    let source_witness = f.cas.check_proof(
        &f.context,
        &steps[..steps.len() - 2],
        &mut default_budget()?,
    )?;
    let source_root = crate::proof_view::application(
        &f.cas,
        f.cas
            .checked(source_witness.proof(), &mut default_budget()?)?,
        &mut default_budget()?,
    )?;
    let source_id = source_root.premises[0];
    let subset_witness = f.cas.check_proof(
        &local.context,
        &[steps[usize::try_from(subset)?].clone()],
        &mut default_budget()?,
    )?;
    let premises = [
        crate::proof_view::application(&f.cas, source_id, &mut default_budget()?)?,
        crate::proof_view::application(
            &f.cas,
            f.cas
                .checked(subset_witness.proof(), &mut default_budget()?)?,
            &mut default_budget()?,
        )?,
    ];
    crate::scoped_check::check_application(
        &mut f.cas,
        &steps[usize::try_from(step)?],
        &premises,
        &mut default_budget()?,
    )?;
    let mut changed = steps[usize::try_from(step)?].clone();
    let crate::proof_model::Statement::Integer(statement) = &mut changed.conclusion else {
        return Err("target cover".into());
    };
    let Claim::ResidueCover { edges, .. } = &mut statement.claim else {
        return Err("target edges".into());
    };
    edges[0].guard = target_edges[1].guard.clone();
    let fault = crate::scoped_check::check_application(
        &mut f.cas,
        &changed,
        &premises,
        &mut default_budget()?,
    )
    .err()
    .ok_or("changed restriction Meet accepted")?;
    assert_eq!(fault.location.operation, "symbolic Integer proof");
    Ok(())
}

/// Equality transport changes the source term of a checked cover at an explicit path.
/// ´test:crate:integer-cover-equality-transport´
#[test]
fn integer_cover_equality_transport() -> TestResult {
    let (mut f, steps) = parity_fixture()?;
    let crate::proof_model::Statement::Integer(source) = &steps[2].conclusion else {
        return Err("source cover".into());
    };
    let root = source.frame.clone();
    let mut target = source.claim.clone();
    let source_witness = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)?;
    let source_root = crate::proof_view::application(
        &f.cas,
        f.cas
            .checked(source_witness.proof(), &mut default_budget()?)?,
        &mut default_budget()?,
    )?;
    let source_id = source_root.premises[0];
    let zero = integer(&mut f.cas, &f.header, "0")?;
    let shifted = term(
        &mut f.cas,
        &f.header,
        Operator::Add,
        &[f.n.clone(), zero.clone()],
    )?;
    let mut equality_steps = Vec::new();
    let defined_n = leaf(&mut equality_steps, &root, &f.n)?;
    let defined_zero = leaf(&mut equality_steps, &root, &zero)?;
    let defined_shifted = affine(
        &mut equality_steps,
        &root,
        Claim::Defined(shifted.clone()),
        &[defined_n, defined_zero],
        AffineMode::DefinedSum,
    )?;
    affine(
        &mut equality_steps,
        &root,
        Claim::Equality {
            left: f.n.clone(),
            right: shifted.clone(),
        },
        &[defined_n, defined_shifted, defined_n],
        AffineMode::Equality,
    )?;
    let equality_witness =
        f.cas
            .check_proof(&f.context, &equality_steps, &mut default_budget()?)?;
    let Claim::ResidueCover { k, .. } = &mut target else {
        return Err("source cover shape".into());
    };
    *k = shifted;
    let mut transport_steps = Vec::new();
    affine(
        &mut transport_steps,
        &root,
        target,
        &[0, 1],
        AffineMode::EqualityTransport {
            paths: vec![vec![0]],
        },
    )?;
    let premises = [
        crate::proof_view::application(&f.cas, source_id, &mut default_budget()?)?,
        crate::proof_view::application(
            &f.cas,
            f.cas
                .checked(equality_witness.proof(), &mut default_budget()?)?,
            &mut default_budget()?,
        )?,
    ];
    let mut draft = transport_steps.pop().ok_or("transport draft")?;
    crate::scoped_check::check_application(&mut f.cas, &draft, &premises, &mut default_budget()?)?;
    let Certificate::IntegerAffine(mode) = &mut draft.certificate else {
        return Err("transport certificate".into());
    };
    **mode = AffineMode::EqualityTransport { paths: vec![] };
    let fault = crate::scoped_check::check_application(
        &mut f.cas,
        &draft,
        &premises,
        &mut default_budget()?,
    )
    .err()
    .ok_or("transport accepted missing operand path")?;
    assert_eq!(fault.location.operation, "symbolic Integer proof");
    Ok(())
}

/// An independently constructed expected family controls fresh-store replay.
/// ´test:crate:integer-parity-fresh-replay-frame-twins´
#[test]
fn integer_parity_fresh_replay_frame_twins() -> TestResult {
    use crate::error::{FaultKind, InvalidCode};
    use crate::proof_model::{Judgment, Statement};

    let (mut source, steps) = parity_fixture()?;
    let witness = source
        .cas
        .check_proof(&source.context, &steps, &mut default_budget()?)?;
    let bytes = source
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let (mut target, target_steps) = parity_fixture()?;
    let statement = target_steps
        .last()
        .ok_or("expected root")?
        .conclusion
        .clone();
    let expected = Judgment {
        context: target.context.clone(),
        layer: crate::statement::layer(&statement),
        space: crate::statement::space(&statement),
        statement,
        residuals: Vec::new(),
    };
    let replayed = target
        .cas
        .replay(&bytes, &expected, &mut default_budget()?)?;
    assert!(matches!(
        crate::integer::checked_view(&replayed).ok_or("Integer view")?.claim,
        Claim::ResidueCover { edges, .. } if edges.len() == 2
    ));
    let mut changed_binder = expected.clone();
    let Statement::Integer(statement) = &mut changed_binder.statement else {
        return Err("Integer expected".into());
    };
    statement.frame.binders.clear();
    let fault = target
        .cas
        .replay(&bytes, &changed_binder, &mut default_budget()?)
        .err()
        .ok_or("changed binder accepted")?;
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::EndpointMismatch)
    );

    let source_cover = &target_steps[2].conclusion;
    let Statement::Integer(source_cover) = source_cover else {
        return Err("source cover".into());
    };
    let Claim::ResidueCover { edges, .. } = &source_cover.claim else {
        return Err("source edges".into());
    };
    let restricted = admit(
        &mut target.cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(target.header.clone()),
            admissible: Reference::Existing(edges[0].guard.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let mut changed_domain = expected;
    changed_domain.context = restricted.clone();
    let Statement::Integer(statement) = &mut changed_domain.statement else {
        return Err("Integer expected".into());
    };
    statement.frame.context = restricted;
    statement.frame.domain = edges[0].guard.clone();
    let fault = target
        .cas
        .replay(&bytes, &changed_domain, &mut default_budget()?)
        .err()
        .ok_or("changed domain accepted")?;
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::EndpointMismatch)
    );
    Ok(())
}

/// Exact and one-below limits cover generation and replay from equal initial stores.
/// ´test:crate:integer-parity-resource-boundaries´
#[test]
fn integer_parity_resource_boundaries() -> TestResult {
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::error::FaultKind;
    use crate::proof_model::Judgment;

    let mut measured_store = fixture()?;
    let mut measured = default_budget()?;
    let witness = crate::integer_producer::parity_cover(
        &mut measured_store.cas,
        &measured_store.context,
        &measured_store.n,
        &mut measured,
    )?;
    let generation_work = measured.usage().work;
    assert!(generation_work > 0);
    for allowance in [generation_work, generation_work - 1] {
        let mut store = fixture()?;
        let limits = Limits {
            work: allowance,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits)?;
        let before = store.cas.counts();
        let result = crate::integer_producer::parity_cover(
            &mut store.cas,
            &store.context,
            &store.n,
            &mut budget,
        );
        if allowance == generation_work {
            result?;
            assert_eq!(budget.usage().work, generation_work);
        } else {
            let fault = result.err().ok_or("generation accepted one below")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(store.cas.counts(), before);
        }
    }

    let bytes = measured_store
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let (mut replay_store, replay_steps) = parity_fixture()?;
    let statement = replay_steps.last().ok_or("replay root")?.conclusion.clone();
    let expected = Judgment {
        context: replay_store.context.clone(),
        layer: crate::statement::layer(&statement),
        space: crate::statement::space(&statement),
        statement,
        residuals: Vec::new(),
    };
    let mut replay_budget = default_budget()?;
    replay_store
        .cas
        .replay(&bytes, &expected, &mut replay_budget)?;
    let replay_work = replay_budget.usage().work;
    assert!(replay_work > 0);
    for allowance in [replay_work, replay_work - 1] {
        let (mut store, steps) = parity_fixture()?;
        let statement = steps.last().ok_or("replay root")?.conclusion.clone();
        let expected = Judgment {
            context: store.context.clone(),
            layer: crate::statement::layer(&statement),
            space: crate::statement::space(&statement),
            statement,
            residuals: Vec::new(),
        };
        let limits = Limits {
            replay_work: allowance,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits)?;
        let before = store.cas.counts();
        let result = store.cas.replay(&bytes, &expected, &mut budget);
        if allowance == replay_work {
            result?;
            assert_eq!(budget.usage().work, replay_work);
        } else {
            let fault = result.err().ok_or("replay accepted one below")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::ReplayWork,
                    ..
                }
            ));
            assert_eq!(store.cas.counts(), before);
        }
    }
    Ok(())
}
