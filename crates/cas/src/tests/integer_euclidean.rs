// SPDX-License-Identifier: AGPL-3.0-only
//! Symbolic Integer syntax roles and exact affine cancellation controls.

use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::encoding::Encoder;
use crate::error::Location;
use crate::graph::{Cas, Draft, ExpressionDraft, Handle, Reference};
use crate::integer::{AffineMode, Claim, Frame, LeSource, ResidueEdge, Statement};
use crate::model::{AtomicSort, Declaration, Environment, Operator, Sort};
use crate::number::Rational;
use crate::substitution::Substitution;
use crate::testing::common::{TestResult, default_budget};
use crate::wire_decode::Decoded;
use crate::wire_read::Reader;

fn admit(cas: &mut Cas, draft: Draft) -> TestResult<Handle> {
    cas.admit(&[draft], &mut default_budget()?)?
        .pop()
        .ok_or_else(|| "missing Integer object".into())
}

fn term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    children: &[Handle],
) -> TestResult<Handle> {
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
    )
}

fn integer(cas: &mut Cas, header: &Handle, value: &str) -> TestResult<Handle> {
    term(
        cas,
        header,
        Operator::Rational(Rational::parse(value, &mut default_budget()?)?),
        &[],
    )
}

struct Fixture {
    cas: Cas,
    header: Handle,
    domain: Handle,
    context: Handle,
    n: Handle,
}

fn fixture() -> TestResult<Fixture> {
    let mut cas = Cas::new(default_budget()?.limits().clone())?;
    let header = admit(
        &mut cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations: vec![Declaration {
                key: "n".into(),
                display_name: "n".into(),
                sort: Sort::Value(AtomicSort::Integer),
            }],
            ..Environment::default()
        })),
    )?;
    let domain = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
    )?;
    let context = admit(
        &mut cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let n = term(&mut cas, &header, Operator::Free("n".into()), &[])?;
    Ok(Fixture {
        cas,
        header,
        domain,
        context,
        n,
    })
}

/// Positive literal moduli admit distinct inert quotient and remainder atoms.
/// ´test:crate:integer-euclidean-syntax-roles´
#[test]
fn integer_euclidean_syntax_roles() -> TestResult {
    let mut f = fixture()?;
    let four = integer(&mut f.cas, &f.header, "4")?;
    let quotient = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanQuotient,
        &[f.n.clone(), four.clone()],
    )?;
    let remainder = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanRemainder,
        &[f.n.clone(), four],
    )?;
    assert_ne!(quotient, remainder);
    let four_again = integer(&mut f.cas, &f.header, "4")?;
    assert_eq!(
        quotient,
        term(
            &mut f.cas,
            &f.header,
            Operator::IntegerEuclideanQuotient,
            &[f.n.clone(), four_again],
        )?
    );
    for bad in ["0", "-4"] {
        let modulus = integer(&mut f.cas, &f.header, bad)?;
        assert!(
            term(
                &mut f.cas,
                &f.header,
                Operator::IntegerEuclideanQuotient,
                &[f.n.clone(), modulus],
            )
            .is_err()
        );
    }
    assert!(
        term(
            &mut f.cas,
            &f.header,
            Operator::IntegerEuclideanRemainder,
            &[f.n.clone(), f.n.clone()],
        )
        .is_err()
    );
    let statement = Statement {
        frame: Frame {
            context: f.context.clone(),
            binders: vec![f.n.clone()],
            domain: f.domain.clone(),
        },
        claim: Claim::EuclideanDivision {
            k: f.n.clone(),
            modulus: Rational::parse("4", &mut default_budget()?)?,
            quotient: quotient.clone(),
            remainder,
        },
    };
    crate::integer::validate(&f.cas, &statement, &mut default_budget()?)?;
    let mut changed = statement;
    let Claim::EuclideanDivision { modulus, .. } = &mut changed.claim else {
        return Err("division claim".into());
    };
    *modulus = Rational::parse("2", &mut default_budget()?)?;
    assert!(crate::integer::validate(&f.cas, &changed, &mut default_budget()?).is_err());
    let minus_one = integer(&mut f.cas, &f.header, "-1")?;
    let replaced = f.cas.substitute(
        &quotient,
        &[Substitution {
            key: "n".into(),
            replacement: minus_one.clone(),
        }],
        &mut default_budget()?,
    )?;
    assert_eq!(
        f.cas.operands(&replaced, &mut default_budget()?)?[0],
        minus_one
    );
    Ok(())
}

/// Cancellation retains a zero-weighted Euclidean atom in the proof inventory.
/// ´test:crate:integer-affine-retains-cancelled-atoms´
#[test]
fn integer_affine_retains_cancelled_atoms() -> TestResult {
    let mut f = fixture()?;
    let four = integer(&mut f.cas, &f.header, "4")?;
    let zero = integer(&mut f.cas, &f.header, "0")?;
    let atom = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanQuotient,
        &[f.n.clone(), four],
    )?;
    let product = term(
        &mut f.cas,
        &f.header,
        Operator::Mul,
        &[zero.clone(), atom.clone()],
    )?;
    let map = crate::integer_affine::read(&f.cas, &product, &mut default_budget()?)?;
    crate::integer_affine::equal(
        &map,
        &crate::integer_affine::read(&f.cas, &zero, &mut default_budget()?)?,
    )?;
    assert_eq!(map.atoms, [atom.logical_id()]);
    Ok(())
}

/// The complete frame, edge associations and affine modes survive typed decoding.
/// ´test:crate:integer-euclidean-wire-round-trip´
#[test]
fn integer_euclidean_wire_round_trip() -> TestResult {
    let mut f = fixture()?;
    let zero = integer(&mut f.cas, &f.header, "0")?;
    let two = integer(&mut f.cas, &f.header, "2")?;
    let frame = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let claims = [
        Claim::Defined(f.n.clone()),
        Claim::Equality {
            left: f.n.clone(),
            right: zero.clone(),
        },
        Claim::Le {
            left: zero,
            right: f.n.clone(),
        },
        Claim::ResidueCover {
            k: f.n.clone(),
            modulus: Rational::parse("4", &mut default_budget()?)?,
            edges: vec![
                ResidueEdge {
                    guard: f.domain.clone(),
                    residue: Rational::zero(),
                    quotient: f.n.clone(),
                },
                ResidueEdge {
                    guard: f.domain.clone(),
                    residue: Rational::parse("2", &mut default_budget()?)?,
                    quotient: two,
                },
            ],
        },
    ];
    for claim in claims {
        let statement = crate::proof_model::Statement::Integer(Box::new(Statement {
            frame: frame.clone(),
            claim,
        }));
        let objects = crate::statement::objects(&statement);
        let records: Vec<_> = objects
            .iter()
            .map(|value| Decoded::Object((*value).clone()))
            .collect();
        let mut budget = default_budget()?;
        let mut out = Encoder::new(&mut budget, Location::new("Integer wire fixture"));
        crate::statement::encode(&statement, &mut out, |handle, out| {
            let position = objects
                .iter()
                .position(|value| *value == handle)
                .ok_or_else(crate::wire_read::invalid)?;
            crate::wire::index(
                u32::try_from(position).map_err(|_| crate::wire_read::invalid())?,
                out,
            )
        })?;
        let bytes = out.finish();
        for length in 0..bytes.len() {
            let mut budget = default_budget()?;
            let mut reader = Reader::new(&bytes[..length], &mut budget)?;
            assert!(crate::wire_statement::statement(&mut reader, &records).is_err());
        }
        let mut budget = default_budget()?;
        let mut reader = Reader::new(&bytes, &mut budget)?;
        assert_eq!(
            crate::wire_statement::statement(&mut reader, &records)?,
            statement
        );
        reader.finished()?;
    }
    for mode in [
        AffineMode::DefinedLeaf,
        AffineMode::Le {
            views: vec![LeSource::DivisionUpper],
            weights: vec![Rational::parse("12", &mut default_budget()?)?],
            constant: Rational::zero(),
        },
        AffineMode::EqualityTransport {
            paths: vec![vec![1, 0]],
        },
        AffineMode::Substitute,
        AffineMode::Restrict,
    ] {
        let mut budget = default_budget()?;
        let mut out = Encoder::new(&mut budget, Location::new("Integer affine wire fixture"));
        crate::integer_wire::encode_affine(&mode, &mut out)?;
        let bytes = out.finish();
        assert_eq!(bytes[0], 21);
        let mut budget = default_budget()?;
        let mut reader = Reader::new(&bytes[1..], &mut budget)?;
        assert_eq!(crate::integer_wire::decode_affine(&mut reader)?, mode);
        reader.finished()?;
    }
    Ok(())
}

fn integer_step(
    context: &Handle,
    frame: &Frame,
    rule: crate::rule::Primitive,
    claim: Claim,
    premises: Vec<u32>,
    certificate: crate::proof_model::Certificate,
) -> crate::proof_model::ApplicationDraft {
    crate::proof_model::ApplicationDraft {
        rule,
        context: context.clone(),
        conclusion: crate::proof_model::Statement::Integer(Box::new(Statement {
            frame: frame.clone(),
            claim,
        })),
        premises,
        substitutions: Vec::new(),
        certificate,
    }
}

/// The two theorem registrations retain exact Q/R atoms and all four guards.
/// ´test:crate:integer-euclidean-theorem-cover´
#[test]
fn integer_euclidean_theorem_cover() -> TestResult {
    use crate::model::PredicateKind;
    use crate::proof_model::Certificate;
    use crate::rule::Primitive;

    let mut f = fixture()?;
    let frame = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let four = integer(&mut f.cas, &f.header, "4")?;
    let modulus = Rational::parse("4", &mut default_budget()?)?;
    let quotient = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanQuotient,
        &[f.n.clone(), four.clone()],
    )?;
    let remainder = term(
        &mut f.cas,
        &f.header,
        Operator::IntegerEuclideanRemainder,
        &[f.n.clone(), four],
    )?;
    let mut edges = Vec::new();
    for value in 0..4 {
        let literal = integer(&mut f.cas, &f.header, &value.to_string())?;
        let predicate = admit(
            &mut f.cas,
            Draft::Condition {
                header: Reference::Existing(f.header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![
                    Reference::Existing(remainder.clone()),
                    Reference::Existing(literal),
                ],
            },
        )?;
        let guard = admit(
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
        )?;
        edges.push(ResidueEdge {
            guard,
            residue: Rational::parse(&value.to_string(), &mut default_budget()?)?,
            quotient: quotient.clone(),
        });
    }
    let steps = vec![
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(f.n.clone()),
            vec![],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        ),
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerEuclideanDivision,
            Claim::EuclideanDivision {
                k: f.n.clone(),
                modulus: modulus.clone(),
                quotient,
                remainder,
            },
            vec![0],
            Certificate::None,
        ),
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerResidueCover,
            Claim::ResidueCover {
                k: f.n.clone(),
                modulus,
                edges,
            },
            vec![1],
            Certificate::None,
        ),
    ];
    let witness = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)?;
    let view = crate::integer::checked_view(&witness).ok_or("Integer view")?;
    assert!(matches!(
        view.claim,
        Claim::ResidueCover { edges, .. } if edges.len() == 4
    ));
    Ok(())
}

fn append_integer_step(
    steps: &mut Vec<crate::proof_model::ApplicationDraft>,
    context: &Handle,
    frame: &Frame,
    rule: crate::rule::Primitive,
    claim: Claim,
    premises: &[u32],
    certificate: crate::proof_model::Certificate,
) -> TestResult<u32> {
    let index = u32::try_from(steps.len())?;
    steps.push(integer_step(
        context,
        frame,
        rule,
        claim,
        premises.to_vec(),
        certificate,
    ));
    Ok(index)
}

/// An exact supplied quotient and remainder use all six checked premise slots.
/// ´test:crate:integer-concrete-residue-witness´
#[test]
#[expect(
    clippy::many_single_char_names,
    clippy::too_many_lines,
    reason = "the four exact arithmetic roles are kept visible in the proof fixture"
)]
fn integer_concrete_residue_witness() -> TestResult {
    use crate::proof_model::Certificate;
    use crate::rule::Primitive;

    for (k_text, m_text, q_text, r_text) in [
        ("0", "4", "0", "0"),
        ("-1", "4", "-1", "3"),
        ("9", "4", "2", "1"),
        ("184467440737095516170", "1", "184467440737095516170", "0"),
    ] {
        let mut f = fixture()?;
        let frame = Frame {
            context: f.context.clone(),
            binders: vec![f.n.clone()],
            domain: f.domain.clone(),
        };
        let k = integer(&mut f.cas, &f.header, k_text)?;
        let m = integer(&mut f.cas, &f.header, m_text)?;
        let q = integer(&mut f.cas, &f.header, q_text)?;
        let r = integer(&mut f.cas, &f.header, r_text)?;
        let zero = integer(&mut f.cas, &f.header, "0")?;
        let modulus = Rational::parse(m_text, &mut default_budget()?)?;
        let remainder = Rational::parse(r_text, &mut default_budget()?)?;
        let upper_value = modulus.sub(&Rational::one(), &mut default_budget()?)?;
        let upper = term(
            &mut f.cas,
            &f.header,
            Operator::Rational(upper_value.clone()),
            &[],
        )?;
        let product = term(&mut f.cas, &f.header, Operator::Mul, &[m, q.clone()])?;
        let sum = term(
            &mut f.cas,
            &f.header,
            Operator::Add,
            &[product.clone(), r.clone()],
        )?;
        let mut steps = Vec::new();
        let mut leaf = |term: Handle| {
            append_integer_step(
                &mut steps,
                &f.context,
                &frame,
                Primitive::IntegerAffine,
                Claim::Defined(term),
                &[],
                Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
            )
        };
        let dk = leaf(k.clone())?;
        let dq = leaf(q.clone())?;
        let dr = leaf(r.clone())?;
        let dz = leaf(zero.clone())?;
        let du = leaf(upper.clone())?;
        drop(leaf);
        let dp = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(product),
            &[dq],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedMultiple)),
        )?;
        let ds = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(sum.clone()),
            &[dp, dr],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedSum)),
        )?;
        let equality = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Equality {
                left: k.clone(),
                right: sum,
            },
            &[dk, ds],
            Certificate::IntegerAffine(Box::new(AffineMode::Equality)),
        )?;
        let lower = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Le {
                left: zero,
                right: r.clone(),
            },
            &[dz, dr],
            Certificate::IntegerAffine(Box::new(AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: remainder.clone(),
            })),
        )?;
        let upper_bound = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Le {
                left: r.clone(),
                right: upper,
            },
            &[dr, du],
            Certificate::IntegerAffine(Box::new(AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: upper_value.sub(&remainder, &mut default_budget()?)?,
            })),
        )?;
        append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerResidueWitness,
            Claim::ResidueWitness {
                k,
                modulus,
                quotient: q,
                remainder: r,
            },
            &[dk, dq, dr, equality, lower, upper_bound],
            Certificate::None,
        )?;
        let witness = f
            .cas
            .check_proof(&f.context, &steps, &mut default_budget()?)?;
        assert!(matches!(
            crate::integer::checked_view(&witness)
                .ok_or("Integer view")?
                .claim,
            Claim::ResidueWitness { .. }
        ));
        let bytes = f.cas.export_witness(&witness, &mut default_budget()?)?;
        let mut fresh = fixture()?;
        let expected_k = integer(&mut fresh.cas, &fresh.header, k_text)?;
        let expected_q = integer(&mut fresh.cas, &fresh.header, q_text)?;
        let expected_r = integer(&mut fresh.cas, &fresh.header, r_text)?;
        let statement = crate::proof_model::Statement::Integer(Box::new(Statement {
            frame: Frame {
                context: fresh.context.clone(),
                binders: vec![fresh.n.clone()],
                domain: fresh.domain.clone(),
            },
            claim: Claim::ResidueWitness {
                k: expected_k,
                modulus: Rational::parse(m_text, &mut default_budget()?)?,
                quotient: expected_q,
                remainder: expected_r,
            },
        }));
        let expected = crate::proof_model::Judgment {
            context: fresh.context.clone(),
            layer: crate::statement::layer(&statement),
            space: crate::statement::space(&statement),
            statement,
            residuals: Vec::new(),
        };
        fresh
            .cas
            .replay(&bytes, &expected, &mut default_budget()?)?;
        let mut nonpositive = steps.clone();
        let Some(crate::proof_model::Statement::Integer(statement)) =
            nonpositive.last_mut().map(|step| &mut step.conclusion)
        else {
            return Err("residue witness root".into());
        };
        let Claim::ResidueWitness { modulus, .. } = &mut statement.claim else {
            return Err("residue witness claim".into());
        };
        *modulus = Rational::zero();
        let fault = f
            .cas
            .check_proof(&f.context, &nonpositive, &mut default_budget()?)
            .err()
            .ok_or("nonpositive modulus accepted")?;
        assert_eq!(fault.location.operation, "integer family roles");
        for omitted in [3, 4] {
            let mut changed = steps.clone();
            changed.last_mut().ok_or("root")?.premises.remove(omitted);
            assert!(
                f.cas
                    .check_proof(&f.context, &changed, &mut default_budget()?)
                    .is_err()
            );
        }
    }
    Ok(())
}

/// Fixed residues are proved for every Integer n by affine equations and bounds.
/// ´test:crate:integer-symbolic-fixed-residues´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "each independently checked premise remains explicit in the fixture"
)]
fn integer_symbolic_fixed_residues() -> TestResult {
    use crate::proof_model::Certificate;
    use crate::rule::Primitive;

    for offset in [0, 1] {
        let mut f = fixture()?;
        let frame = Frame {
            context: f.context.clone(),
            binders: vec![f.n.clone()],
            domain: f.domain.clone(),
        };
        let four = integer(&mut f.cas, &f.header, "4")?;
        let remainder = integer(&mut f.cas, &f.header, &offset.to_string())?;
        let zero = integer(&mut f.cas, &f.header, "0")?;
        let three = integer(&mut f.cas, &f.header, "3")?;
        let product = term(&mut f.cas, &f.header, Operator::Mul, &[four, f.n.clone()])?;
        let equation_right = term(
            &mut f.cas,
            &f.header,
            Operator::Add,
            &[product.clone(), remainder.clone()],
        )?;
        let k = if offset == 0 {
            product.clone()
        } else {
            equation_right.clone()
        };
        let mut steps = Vec::new();
        let dn = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(f.n.clone()),
            &[],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        )?;
        let dr = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(remainder.clone()),
            &[],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        )?;
        let dz = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(zero.clone()),
            &[],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        )?;
        let dt = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(three.clone()),
            &[],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        )?;
        let dp = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(product),
            &[dn],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedMultiple)),
        )?;
        let ds = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(equation_right.clone()),
            &[dp, dr],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedSum)),
        )?;
        let equality = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Equality {
                left: k.clone(),
                right: equation_right,
            },
            &[if offset == 0 { dp } else { ds }, ds, dn],
            Certificate::IntegerAffine(Box::new(AffineMode::Equality)),
        )?;
        let lower = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Le {
                left: zero,
                right: remainder.clone(),
            },
            &[dz, dr],
            Certificate::IntegerAffine(Box::new(AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::parse(&offset.to_string(), &mut default_budget()?)?,
            })),
        )?;
        let upper = append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Le {
                left: remainder.clone(),
                right: three,
            },
            &[dr, dt],
            Certificate::IntegerAffine(Box::new(AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::parse(&(3 - offset).to_string(), &mut default_budget()?)?,
            })),
        )?;
        append_integer_step(
            &mut steps,
            &f.context,
            &frame,
            Primitive::IntegerResidueWitness,
            Claim::ResidueWitness {
                k,
                modulus: Rational::parse("4", &mut default_budget()?)?,
                quotient: f.n.clone(),
                remainder,
            },
            &[
                if offset == 0 { dp } else { ds },
                dn,
                dr,
                equality,
                lower,
                upper,
            ],
            Certificate::None,
        )?;
        let witness = f
            .cas
            .check_proof(&f.context, &steps, &mut default_budget()?)?;
        assert!(matches!(
            crate::integer::checked_view(&witness)
                .ok_or("Integer view")?
                .claim,
            Claim::ResidueWitness { .. }
        ));
        let mut produced = fixture()?;
        let production = crate::integer_producer::fixed_residue(
            &mut produced.cas,
            &produced.context,
            &produced.n,
            u8::try_from(offset)?,
            &mut default_budget()?,
        )?;
        let view = crate::integer::checked_view(&production).ok_or("produced Integer view")?;
        let Claim::ResidueWitness { remainder, .. } = view.claim else {
            return Err("fixed residue witness".into());
        };
        assert_eq!(
            produced
                .cas
                .expression(remainder, &mut default_budget()?)?
                .0,
            &Operator::Rational(Rational::parse(
                &offset.to_string(),
                &mut default_budget()?,
            )?)
        );
    }
    Ok(())
}

#[path = "integer_euclidean/parity.rs"]
mod parity;

/// Simultaneous family substitution checks the binder slot and domain implication.
/// ´test:crate:integer-affine-family-substitution´
#[test]
fn integer_affine_family_substitution() -> TestResult {
    use crate::proof_model::{ApplicationDraft, Certificate};
    use crate::rule::Primitive;

    let mut f = fixture()?;
    let frame = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let four = integer(&mut f.cas, &f.header, "4")?;
    let multiple = term(&mut f.cas, &f.header, Operator::Mul, &[four, f.n.clone()])?;
    let mut steps = vec![
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(f.n.clone()),
            vec![],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        ),
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(multiple.clone()),
            vec![0],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedMultiple)),
        ),
        ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: f.context.clone(),
            conclusion: crate::proof_model::Statement::Subset {
                subset: f.domain.clone(),
                superset: f.domain.clone(),
            },
            premises: vec![],
            substitutions: vec![],
            certificate: Certificate::None,
        },
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(multiple.clone()),
            vec![0, 1, 2],
            Certificate::IntegerAffine(Box::new(AffineMode::Substitute)),
        ),
    ];
    steps.last_mut().ok_or("substitution root")?.substitutions = vec![Substitution {
        key: "n".into(),
        replacement: multiple,
    }];
    let witness = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)?;
    assert!(matches!(
        crate::integer::checked_view(&witness)
            .ok_or("Integer view")?
            .claim,
        Claim::Defined(_)
    ));
    steps.last_mut().ok_or("substitution root")?.substitutions[0].key = "other".into();
    let fault = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)
        .err()
        .ok_or("wrong binder key accepted")?;
    assert_eq!(fault.location.operation, "symbolic Integer proof");
    Ok(())
}

/// Ordinary Integer graph substitution lifts a free replacement beneath a Sum binder.
/// ´test:crate:integer-substitution-binder-capture´
#[test]
fn integer_substitution_binder_capture() -> TestResult {
    use crate::model::Binding;

    let mut f = fixture()?;
    let atom = AtomicSort::Integer;
    let outer = vec![vec![atom.clone()]];
    let inner = vec![vec![atom]; 2];
    let scoped = |cas: &mut Cas,
                  operator: Operator,
                  scope: Vec<Vec<AtomicSort>>,
                  binding: Option<Binding>,
                  operands: Vec<Handle>|
     -> TestResult<Handle> {
        admit(
            cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                operator,
                sort: Sort::Value(AtomicSort::Integer),
                header: Reference::Existing(f.header.clone()),
                scope,
                binding,
                operands: operands.into_iter().map(Reference::Existing).collect(),
            }),
        )
    };
    let replacement = scoped(
        &mut f.cas,
        Operator::Bound { depth: 0, slot: 0 },
        outer.clone(),
        None,
        vec![],
    )?;
    let body = scoped(&mut f.cas, Operator::Free("n".into()), inner, None, vec![])?;
    let lower = scoped(
        &mut f.cas,
        Operator::Rational(Rational::zero()),
        outer.clone(),
        None,
        vec![],
    )?;
    let upper = scoped(
        &mut f.cas,
        Operator::Rational(Rational::one()),
        outer.clone(),
        None,
        vec![],
    )?;
    let sum = scoped(
        &mut f.cas,
        Operator::Sum,
        outer,
        Some(Binding {
            sorts: vec![AtomicSort::Integer],
            body_operands: vec![0],
        }),
        vec![body.clone(), lower, upper],
    )?;
    let changed = f.cas.substitute(
        &sum,
        &[Substitution {
            key: "n".into(),
            replacement: replacement.clone(),
        }],
        &mut default_budget()?,
    )?;
    let changed_body = f.cas.operands(&changed, &mut default_budget()?)?[0].clone();
    assert_eq!(
        f.cas.expression(&changed_body, &mut default_budget()?)?.0,
        &Operator::Bound { depth: 1, slot: 0 }
    );
    assert_eq!(f.cas.operands(&sum, &mut default_budget()?)?[0], body);
    let wrong_key = f
        .cas
        .substitute(
            &sum,
            &[Substitution {
                key: "other".into(),
                replacement,
            }],
            &mut default_budget()?,
        )
        .err()
        .ok_or("undeclared replacement key accepted")?;
    assert_eq!(wrong_key.location.operation, "typed substitution");
    Ok(())
}

/// A negative remainder cannot acquire the required lower-bound premise.
/// ´test:crate:integer-negative-remainder-lower-bound´
#[test]
fn integer_negative_remainder_lower_bound() -> TestResult {
    use crate::proof_model::Certificate;
    use crate::rule::Primitive;

    let mut f = fixture()?;
    let frame = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let zero = integer(&mut f.cas, &f.header, "0")?;
    let negative = integer(&mut f.cas, &f.header, "-1")?;
    let steps = vec![
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(zero.clone()),
            vec![],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        ),
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Defined(negative.clone()),
            vec![],
            Certificate::IntegerAffine(Box::new(AffineMode::DefinedLeaf)),
        ),
        integer_step(
            &f.context,
            &frame,
            Primitive::IntegerAffine,
            Claim::Le {
                left: zero,
                right: negative,
            },
            vec![0, 1],
            Certificate::IntegerAffine(Box::new(AffineMode::Le {
                views: vec![],
                weights: vec![],
                constant: Rational::parse("-1", &mut default_budget()?)?,
            })),
        ),
    ];
    let fault = f
        .cas
        .check_proof(&f.context, &steps, &mut default_budget()?)
        .err()
        .ok_or("negative lower bound accepted")?;
    assert_eq!(fault.location.operation, "symbolic Integer proof");
    Ok(())
}
