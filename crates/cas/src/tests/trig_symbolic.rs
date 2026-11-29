// SPDX-License-Identifier: AGPL-3.0-only
//! Independent symbolic half-Pi and quadrant replay controls.

use crate::domain_model::{
    AmbientDomain, ContextDraft, HeaderDraft, HypothesisRef, Layer, RegionDraft, RegionExpr,
};
use crate::graph::{AssumptionDraft, Cas, Draft, ExpressionDraft, Handle, Reference};
use crate::integer::{Claim, Frame};
use crate::model::{
    AtomicSort, Constant, Declaration, Environment, Field, Operator, PredicateKind, Sort,
};
use crate::number::Rational;
use crate::proof_model::{
    ApplicationDraft, Certificate, DomainContract, Statement, VerifiedWitness,
};
use crate::rule::Primitive;
use crate::testing::common::{TestResult, default_budget};
use crate::{HalfPiFamily, QuadrantEdge, QuadrantFamily};

fn admit(cas: &mut Cas, draft: Draft) -> TestResult<Handle> {
    Ok(cas
        .admit(&[draft], &mut default_budget()?)?
        .pop()
        .ok_or("object")?)
}

fn term(
    cas: &mut Cas,
    header: &Handle,
    sort: Sort,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    admit(
        cas,
        Draft::Expression(ExpressionDraft {
            header: Reference::Existing(header.clone()),
            space: None,
            operator,
            sort,
            scope: Vec::new(),
            binding: None,
            operands: operands.iter().cloned().map(Reference::Existing).collect(),
        }),
    )
}

fn integer(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    term(
        cas,
        header,
        Sort::Value(AtomicSort::Integer),
        operator,
        operands,
    )
}

fn real(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    term(
        cas,
        header,
        Sort::Value(AtomicSort::Scalar(Field::Real)),
        operator,
        operands,
    )
}

struct Fixture {
    cas: Cas,
    header: Handle,
    context: Handle,
    domain: Handle,
    n: Handle,
    k: Handle,
    u: Handle,
    base: Handle,
    original: Handle,
    sine: Handle,
    cosine: Handle,
    defined_u: Handle,
    defined_original: Handle,
}

#[expect(clippy::too_many_lines, reason = "independent original syntax fixture")]
fn fixture(factor: i64, offset: i64) -> TestResult<Fixture> {
    let mut cas = Cas::new(default_budget()?.limits().clone())?;
    let header = admit(
        &mut cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations: vec![
                Declaration {
                    key: "n".into(),
                    display_name: "n".into(),
                    sort: Sort::Value(AtomicSort::Integer),
                },
                Declaration {
                    key: "x".into(),
                    display_name: "x".into(),
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                },
            ],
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
    let n = integer(&mut cas, &header, Operator::Free("n".into()), &[])?;
    let m = integer(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(factor, 1, &mut default_budget()?)?),
        &[],
    )?;
    let product = integer(&mut cas, &header, Operator::Mul, &[m, n.clone()])?;
    let k = if offset == 0 {
        product
    } else {
        let r = integer(
            &mut cas,
            &header,
            Operator::Rational(Rational::from_ratio(offset, 1, &mut default_budget()?)?),
            &[],
        )?;
        integer(&mut cas, &header, Operator::Add, &[product, r])?
    };
    let embed = real(
        &mut cas,
        &header,
        Operator::IntegerEmbed,
        std::slice::from_ref(&k),
    )?;
    let half = real(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(1, 2, &mut default_budget()?)?),
        &[],
    )?;
    let scaled = real(&mut cas, &header, Operator::Mul, &[embed, half])?;
    let pi = real(&mut cas, &header, Operator::Constant(Constant::Pi), &[])?;
    let u = real(&mut cas, &header, Operator::Mul, &[pi, scaled])?;
    let base = real(&mut cas, &header, Operator::Free("x".into()), &[])?;
    let original = real(&mut cas, &header, Operator::Add, &[base.clone(), u.clone()])?;
    let sine = real(
        &mut cas,
        &header,
        Operator::Sine,
        std::slice::from_ref(&original),
    )?;
    let cosine = real(
        &mut cas,
        &header,
        Operator::Cosine,
        std::slice::from_ref(&original),
    )?;
    let defined_u = admit(
        &mut cas,
        Draft::Condition {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Defined,
            arguments: vec![Reference::Existing(u.clone())],
        },
    )?;
    let defined_original = admit(
        &mut cas,
        Draft::Condition {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Defined,
            arguments: vec![Reference::Existing(original.clone())],
        },
    )?;
    let context = admit(
        &mut cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: [(&defined_u, "u"), (&defined_original, "original")]
                .into_iter()
                .map(|(condition, key)| AssumptionDraft {
                    key: key.into(),
                    condition: Reference::Existing(condition.clone()),
                })
                .collect(),
        }),
    )?;
    Ok(Fixture {
        cas,
        header,
        context,
        domain,
        n,
        k,
        u,
        base,
        original,
        sine,
        cosine,
        defined_u,
        defined_original,
    })
}

fn single(
    f: &mut Fixture,
    rule: Primitive,
    statement: Statement,
    certificate: Certificate,
) -> TestResult<VerifiedWitness> {
    Ok(f.cas.check_proof(
        &f.context,
        &[ApplicationDraft {
            rule,
            context: f.context.clone(),
            conclusion: statement,
            premises: vec![],
            substitutions: vec![],
            certificate,
        }],
        &mut default_budget()?,
    )?)
}

fn defined(f: &mut Fixture, original: bool) -> TestResult<VerifiedWitness> {
    let slot = u32::from(!original);
    let predicate = if original {
        f.defined_original.clone()
    } else {
        f.defined_u.clone()
    };
    single(
        f,
        Primitive::ContextHypothesis,
        Statement::PredicateFact {
            region: f.domain.clone(),
            predicate,
        },
        Certificate::Hypothesis(HypothesisRef {
            context: f.context.clone(),
            slot,
        }),
    )
}

fn reflexive(f: &mut Fixture, original: bool) -> TestResult<VerifiedWitness> {
    let value = if original {
        f.original.clone()
    } else {
        f.u.clone()
    };
    single(
        f,
        Primitive::Reflexivity,
        Statement::Equality {
            left: value.clone(),
            right: value,
            domain: f.domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        },
        Certificate::None,
    )
}

fn edge(f: &mut Fixture, guard: Handle, residue: Rational) -> TestResult<QuadrantEdge> {
    let mut found = None;
    for candidate in 0_u8..4 {
        if residue == Rational::from_ratio(i64::from(candidate), 1, &mut default_budget()?)? {
            found = Some(candidate);
        }
    }
    let residue_index = found.ok_or("residue")?;
    let sine_operator = if residue_index % 2 == 0 {
        Operator::Sine
    } else {
        Operator::Cosine
    };
    let cosine_operator = if residue_index % 2 == 0 {
        Operator::Cosine
    } else {
        Operator::Sine
    };
    let mut sine_right = real(
        &mut f.cas,
        &f.header,
        sine_operator,
        std::slice::from_ref(&f.base),
    )?;
    let mut cosine_right = real(
        &mut f.cas,
        &f.header,
        cosine_operator,
        std::slice::from_ref(&f.base),
    )?;
    if residue_index >= 2 {
        sine_right = real(&mut f.cas, &f.header, Operator::Neg, &[sine_right])?;
    }
    if residue_index == 1 || residue_index == 2 {
        cosine_right = real(&mut f.cas, &f.header, Operator::Neg, &[cosine_right])?;
    }
    Ok(QuadrantEdge {
        guard,
        residue,
        sine_right,
        cosine_right,
    })
}

fn prove(
    f: &mut Fixture,
    cover: bool,
    offset: u8,
) -> TestResult<(VerifiedWitness, QuadrantFamily, [Handle; 4])> {
    let integer = if cover {
        crate::integer_producer::parity_cover(&mut f.cas, &f.context, &f.n, &mut default_budget()?)?
    } else {
        crate::integer_producer::fixed_residue(
            &mut f.cas,
            &f.context,
            &f.n,
            offset,
            &mut default_budget()?,
        )?
    };
    let frame = Frame {
        context: f.context.clone(),
        binders: vec![f.n.clone()],
        domain: f.domain.clone(),
    };
    let u_defined = defined(f, false)?;
    let original_defined = defined(f, true)?;
    let u_equality = reflexive(f, false)?;
    let original_equality = reflexive(f, true)?;
    let half = f.cas.symbolic_half_pi(
        HalfPiFamily {
            frame: frame.clone(),
            u: f.u.clone(),
            k: f.k.clone(),
        },
        &[
            integer.proof().clone(),
            u_defined.proof().clone(),
            u_equality.proof().clone(),
        ],
        &mut default_budget()?,
    )?;
    let claim = crate::integer::checked_view(&integer)
        .ok_or("Integer view")?
        .claim;
    let edges = match claim {
        Claim::ResidueCover { edges, .. } => edges
            .iter()
            .map(|edge| (edge.guard.clone(), edge.residue.clone()))
            .map(|(guard, residue)| edge(f, guard, residue))
            .collect::<TestResult<Vec<_>>>()?,
        Claim::ResidueWitness { remainder, .. } => {
            let (Operator::Rational(residue), _) =
                f.cas.expression(remainder, &mut default_budget()?)?
            else {
                return Err("literal residue".into());
            };
            vec![edge(f, f.domain.clone(), residue.clone())?]
        }
        _ => return Err("residue source".into()),
    };
    let value = QuadrantFamily {
        frame,
        original: f.original.clone(),
        base: f.base.clone(),
        shift: f.u.clone(),
        k: f.k.clone(),
        sine: f.sine.clone(),
        cosine: f.cosine.clone(),
        edges,
    };
    let proofs = [
        original_defined.proof().clone(),
        half.proof().clone(),
        original_equality.proof().clone(),
        integer.proof().clone(),
    ];
    Ok((half, value, proofs))
}

/// Construct the expected parity family without publishing any proof application.
fn parity_expected(f: &mut Fixture) -> TestResult<crate::proof_model::Judgment> {
    // The half-Pi equality retains Defined(IntegerEmbed(k)) as its scalar residual.
    let embed = real(
        &mut f.cas,
        &f.header,
        Operator::IntegerEmbed,
        std::slice::from_ref(&f.k),
    )?;
    let defined_embed = admit(
        &mut f.cas,
        Draft::Condition {
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Defined,
            arguments: vec![Reference::Existing(embed)],
        },
    )?;
    let steps = crate::integer_producer::parity_steps(
        &mut f.cas,
        &f.context,
        &f.n,
        &mut default_budget()?,
    )?;
    let Statement::Integer(integer) = &steps.last().ok_or("parity root")?.conclusion else {
        return Err("parity statement".into());
    };
    let Claim::ResidueCover { edges, .. } = &integer.claim else {
        return Err("parity cover".into());
    };
    let edges = edges
        .iter()
        .map(|source| edge(f, source.guard.clone(), source.residue.clone()))
        .collect::<TestResult<Vec<_>>>()?;
    let statement = Statement::TrigQuadrantFamily(Box::new(QuadrantFamily {
        frame: Frame {
            context: f.context.clone(),
            binders: vec![f.n.clone()],
            domain: f.domain.clone(),
        },
        original: f.original.clone(),
        base: f.base.clone(),
        shift: f.u.clone(),
        k: f.k.clone(),
        sine: f.sine.clone(),
        cosine: f.cosine.clone(),
        edges,
    }));
    Ok(crate::proof_model::Judgment {
        context: f.context.clone(),
        layer: crate::statement::layer(&statement),
        space: crate::statement::space(&statement),
        statement,
        residuals: vec![crate::proof_model::GuardedObligation {
            home: f.context.clone(),
            scope: Vec::new(),
            layer: Layer::Pointwise,
            space: None,
            region: f.domain.clone(),
            predicate: defined_embed,
        }],
    })
}

/// Fixed zero and one residues, plus the transported two-guard parity cover.
/// ´test:crate:trig-symbolic-registered-consumers´
#[test]
fn trig_symbolic_registered_consumers() -> TestResult {
    for (factor, offset, rule, count) in [
        (4, 0, Primitive::TrigPeriodic, 1),
        (4, 1, Primitive::TrigQuadrantFixed, 1),
        (2, 0, Primitive::TrigQuadrantCover, 2),
    ] {
        let mut f = fixture(factor, i64::from(offset))?;
        let (_, value, proofs) = prove(&mut f, factor == 2, offset)?;
        assert_eq!(value.edges.len(), count);
        let result = f
            .cas
            .trig_quadrant_family(rule, value, &proofs, &mut default_budget()?)?;
        assert!(matches!(
            result.judgment().statement,
            Statement::TrigQuadrantFamily(_)
        ));
        assert_eq!(result.judgment().context, f.context);
        assert_eq!(result.hypotheses().len(), 2);
    }
    Ok(())
}

/// The consumer checks the original roles and every expected guard, sign and residue.
#[test]
fn trig_symbolic_consumer_mutation_twins() -> TestResult {
    let mut f = fixture(2, 0)?;
    let (_, value, proofs) = prove(&mut f, true, 0)?;
    f.cas.trig_quadrant_family(
        Primitive::TrigQuadrantCover,
        value.clone(),
        &proofs,
        &mut default_budget()?,
    )?;
    let mut wrong_defined_proofs = proofs.clone();
    wrong_defined_proofs[0] = defined(&mut f, false)?.proof().clone();
    let fault = f
        .cas
        .trig_quadrant_family(
            Primitive::TrigQuadrantCover,
            value.clone(),
            &wrong_defined_proofs,
            &mut default_budget()?,
        )
        .err()
        .ok_or("wrong original definedness premise accepted")?;
    assert_eq!(
        fault.kind,
        crate::error::FaultKind::Invalid(crate::error::InvalidCode::EndpointMismatch)
    );
    assert_eq!(fault.location.operation, "integer half-Pi witness");
    let mut mutations = Vec::new();
    let mut changed = value.clone();
    changed.edges[0].guard = f.domain.clone();
    mutations.push(("source guard", changed, "symbolic trigonometric family"));
    let mut changed = value.clone();
    changed.edges[0].residue = Rational::from_ratio(1, 1, &mut default_budget()?)?;
    mutations.push(("source residue", changed, "symbolic trigonometric family"));
    let mut changed = value.clone();
    changed.edges[0] = edge(&mut f, value.edges[0].guard.clone(), Rational::one())?;
    let fault = f
        .cas
        .trig_quadrant_family(
            Primitive::TrigQuadrantCover,
            changed,
            &proofs,
            &mut default_budget()?,
        )
        .err()
        .ok_or("residue-associated RHS relabel accepted")?;
    assert_eq!(fault.location.operation, "symbolic trigonometric family");
    let mut changed = value.clone();
    changed.edges[0].sine_right = value.edges[0].cosine_right.clone();
    mutations.push(("sine right side", changed, "primitive schema"));
    let mut changed = value.clone();
    changed.edges.pop();
    mutations.push(("edge inventory", changed, "symbolic trigonometric family"));
    let mut changed = value.clone();
    changed.original = f.base.clone();
    mutations.push((
        "original operand role",
        changed,
        "symbolic trigonometric family",
    ));
    let mut changed = value.clone();
    changed.k = f.n.clone();
    mutations.push((
        "Integer coefficient",
        changed,
        "symbolic trigonometric family",
    ));
    let mut changed = value;
    changed.frame.binders.clear();
    mutations.push(("half-Pi frame", changed, "symbolic trigonometric family"));
    for (name, mutation, operation) in mutations {
        let fault = f
            .cas
            .trig_quadrant_family(
                Primitive::TrigQuadrantCover,
                mutation,
                &proofs,
                &mut default_budget()?,
            )
            .err()
            .ok_or_else(|| format!("{name} accepted"))?;
        assert_eq!(fault.location.operation, operation, "{name}");
        if name == "half-Pi frame" {
            assert_eq!(
                fault.kind,
                crate::error::FaultKind::Invalid(crate::error::InvalidCode::EndpointMismatch)
            );
        }
    }
    Ok(())
}

/// Both output roles are tied to their own original circular node.
#[test]
fn trig_symbolic_output_role_twins() -> TestResult {
    use crate::error::{FaultKind, InvalidCode};
    let mut f = fixture(2, 0)?;
    let (_, value, proofs) = prove(&mut f, true, 0)?;
    for (name, sine, cosine) in [
        ("swapped outputs", value.cosine.clone(), value.sine.clone()),
        ("duplicated sine", value.sine.clone(), value.sine.clone()),
        (
            "duplicated cosine",
            value.cosine.clone(),
            value.cosine.clone(),
        ),
    ] {
        let mut changed = value.clone();
        changed.sine = sine;
        changed.cosine = cosine;
        for edge in &mut changed.edges {
            match name {
                "swapped outputs" => {
                    std::mem::swap(&mut edge.sine_right, &mut edge.cosine_right);
                }
                "duplicated sine" => edge.cosine_right = edge.sine_right.clone(),
                "duplicated cosine" => edge.sine_right = edge.cosine_right.clone(),
                _ => return Err("output twin".into()),
            }
        }
        let fault = f
            .cas
            .trig_quadrant_family(
                Primitive::TrigQuadrantCover,
                changed,
                &proofs,
                &mut default_budget()?,
            )
            .err()
            .ok_or_else(|| format!("{name} passed output-role check"))?;
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule), "{name}");
        assert_eq!(fault.location.operation, "primitive schema", "{name}");
    }
    Ok(())
}

/// The half-Pi producer cannot infer an Integer from a changed coefficient or a changed frame.
#[test]
fn trig_symbolic_half_pi_mutation_twins() -> TestResult {
    let mut f = fixture(4, 1)?;
    let (half, value, proofs) = prove(&mut f, false, 1)?;
    assert!(matches!(
        half.judgment().statement,
        Statement::SymbolicHalfPi(_)
    ));
    let source = f.cas.trig_quadrant_family(
        Primitive::TrigQuadrantFixed,
        value.clone(),
        &proofs,
        &mut default_budget()?,
    )?;
    assert_eq!(source.judgment().layer, Layer::Logic);
    let defined_u = defined(&mut f, false)?;
    let equality_u = reflexive(&mut f, false)?;
    let half_proofs = [
        proofs[3].clone(),
        defined_u.proof().clone(),
        equality_u.proof().clone(),
    ];
    let frame = value.frame.clone();
    let mut changed = HalfPiFamily {
        frame,
        u: f.u.clone(),
        k: f.n.clone(),
    };
    assert!(
        f.cas
            .symbolic_half_pi(changed.clone(), &half_proofs, &mut default_budget()?)
            .is_err()
    );
    changed.k = f.k.clone();
    changed.u = f.original.clone();
    assert!(
        f.cas
            .symbolic_half_pi(changed, &half_proofs, &mut default_budget()?)
            .is_err()
    );
    let restricted = admit(
        &mut f.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(f.domain.clone()),
                predicate: Reference::Existing(f.defined_u.clone()),
            },
        }),
    )?;
    let mut changed = value;
    changed.frame.domain = restricted;
    let fault = f
        .cas
        .trig_quadrant_family(
            Primitive::TrigQuadrantFixed,
            changed,
            &proofs,
            &mut default_budget()?,
        )
        .err()
        .ok_or("nonadmissible frame domain accepted")?;
    assert_eq!(
        fault.kind,
        crate::error::FaultKind::Invalid(crate::error::InvalidCode::Sort)
    );
    assert_eq!(fault.location.operation, "integer family roles");
    Ok(())
}

/// A fresh store independently checks every portable edge and its expected family.
/// ´test:crate:trig-symbolic-receiving-store-replay´
#[test]
fn trig_symbolic_receiving_store_replay() -> TestResult {
    let mut source = fixture(2, 0)?;
    let (_, value, proofs) = prove(&mut source, true, 0)?;
    let checked = source.cas.trig_quadrant_family(
        Primitive::TrigQuadrantCover,
        value,
        &proofs,
        &mut default_budget()?,
    )?;
    let bytes = source
        .cas
        .export_witness(&checked, &mut default_budget()?)?;
    let mut receiver = fixture(2, 0)?;
    let expected = parity_expected(&mut receiver)?;
    let replayed = receiver
        .cas
        .replay(&bytes, &expected, &mut default_budget()?)?;
    assert_eq!(replayed.judgment(), &expected);
    for mutation in [0, 1, 2, 3] {
        let mut wrong = expected.clone();
        let Statement::TrigQuadrantFamily(value) = &mut wrong.statement else {
            return Err("quadrant".into());
        };
        match mutation {
            0 => value.frame.binders.clear(),
            1 => value.edges[0].guard = receiver.domain.clone(),
            2 => value.edges[0].residue = Rational::one(),
            _ => value.original = receiver.base.clone(),
        }
        assert!(
            receiver
                .cas
                .replay(&bytes, &wrong, &mut default_budget()?)
                .is_err()
        );
    }
    Ok(())
}

/// Consumer construction charges work exactly and leaves no root after exhaustion.
#[test]
fn trig_symbolic_consumer_work_boundary() -> TestResult {
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::error::FaultKind;

    let mut measured = fixture(2, 0)?;
    let (_, value, proofs) = prove(&mut measured, true, 0)?;
    let mut budget = default_budget()?;
    measured
        .cas
        .trig_quadrant_family(Primitive::TrigQuadrantCover, value, &proofs, &mut budget)?;
    let work = budget.usage().work;
    assert!(work > 0);
    for allowance in [work, work - 1] {
        let mut f = fixture(2, 0)?;
        let (_, value, proofs) = prove(&mut f, true, 0)?;
        let before = f.cas.counts();
        let mut budget = Budget::new(Limits {
            work: allowance,
            ..Limits::default()
        })?;
        let result =
            f.cas
                .trig_quadrant_family(Primitive::TrigQuadrantCover, value, &proofs, &mut budget);
        if allowance == work {
            result?;
            assert_eq!(budget.usage().work, work);
        } else {
            let fault = result.err().ok_or("consumer accepted one below")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(f.cas.counts(), before);
        }
    }
    Ok(())
}

/// Fresh replay has an exact Work boundary for the complete guarded proof closure.
#[test]
fn trig_symbolic_replay_work_boundary() -> TestResult {
    use crate::budget::{Budget, BudgetKind, Limits};
    use crate::error::FaultKind;

    let mut source = fixture(2, 0)?;
    let (_, value, proofs) = prove(&mut source, true, 0)?;
    let witness = source.cas.trig_quadrant_family(
        Primitive::TrigQuadrantCover,
        value,
        &proofs,
        &mut default_budget()?,
    )?;
    let bytes = source
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let mut measured = fixture(2, 0)?;
    let expected = parity_expected(&mut measured)?;
    let mut budget = default_budget()?;
    measured.cas.replay(&bytes, &expected, &mut budget)?;
    let work = budget.usage().work;
    assert!(work > 0);
    for allowance in [work, work - 1] {
        let mut receiver = fixture(2, 0)?;
        let expected = parity_expected(&mut receiver)?;
        let before = receiver.cas.counts();
        let mut budget = Budget::new(Limits {
            work: allowance,
            ..Limits::default()
        })?;
        let result = receiver.cas.replay(&bytes, &expected, &mut budget);
        if allowance == work {
            result?;
            assert_eq!(budget.usage().work, work);
        } else {
            let fault = result.err().ok_or("replay accepted one below")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(receiver.cas.counts(), before);
        }
    }
    Ok(())
}
