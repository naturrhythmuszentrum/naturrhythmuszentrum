// SPDX-License-Identifier: AGPL-3.0-only
//! Original chart sign proofs must name the exact source components and region.

use crate::testing::readings::{Fixture as ReadingFixture, ledger};
use crate::testing::strict_sign::fixture;
use crate::testing::trig::Fixture;
use nrz_cas::domain::{
    AmbientDomain, AssumptionDraft, ContextDraft, HypothesisRef, RegionDraft, RegionExpr,
};
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Primitive, Statement};
use nrz_cas::solving::{
    CertificateRealSign, RealSignConclusion, RealSignRule, RealSignStep, SolveCertificate,
    SolveSchema, SolveStatement, StatementRealSign,
};
use nrz_cas::syntax::{Draft, Operator, PredicateKind};
use nrz_cas::{
    Cas, FaultKind, Handle, InvalidCode, PhaseChart, PhaseNormalizationEvidence, PhaseSource,
    PhaseSourceGuards, Rational, Reference, check_phase_chart_signs, check_phase_normalization,
    check_phase_source, check_phase_source_domain,
};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn literal_zero(
    cas: &mut Cas,
    context: &Handle,
    subject: &Handle,
) -> TestResult<nrz_cas::proof::VerifiedWitness> {
    let region = cas.admissible_region(context, &mut ledger()?)?;
    let statement = StatementRealSign {
        subject: subject.clone(),
        region: region.clone(),
        conclusion: RealSignConclusion::Zero,
    };
    let certificate = CertificateRealSign {
        subject: subject.clone(),
        region,
        steps: vec![RealSignStep {
            rule: RealSignRule::Rational,
            subject: subject.clone(),
            conclusion: RealSignConclusion::Zero,
            arguments: Vec::new(),
            premises: Vec::new(),
            exponent: 0,
        }],
        root: 0,
    };
    let draft = ApplicationDraft {
        rule: Primitive::Solve(SolveSchema::RealSign),
        context: context.clone(),
        conclusion: Statement::Solve(Box::new(SolveStatement::RealSign(statement))),
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(certificate))),
    };
    Ok(cas.check_proof(context, &[draft], &mut ledger()?)?)
}

/// A checked negative sign for the first coordinate and positive sign for the
/// second names the upper-left chart, not a swapped-source or lower-left chart.
/// ´test:integration:phase-chart-original-signs´
#[test]
fn phase_chart_original_signs() -> TestResult {
    for (first, second, chart) in [
        (1, 1, PhaseChart::PositiveReal),
        (-1, 1, PhaseChart::UpperLeft),
        (-1, -1, PhaseChart::LowerLeft),
    ] {
        let (mut source, _) = fixture(first, second)?;
        let a = source.symbol("L")?;
        let b = source.symbol("C")?;
        let a_sign = source
            .cas
            .prove_strict_sign(&source.context, &a, &mut ledger()?)?;
        let b_sign = source
            .cas
            .prove_strict_sign(&source.context, &b, &mut ledger()?)?;
        let mut budget = Budget::new(Limits::default())?;
        let pair = check_phase_source(
            &source.cas,
            PhaseSource::RealPair {
                a: a.clone(),
                b: b.clone(),
            },
            &mut budget,
        )?;
        let supplied_b = if chart == PhaseChart::PositiveReal {
            None
        } else {
            Some(&b_sign)
        };
        check_phase_chart_signs(
            &source.cas,
            &pair,
            &source.context,
            chart,
            Some(&a_sign),
            supplied_b,
            &mut budget,
        )?;
        let wrong_subject = check_phase_chart_signs(
            &source.cas,
            &pair,
            &source.context,
            chart,
            Some(&b_sign),
            supplied_b,
            &mut budget,
        )
        .expect_err("other component must refuse");
        assert_eq!(
            wrong_subject.kind,
            FaultKind::Invalid(InvalidCode::PhaseChartMismatch)
        );
        assert!(
            check_phase_chart_signs(
                &source.cas,
                &pair,
                &source.context,
                PhaseChart::NegativeRealAxis,
                Some(&a_sign),
                supplied_b,
                &mut budget,
            )
            .is_err()
        );
    }
    Ok(())
}

/// Axis membership needs a checked exact zero of the original component.
/// ´test:integration:phase-chart-exact-axes´
#[test]
fn phase_chart_exact_axes() -> TestResult {
    for (first, second, chart) in [
        (-1, 1, PhaseChart::NegativeRealAxis),
        (1, 1, PhaseChart::PositiveImaginaryAxis),
        (1, -1, PhaseChart::NegativeImaginaryAxis),
    ] {
        let (mut source, _) = fixture(first, second)?;
        let zero = source.term(
            Operator::Rational(Rational::zero()),
            crate::testing::common::real(),
            &[],
        )?;
        let a = if chart == PhaseChart::NegativeRealAxis {
            source.symbol("L")?
        } else {
            zero.clone()
        };
        let b = if chart == PhaseChart::NegativeRealAxis {
            zero.clone()
        } else {
            source.symbol("C")?
        };
        let a_sign = if a == zero {
            literal_zero(&mut source.cas, &source.context, &zero)?
        } else {
            source
                .cas
                .prove_strict_sign(&source.context, &a, &mut ledger()?)?
        };
        let b_sign = if b == zero {
            literal_zero(&mut source.cas, &source.context, &zero)?
        } else {
            source
                .cas
                .prove_strict_sign(&source.context, &b, &mut ledger()?)?
        };
        let pair = check_phase_source(&source.cas, PhaseSource::RealPair { a, b }, &mut ledger()?)?;
        check_phase_chart_signs(
            &source.cas,
            &pair,
            &source.context,
            chart,
            Some(&a_sign),
            Some(&b_sign),
            &mut ledger()?,
        )?;
        assert!(
            check_phase_chart_signs(
                &source.cas,
                &pair,
                &source.context,
                PhaseChart::UpperLeft,
                Some(&a_sign),
                Some(&b_sign),
                &mut ledger()?,
            )
            .is_err()
        );
    }
    Ok(())
}

/// Both original Real components keep separate Defined premises on one domain.
/// ´test:integration:phase-original-definedness´
#[test]
fn phase_original_definedness() -> TestResult {
    let (mut source, _) = fixture(1, 1)?;
    let a = source.symbol("L")?;
    let b = source.symbol("C")?;
    let guard_a = source
        .cas
        .defined_total(&a, &source.context, &mut ledger()?)?;
    let guard_b = source
        .cas
        .defined_total(&b, &source.context, &mut ledger()?)?;
    let domain = source
        .cas
        .admissible_region(&source.context, &mut ledger()?)?;
    let pair = check_phase_source(
        &source.cas,
        PhaseSource::RealPair { a: a.clone(), b },
        &mut ledger()?,
    )?;
    check_phase_source_domain(
        &source.cas,
        &pair,
        &source.context,
        &domain,
        PhaseSourceGuards::RealPair {
            a: &guard_a,
            b: &guard_b,
        },
        &mut ledger()?,
    )?;
    assert!(
        check_phase_source_domain(
            &source.cas,
            &pair,
            &source.context,
            &a,
            PhaseSourceGuards::RealPair {
                a: &guard_a,
                b: &guard_b,
            },
            &mut ledger()?,
        )
        .is_err()
    );
    assert!(
        check_phase_source_domain(
            &source.cas,
            &pair,
            &source.context,
            &domain,
            PhaseSourceGuards::RealPair {
                a: &guard_a,
                b: &guard_a,
            },
            &mut ledger()?,
        )
        .is_err()
    );
    assert!(
        check_phase_source_domain(
            &source.cas,
            &pair,
            &source.context,
            &domain,
            PhaseSourceGuards::ComplexTarget {
                target: &guard_a,
                a: &guard_a,
                b: &guard_b,
            },
            &mut ledger()?,
        )
        .is_err()
    );
    Ok(())
}

/// A Complex target and each exact projection require their own original premise.
/// ´test:integration:phase-complex-original-definedness´
#[expect(
    clippy::too_many_lines,
    reason = "the complete three-premise original fixture stays visible in one control"
)]
#[test]
fn phase_complex_original_definedness() -> TestResult {
    let mut fixture = Fixture::new()?;
    let target = fixture.z.clone();
    let a = fixture.term(Operator::RealPart, std::slice::from_ref(&target))?;
    let b = fixture.term(Operator::ImagPart, std::slice::from_ref(&target))?;
    let domain = fixture
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("complex region")?;
    let mut predicates = Vec::new();
    for expression in [&target, &a, &b] {
        let predicate = fixture
            .cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Defined,
                    arguments: vec![Reference::Existing(expression.clone())],
                }],
                &mut ledger()?,
            )?
            .pop()
            .ok_or("defined condition")?;
        predicates.push(predicate);
    }
    let assumptions = predicates
        .iter()
        .enumerate()
        .map(|(index, condition)| AssumptionDraft {
            key: format!("defined{index}"),
            condition: Reference::Existing(condition.clone()),
        })
        .collect();
    let context = fixture
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(fixture.header.clone()),
                admissible: Reference::Existing(domain.clone()),
                assumptions,
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("complex context")?;
    let mut guards = Vec::new();
    for (index, predicate) in predicates.into_iter().enumerate() {
        let witness = fixture.cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::ContextHypothesis,
                context: context.clone(),
                conclusion: Statement::PredicateFact {
                    region: domain.clone(),
                    predicate,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Hypothesis(HypothesisRef {
                    context: context.clone(),
                    slot: u32::try_from(index)?,
                }),
            }],
            &mut ledger()?,
        )?;
        guards.push(witness);
    }
    let source = check_phase_source(
        &fixture.cas,
        PhaseSource::ComplexTarget { target, a, b },
        &mut ledger()?,
    )?;
    check_phase_source_domain(
        &fixture.cas,
        &source,
        &context,
        &domain,
        PhaseSourceGuards::ComplexTarget {
            target: &guards[0],
            a: &guards[1],
            b: &guards[2],
        },
        &mut ledger()?,
    )?;
    assert!(
        check_phase_source_domain(
            &fixture.cas,
            &source,
            &context,
            &domain,
            PhaseSourceGuards::ComplexTarget {
                target: &guards[1],
                a: &guards[1],
                b: &guards[2],
            },
            &mut ledger()?,
        )
        .is_err()
    );
    Ok(())
}

/// A checked positive root and exact equation retain all original operands.
/// ´test:integration:phase-original-positive-normalization´
#[expect(
    clippy::too_many_lines,
    reason = "the exact source equation and both independent refusals stay visible together"
)]
#[test]
fn phase_original_positive_normalization() -> TestResult {
    let mut fixture = ReadingFixture::new(&[])?;
    let real = crate::testing::common::real();
    let a = fixture.term(
        Operator::Rational(Rational::from_ratio(3, 1, &mut ledger()?)?),
        real.clone(),
        &[],
    )?;
    let b = fixture.term(
        Operator::Rational(Rational::from_ratio(4, 1, &mut ledger()?)?),
        real.clone(),
        &[],
    )?;
    let rho = fixture.term(
        Operator::Rational(Rational::from_ratio(5, 1, &mut ledger()?)?),
        real.clone(),
        &[],
    )?;
    let other = fixture.term(
        Operator::Rational(Rational::from_ratio(6, 1, &mut ledger()?)?),
        real.clone(),
        &[],
    )?;
    let twenty_five = fixture.term(
        Operator::Rational(Rational::from_ratio(25, 1, &mut ledger()?)?),
        real.clone(),
        &[],
    )?;
    let a_square = fixture.term(
        Operator::IntegerPower(2),
        real.clone(),
        std::slice::from_ref(&a),
    )?;
    let b_square = fixture.term(
        Operator::IntegerPower(2),
        real.clone(),
        std::slice::from_ref(&b),
    )?;
    let rho_square = fixture.term(
        Operator::IntegerPower(2),
        real.clone(),
        std::slice::from_ref(&rho),
    )?;
    let sum = fixture.term(Operator::Add, real, &[a_square, b_square])?;
    let context = fixture.context.clone();
    let domain = fixture.cas.admissible_region(&context, &mut ledger()?)?;
    let positive = fixture
        .cas
        .prove_strict_sign(&context, &rho, &mut ledger()?)?;
    let equality = fixture.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: context.clone(),
            conclusion: Statement::Equality {
                left: rho_square.clone(),
                right: sum,
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut ledger()?,
    )?;
    let source = check_phase_source(&fixture.cas, PhaseSource::RealPair { a, b }, &mut ledger()?)?;
    let checked = check_phase_normalization(
        &fixture.cas,
        &source,
        PhaseNormalizationEvidence {
            context: &context,
            domain: &domain,
            rho: &rho,
            positive: &positive,
            equality: &equality,
        },
        &mut ledger()?,
    )?;
    assert_eq!(checked.source(), source.source());
    assert_eq!(checked.rho(), &rho);
    assert_eq!(checked.domain(), &domain);
    assert_eq!(checked.context(), &context);
    assert_eq!(checked.positive_proof(), positive.proof());
    assert_eq!(checked.equality_proof(), equality.proof());
    assert!(
        check_phase_normalization(
            &fixture.cas,
            &source,
            PhaseNormalizationEvidence {
                context: &context,
                domain: &rho,
                rho: &rho,
                positive: &positive,
                equality: &equality,
            },
            &mut ledger()?,
        )
        .is_err()
    );
    let wrong = check_phase_normalization(
        &fixture.cas,
        &source,
        PhaseNormalizationEvidence {
            context: &context,
            domain: &domain,
            rho: &other,
            positive: &positive,
            equality: &equality,
        },
        &mut ledger()?,
    )
    .expect_err("changed positive root");
    assert!(matches!(wrong.kind, FaultKind::Invalid(_)));
    let substituted = fixture.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: context.clone(),
            conclusion: Statement::Equality {
                left: rho_square,
                right: twenty_five,
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut ledger()?,
    )?;
    let wrong = check_phase_normalization(
        &fixture.cas,
        &source,
        PhaseNormalizationEvidence {
            context: &context,
            domain: &domain,
            rho: &rho,
            positive: &positive,
            equality: &substituted,
        },
        &mut ledger()?,
    )
    .expect_err("mathematically equal but changed source equation");
    assert_eq!(
        wrong.kind,
        FaultKind::Invalid(InvalidCode::PhaseNormalizationMismatch)
    );
    Ok(())
}
