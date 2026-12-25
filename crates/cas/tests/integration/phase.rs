// SPDX-License-Identifier: AGPL-3.0-only
//! Original chart sign proofs must name the exact source components and region.

use crate::testing::readings::{Fixture as ReadingFixture, ledger};
use crate::testing::strict_sign::{fixture, guarded};
use crate::testing::trig::Fixture;
use nrz_cas::domain::{
    AmbientDomain, AssumptionDraft, ContextDraft, HypothesisRef, RegionDraft, RegionExpr,
};
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::proof::{
    ApplicationDraft, Certificate, DomainContract, Judgment, Primitive, Statement, VerifiedWitness,
};
use nrz_cas::solving::{
    CertificateRealSign, RealSignConclusion, RealSignRule, RealSignStep, SolveCertificate,
    SolveSchema, SolveStatement, StatementRealSign,
};
use nrz_cas::syntax::{Draft, Operator, PredicateKind};
use nrz_cas::{
    Cas, FaultKind, Handle, InvalidCode, PhaseArgument, PhaseArgumentChart, PhaseChart,
    PhaseCoverEvidence, PhaseNormalizationEvidence, PhaseRowPremise, PhaseSource,
    PhaseSourceGuards, Rational, Reference, check_phase_chart_cover, check_phase_chart_signs,
    check_phase_nonzero, check_phase_normalization, check_phase_source, check_phase_source_domain,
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

fn region_theorem(
    cas: &mut Cas,
    context: &Handle,
    conclusion: Statement,
) -> TestResult<nrz_cas::proof::VerifiedWitness> {
    Ok(cas.check_proof(
        context,
        &[ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: context.clone(),
            conclusion,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut ledger()?,
    )?)
}

/// A checked negative sign for the first coordinate and positive sign for the
/// second names the upper-left chart, not a swapped-source or lower-left chart.
/// ´test:integration:phase-chart-original-signs´
#[expect(
    clippy::too_many_lines,
    reason = "the original chart signs and their extra row premise share one source fixture"
)]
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
        let checked_chart = check_phase_chart_signs(
            &source.cas,
            &pair,
            &source.context,
            chart,
            Some(&a_sign),
            supplied_b,
            &mut budget,
        )?;
        checked_chart.check_expected(&source.cas, &pair, &source.context, chart, &mut budget)?;
        if chart == PhaseChart::PositiveReal {
            checked_chart.check_row_premise(
                &source.cas,
                &pair,
                &source.context,
                PhaseRowPremise::PositiveBDenominator,
                &b_sign,
                &mut budget,
            )?;
            assert!(
                checked_chart
                    .check_row_premise(
                        &source.cas,
                        &pair,
                        &source.context,
                        PhaseRowPremise::PositiveRealAxis,
                        &b_sign,
                        &mut budget,
                    )
                    .is_err()
            );
            let changed = check_phase_source(
                &source.cas,
                PhaseSource::RealPair {
                    a: a.clone(),
                    b: a.clone(),
                },
                &mut budget,
            )?;
            assert_eq!(
                checked_chart
                    .check_expected(&source.cas, &changed, &source.context, chart, &mut budget,)
                    .expect_err("equal-sign foreign original pair")
                    .kind,
                FaultKind::Invalid(InvalidCode::PhaseChartMismatch)
            );
        }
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
    let (mut source, _) = fixture(1, 1)?;
    let a = source.symbol("L")?;
    let b = source.term(
        Operator::Rational(Rational::zero()),
        crate::testing::common::real(),
        &[],
    )?;
    let a_sign = source
        .cas
        .prove_strict_sign(&source.context, &a, &mut ledger()?)?;
    let b_zero = literal_zero(&mut source.cas, &source.context, &b)?;
    let pair = check_phase_source(
        &source.cas,
        PhaseSource::RealPair { a, b: b.clone() },
        &mut ledger()?,
    )?;
    let chart = check_phase_chart_signs(
        &source.cas,
        &pair,
        &source.context,
        PhaseChart::PositiveReal,
        Some(&a_sign),
        None,
        &mut ledger()?,
    )?;
    chart.check_row_premise(
        &source.cas,
        &pair,
        &source.context,
        PhaseRowPremise::PositiveRealAxis,
        &b_zero,
        &mut ledger()?,
    )?;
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

/// A checked one-chart restriction covers its exact original region.
/// ´test:integration:phase-chart-original-cover´
#[expect(
    clippy::too_many_lines,
    reason = "the original chart, Cover and Subset theorems share one exact fixture"
)]
#[test]
fn phase_chart_original_cover() -> TestResult {
    let (mut source, _) = fixture(1, 1)?;
    let a = source.symbol("L")?;
    let b = source.symbol("C")?;
    let a_sign = source
        .cas
        .prove_strict_sign(&source.context, &a, &mut ledger()?)?;
    let pair = check_phase_source(&source.cas, PhaseSource::RealPair { a, b }, &mut ledger()?)?;
    let chart = check_phase_chart_signs(
        &source.cas,
        &pair,
        &source.context,
        PhaseChart::PositiveReal,
        Some(&a_sign),
        None,
        &mut ledger()?,
    )?;
    let member = source
        .cas
        .admissible_region(&source.context, &mut ledger()?)?;
    let header = source.cas.context_header(&source.context, &mut ledger()?)?;
    let domain = source
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Union(vec![Reference::Existing(member.clone())]),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("cover union")?;
    let root = source
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("cover context")?;
    let cover = source.cas.check_proof(
        &root,
        &[ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: root.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: vec![member.clone()],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut ledger()?,
    )?;
    let subset = source.cas.check_proof(
        &root,
        &[ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: root.clone(),
            conclusion: Statement::Subset {
                subset: member.clone(),
                superset: domain.clone(),
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut ledger()?,
    )?;
    let checked = check_phase_chart_cover(
        &source.cas,
        &pair,
        &root,
        &domain,
        PhaseCoverEvidence {
            charts: std::slice::from_ref(&chart),
            cover: &cover,
            subsets: std::slice::from_ref(&subset),
            disjoint: &[],
        },
        &mut ledger()?,
    )?;
    assert_eq!(checked.source(), pair.source());
    assert_eq!(checked.domain(), &domain);
    assert_eq!(checked.charts().len(), 1);
    assert!(
        check_phase_chart_cover(
            &source.cas,
            &pair,
            &root,
            &domain,
            PhaseCoverEvidence {
                charts: std::slice::from_ref(&chart),
                cover: &cover,
                subsets: &[],
                disjoint: &[]
            },
            &mut ledger()?,
        )
        .is_err()
    );
    assert!(
        check_phase_chart_cover(
            &source.cas,
            &pair,
            &root,
            &member,
            PhaseCoverEvidence {
                charts: std::slice::from_ref(&chart),
                cover: &cover,
                subsets: std::slice::from_ref(&subset),
                disjoint: &[]
            },
            &mut ledger()?,
        )
        .is_err()
    );
    Ok(())
}

/// Two nonempty opposite strict-sign guards have a checked disjoint cover.
/// ´test:integration:phase-chart-opposite-sign-cover´
#[expect(
    clippy::too_many_lines,
    reason = "both chart branches and their original set theorems share one fixture"
)]
#[test]
fn phase_chart_opposite_sign_cover() -> TestResult {
    let (mut source, _) = fixture(0, 1)?;
    let a = source.symbol("L")?;
    let b = source.symbol("C")?;
    let pair = check_phase_source(
        &source.cas,
        PhaseSource::RealPair {
            a: a.clone(),
            b: b.clone(),
        },
        &mut ledger()?,
    )?;
    let common = source.context.clone();
    guarded(&mut source, &a, 1)?;
    let positive_context = source.context.clone();
    let positive_a = source
        .cas
        .prove_strict_sign(&positive_context, &a, &mut ledger()?)?;
    let positive_chart = check_phase_chart_signs(
        &source.cas,
        &pair,
        &positive_context,
        PhaseChart::PositiveReal,
        Some(&positive_a),
        None,
        &mut ledger()?,
    )?;
    let positive_region = source
        .cas
        .admissible_region(&positive_context, &mut ledger()?)?;
    source.context = common;
    guarded(&mut source, &a, -1)?;
    let negative_context = source.context.clone();
    let negative_a = source
        .cas
        .prove_strict_sign(&negative_context, &a, &mut ledger()?)?;
    let positive_b = source
        .cas
        .prove_strict_sign(&negative_context, &b, &mut ledger()?)?;
    let upper_chart = check_phase_chart_signs(
        &source.cas,
        &pair,
        &negative_context,
        PhaseChart::UpperLeft,
        Some(&negative_a),
        Some(&positive_b),
        &mut ledger()?,
    )?;
    let negative_region = source
        .cas
        .admissible_region(&negative_context, &mut ledger()?)?;
    let header = source
        .cas
        .context_header(&negative_context, &mut ledger()?)?;
    let domain = source
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Union(vec![
                    Reference::Existing(positive_region.clone()),
                    Reference::Existing(negative_region.clone()),
                ]),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("two-chart union")?;
    let root = source
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("two-chart root")?;
    let cover = region_theorem(
        &mut source.cas,
        &root,
        Statement::Cover {
            domain: domain.clone(),
            members: vec![positive_region.clone(), negative_region.clone()],
        },
    )?;
    let first_subset = region_theorem(
        &mut source.cas,
        &root,
        Statement::Subset {
            subset: positive_region.clone(),
            superset: domain.clone(),
        },
    )?;
    let second_subset = region_theorem(
        &mut source.cas,
        &root,
        Statement::Subset {
            subset: negative_region.clone(),
            superset: domain.clone(),
        },
    )?;
    let disjoint = region_theorem(
        &mut source.cas,
        &root,
        Statement::Disjoint {
            left: positive_region.clone(),
            right: negative_region,
        },
    )?;
    let checked = check_phase_chart_cover(
        &source.cas,
        &pair,
        &root,
        &domain,
        PhaseCoverEvidence {
            charts: &[positive_chart, upper_chart.clone()],
            cover: &cover,
            subsets: &[first_subset.clone(), second_subset.clone()],
            disjoint: std::slice::from_ref(&disjoint),
        },
        &mut ledger()?,
    )?;
    assert_eq!(checked.charts().len(), 2);
    assert_eq!(checked.disjoint_proofs().len(), 1);
    let foreign_header = source
        .cas
        .context_header(&positive_context, &mut ledger()?)?;
    let predicate = source
        .cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(foreign_header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Positive,
                arguments: vec![Reference::Existing(a.clone())],
            }],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("foreign sign predicate")?;
    let foreign = source
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(foreign_header),
                admissible: Reference::Existing(positive_region.clone()),
                assumptions: vec![AssumptionDraft {
                    key: "foreign-positive".into(),
                    condition: Reference::Existing(predicate.clone()),
                }],
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("foreign sign context")?;
    let assumed = ApplicationDraft {
        rule: Primitive::ContextHypothesis,
        context: foreign.clone(),
        conclusion: Statement::PredicateFact {
            region: positive_region.clone(),
            predicate,
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::Hypothesis(HypothesisRef {
            context: foreign.clone(),
            slot: 0,
        }),
    };
    let sign = ApplicationDraft {
        rule: Primitive::Solve(SolveSchema::RealSign),
        context: foreign.clone(),
        conclusion: Statement::Solve(Box::new(SolveStatement::RealSign(StatementRealSign {
            subject: a.clone(),
            region: positive_region.clone(),
            conclusion: RealSignConclusion::Positive,
        }))),
        premises: vec![0],
        substitutions: Vec::new(),
        certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
            CertificateRealSign {
                subject: a.clone(),
                region: positive_region,
                root: 0,
                steps: vec![RealSignStep {
                    rule: RealSignRule::Hypothesis,
                    subject: a,
                    conclusion: RealSignConclusion::Positive,
                    arguments: Vec::new(),
                    premises: vec![0],
                    exponent: 0,
                }],
            },
        ))),
    };
    let foreign_sign = source
        .cas
        .check_proof(&foreign, &[assumed, sign], &mut ledger()?)?;
    assert_eq!(foreign_sign.hypotheses().len(), 1);
    let foreign_chart = check_phase_chart_signs(
        &source.cas,
        &pair,
        &foreign,
        PhaseChart::PositiveReal,
        Some(&foreign_sign),
        None,
        &mut ledger()?,
    )?;
    assert!(
        check_phase_chart_cover(
            &source.cas,
            &pair,
            &root,
            &domain,
            PhaseCoverEvidence {
                charts: &[foreign_chart, upper_chart],
                cover: &cover,
                subsets: &[first_subset, second_subset],
                disjoint: &[disjoint],
            },
            &mut ledger()?,
        )
        .is_err()
    );
    Ok(())
}

/// Both original Real components keep separate Defined premises on one domain.
/// ´test:integration:phase-original-definedness´
#[expect(
    clippy::too_many_lines,
    reason = "the original proof inventory and its paired refusals stay in one control"
)]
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
    let checked = check_phase_source_domain(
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
    assert_eq!(checked.source(), pair.source());
    assert_eq!(checked.context(), &source.context);
    assert_eq!(checked.domain(), &domain);
    assert_eq!(checked.proof_roots()[1].as_ref(), Some(guard_a.proof()));
    assert_eq!(checked.proof_roots()[2].as_ref(), Some(guard_b.proof()));
    checked.check_expected(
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
    let mut measured = ledger()?;
    check_phase_source_domain(
        &source.cas,
        &pair,
        &source.context,
        &domain,
        PhaseSourceGuards::RealPair {
            a: &guard_a,
            b: &guard_b,
        },
        &mut measured,
    )?;
    let needed = measured.usage().work;
    let mut one_below = Budget::new(Limits {
        work: needed - 1,
        ..Limits::default()
    })?;
    assert!(
        check_phase_source_domain(
            &source.cas,
            &pair,
            &source.context,
            &domain,
            PhaseSourceGuards::RealPair {
                a: &guard_a,
                b: &guard_b,
            },
            &mut one_below,
        )
        .is_err()
    );
    assert!(
        checked
            .check_expected(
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
    let checked = check_phase_source_domain(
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
    assert_eq!(checked.proof_roots()[0].as_ref(), Some(guards[0].proof()));
    checked.check_expected(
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
    let source = check_phase_source(
        &fixture.cas,
        PhaseSource::RealPair {
            a: a.clone(),
            b: b.clone(),
        },
        &mut ledger()?,
    )?;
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
    let defined_a = fixture.cas.defined_total(&a, &context, &mut ledger()?)?;
    let defined_b = fixture.cas.defined_total(&b, &context, &mut ledger()?)?;
    let source_domain = check_phase_source_domain(
        &fixture.cas,
        &source,
        &context,
        &domain,
        PhaseSourceGuards::RealPair {
            a: &defined_a,
            b: &defined_b,
        },
        &mut ledger()?,
    )?;
    let nonzero = check_phase_nonzero(&source_domain, &checked, &mut ledger()?)?;
    assert_eq!(nonzero.domain().source(), source.source());
    assert_eq!(nonzero.normalization().rho(), &rho);
    let header = fixture.cas.context_header(&context, &mut ledger()?)?;
    let empty = fixture
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Empty,
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("empty source region")?;
    let empty_context = fixture
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(empty.clone()),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("empty source context")?;
    let empty_a = fixture
        .cas
        .defined_total(&a, &empty_context, &mut ledger()?)?;
    let empty_b = fixture
        .cas
        .defined_total(&b, &empty_context, &mut ledger()?)?;
    let empty_domain = check_phase_source_domain(
        &fixture.cas,
        &source,
        &empty_context,
        &empty,
        PhaseSourceGuards::RealPair {
            a: &empty_a,
            b: &empty_b,
        },
        &mut ledger()?,
    )?;
    assert!(check_phase_nonzero(&empty_domain, &checked, &mut ledger()?).is_err());
    let mut measured = ledger()?;
    check_phase_nonzero(&source_domain, &checked, &mut measured)?;
    let mut one_below = Budget::new(Limits {
        work: measured.usage().work - 1,
        ..Limits::default()
    })?;
    assert!(check_phase_nonzero(&source_domain, &checked, &mut one_below).is_err());
    let other_source = check_phase_source(
        &fixture.cas,
        PhaseSource::RealPair {
            a: a.clone(),
            b: other.clone(),
        },
        &mut ledger()?,
    )?;
    let defined_other = fixture
        .cas
        .defined_total(&other, &context, &mut ledger()?)?;
    let changed_domain = check_phase_source_domain(
        &fixture.cas,
        &other_source,
        &context,
        &domain,
        PhaseSourceGuards::RealPair {
            a: &defined_a,
            b: &defined_other,
        },
        &mut ledger()?,
    )?;
    assert!(check_phase_nonzero(&changed_domain, &checked, &mut ledger()?).is_err());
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

/// Build the same original one-chart graph independently in either store.
#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs the complete original proof inventory in one store"
)]
fn principal_argument_fixture() -> TestResult<(Cas, PhaseArgument, Vec<VerifiedWitness>)> {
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
    let chart_context = fixture.context.clone();
    let chart_region = fixture
        .cas
        .admissible_region(&chart_context, &mut ledger()?)?;
    let chart_a = fixture
        .cas
        .prove_strict_sign(&chart_context, &a, &mut ledger()?)?;
    let header = fixture.cas.context_header(&chart_context, &mut ledger()?)?;
    let domain = fixture
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Union(vec![Reference::Existing(chart_region.clone())]),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("one-chart union")?;
    let context = fixture
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("one-chart context")?;
    let defined_a = fixture.cas.defined_total(&a, &context, &mut ledger()?)?;
    let defined_b = fixture.cas.defined_total(&b, &context, &mut ledger()?)?;
    let positive_rho = fixture
        .cas
        .prove_strict_sign(&context, &rho, &mut ledger()?)?;
    let equality = fixture.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: context.clone(),
            conclusion: Statement::Equality {
                left: rho_square,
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
    let cover = region_theorem(
        &mut fixture.cas,
        &context,
        Statement::Cover {
            domain: domain.clone(),
            members: vec![chart_region.clone()],
        },
    )?;
    let subset = region_theorem(
        &mut fixture.cas,
        &context,
        Statement::Subset {
            subset: chart_region.clone(),
            superset: domain.clone(),
        },
    )?;
    Ok((
        fixture.cas,
        PhaseArgument {
            source: PhaseSource::RealPair { a, b },
            context,
            domain,
            rho,
            charts: vec![PhaseArgumentChart {
                chart: PhaseChart::PositiveReal,
                context: chart_context,
                region: chart_region,
            }],
        },
        vec![
            defined_a,
            defined_b,
            positive_rho,
            equality,
            chart_a,
            cover,
            subset,
        ],
    ))
}

/// Original inverse authority replays in a fresh store and refuses a missing
/// sign root or changed source independently of the numerical chart program.
/// ´test:integration:phase-argument-principal-replay´
#[test]
fn phase_argument_principal_replay() -> TestResult {
    let (mut origin, argument, premises) = principal_argument_fixture()?;
    let witness = origin.trig_phase_argument(argument.clone(), &premises, &mut ledger()?)?;
    assert_eq!(
        witness.judgment().statement,
        Statement::PhaseArgument(Box::new(argument.clone()))
    );
    let bytes = origin.export_witness(&witness, &mut ledger()?)?;
    let (mut receiver, expected_argument, _) = principal_argument_fixture()?;
    let expected = Judgment {
        context: expected_argument.context.clone(),
        layer: nrz_cas::domain::Layer::Logic,
        space: None,
        statement: Statement::PhaseArgument(Box::new(expected_argument)),
        residuals: Vec::new(),
    };
    let replayed = receiver.replay(&bytes, &expected, &mut ledger()?)?;
    assert_eq!(replayed.judgment(), &expected);
    let mut changed = expected;
    if let Statement::PhaseArgument(value) = &mut changed.statement
        && let PhaseSource::RealPair { a, b } = &mut value.source
    {
        std::mem::swap(a, b);
    }
    assert!(receiver.replay(&bytes, &changed, &mut ledger()?).is_err());
    let mut omitted = premises.clone();
    omitted.remove(4);
    assert!(
        origin
            .trig_phase_argument(argument.clone(), &omitted, &mut ledger()?)
            .is_err()
    );
    let b = match &argument.source {
        PhaseSource::RealPair { b, .. } => b,
        PhaseSource::ComplexTarget { .. } => return Err("expected Real pair".into()),
    };
    let wrong_sign = origin.prove_strict_sign(&argument.charts[0].context, b, &mut ledger()?)?;
    let mut crossed = premises;
    crossed[4] = wrong_sign;
    assert!(
        origin
            .trig_phase_argument(argument, &crossed, &mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// A negative-real parent box retains both limiting sides and the owned axis.
/// ´test:integration:phase-rectangle-negative-axis-cover´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the three original sign regions and their exact cover share one fixture"
)]
fn phase_rectangle_negative_axis_cover() -> TestResult {
    use nrz_cas::{PhaseRectangleFace as Face, PhaseRectangleRow, check_phase_rectangle_cover};
    use std::rc::Rc;
    let (mut source, _) = fixture(-1, 0)?;
    let a = source.symbol("L")?;
    let b = source.symbol("C")?;
    let base = source.context.clone();
    let base_region = source.cas.admissible_region(&base, &mut ledger()?)?;
    let pair = check_phase_source(
        &source.cas,
        PhaseSource::RealPair {
            a: a.clone(),
            b: b.clone(),
        },
        &mut ledger()?,
    )?;
    guarded(&mut source, &b, 1)?;
    let upper_context = source.context.clone();
    let upper_region = source
        .cas
        .admissible_region(&upper_context, &mut ledger()?)?;
    let upper_a = source
        .cas
        .prove_strict_sign(&upper_context, &a, &mut ledger()?)?;
    let upper_b = source
        .cas
        .prove_strict_sign(&upper_context, &b, &mut ledger()?)?;
    let upper = check_phase_chart_signs(
        &source.cas,
        &pair,
        &upper_context,
        PhaseChart::UpperLeft,
        Some(&upper_a),
        Some(&upper_b),
        &mut ledger()?,
    )?;

    source.context = base.clone();
    guarded(&mut source, &b, -1)?;
    let lower_context = source.context.clone();
    let lower_region = source
        .cas
        .admissible_region(&lower_context, &mut ledger()?)?;
    let lower_a = source
        .cas
        .prove_strict_sign(&lower_context, &a, &mut ledger()?)?;
    let lower_b = source
        .cas
        .prove_strict_sign(&lower_context, &b, &mut ledger()?)?;
    let lower = check_phase_chart_signs(
        &source.cas,
        &pair,
        &lower_context,
        PhaseChart::LowerLeft,
        Some(&lower_a),
        Some(&lower_b),
        &mut ledger()?,
    )?;

    let header = source.cas.context_header(&base, &mut ledger()?)?;
    let zero = source.term(
        Operator::Rational(Rational::zero()),
        crate::testing::common::real(),
        &[],
    )?;
    let predicate = source
        .cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![Reference::Existing(b.clone()), Reference::Existing(zero)],
            }],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("axis predicate")?;
    let axis_region = source
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(base_region),
                    predicate: Reference::Existing(predicate),
                },
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("axis region")?;
    let axis_context = source
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(axis_region.clone()),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("axis context")?;
    let axis_a = source
        .cas
        .prove_strict_sign(&axis_context, &a, &mut ledger()?)?;
    let axis_statement = StatementRealSign {
        subject: b.clone(),
        region: axis_region.clone(),
        conclusion: RealSignConclusion::Zero,
    };
    let axis_b = source.cas.check_proof(
        &axis_context,
        &[ApplicationDraft {
            rule: Primitive::Solve(SolveSchema::RealSign),
            context: axis_context.clone(),
            conclusion: Statement::Solve(Box::new(SolveStatement::RealSign(axis_statement))),
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                CertificateRealSign {
                    subject: b.clone(),
                    region: axis_region.clone(),
                    steps: vec![RealSignStep {
                        rule: RealSignRule::Hypothesis,
                        subject: b.clone(),
                        conclusion: RealSignConclusion::Zero,
                        arguments: Vec::new(),
                        premises: Vec::new(),
                        exponent: 0,
                    }],
                    root: 0,
                },
            ))),
        }],
        &mut ledger()?,
    )?;
    let axis = check_phase_chart_signs(
        &source.cas,
        &pair,
        &axis_context,
        PhaseChart::NegativeRealAxis,
        Some(&axis_a),
        Some(&axis_b),
        &mut ledger()?,
    )?;

    let regions = [upper_region, lower_region, axis_region];
    let domain = source
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Union(
                    regions.iter().cloned().map(Reference::Existing).collect(),
                ),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("three-chart union")?;
    let root = source
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut ledger()?,
        )?
        .pop()
        .ok_or("cover context")?;
    let cover = region_theorem(
        &mut source.cas,
        &root,
        Statement::Cover {
            domain: domain.clone(),
            members: regions.to_vec(),
        },
    )?;
    let mut subsets = Vec::new();
    for region in &regions {
        subsets.push(region_theorem(
            &mut source.cas,
            &root,
            Statement::Subset {
                subset: region.clone(),
                superset: domain.clone(),
            },
        )?);
    }
    let mut disjoint = Vec::new();
    for (index, left) in regions.iter().enumerate() {
        for right in regions.iter().skip(index + 1) {
            disjoint.push(region_theorem(
                &mut source.cas,
                &root,
                Statement::Disjoint {
                    left: left.clone(),
                    right: right.clone(),
                },
            )?);
        }
    }
    let checked = Rc::new(check_phase_chart_cover(
        &source.cas,
        &pair,
        &root,
        &domain,
        PhaseCoverEvidence {
            charts: &[upper, lower, axis],
            cover: &cover,
            subsets: &subsets,
            disjoint: &disjoint,
        },
        &mut ledger()?,
    )?);
    let r = |value| Rational::from_ratio(value, 1, &mut ledger()?);
    let parent = [[r(-2)?, r(-1)?], [r(-1)?, r(1)?]];
    let rows = vec![
        PhaseRectangleRow {
            chart_ordinal: 0,
            bounds: [[r(-2)?, r(-1)?], [r(0)?, r(1)?]],
            faces: [[Face::Owned; 2], [Face::Limit, Face::Owned]],
        },
        PhaseRectangleRow {
            chart_ordinal: 1,
            bounds: [[r(-2)?, r(-1)?], [r(-1)?, r(0)?]],
            faces: [[Face::Owned; 2], [Face::Owned, Face::Limit]],
        },
        PhaseRectangleRow {
            chart_ordinal: 2,
            bounds: [[r(-2)?, r(-1)?], [r(0)?, r(0)?]],
            faces: [[Face::Owned; 2], [Face::Owned; 2]],
        },
    ];
    let sealed = check_phase_rectangle_cover(
        Rc::clone(&checked),
        pair.source(),
        parent.clone(),
        &rows,
        &mut ledger()?,
    )?;
    assert!(sealed.is_conditional());
    let swapped = PhaseSource::RealPair {
        a: b.clone(),
        b: a.clone(),
    };
    assert!(
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            &swapped,
            parent.clone(),
            &rows,
            &mut ledger()?,
        )
        .is_err()
    );
    assert_eq!(sealed.rows(), rows);
    let mut wrong_chart = rows.clone();
    wrong_chart[1].chart_ordinal = 2;
    assert!(
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            pair.source(),
            parent.clone(),
            &wrong_chart,
            &mut ledger()?,
        )
        .is_err()
    );
    let mut altered = rows.clone();
    altered[1].faces[1][1] = Face::Owned;
    assert!(
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            pair.source(),
            parent.clone(),
            &altered,
            &mut ledger()?,
        )
        .is_err()
    );
    assert!(
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            pair.source(),
            parent.clone(),
            &rows[..2],
            &mut ledger()?,
        )
        .is_err()
    );
    assert!(
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            pair.source(),
            [[r(0)?, r(0)?], parent[1].clone()],
            &rows,
            &mut ledger()?,
        )
        .is_err()
    );
    assert!(
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            pair.source(),
            [[r(-2)?, r(-1)?], [r(0)?, r(0)?]],
            &rows,
            &mut ledger()?,
        )
        .is_err()
    );

    let at = nrz_cas::Location::new("phase rectangle resource control");
    let mut measured = ledger()?;
    measured.work(7, at)?;
    check_phase_rectangle_cover(
        Rc::clone(&checked),
        pair.source(),
        parent.clone(),
        &rows,
        &mut measured,
    )?;
    let exact_work = measured.usage().work;
    let mut limits = ledger()?.limits().clone();
    limits.work = exact_work;
    let mut exact = Budget::new(limits.clone())?;
    exact.work(7, at)?;
    check_phase_rectangle_cover(
        Rc::clone(&checked),
        pair.source(),
        parent.clone(),
        &rows,
        &mut exact,
    )?;
    assert_eq!(exact.usage().work, exact_work);
    limits.work = exact_work - 1;
    let mut short = Budget::new(limits)?;
    short.work(7, at)?;
    let refused = check_phase_rectangle_cover(
        Rc::clone(&checked),
        pair.source(),
        parent.clone(),
        &rows,
        &mut short,
    );
    assert!(matches!(
        refused,
        Err(nrz_cas::Fault {
            kind: FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    assert!(short.usage().work >= 7);

    let backing = |value: &Rational| {
        let (a, b) = value.component_bits();
        (a.div_ceil(64) + b.div_ceil(64)) * 8
    };
    let parent_backing: u64 = parent.iter().flatten().map(&backing).sum();
    let row_backing: u64 = rows
        .iter()
        .flat_map(|row| row.bounds.iter().flatten())
        .map(&backing)
        .sum();
    let exact_bytes = (std::mem::size_of::<nrz_cas::CheckedPhaseRectangleCover>()
        + 3 * std::mem::size_of::<PhaseRectangleRow>()) as u64
        + parent_backing
        + row_backing;
    assert_eq!(exact_work, 539);
    assert_eq!(exact_bytes, 1456);
    for kind in [
        nrz_cas::limits::BudgetKind::StagedPayloadBytes,
        nrz_cas::limits::BudgetKind::OutputBytes,
    ] {
        let mut limits = ledger()?.limits().clone();
        match kind {
            nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                limits.staged_payload_bytes = exact_bytes;
            }
            nrz_cas::limits::BudgetKind::OutputBytes => limits.output_bytes = exact_bytes,
            _ => return Err("unsupported byte kind".into()),
        }
        let mut exact = Budget::new(limits.clone())?;
        exact.work(7, at)?;
        check_phase_rectangle_cover(
            Rc::clone(&checked),
            pair.source(),
            parent.clone(),
            &rows,
            &mut exact,
        )?;
        match kind {
            nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                limits.staged_payload_bytes = exact_bytes - 1;
            }
            nrz_cas::limits::BudgetKind::OutputBytes => limits.output_bytes = exact_bytes - 1,
            _ => return Err("unsupported byte kind".into()),
        }
        let mut short = Budget::new(limits)?;
        short.work(7, at)?;
        assert!(
            check_phase_rectangle_cover(
                Rc::clone(&checked),
                pair.source(),
                parent.clone(),
                &rows,
                &mut short,
            )
            .is_err()
        );
        assert_eq!(short.usage().work, exact_work);
    }
    Ok(())
}

/// A strict sign and literal-zero equality are disjoint in either order.
/// ´test:integration:region-strict-sign-zero-disjoint´
#[expect(
    clippy::too_many_lines,
    reason = "nine sign pairs share one region fixture"
)]
#[test]
fn region_strict_sign_zero_disjoint() -> TestResult {
    fn guard(
        cas: &mut Cas,
        header: &Handle,
        base: &Handle,
        kind: PredicateKind,
        arguments: &[Handle],
    ) -> TestResult<Handle> {
        let predicate = cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind,
                    arguments: arguments.iter().cloned().map(Reference::Existing).collect(),
                }],
                &mut ledger()?,
            )?
            .pop()
            .ok_or("guard predicate")?;
        Ok(cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(base.clone()),
                        predicate: Reference::Existing(predicate),
                    },
                })],
                &mut ledger()?,
            )?
            .pop()
            .ok_or("guard region")?)
    }

    let (mut source, _) = fixture(0, 0)?;
    let b = source.symbol("C")?;
    let a = source.symbol("L")?;
    let below_b = source.term(
        Operator::Neg,
        crate::testing::common::real(),
        std::slice::from_ref(&b),
    )?;
    let zero = source.term(
        Operator::Rational(Rational::zero()),
        crate::testing::common::real(),
        &[],
    )?;
    let one = source.term(
        Operator::Rational(Rational::from_ratio(1, 1, &mut ledger()?)?),
        crate::testing::common::real(),
        &[],
    )?;
    let base = source
        .cas
        .admissible_region(&source.context, &mut ledger()?)?;
    let header = source.cas.context_header(&source.context, &mut ledger()?)?;
    let regions = [
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::Positive,
            std::slice::from_ref(&b),
        )?,
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::Positive,
            std::slice::from_ref(&below_b),
        )?,
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::Equal,
            &[b.clone(), zero.clone()],
        )?,
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::Equal,
            &[zero, b.clone()],
        )?,
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::Equal,
            &[a, b.clone()],
        )?,
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::Equal,
            &[b.clone(), one],
        )?,
        guard(
            &mut source.cas,
            &header,
            &base,
            PredicateKind::NonNegative,
            std::slice::from_ref(&b),
        )?,
    ];
    for (left, right, expected) in [
        (0, 2, true),
        (2, 0, true),
        (1, 2, true),
        (2, 1, true),
        (0, 3, true),
        (0, 4, false),
        (4, 1, false),
        (0, 5, false),
        (6, 2, false),
    ] {
        let result = region_theorem(
            &mut source.cas,
            &source.context,
            Statement::Disjoint {
                left: regions[left].clone(),
                right: regions[right].clone(),
            },
        );
        assert_eq!(result.is_ok(), expected, "pair {left}, {right}");
    }
    Ok(())
}
