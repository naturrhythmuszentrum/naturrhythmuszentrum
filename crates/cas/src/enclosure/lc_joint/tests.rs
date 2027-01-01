// SPDX-License-Identifier: AGPL-3.0-only
//! Original-index composition controls; graph authentication belongs to the enclosing receipt.

use super::{
    Authority, Direction, FamilyDomain, Form, Guard, Leaf, Recipe, check, checked_leaves, original,
    replay, replay_relation, replay_relation_with_root, wire,
};
use crate::budget::{Budget, BudgetKind, Limits};
use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::enclosure::{lc_root, lc_source_substitution};
use crate::graph::{Draft, ExpressionDraft};
use crate::model::{AtomicSort, Branch, Declaration, Environment, Field, Operator, Sort};
use crate::{Cas, Handle, Reference};
use crate::{Fault, FaultKind, InvalidCode, Rational};

fn member_question(
    fixture: &mut crate::testing::solve_elementary_public::Fixture,
    variable: Handle,
    equation: &Handle,
    problem: &Handle,
) -> Result<original::Question, Box<dyn std::error::Error>> {
    let predicate = condition_predicate(fixture, equation)?;
    let checked_problem =
        crate::solving::elementary::proof::problem(&fixture.cas, problem, &mut budget()?)?;
    Ok(original::Question {
        context: fixture.context.clone(),
        variables: vec![variable.clone()],
        constraints: vec![predicate.clone()],
        predicates: vec![predicate],
        denominators: Vec::new(),
        queries: vec![variable],
        solve_problem: Some(problem.clone()),
        solve_domain: Some(checked_problem.domain.clone()),
    })
}

fn condition_predicate(
    fixture: &mut crate::testing::solve_elementary_public::Fixture,
    equation: &Handle,
) -> Result<Handle, Box<dyn std::error::Error>> {
    use crate::graph::Vertex;

    let Vertex::Condition(condition) = fixture.cas.state.node(
        fixture.cas.checked(equation, &mut budget()?)?,
        &mut budget()?,
    )?
    else {
        return Err("expected original condition".into());
    };
    let arguments: Vec<_> = condition
        .arguments
        .iter()
        .map(|id| fixture.cas.handle(*id))
        .collect();
    fixture
        .cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(condition.kind.clone()),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                binding: None,
                operands: arguments.into_iter().map(Reference::Existing).collect(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or_else(|| "expected original predicate".into())
}

/// ´test:unit:lc-joint-checked-empty-coverage-excludes-root´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the control enumerates all supplied form shapes"
)]
fn checked_empty_coverage_excludes_root() -> TestResult {
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;

    let (mut fixture, steps) = crate::testing::solve_elementary_public::constant_cover()?;
    let Statement::Solve(statement) = &steps.last().ok_or("coverage step")?.conclusion else {
        return Err("expected solve coverage".into());
    };
    let SolveStatement::Coverage(coverage) = statement.as_ref() else {
        return Err("expected complete coverage".into());
    };
    let problem = coverage.problem.clone();
    let predicate =
        crate::solving::elementary::proof::problem(&fixture.cas, &problem, &mut budget()?)?
            .predicate
            .clone();
    let variable = fixture.free("x")?;
    let question = member_question(&mut fixture, variable, &predicate, &problem)?;
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &steps,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::EmptyCoverage,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::Exclusion,
    }];
    let measured = super::intake::typed(
        &fixture.cas,
        &question,
        &[Authority::EmptyCoverage(&witness)],
        &forms,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    assert_eq!(
        (measured.q, measured.a, measured.f, measured.i),
        (7, 1, 1, 3)
    );
    assert_eq!(measured.b, u64::try_from(witness.bytes.len() * 2)?);

    let authorities = [
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::Exclusion,
        },
        Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::Exclusion,
        },
        Authority::SolveMembership {
            witness: &witness,
            direction: Direction::Exclusion,
        },
        Authority::EmptyCoverage(&witness),
    ];
    let shapes = [
        forms[0].clone(),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: true,
            },
            original_constraint: false,
            direction: Direction::Exclusion,
        },
        Form::ChangeOfCoordinates {
            child: 1,
            forward: vec![0, 0],
            reverse: vec![0, 0],
            theorem: Some(1),
            direction: Direction::Exclusion,
        },
        Form::CoveredUnion {
            children: vec![0, 1, 2],
            coverage: Some(2),
            direction: Direction::Exclusion,
        },
        Form::Join {
            left: 2,
            right: 3,
            omitted: vec![0],
            residuals: vec![0],
            shared: vec![[0, 0]],
            direction: Direction::Exclusion,
        },
    ];
    let shape_measure = super::intake::typed(
        &fixture.cas,
        &question,
        &authorities,
        &shapes,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    assert_eq!(
        (
            shape_measure.q,
            shape_measure.a,
            shape_measure.f,
            shape_measure.i
        ),
        (7, 4, 5, 21)
    );
    assert_eq!(shape_measure.b, u64::try_from(witness.bytes.len() * 5)?);
    let forward = [Form::Restriction {
        child: 0,
        guard: Guard {
            predicate: 0,
            positive: true,
        },
        original_constraint: false,
        direction: Direction::Exclusion,
    }];
    assert!(
        super::intake::typed(
            &fixture.cas,
            &question,
            &authorities,
            &forward,
            &mut Budget::new(Limits::blind_cubic())?,
        )
        .is_err_and(|fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
    );
    let mut missing_authority = forms.clone();
    if let Form::Leaf { authority, .. } = &mut missing_authority[0] {
        *authority = 4;
    }
    assert!(
        super::intake::typed(
            &fixture.cas,
            &question,
            &authorities,
            &missing_authority,
            &mut Budget::new(Limits::blind_cubic())?,
        )
        .is_err_and(|fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
    );

    let receipt = fixture.cas.check_lc_joint(
        &question,
        &[Authority::EmptyCoverage(&witness)],
        &forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let (root, direction, relation) = receipt.claim(&fixture.cas, &mut budget()?)?;
    assert_eq!(root, &question);
    assert_eq!(direction, Direction::Exclusion);
    assert_eq!(relation.guards.len(), 0);
    assert_eq!(relation.variables, vec![0]);
    assert_eq!(relation.constraints, vec![0]);
    Ok(())
}

/// ´test:unit:lc-joint-nonempty-coverage-cannot-exclude´
#[test]
fn nonempty_coverage_cannot_exclude() -> TestResult {
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;

    let (mut fixture, steps) = crate::testing::solve_elementary_public::identity_family(0)?;
    let Statement::Solve(statement) = &steps.last().ok_or("coverage step")?.conclusion else {
        return Err("expected solve coverage".into());
    };
    let SolveStatement::Coverage(coverage) = statement.as_ref() else {
        return Err("expected complete coverage".into());
    };
    let problem = coverage.problem.clone();
    let predicate =
        crate::solving::elementary::proof::problem(&fixture.cas, &problem, &mut budget()?)?
            .predicate
            .clone();
    let variable = fixture.free("x")?;
    let question = member_question(&mut fixture, variable, &predicate, &problem)?;
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &steps,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::EmptyCoverage,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::Exclusion,
    }];
    let fault = super::check(
        &fixture.cas,
        &question,
        &[Authority::EmptyCoverage(&witness)],
        &forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("a complete image cannot be cited as empty coverage");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

fn constant_empty_face(
    fixture: &mut crate::testing::solve_elementary_public::Fixture,
    problem: &Handle,
    scalar: &Handle,
    region: Handle,
) -> Result<crate::proof_model::VerifiedWitness, Box<dyn std::error::Error>> {
    use crate::solving::{
        CertificateProductCompleteness, SolveCertificate, SolveSchema, SolveStatement,
        StatementCoverage,
    };

    fixture.enter_region(region)?;
    let set = fixture.finite(problem, &[])?;
    let algebra = fixture.algebra.clone();
    let map = fixture.scalar_map(&algebra, &[])?;
    let identity = fixture.identity(scalar, scalar, &map);
    let mut coverage = fixture.step(
        SolveSchema::ProductCompleteness,
        SolveStatement::Coverage(StatementCoverage {
            problem: problem.clone(),
            set: set.clone(),
            region: fixture.region.clone(),
        }),
        SolveCertificate::ProductCompleteness(CertificateProductCompleteness {
            problem: problem.clone(),
            set,
            scalar: scalar.clone(),
            factors: Vec::new(),
            product: 0,
            existence: Vec::new(),
            region: fixture.region.clone(),
        }),
    );
    coverage.premises = vec![0];
    Ok(fixture.cas.check_proof(
        &fixture.context,
        &[identity, coverage],
        &mut Budget::new(Limits::blind_cubic())?,
    )?)
}

/// ´test:unit:lc-joint-checked-excluded-faces-cover-root´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the two checked face proofs and their refusals share one original fixture"
)]
fn checked_excluded_faces_cover_root() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let scalar = fixture.integer(3, false)?;
    let zero = fixture.integer(0, false)?;
    let equation = fixture.equation(&scalar, &zero)?;
    let problem = fixture.problem("x", &equation, &[])?;
    let variable = fixture.free("x")?;
    let mut question = member_question(&mut fixture, variable, &equation, &problem)?;
    let coefficient = fixture.free("a")?;
    let guard_equation = fixture.equation(&coefficient, &zero)?;
    let predicate = condition_predicate(&mut fixture, &guard_equation)?;
    question.predicates.push(predicate.clone());
    let root_region = fixture.region.clone();
    let mut witnesses = Vec::new();
    for positive in [false, true] {
        let base = Reference::Existing(root_region.clone());
        let predicate = Reference::Existing(predicate.clone());
        let expression = if positive {
            RegionExpr::GuardTrue { base, predicate }
        } else {
            RegionExpr::GuardFalse { base, predicate }
        };
        let region = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression,
            }),
        )?;
        witnesses.push(constant_empty_face(
            &mut fixture,
            &problem,
            &scalar,
            region,
        )?);
    }
    let forms = [
        Form::Leaf {
            authority: 0,
            recipe: Recipe::EmptyCoverage,
            premise: witnesses[0].bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::Exclusion,
        },
        Form::Leaf {
            authority: 1,
            recipe: Recipe::EmptyCoverage,
            premise: witnesses[1].bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::Exclusion,
        },
        Form::CoveredUnion {
            children: vec![0, 1],
            coverage: None,
            direction: Direction::Exclusion,
        },
    ];
    let authorities = [
        Authority::EmptyCoverage(&witnesses[0]),
        Authority::EmptyCoverage(&witnesses[1]),
    ];
    let receipt = fixture.cas.check_lc_joint(
        &question,
        &authorities,
        &forms,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let (_, direction, relation) = receipt.claim(&fixture.cas, &mut budget()?)?;
    assert_eq!(direction, Direction::Exclusion);
    assert_eq!(relation.alternatives.len(), 2);
    assert!(!relation.alternatives[0].guards[0].positive);
    assert!(relation.alternatives[1].guards[0].positive);
    let mut unlisted = question.clone();
    unlisted.predicates.pop();
    let fault = super::check(
        &fixture.cas,
        &unlisted,
        &authorities,
        &forms,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("a theorem face absent from the expected root cannot be cited");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let missing = [
        forms[0].clone(),
        Form::CoveredUnion {
            children: vec![0],
            coverage: None,
            direction: Direction::Exclusion,
        },
    ];
    let fault = super::check(
        &fixture.cas,
        &question,
        &authorities,
        &missing,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("one excluded face cannot exclude the complete original domain");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-undefined-guard-face-refuses´
#[test]
fn undefined_guard_face_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let scalar = fixture.integer(3, false)?;
    let zero = fixture.integer(0, false)?;
    let equation = fixture.equation(&scalar, &zero)?;
    let problem = fixture.problem("x", &equation, &[])?;
    let variable = fixture.free("x")?;
    let mut question = member_question(&mut fixture, variable, &equation, &problem)?;
    let coefficient = fixture.free("a")?;
    let one = fixture.integer(1, false)?;
    let quotient = fixture.expression(Operator::Div, &[one, coefficient], false)?;
    let guard_equation = fixture.equation(&quotient, &zero)?;
    let predicate = condition_predicate(&mut fixture, &guard_equation)?;
    question.predicates.push(predicate.clone());
    let root_region = fixture.region.clone();
    let mut witnesses = Vec::new();
    for positive in [false, true] {
        let base = Reference::Existing(root_region.clone());
        let predicate = Reference::Existing(predicate.clone());
        let expression = if positive {
            RegionExpr::GuardTrue { base, predicate }
        } else {
            RegionExpr::GuardFalse { base, predicate }
        };
        let region = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression,
            }),
        )?;
        witnesses.push(constant_empty_face(
            &mut fixture,
            &problem,
            &scalar,
            region,
        )?);
    }
    let forms = [
        Form::Leaf {
            authority: 0,
            recipe: Recipe::EmptyCoverage,
            premise: witnesses[0].bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::Exclusion,
        },
        Form::Leaf {
            authority: 1,
            recipe: Recipe::EmptyCoverage,
            premise: witnesses[1].bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::Exclusion,
        },
        Form::CoveredUnion {
            children: vec![0, 1],
            coverage: None,
            direction: Direction::Exclusion,
        },
    ];
    let fault = super::check(
        &fixture.cas,
        &question,
        &[
            Authority::EmptyCoverage(&witnesses[0]),
            Authority::EmptyCoverage(&witnesses[1]),
        ],
        &forms,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("undefined coefficient points are in neither Boolean face");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-closed-membership-common-tuple´
#[test]
fn closed_membership_common_tuple() -> TestResult {
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;

    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let x = fixture.free("x")?;
    let one = fixture.integer(1, false)?;
    let equation = fixture.equation(&x, &one)?;
    let problem = fixture.problem("x", &equation, &[])?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let step = fixture.member(&problem, &one)?;
    let Statement::Solve(statement) = &step.conclusion else {
        return Err("expected membership theorem".into());
    };
    let SolveStatement::Member(member) = statement.as_ref() else {
        return Err("expected member".into());
    };
    let member_tuple = member.tuple.clone();
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &[step],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::SolveMembership,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::Existence,
    }];
    let receipt = fixture.cas.check_lc_joint(
        &question,
        &[Authority::SolveMembership {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let (root, direction, relation) = receipt.claim(&fixture.cas, &mut budget()?)?;
    assert_eq!(root, &question);
    assert_eq!(direction, Direction::Existence);
    assert_eq!(relation.values[0].expression, one);
    assert!(
        matches!(&relation.domains[0], FamilyDomain::Member { problem: p, tuple: t, region: r }
        if p == &problem && t == &member_tuple && r == &fixture.region)
    );
    let family_forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::SolveMembership,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::ParameterToOriginal,
    }];
    let family = fixture.cas.check_lc_joint(
        &question,
        &[Authority::SolveMembership {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &family_forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let (_, family_direction, family_relation) = family.claim(&fixture.cas, &mut budget()?)?;
    assert_eq!(family_direction, Direction::ParameterToOriginal);
    assert_eq!(family_relation.values[0].expression, one);
    let mut extra = question.clone();
    extra.constraints.push(question.constraints[0].clone());
    extra.predicates.push(question.predicates[0].clone());
    let extra_forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::SolveMembership,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0, 1],
        direction: Direction::Existence,
    }];
    let fault = super::check(
        &fixture.cas,
        &extra,
        &[Authority::SolveMembership {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &extra_forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("membership cannot omit an original constraint occurrence");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

#[derive(Clone, Copy)]
enum MemberEntry {
    One,
    Unknown,
    Coefficient,
}

fn member_refusal(
    mut fixture: crate::testing::solve_elementary_public::Fixture,
    directions: &[Direction],
    entry: MemberEntry,
    accepted: Option<Direction>,
) -> TestResult {
    let x = fixture.free("x")?;
    let entry = match entry {
        MemberEntry::One => fixture.integer(1, false)?,
        MemberEntry::Unknown => x.clone(),
        MemberEntry::Coefficient => fixture.free("a")?,
    };
    let equation = fixture.equation(&x, &entry)?;
    let problem = fixture.problem("x", &equation, &[])?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let step = fixture.member(&problem, &entry)?;
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &[step],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    if let Some(direction) = accepted {
        let forms = [Form::Leaf {
            authority: 0,
            recipe: Recipe::SolveMembership,
            premise: witness.bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction,
        }];
        let receipt = fixture.cas.check_lc_joint(
            &question,
            &[Authority::SolveMembership {
                witness: &witness,
                direction,
            }],
            &forms,
            1,
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        let (_, checked_direction, relation) = receipt.claim(&fixture.cas, &mut budget()?)?;
        assert_eq!(checked_direction, direction);
        assert_eq!(relation.values[0].expression, entry);
    }
    for direction in directions {
        let forms = [Form::Leaf {
            authority: 0,
            recipe: Recipe::SolveMembership,
            premise: witness.bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: *direction,
        }];
        let fault = super::check(
            &fixture.cas,
            &question,
            &[Authority::SolveMembership {
                witness: &witness,
                direction: *direction,
            }],
            &forms,
            1,
            &mut Budget::new(Limits::blind_cubic())?,
        )
        .expect_err("uninhabited or conditional member cannot claim the direction");
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
    }
    Ok(())
}

/// ´test:unit:lc-joint-member-named-field-existence-refuses´
#[test]
fn member_named_field_existence_refuses() -> TestResult {
    let fixture = crate::testing::solve_elementary_public::Fixture::in_field(
        &crate::model::Field::Named("K".into()),
    )?;
    member_refusal(
        fixture,
        &[Direction::Existence],
        MemberEntry::Coefficient,
        Some(Direction::ParameterToOriginal),
    )
}

/// ´test:unit:lc-joint-member-fraction-algebra-existence-refuses´
#[test]
fn member_fraction_algebra_existence_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let base = fixture.algebra.clone();
    fixture.algebra = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Solve(crate::solving::SolveDraft::CoefficientDomain(
            crate::solving::CoefficientDomainData::Fraction {
                base: Reference::Existing(base),
                coordinates: Reference::Existing(fixture.coefficients.clone()),
            },
        )),
    )?;
    member_refusal(
        fixture,
        &[Direction::Existence],
        MemberEntry::Coefficient,
        Some(Direction::ParameterToOriginal),
    )
}

/// ´test:unit:lc-joint-member-noncoefficient-reconstruction-refuses´
#[test]
fn member_noncoefficient_reconstruction_refuses() -> TestResult {
    let fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    member_refusal(
        fixture,
        &[Direction::ParameterToOriginal],
        MemberEntry::Unknown,
        None,
    )
}

/// ´test:unit:lc-joint-member-guarded-region-refuses´
#[test]
fn member_guarded_region_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let c = fixture.free("c")?;
    let zero = fixture.integer(0, false)?;
    let condition = fixture.equation(&c, &zero)?;
    fixture.region = fixture
        .cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(fixture.region.clone()),
                    predicate: Reference::Existing(condition),
                },
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("expected guarded region")?;
    fixture.context = fixture
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(fixture.header.clone()),
                admissible: Reference::Existing(fixture.region.clone()),
                assumptions: Vec::new(),
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("expected guarded context")?;
    member_refusal(
        fixture,
        &[Direction::ParameterToOriginal, Direction::Existence],
        MemberEntry::One,
        None,
    )
}

/// ´test:unit:lc-joint-member-context-assumption-refuses´
#[test]
fn member_context_assumption_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let c = fixture.free("c")?;
    let zero = fixture.integer(0, false)?;
    let condition = fixture.equation(&c, &zero)?;
    fixture.context = fixture
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(fixture.header.clone()),
                admissible: Reference::Existing(fixture.region.clone()),
                assumptions: vec![crate::graph::AssumptionDraft {
                    key: "given".into(),
                    condition: Reference::Existing(condition),
                }],
            })],
            &mut budget()?,
        )?
        .pop()
        .ok_or("expected assumed context")?;
    member_refusal(fixture, &[Direction::Existence], MemberEntry::One, None)
}

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn budget() -> Result<Budget, Fault> {
    Budget::new(Limits::default())
}

fn leaf(authority: u32, variables: &[u32], constraints: &[u32], direction: Direction) -> Form {
    Form::Leaf {
        authority,
        recipe: Recipe::SourceSubstitution,
        premise: b"checked-source-closure".to_vec(),
        variables: variables.to_vec(),
        constraints: constraints.to_vec(),
        direction,
    }
}

fn authority(variables: &[u32], constraints: &[u32], direction: Direction) -> Leaf {
    Leaf {
        recipe: Recipe::SourceSubstitution,
        premise: b"checked-source-closure".to_vec(),
        variables: variables.to_vec(),
        parameter_map: variables.to_vec(),
        constraints: constraints.to_vec(),
        guards: Vec::new(),
        direction,
        domains: Vec::new(),
        values: Vec::new(),
        permutation: None,
        scale: None,
    }
}

fn refusal(
    forms: &[Form],
    leaves: &[Leaf],
    variables: u32,
    constraints: u32,
    predicates: u32,
) -> TestResult {
    let fault = replay(
        variables,
        constraints,
        predicates,
        leaves,
        forms,
        16,
        &mut budget()?,
    )
    .expect_err("incomplete original relation must refuse");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-restriction-and-coordinate-directions´
#[test]
fn restriction_and_coordinates() -> TestResult {
    let leaves = [authority(&[0, 1], &[0], Direction::OriginalToCover)];
    let forms = [
        leaf(0, &[0, 1], &[0], Direction::OriginalToCover),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive: true,
            },
            original_constraint: true,
            direction: Direction::OriginalToCover,
        },
        Form::ChangeOfCoordinates {
            child: 1,
            forward: vec![1, 0],
            reverse: vec![1, 0],
            theorem: None,
            direction: Direction::OriginalToCover,
        },
    ];
    assert_eq!(
        replay(2, 2, 2, &leaves, &forms, 16, &mut budget()?)?,
        Direction::OriginalToCover
    );
    let mut broken = forms.to_vec();
    broken[2] = Form::ChangeOfCoordinates {
        child: 1,
        forward: vec![1, 0],
        reverse: vec![0, 1],
        theorem: None,
        direction: Direction::OriginalToCover,
    };
    refusal(&broken, &leaves, 2, 2, 2)?;
    refusal(&forms[..1], &leaves, 2, 2, 2)
}

/// ´test:unit:lc-joint-covered-union-faces´
#[test]
fn covered_union_faces() -> TestResult {
    let leaves = [authority(&[0], &[0], Direction::OriginalToCover)];
    let mut forms = vec![leaf(0, &[0], &[0], Direction::OriginalToCover)];
    for positive in [false, true] {
        forms.push(Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive,
            },
            original_constraint: false,
            direction: Direction::OriginalToCover,
        });
    }
    forms.push(Form::CoveredUnion {
        children: vec![1, 2],
        coverage: None,
        direction: Direction::OriginalToCover,
    });
    assert_eq!(
        replay(1, 1, 2, &leaves, &forms, 16, &mut budget()?)?,
        Direction::OriginalToCover
    );
    let mut missing_face = forms.clone();
    missing_face[3] = Form::CoveredUnion {
        children: vec![1],
        coverage: None,
        direction: Direction::OriginalToCover,
    };
    refusal(&missing_face, &leaves, 1, 1, 2)?;
    Ok(())
}

/// ´test:unit:lc-joint-covered-union-direction-refusals´
#[test]
fn covered_union_direction_refusals() -> TestResult {
    for direction in [Direction::Structural, Direction::Existence] {
        let leaves = [authority(&[0], &[], direction)];
        let forms = [
            leaf(0, &[0], &[], direction),
            Form::CoveredUnion {
                children: vec![0],
                coverage: None,
                direction,
            },
        ];
        refusal(&forms, &leaves, 1, 0, 0)?;
    }
    Ok(())
}

/// Nested unions can flatten more branches than there are supplied forms.
#[test]
fn nested_union_branches_exceed_form_count() -> TestResult {
    let leaves = [authority(&[0], &[0], Direction::OriginalToCover)];
    let mut forms = vec![leaf(0, &[0], &[0], Direction::OriginalToCover)];
    for positive in [false, true] {
        forms.push(Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive,
            },
            original_constraint: false,
            direction: Direction::OriginalToCover,
        });
    }
    for children in [[1, 2], [1, 2], [3, 4], [3, 4], [5, 6], [5, 6], [7, 8]] {
        forms.push(Form::CoveredUnion {
            children: children.to_vec(),
            coverage: None,
            direction: Direction::OriginalToCover,
        });
    }
    let relation = replay_relation(1, 1, 2, &leaves, &forms, 16, &mut budget()?)?;
    assert_eq!(forms.len(), 10);
    assert_eq!(relation.alternatives.len(), 16);
    Ok(())
}

/// Synthetic checked leaves isolate the finite exclusion-face combiner.
/// ´test:unit:lc-joint-exclusion-union-covers-every-face´
#[test]
fn exclusion_union_covers_every_face() -> TestResult {
    let mut positive = authority(&[0], &[0], Direction::Exclusion);
    positive.guards.push(Guard {
        predicate: 1,
        positive: true,
    });
    let mut negative = authority(&[0], &[0], Direction::Exclusion);
    negative.guards.push(Guard {
        predicate: 1,
        positive: false,
    });
    let leaves = [positive, negative];
    let forms = [
        leaf(0, &[0], &[0], Direction::Exclusion),
        leaf(1, &[0], &[0], Direction::Exclusion),
        Form::CoveredUnion {
            children: vec![0, 1],
            coverage: None,
            direction: Direction::Exclusion,
        },
    ];
    let relation = replay_relation(1, 1, 2, &leaves, &forms, 4, &mut budget()?)?;
    assert_eq!(relation.direction, Direction::Exclusion);
    assert_eq!(relation.alternatives[0].guards, leaves[0].guards);
    assert_eq!(relation.alternatives[1].guards, leaves[1].guards);
    let missing = [
        forms[0].clone(),
        Form::CoveredUnion {
            children: vec![0],
            coverage: None,
            direction: Direction::Exclusion,
        },
    ];
    refusal(&missing, &leaves, 1, 1, 2)?;
    Ok(())
}

/// ´test:unit:lc-joint-unresolved-original-face´
#[test]
fn unresolved_original_face_refuses() -> TestResult {
    let leaves = [authority(&[0], &[0], Direction::OriginalToCover)];
    let forms = [
        leaf(0, &[0], &[0], Direction::OriginalToCover),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive: true,
            },
            original_constraint: false,
            direction: Direction::OriginalToCover,
        },
    ];
    refusal(&forms, &leaves, 1, 1, 2)
}

/// ´test:unit:lc-joint-omitted-root-and-outer-strength´
#[test]
fn omitted_root_and_outer_strength() -> TestResult {
    let leaves = [
        authority(&[0], &[0], Direction::OriginalToCover),
        authority(&[1], &[], Direction::OriginalToCover),
    ];
    let mut forms = vec![
        leaf(0, &[0], &[0], Direction::OriginalToCover),
        leaf(1, &[1], &[], Direction::OriginalToCover),
        Form::Join {
            left: 0,
            right: 1,
            omitted: vec![2],
            residuals: vec![1],
            shared: Vec::new(),
            direction: Direction::OriginalToCover,
        },
    ];
    assert_eq!(
        replay(3, 2, 2, &leaves, &forms, 16, &mut budget()?)?,
        Direction::OriginalToCover
    );
    let joined = replay_relation(3, 2, 2, &leaves, &forms, 16, &mut budget()?)?;
    assert_eq!(joined.parameter_map, [0, 1, 2]);
    assert_eq!(
        joined.guards,
        [Guard {
            predicate: 1,
            positive: true,
        }]
    );
    let mut missing = forms.clone();
    missing[2] = Form::Join {
        left: 0,
        right: 1,
        omitted: vec![],
        residuals: vec![1],
        shared: Vec::new(),
        direction: Direction::OriginalToCover,
    };
    refusal(&missing, &leaves, 3, 2, 2)?;
    forms[2] = Form::Join {
        left: 0,
        right: 1,
        omitted: vec![2],
        residuals: vec![1],
        shared: Vec::new(),
        direction: Direction::ParameterToOriginal,
    };
    refusal(&forms, &leaves, 3, 2, 2)?;
    Ok(())
}

fn original_fixture() -> Result<(Cas, original::Question), Box<dyn std::error::Error>> {
    let mut environment = Environment::default();
    for (name, sort) in [
        ("x", Sort::Value(AtomicSort::Scalar(Field::Real))),
        ("p", Sort::Value(AtomicSort::Boolean)),
    ] {
        environment.declarations.push(Declaration {
            key: name.into(),
            display_name: name.into(),
            sort,
        });
    }
    let mut cas = Cas::new(Limits::default())?;
    let [header, region]: [Handle; 2] = cas
        .admit(
            &[
                Draft::Header(HeaderDraft::Core(environment)),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
            ],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "original header")?;
    let [context]: [Handle; 1] = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(region),
                assumptions: Vec::new(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "original context")?;
    let mut terms = Vec::new();
    for (name, sort) in [
        ("x", Sort::Value(AtomicSort::Scalar(Field::Real))),
        ("p", Sort::Value(AtomicSort::Boolean)),
    ] {
        let [term]: [Handle; 1] = cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    operator: Operator::Free(name.into()),
                    sort,
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    binding: None,
                    operands: Vec::new(),
                })],
                &mut budget()?,
            )?
            .try_into()
            .map_err(|_| "original term")?;
        terms.push(term);
    }
    Ok((
        cas,
        original::Question {
            context,
            variables: vec![terms[0].clone()],
            constraints: vec![terms[1].clone()],
            predicates: vec![terms[1].clone()],
            denominators: Vec::new(),
            queries: vec![terms[0].clone()],
            solve_problem: None,
            solve_domain: None,
        },
    ))
}

/// ´test:unit:lc-joint-checked-converse-permutation´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture authenticates the map and its independent root"
)]
fn checked_converse_permutation() -> TestResult {
    use crate::graph::Vertex;
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;
    let (mut fixture, step) = crate::testing::solve_elementary_public::permutation_transport()?;
    let Statement::Solve(statement) = &step.conclusion else {
        return Err("expected solve theorem".into());
    };
    let SolveStatement::Equivalent(equivalence) = statement.as_ref() else {
        return Err("expected transport theorem".into());
    };
    let problem = crate::solving::elementary::proof::problem(
        &fixture.cas,
        &equivalence.source,
        &mut budget()?,
    )?;
    let domain = problem.domain.clone();
    let denominators = problem.denominators.clone();
    let Vertex::Condition(condition) = fixture.cas.state.node(
        fixture.cas.checked(&problem.predicate, &mut budget()?)?,
        &mut budget()?,
    )?
    else {
        return Err("expected original condition".into());
    };
    let operands: Vec<_> = condition
        .arguments
        .iter()
        .map(|id| Reference::Existing(fixture.cas.handle(*id)))
        .collect();
    let predicate_kind = condition.kind.clone();
    let [predicate]: [Handle; 1] = fixture
        .cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(predicate_kind),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                binding: None,
                operands,
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "expected Boolean predicate")?;
    let x = fixture.free("x")?;
    let y = fixture.free("y")?;
    let one = fixture.integer(1, false)?;
    let derived = fixture.expression(Operator::Div, &[x.clone(), one], false)?;
    let question = original::Question {
        context: fixture.context.clone(),
        variables: vec![x, y.clone()],
        constraints: vec![predicate.clone()],
        predicates: vec![predicate],
        denominators,
        queries: vec![derived, y],
        solve_problem: Some(equivalence.source.clone()),
        solve_domain: Some(domain),
    };
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &[step],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let authorities = [
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::OriginalToCover,
        },
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        },
    ];
    let leaves = checked_leaves(&fixture.cas, &question, &authorities, &mut budget()?)?;
    assert_eq!(leaves[1].permutation, Some(vec![1, 0]));
    let nodes = [
        Form::Leaf {
            authority: 0,
            recipe: Recipe::SolveTransport,
            premise: witness.bytes.clone(),
            variables: vec![0, 1],
            constraints: vec![0],
            direction: Direction::OriginalToCover,
        },
        Form::ChangeOfCoordinates {
            child: 0,
            forward: vec![1, 0],
            reverse: vec![1, 0],
            theorem: Some(1),
            direction: Direction::ParameterToOriginal,
        },
    ];
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &authorities,
            &nodes,
            4,
            &mut budget()?
        )?,
        Direction::ParameterToOriginal
    );
    let distinct_branches = [
        nodes[0].clone(),
        Form::Leaf {
            authority: 1,
            recipe: Recipe::SolveTransport,
            premise: witness.bytes.clone(),
            variables: vec![0, 1],
            constraints: vec![0],
            direction: Direction::ParameterToOriginal,
        },
        nodes[1].clone(),
        Form::CoveredUnion {
            children: vec![1, 2],
            coverage: None,
            direction: Direction::ParameterToOriginal,
        },
    ];
    let retained = replay_relation_with_root(
        2,
        1,
        1,
        None,
        &leaves,
        &distinct_branches,
        4,
        &mut budget()?,
    )?;
    assert_eq!(retained.alternatives.len(), 2);
    assert_eq!(retained.alternatives[0].parameter_map, vec![0, 1]);
    assert_eq!(retained.alternatives[1].parameter_map, vec![1, 0]);
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &authorities,
            &distinct_branches,
            4,
            &mut budget()?
        )?,
        Direction::ParameterToOriginal
    );
    let mut missing_denominator = question.clone();
    missing_denominator.denominators.clear();
    missing_denominator.queries = missing_denominator.variables.clone();
    let fault = check(
        &fixture.cas,
        &missing_denominator,
        &authorities,
        &nodes,
        4,
        &mut budget()?,
    )
    .expect_err("omitted original nonzero obligation cannot embed the solver relation");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut alien_query = question.clone();
    alien_query.queries[0] = fixture.free("a")?;
    let fault = check(
        &fixture.cas,
        &alien_query,
        &authorities,
        &nodes,
        4,
        &mut budget()?,
    )
    .expect_err("derived query cannot introduce an absent root coordinate");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let unguarded = fixture.expression(
        Operator::Div,
        &[question.variables[0].clone(), question.variables[1].clone()],
        false,
    )?;
    let mut unguarded_query = question.clone();
    unguarded_query.queries[0] = unguarded;
    let fault = check(
        &fixture.cas,
        &unguarded_query,
        &authorities,
        &nodes,
        4,
        &mut budget()?,
    )
    .expect_err("derived quotient needs its original nonzero obligation");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut wrong_reverse = nodes;
    if let Form::ChangeOfCoordinates { reverse, .. } = &mut wrong_reverse[1] {
        *reverse = vec![0, 1];
    }
    let fault = check(
        &fixture.cas,
        &question,
        &authorities,
        &wrong_reverse,
        4,
        &mut budget()?,
    )
    .expect_err("inverse index claim must agree with the checked reconstruction map");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-checked-family-coverage´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture binds a real theorem, two implications and three independent refusals"
)]
fn checked_family_coverage() -> TestResult {
    use crate::graph::Vertex;
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;
    use crate::test_api::solving::{
        CertificateParameterImageCoverage, SolveCertificate, SolveSchema, StatementFamilyCoverage,
        StatementFamilyMembership,
    };
    let (mut fixture, steps) = crate::testing::solve_elementary_public::identity_family(0)?;
    let Statement::Solve(statement) = &steps[1].conclusion else {
        return Err("expected family theorem".into());
    };
    let SolveStatement::FamilyCoverage(coverage) = statement.as_ref() else {
        return Err("expected checked family coverage".into());
    };
    let problem = crate::solving::elementary::proof::problem(
        &fixture.cas,
        &coverage.problem,
        &mut budget()?,
    )?;
    let domain = problem.domain.clone();
    let Vertex::Condition(condition) = fixture.cas.state.node(
        fixture.cas.checked(&problem.predicate, &mut budget()?)?,
        &mut budget()?,
    )?
    else {
        return Err("expected original condition".into());
    };
    let operands: Vec<_> = condition
        .arguments
        .iter()
        .map(|id| Reference::Existing(fixture.cas.handle(*id)))
        .collect();
    let predicate_kind = condition.kind.clone();
    let [predicate]: [Handle; 1] = fixture
        .cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(predicate_kind),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                binding: None,
                operands,
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "expected predicate")?;
    let x = fixture.free("x")?;
    let question = original::Question {
        context: fixture.context.clone(),
        variables: vec![x.clone()],
        constraints: vec![predicate.clone()],
        predicates: vec![predicate],
        denominators: Vec::new(),
        queries: vec![x],
        solve_problem: Some(coverage.problem.clone()),
        solve_domain: Some(domain),
    };
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &steps[..2],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let authorities = [
        Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        },
        Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::ReverseRecovery,
        },
    ];
    let leaves = checked_leaves(&fixture.cas, &question, &authorities, &mut budget()?)?;
    let map =
        crate::solving::elementary::proof::family(&fixture.cas, &coverage.family, &mut budget()?)?;
    let FamilyDomain::Checked { region, .. } = &leaves[0].domains[0] else {
        return Err("expected checked family domain".into());
    };
    assert_eq!(region, &map.region);
    assert_ne!(region, &coverage.region);
    let nodes = [
        Form::Leaf {
            authority: 0,
            recipe: Recipe::FamilyCoverage,
            premise: witness.bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::ParameterToOriginal,
        },
        Form::CoveredUnion {
            children: vec![0],
            coverage: Some(1),
            direction: Direction::ReverseRecovery,
        },
    ];
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &authorities,
            &nodes,
            4,
            &mut budget()?
        )?,
        Direction::ReverseRecovery
    );
    let mut missing = nodes.to_vec();
    missing[1] = Form::CoveredUnion {
        children: vec![0],
        coverage: Some(0),
        direction: Direction::ReverseRecovery,
    };
    refusal(&missing, &leaves, 1, 1, 1)?;
    let restricted = [
        nodes[0].clone(),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: true,
            },
            original_constraint: false,
            direction: Direction::ParameterToOriginal,
        },
        Form::CoveredUnion {
            children: vec![1],
            coverage: Some(1),
            direction: Direction::ReverseRecovery,
        },
    ];
    refusal(&restricted, &leaves, 1, 1, 1)?;
    let other_family = fixture.affine_named(&coverage.problem, 0, "a")?;
    let other_recovery = fixture.recovery(&other_family, 0)?;
    let other_certificate = CertificateParameterImageCoverage {
        problem: coverage.problem.clone(),
        family: other_family.clone(),
        recovery: None,
        region: fixture.region.clone(),
        membership: Vec::new(),
        recovery_proofs: Vec::new(),
        domain: Vec::new(),
        scope: Vec::new(),
    };
    let other_member = fixture.step(
        SolveSchema::ParameterImageCoverage,
        SolveStatement::FamilyMembership(StatementFamilyMembership {
            problem: coverage.problem.clone(),
            family: other_family.clone(),
            region: fixture.region.clone(),
        }),
        SolveCertificate::ParameterImageCoverage(other_certificate.clone()),
    );
    let mut other_covered = fixture.step(
        SolveSchema::ParameterImageCoverage,
        SolveStatement::FamilyCoverage(StatementFamilyCoverage {
            problem: coverage.problem.clone(),
            family: other_family,
            recovery: other_recovery.clone(),
            region: fixture.region.clone(),
        }),
        SolveCertificate::ParameterImageCoverage(CertificateParameterImageCoverage {
            recovery: Some(other_recovery),
            membership: vec![0],
            ..other_certificate
        }),
    );
    other_covered.premises = vec![0];
    let other_witness = fixture.cas.check_proof(
        &fixture.context,
        &[other_member, other_covered],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let joined_authorities = [
        Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        },
        Authority::FamilyCoverage {
            witness: &other_witness,
            direction: Direction::ParameterToOriginal,
        },
    ];
    let joined_nodes = [
        nodes[0].clone(),
        Form::Leaf {
            authority: 1,
            recipe: Recipe::FamilyCoverage,
            premise: other_witness.bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::ParameterToOriginal,
        },
        Form::Join {
            left: 0,
            right: 1,
            omitted: Vec::new(),
            residuals: vec![0],
            shared: vec![[0, 0]],
            direction: Direction::ParameterToOriginal,
        },
    ];
    let joined_leaves =
        checked_leaves(&fixture.cas, &question, &joined_authorities, &mut budget()?)?;
    let joined = replay_relation_with_root(
        1,
        1,
        1,
        None,
        &joined_leaves,
        &joined_nodes,
        4,
        &mut budget()?,
    )?;
    assert_eq!(joined.domains.len(), 2);
    assert_ne!(joined.domains[0], joined.domains[1]);
    assert_eq!(joined.equalities.len(), 1);
    assert_eq!(
        joined.guards,
        vec![Guard {
            predicate: 0,
            positive: true
        }]
    );
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &joined_authorities,
            &joined_nodes,
            4,
            &mut budget()?,
        )?,
        Direction::ParameterToOriginal
    );
    let one = fixture.integer(1, false)?;
    let quotient = fixture.expression(
        Operator::Div,
        &[question.variables[0].clone(), one.clone()],
        false,
    )?;
    let [guard]: [Handle; 1] = fixture
        .cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(crate::model::PredicateKind::Equal),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                binding: None,
                operands: vec![Reference::Existing(quotient), Reference::Existing(one)],
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "expected guard")?;
    let mut undefined = question;
    undefined.predicates.push(guard);
    let unproved_guard = [
        nodes[0].clone(),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive: true,
            },
            original_constraint: false,
            direction: Direction::ParameterToOriginal,
        },
    ];
    let fault = check(
        &fixture.cas,
        &undefined,
        &authorities,
        &unproved_guard,
        4,
        &mut budget()?,
    )
    .expect_err("guard division needs an original nonzero obligation");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-ambient-family-existence´
#[test]
fn ambient_family_existence() -> TestResult {
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;

    let (mut fixture, steps) = crate::testing::solve_elementary_public::identity_family(0)?;
    let Statement::Solve(statement) = &steps[1].conclusion else {
        return Err("expected family theorem".into());
    };
    let SolveStatement::FamilyCoverage(coverage) = statement.as_ref() else {
        return Err("expected family coverage".into());
    };
    let problem = crate::solving::elementary::proof::problem(
        &fixture.cas,
        &coverage.problem,
        &mut budget()?,
    )?;
    let predicate = problem.predicate.clone();
    let x = fixture.free("x")?;
    let question = member_question(&mut fixture, x, &predicate, &coverage.problem)?;
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &steps[..2],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::FamilyCoverage,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::Existence,
    }];
    let receipt = fixture.cas.check_lc_joint(
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let (root, direction, relation) = receipt.claim(&fixture.cas, &mut budget()?)?;
    assert_eq!(root, &question);
    assert_eq!(direction, Direction::Existence);
    assert_eq!(relation.values.len(), 1);
    assert_eq!(relation.domains.len(), 1);
    Ok(())
}

fn checked_identity_family(
    mut fixture: crate::testing::solve_elementary_public::Fixture,
) -> Result<
    (
        crate::testing::solve_elementary_public::Fixture,
        Handle,
        Handle,
        crate::proof_model::VerifiedWitness,
    ),
    Box<dyn std::error::Error>,
> {
    use crate::solving::{
        CertificateParameterImageCoverage, SolveCertificate, SolveSchema, SolveStatement,
        StatementFamilyCoverage, StatementFamilyMembership,
    };

    let zero = fixture.integer(0, false)?;
    let equation = fixture.equation(&zero, &zero)?;
    let problem = fixture.problem("x", &equation, &[])?;
    let family = fixture.affine(&problem, 0)?;
    let recovery = fixture.recovery(&family, 0)?;
    let certificate = CertificateParameterImageCoverage {
        problem: problem.clone(),
        family: family.clone(),
        recovery: None,
        region: fixture.region.clone(),
        membership: Vec::new(),
        recovery_proofs: Vec::new(),
        domain: Vec::new(),
        scope: Vec::new(),
    };
    let member = fixture.step(
        SolveSchema::ParameterImageCoverage,
        SolveStatement::FamilyMembership(StatementFamilyMembership {
            problem: problem.clone(),
            family: family.clone(),
            region: fixture.region.clone(),
        }),
        SolveCertificate::ParameterImageCoverage(certificate.clone()),
    );
    let mut complete = certificate;
    complete.recovery = Some(recovery.clone());
    complete.membership = vec![0];
    let mut covered = fixture.step(
        SolveSchema::ParameterImageCoverage,
        SolveStatement::FamilyCoverage(StatementFamilyCoverage {
            problem: problem.clone(),
            family,
            recovery,
            region: fixture.region.clone(),
        }),
        SolveCertificate::ParameterImageCoverage(complete),
    );
    covered.premises = vec![0];
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &[member, covered],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    Ok((fixture, problem, equation, witness))
}

/// ´test:unit:lc-joint-guarded-family-existence-refuses´
#[test]
fn guarded_family_existence_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let coefficient = fixture.free("a")?;
    let zero = fixture.integer(0, false)?;
    let guard = fixture.equation(&coefficient, &zero)?;
    let predicate = condition_predicate(&mut fixture, &guard)?;
    let region = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Region(RegionDraft {
            header: Reference::Existing(fixture.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Product {
                coordinates: fixture.coefficients.clone(),
            },
            expression: RegionExpr::GuardFalse {
                base: Reference::Existing(fixture.region.clone()),
                predicate: Reference::Existing(predicate),
            },
        }),
    )?;
    fixture.enter_region(region)?;
    let (mut fixture, problem, equation, witness) = checked_identity_family(fixture)?;
    let x = fixture.free("x")?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let form = |direction| Form::Leaf {
        authority: 0,
        recipe: Recipe::FamilyCoverage,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction,
    };
    let forward = fixture.cas.check_lc_joint(
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &[form(Direction::ParameterToOriginal)],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    assert_eq!(
        forward.claim(&fixture.cas, &mut budget()?)?.1,
        Direction::ParameterToOriginal
    );
    let fault = super::check(
        &fixture.cas,
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &[form(Direction::Existence)],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("guarded coefficient regions require a separate nonemptiness proof");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-fraction-algebra-family-existence-refuses´
#[test]
fn fraction_algebra_family_existence_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    fixture.algebra = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Solve(crate::solving::SolveDraft::CoefficientDomain(
            crate::solving::CoefficientDomainData::Fraction {
                base: Reference::Existing(fixture.algebra.clone()),
                coordinates: Reference::Existing(fixture.coefficients.clone()),
            },
        )),
    )?;
    let (mut fixture, problem, equation, witness) = checked_identity_family(fixture)?;
    let x = fixture.free("x")?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let form = |direction| Form::Leaf {
        authority: 0,
        recipe: Recipe::FamilyCoverage,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction,
    };
    let forward = fixture.cas.check_lc_joint(
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &[form(Direction::ParameterToOriginal)],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    assert_eq!(
        forward.claim(&fixture.cas, &mut budget()?)?.1,
        Direction::ParameterToOriginal
    );
    let fault = super::check(
        &fixture.cas,
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &[form(Direction::Existence)],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("a fraction algebra has no total ambient specialization theorem");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

type CheckedLiteralFreeFamily = (
    crate::testing::solve_elementary_public::Fixture,
    Handle,
    Handle,
    Handle,
    crate::proof_model::VerifiedWitness,
);

#[expect(
    clippy::too_many_lines,
    reason = "the literal-free checked family makes field and parameter-region refusals independent of fixture sorts"
)]
fn checked_literal_free_family(
    field: Field,
    guard_family: bool,
    executed_coefficients: bool,
) -> Result<CheckedLiteralFreeFamily, Box<dyn std::error::Error>> {
    use crate::solving::{
        CertificateParameterImageCoverage, Coordinate, CoordinateRole, CoordinateSpaceData,
        FamilyMapData, SolveCertificate, SolveDraft, SolveSchema, SolveStatement,
        StatementFamilyCoverage, StatementFamilyMembership, TupleData,
    };

    let mut fixture = crate::testing::solve_elementary_public::Fixture::in_field(&field)?;
    if executed_coefficients {
        let declarations = ["a", "b", "c", "t", "x", "y"]
            .into_iter()
            .map(|key| Declaration {
                key: key.into(),
                display_name: key.into(),
                sort: Sort::Value(AtomicSort::Scalar(if ["a", "b", "c"].contains(&key) {
                    Field::Real
                } else {
                    field.clone()
                })),
            })
            .collect();
        fixture.header = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Header(HeaderDraft::Core(Environment {
                field: field.clone(),
                branch: Branch::StrictReal,
                declarations,
            })),
        )?;
        fixture.coefficients = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Solve(SolveDraft::CoordinateSpace(CoordinateSpaceData {
                scalar_spaces: Vec::new(),
                header: Reference::Existing(fixture.header.clone()),
                coordinates: ["a", "b", "c"]
                    .into_iter()
                    .map(|key| Coordinate {
                        key: key.into(),
                        field: Field::Real,
                        role: CoordinateRole::Coefficient,
                    })
                    .collect(),
            })),
        )?;
        fixture.region = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::Ambient,
            }),
        )?;
        fixture.context = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Context(ContextDraft::Root {
                header: Reference::Existing(fixture.header.clone()),
                admissible: Reference::Existing(fixture.region.clone()),
                assumptions: Vec::new(),
            }),
        )?;
    }
    let x = fixture.free("x")?;
    let equation = fixture.equation(&x, &x)?;
    let problem = fixture.problem("x", &equation, &[])?;
    let original =
        crate::solving::elementary::proof::problem(&fixture.cas, &problem, &mut budget()?)?;
    let unknowns = original.unknowns.clone();
    let parameters = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Solve(SolveDraft::CoordinateSpace(CoordinateSpaceData {
            scalar_spaces: Vec::new(),
            header: Reference::Existing(fixture.header.clone()),
            coordinates: vec![Coordinate {
                key: "t".into(),
                field: field.clone(),
                role: CoordinateRole::Family,
            }],
        })),
    )?;
    let scope = vec![vec![AtomicSort::Scalar(field)]];
    let ambient_parameter_region = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Region(RegionDraft {
            header: Reference::Existing(fixture.header.clone()),
            scope: scope.clone(),
            ambient: AmbientDomain::Product {
                coordinates: parameters.clone(),
            },
            expression: RegionExpr::Ambient,
        }),
    )?;
    let parameter_region = if guard_family {
        let t = fixture.expression(Operator::Bound { depth: 0, slot: 0 }, &[], true)?;
        let predicate = crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Expression(ExpressionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: scope.clone(),
                operator: Operator::Predicate(crate::model::PredicateKind::Equal),
                sort: Sort::Value(AtomicSort::Boolean),
                operands: vec![Reference::Existing(t.clone()), Reference::Existing(t)],
                space: None,
                binding: None,
            }),
        )?;
        crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: scope.clone(),
                ambient: AmbientDomain::Product {
                    coordinates: parameters.clone(),
                },
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(ambient_parameter_region),
                    predicate: Reference::Existing(predicate),
                },
            }),
        )?
    } else {
        ambient_parameter_region
    };
    let original_region = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Region(RegionDraft {
            header: Reference::Existing(fixture.header.clone()),
            scope: scope.clone(),
            ambient: AmbientDomain::Product {
                coordinates: unknowns.clone(),
            },
            expression: RegionExpr::Ambient,
        }),
    )?;
    let bound = fixture.expression(Operator::Bound { depth: 0, slot: 0 }, &[], true)?;
    let tuple = |fixture: &mut crate::testing::solve_elementary_public::Fixture,
                 coordinates: &Handle|
     -> Result<Handle, Box<dyn std::error::Error>> {
        crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Solve(SolveDraft::Tuple(TupleData {
                header: Reference::Existing(fixture.header.clone()),
                scope: scope.clone(),
                coordinates: Reference::Existing(coordinates.clone()),
                entries: vec![Reference::Existing(bound.clone())],
            })),
        )
    };
    let forward_body = tuple(&mut fixture, &unknowns)?;
    let recovery_body = tuple(&mut fixture, &parameters)?;
    let map = |fixture: &mut crate::testing::solve_elementary_public::Fixture,
               family: &Handle,
               region: &Handle,
               target: &Handle,
               body: &Handle|
     -> Result<Handle, Box<dyn std::error::Error>> {
        crate::testing::solve_elementary_public::admit(
            &mut fixture.cas,
            &Draft::Solve(SolveDraft::FamilyMap(FamilyMapData {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                coefficients: Reference::Existing(fixture.coefficients.clone()),
                family: Reference::Existing(family.clone()),
                region: Reference::Existing(region.clone()),
                target: Reference::Existing(target.clone()),
                body: Reference::Existing(body.clone()),
            })),
        )
    };
    let family = map(
        &mut fixture,
        &parameters,
        &parameter_region,
        &unknowns,
        &forward_body,
    )?;
    let recovery = map(
        &mut fixture,
        &unknowns,
        &original_region,
        &parameters,
        &recovery_body,
    )?;
    let certificate = CertificateParameterImageCoverage {
        problem: problem.clone(),
        family: family.clone(),
        recovery: None,
        region: fixture.region.clone(),
        membership: Vec::new(),
        recovery_proofs: Vec::new(),
        domain: Vec::new(),
        scope: Vec::new(),
    };
    let member = fixture.step(
        SolveSchema::ParameterImageCoverage,
        SolveStatement::FamilyMembership(StatementFamilyMembership {
            problem: problem.clone(),
            family: family.clone(),
            region: fixture.region.clone(),
        }),
        SolveCertificate::ParameterImageCoverage(certificate.clone()),
    );
    let mut complete = certificate;
    complete.recovery = Some(recovery.clone());
    complete.membership = vec![0];
    let mut covered = fixture.step(
        SolveSchema::ParameterImageCoverage,
        SolveStatement::FamilyCoverage(StatementFamilyCoverage {
            problem: problem.clone(),
            family,
            recovery,
            region: fixture.region.clone(),
        }),
        SolveCertificate::ParameterImageCoverage(complete),
    );
    covered.premises = vec![0];
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &[member, covered],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    Ok((fixture, problem, equation, x, witness))
}

fn checked_family_existence_refusal(
    field: Field,
    guard_family: bool,
    executed_coefficients: bool,
) -> TestResult {
    let (mut fixture, problem, equation, x, witness) =
        checked_literal_free_family(field, guard_family, executed_coefficients)?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let form = |direction| Form::Leaf {
        authority: 0,
        recipe: Recipe::FamilyCoverage,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction,
    };
    let forward = fixture.cas.check_lc_joint(
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &[form(Direction::ParameterToOriginal)],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    assert_eq!(
        forward.claim(&fixture.cas, &mut budget()?)?.1,
        Direction::ParameterToOriginal
    );
    let fault = super::check(
        &fixture.cas,
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &[form(Direction::Existence)],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("a guarded or non-executed family product needs an inhabitation theorem");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-named-coefficient-family-existence-refuses´
#[test]
fn named_coefficient_family_existence_refuses() -> TestResult {
    checked_family_existence_refusal(Field::Named("K".into()), false, false)
}

/// ´test:unit:lc-joint-named-family-only-existence-refuses´
#[test]
fn named_family_only_existence_refuses() -> TestResult {
    // Real coefficients and a Named family/unknown pair admit the checked
    // identity theorem; only the family's product lacks an inhabitation theorem.
    checked_family_existence_refusal(Field::Named("K".into()), false, true)
}

/// ´test:unit:lc-joint-positive-characteristic-family-existence-refuses´
#[test]
fn positive_characteristic_family_existence_refuses() -> TestResult {
    checked_family_existence_refusal(Field::PositiveCharacteristic(5), false, true)
}

/// ´test:unit:lc-joint-guarded-parameter-family-existence-refuses´
#[test]
fn guarded_parameter_family_existence_refuses() -> TestResult {
    checked_family_existence_refusal(Field::Real, true, false)
}

/// ´test:unit:lc-joint-guarded-family-witnessed-existence´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the same checked witnesses exercise the accepted combination and each refusal"
)]
fn guarded_family_witnessed_existence() -> TestResult {
    let (mut fixture, problem, equation, x, family_witness) =
        checked_literal_free_family(Field::Real, true, false)?;
    let a = fixture.free("a")?;
    let member = fixture.member(&problem, &a)?;
    let member_witness = fixture.cas.check_proof(
        &fixture.context,
        &[member],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let leaves = |family_direction| {
        [
            Form::Leaf {
                authority: 0,
                recipe: Recipe::SolveMembership,
                premise: member_witness.bytes.clone(),
                variables: vec![0],
                constraints: vec![0],
                direction: Direction::Existence,
            },
            Form::Leaf {
                authority: 1,
                recipe: Recipe::FamilyCoverage,
                premise: family_witness.bytes.clone(),
                variables: vec![0],
                constraints: vec![0],
                direction: family_direction,
            },
        ]
    };
    let authorities = |family_direction| {
        [
            Authority::SolveMembership {
                witness: &member_witness,
                direction: Direction::Existence,
            },
            Authority::FamilyCoverage {
                witness: &family_witness,
                direction: family_direction,
            },
        ]
    };
    let join = |omitted, residuals, shared| Form::Join {
        left: 0,
        right: 1,
        omitted,
        residuals,
        shared,
        direction: Direction::Existence,
    };
    let mut forms = leaves(Direction::ReverseRecovery).to_vec();
    forms.push(join(Vec::new(), Vec::new(), Vec::new()));
    let receipt = fixture.cas.check_lc_joint(
        &question,
        &authorities(Direction::ReverseRecovery),
        &forms,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let (root, direction, relation) = receipt.claim(&fixture.cas, &mut budget()?)?;
    assert_eq!(root, &question);
    assert_eq!(direction, Direction::Existence);
    assert_eq!(relation.domains.len(), 1);
    assert_eq!(relation.values.len(), 1);
    let FamilyDomain::Checked { region, .. } = &relation.domains[0] else {
        return Err("expected checked family domain".into());
    };
    let retained = fixture
        .cas
        .state
        .region(fixture.cas.checked(region, &mut budget()?)?, &mut budget()?)?;
    assert!(matches!(retained.expression, RegionExpr::GuardTrue { .. }));

    let forward = leaves(Direction::ParameterToOriginal);
    assert_eq!(
        super::check(
            &fixture.cas,
            &question,
            &authorities(Direction::ParameterToOriginal),
            &forward[1..],
            1,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    let mut member_forward = leaves(Direction::ReverseRecovery).to_vec();
    member_forward[0] = Form::Leaf {
        authority: 0,
        recipe: Recipe::SolveMembership,
        premise: member_witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::ParameterToOriginal,
    };
    let member_forward_authorities = [
        Authority::SolveMembership {
            witness: &member_witness,
            direction: Direction::ParameterToOriginal,
        },
        Authority::FamilyCoverage {
            witness: &family_witness,
            direction: Direction::ReverseRecovery,
        },
    ];
    assert_eq!(
        super::check(
            &fixture.cas,
            &question,
            &member_forward_authorities,
            &member_forward[..1],
            1,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    member_forward.push(join(Vec::new(), Vec::new(), Vec::new()));
    let fault = super::check(
        &fixture.cas,
        &question,
        &member_forward_authorities,
        &member_forward,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("member reconstruction alone cannot inhabit the coefficient product");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut forward_only = forward.to_vec();
    forward_only.push(join(Vec::new(), Vec::new(), Vec::new()));
    let fault = super::check(
        &fixture.cas,
        &question,
        &authorities(Direction::ParameterToOriginal),
        &forward_only,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("forward family membership cannot inhabit its guarded domain");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut unproved_residual = leaves(Direction::ReverseRecovery).to_vec();
    unproved_residual.push(join(Vec::new(), vec![0], Vec::new()));
    let fault = super::check(
        &fixture.cas,
        &question,
        &authorities(Direction::ReverseRecovery),
        &unproved_residual,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("a new residual needs its own original proof");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut duplicated_original = leaves(Direction::ReverseRecovery).to_vec();
    duplicated_original.push(join(vec![0], Vec::new(), Vec::new()));
    let fault = super::check(
        &fixture.cas,
        &question,
        &authorities(Direction::ReverseRecovery),
        &duplicated_original,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("a complete root leaves no omitted original coordinate");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut unproved_agreement = leaves(Direction::ReverseRecovery).to_vec();
    unproved_agreement.push(join(Vec::new(), Vec::new(), vec![[0, 0]]));
    let fault = super::check(
        &fixture.cas,
        &question,
        &authorities(Direction::ReverseRecovery),
        &unproved_agreement,
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("recovery of one original tuple needs no invented agreement");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-assumed-family-existence-refuses´
#[test]
fn assumed_family_existence_refuses() -> TestResult {
    let mut fixture = crate::testing::solve_elementary_public::Fixture::new()?;
    let a = fixture.free("a")?;
    let zero = fixture.integer(0, false)?;
    let condition = fixture.equation(&a, &zero)?;
    fixture.context = crate::testing::solve_elementary_public::admit(
        &mut fixture.cas,
        &Draft::Context(ContextDraft::Root {
            header: Reference::Existing(fixture.header.clone()),
            admissible: Reference::Existing(fixture.region.clone()),
            assumptions: vec![crate::graph::AssumptionDraft {
                key: "given".into(),
                condition: Reference::Existing(condition),
            }],
        }),
    )?;
    let (mut fixture, problem, equation, witness) = checked_identity_family(fixture)?;
    let x = fixture.free("x")?;
    let question = member_question(&mut fixture, x, &equation, &problem)?;
    let fault = super::check(
        &fixture.cas,
        &question,
        &[Authority::FamilyCoverage {
            witness: &witness,
            direction: Direction::Existence,
        }],
        &[Form::Leaf {
            authority: 0,
            recipe: Recipe::FamilyCoverage,
            premise: witness.bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::Existence,
        }],
        1,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("an assumed root does not supply an unconditional point");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-solve-transport-expected-embedding´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one checked theorem exercises each direction and the expected-root refusals"
)]
fn solve_transport_expected_embedding() -> TestResult {
    use crate::graph::Vertex;
    use crate::proof_model::Statement;
    use crate::solving::SolveStatement;
    let (mut fixture, step) = crate::testing::solve_elementary_public::translation(-1)?;
    let Statement::Solve(statement) = &step.conclusion else {
        return Err("expected solve theorem".into());
    };
    let SolveStatement::Equivalent(equivalence) = statement.as_ref() else {
        return Err("expected transport theorem".into());
    };
    let source = equivalence.source.clone();
    let target = equivalence.target.clone();
    let backward = equivalence.backward.clone();
    let problem =
        crate::solving::elementary::proof::problem(&fixture.cas, &source, &mut budget()?)?;
    let domain = problem.domain.clone();
    let Vertex::Condition(condition) = fixture.cas.state.node(
        fixture.cas.checked(&problem.predicate, &mut budget()?)?,
        &mut budget()?,
    )?
    else {
        return Err("expected original condition".into());
    };
    let arguments: Vec<_> = condition
        .arguments
        .iter()
        .map(|id| fixture.cas.handle(*id))
        .collect();
    let kind = condition.kind.clone();
    let [predicate]: [Handle; 1] = fixture
        .cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(kind),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                binding: None,
                operands: arguments.into_iter().map(Reference::Existing).collect(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "expected Boolean predicate")?;
    let variable = fixture.free("x")?;
    let other_variable = fixture.free("y")?;
    let question = original::Question {
        context: fixture.context.clone(),
        variables: vec![variable.clone()],
        constraints: vec![predicate.clone()],
        predicates: vec![predicate],
        denominators: Vec::new(),
        queries: vec![variable],
        solve_problem: Some(source),
        solve_domain: Some(domain),
    };
    let witness = fixture.cas.check_proof(
        &fixture.context,
        &[step],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let nodes = [Form::Leaf {
        authority: 0,
        recipe: Recipe::SolveTransport,
        premise: witness.bytes.clone(),
        variables: vec![0],
        constraints: vec![0],
        direction: Direction::ParameterToOriginal,
    }];
    let checked = super::checked_leaves(
        &fixture.cas,
        &question,
        &[Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    let retained = replay_relation(
        1,
        1,
        1,
        &checked,
        &nodes,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )?;
    assert_eq!(retained.values.len(), 1);
    assert_eq!(retained.values[0].original, 0);
    assert_eq!(retained.domains.len(), 1);
    let FamilyDomain::Checked {
        problem: parameter_problem,
        family,
        ..
    } = &retained.domains[0]
    else {
        return Err("expected checked family binder".into());
    };
    assert_eq!(parameter_problem, &target);
    let target_problem =
        crate::solving::elementary::proof::problem(&fixture.cas, &target, &mut budget()?)?;
    let Vertex::Condition(target_condition) = fixture.cas.state.node(
        fixture
            .cas
            .checked(&target_problem.predicate, &mut budget()?)?,
        &mut budget()?,
    )?
    else {
        return Err("expected parameter-side condition".into());
    };
    assert_ne!(target_condition.arguments[0], target_condition.arguments[1]);
    let reconstruction =
        crate::solving::elementary::proof::family(&fixture.cas, &backward, &mut budget()?)?;
    assert_eq!(family, &reconstruction.family);
    let mut second_leaf = nodes[0].clone();
    if let Form::Leaf { authority, .. } = &mut second_leaf {
        *authority = 1;
    }
    let joined_nodes = [
        nodes[0].clone(),
        second_leaf,
        Form::Join {
            left: 0,
            right: 1,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: vec![[0, 0]],
            direction: Direction::ParameterToOriginal,
        },
    ];
    let joined_authorities = [
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        },
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        },
    ];
    let mut joined_leaves =
        checked_leaves(&fixture.cas, &question, &joined_authorities, &mut budget()?)?;
    let joined = replay_relation_with_root(
        1,
        1,
        1,
        None,
        &joined_leaves,
        &joined_nodes,
        4,
        &mut budget()?,
    )?;
    assert_eq!(joined.domains.len(), 2);
    assert_eq!(joined.values.len(), 2);
    assert_eq!(joined.equalities.len(), 1);
    assert_eq!(joined.equalities[0][0].family, 0);
    assert_eq!(joined.equalities[0][1].family, 1);
    assert_eq!(
        joined.equalities[0][0].expression,
        joined.equalities[0][1].expression
    );
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &joined_authorities,
            &joined_nodes,
            4,
            &mut budget()?
        )?,
        Direction::ParameterToOriginal
    );
    joined_leaves[1].values[0].family = 2;
    let fault = replay_relation_with_root(
        1,
        1,
        1,
        None,
        &joined_leaves,
        &joined_nodes,
        4,
        &mut budget()?,
    )
    .expect_err("shared reconstruction must stay within its checked binder");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let reverse_authorities = [
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ReverseRecovery,
        },
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ReverseRecovery,
        },
    ];
    let mut reverse_nodes = joined_nodes;
    for form in &mut reverse_nodes {
        match form {
            Form::Leaf { direction, .. } | Form::Join { direction, .. } => {
                *direction = Direction::ReverseRecovery;
            }
            _ => return Err("unexpected reverse form".into()),
        }
    }
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &reverse_authorities,
            &reverse_nodes,
            4,
            &mut budget()?
        )?,
        Direction::ReverseRecovery
    );
    let mut conditional_question = question.clone();
    conditional_question
        .predicates
        .push(question.predicates[0].clone());
    let conditional_nodes = [
        nodes[0].clone(),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive: true,
            },
            original_constraint: false,
            direction: Direction::ParameterToOriginal,
        },
    ];
    let conditional_authority = [Authority::SolveTransport {
        witness: &witness,
        direction: Direction::ParameterToOriginal,
    }];
    assert_eq!(
        check(
            &fixture.cas,
            &conditional_question,
            &conditional_authority,
            &conditional_nodes,
            4,
            &mut budget()?,
        )?,
        Direction::ParameterToOriginal
    );
    let conditional_leaves = checked_leaves(
        &fixture.cas,
        &conditional_question,
        &conditional_authority,
        &mut budget()?,
    )?;
    let conditional = replay_relation(
        1,
        1,
        2,
        &conditional_leaves,
        &conditional_nodes,
        4,
        &mut budget()?,
    )?;
    assert_eq!(
        conditional.guards,
        vec![Guard {
            predicate: 1,
            positive: true
        }]
    );
    assert_eq!(
        conditional.values[0].expression,
        retained.values[0].expression
    );
    let [alien_predicate]: [Handle; 1] = fixture
        .cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(crate::model::PredicateKind::Equal),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                binding: None,
                operands: vec![
                    Reference::Existing(other_variable.clone()),
                    Reference::Existing(other_variable.clone()),
                ],
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "expected Boolean predicate")?;
    let mut alien_question = conditional_question.clone();
    alien_question.predicates[1] = alien_predicate;
    let fault = check(
        &fixture.cas,
        &alien_question,
        &conditional_authority,
        &conditional_nodes,
        4,
        &mut budget()?,
    )
    .expect_err("predicate on an absent original coordinate has no pullback");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut reverse_leaf = nodes[0].clone();
    if let Form::Leaf { direction, .. } = &mut reverse_leaf {
        *direction = Direction::ReverseRecovery;
    }
    let reverse_optional = [
        reverse_leaf,
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 1,
                positive: true,
            },
            original_constraint: false,
            direction: Direction::ReverseRecovery,
        },
    ];
    let fault = check(
        &fixture.cas,
        &conditional_question,
        &[Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ReverseRecovery,
        }],
        &reverse_optional,
        4,
        &mut budget()?,
    )
    .expect_err("conditional guard cannot establish reverse coverage of the whole root");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &[Authority::SolveTransport {
                witness: &witness,
                direction: Direction::ParameterToOriginal,
            }],
            &nodes,
            4,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    let general = [
        Form::Leaf {
            authority: 0,
            recipe: Recipe::SolveTransport,
            premise: witness.bytes.clone(),
            variables: vec![0],
            constraints: vec![0],
            direction: Direction::OriginalToCover,
        },
        Form::ChangeOfCoordinates {
            child: 0,
            forward: Vec::new(),
            reverse: Vec::new(),
            theorem: Some(1),
            direction: Direction::ParameterToOriginal,
        },
    ];
    let directions = [
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::OriginalToCover,
        },
        Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        },
    ];
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &directions,
            &general,
            4,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    let mut forward_only = general.clone();
    if let Form::ChangeOfCoordinates { theorem, .. } = &mut forward_only[1] {
        *theorem = Some(0);
    }
    let fault = check(
        &fixture.cas,
        &question,
        &directions,
        &forward_only,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("forward-only theorem slot cannot prove reconstruction");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let guarded_change = [
        general[0].clone(),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: true,
            },
            original_constraint: true,
            direction: Direction::OriginalToCover,
        },
        Form::ChangeOfCoordinates {
            child: 1,
            forward: Vec::new(),
            reverse: Vec::new(),
            theorem: Some(1),
            direction: Direction::ParameterToOriginal,
        },
    ];
    let fault = check(
        &fixture.cas,
        &question,
        &directions,
        &guarded_change,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("unproved branch transport cannot inherit a whole-root converse");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let restricted = [
        nodes[0].clone(),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: true,
            },
            original_constraint: true,
            direction: Direction::ParameterToOriginal,
        },
    ];
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &[Authority::SolveTransport {
                witness: &witness,
                direction: Direction::ParameterToOriginal,
            }],
            &restricted,
            4,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    let coordinates = [
        nodes[0].clone(),
        Form::ChangeOfCoordinates {
            child: 0,
            forward: vec![0],
            reverse: vec![0],
            theorem: None,
            direction: Direction::ParameterToOriginal,
        },
    ];
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &[Authority::SolveTransport {
                witness: &witness,
                direction: Direction::ParameterToOriginal,
            }],
            &coordinates,
            4,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    let union = [
        nodes[0].clone(),
        Form::CoveredUnion {
            children: vec![0],
            coverage: None,
            direction: Direction::ParameterToOriginal,
        },
    ];
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &[Authority::SolveTransport {
                witness: &witness,
                direction: Direction::ParameterToOriginal,
            }],
            &union,
            4,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ParameterToOriginal
    );
    let mut reverse = nodes.clone();
    let Form::Leaf { direction, .. } = &mut reverse[0] else {
        return Err("expected checked leaf".into());
    };
    *direction = Direction::ReverseRecovery;
    assert_eq!(
        check(
            &fixture.cas,
            &question,
            &[Authority::SolveTransport {
                witness: &witness,
                direction: Direction::ReverseRecovery,
            }],
            &reverse,
            4,
            &mut Budget::new(Limits::blind_cubic())?,
        )?,
        Direction::ReverseRecovery
    );
    let mut wrong = question.clone();
    wrong.solve_domain = Some(target);
    let fault = check(
        &fixture.cas,
        &wrong,
        &[Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &nodes,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("wrong expected domain cannot inherit the theorem");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut wrong_query = wrong;
    wrong_query.solve_domain = question.solve_domain;
    wrong_query.queries = vec![other_variable];
    let fault = check(
        &fixture.cas,
        &wrong_query,
        &[Authority::SolveTransport {
            witness: &witness,
            direction: Direction::ParameterToOriginal,
        }],
        &nodes,
        4,
        &mut Budget::new(Limits::blind_cubic())?,
    )
    .expect_err("unrelated original query cannot inherit the theorem");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// Round-trip every form and refuse corrupt fields before typed replay.
/// ´test:unit:lc-joint-wire-forms-and-frames´
#[test]
fn joint_wire_forms_and_frames() -> TestResult {
    let direction = Direction::OriginalToCover;
    let forms = [
        leaf(0, &[0], &[0], direction),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: true,
            },
            original_constraint: false,
            direction,
        },
        Form::ChangeOfCoordinates {
            child: 1,
            forward: vec![0],
            reverse: vec![0],
            theorem: Some(0),
            direction,
        },
        Form::CoveredUnion {
            children: Vec::new(),
            coverage: None,
            direction,
        },
        Form::Join {
            left: 0,
            right: 2,
            omitted: Vec::new(),
            residuals: vec![1],
            shared: vec![[0, 0]],
            direction,
        },
    ];
    let bytes = wire::encode(&[], &forms, &mut budget()?)?;
    let decoded = wire::decode(&bytes, &[], &mut budget()?)?;
    assert_eq!(decoded, forms);
    assert_eq!(wire::encode(&[], &decoded, &mut budget()?)?, bytes);
    for end in 0..bytes.len() {
        assert!(wire::decode(&bytes[..end], &[], &mut budget()?).is_err());
    }
    for (form, offset) in [(0, 0), (0, 5), (1, 9), (1, 10), (2, 21), (3, 5), (3, 6)] {
        let mut bad = wire::encode(&[], &forms[form..=form], &mut budget()?)?;
        bad[16 + offset] = 255;
        assert!(wire::decode(&bad, &[], &mut budget()?).is_err());
    }
    for (form, offset, kind) in [
        (0, 6, BudgetKind::WitnessBytes),
        (0, 32, BudgetKind::MatrixEntries),
        (4, 21, BudgetKind::MatrixEntries),
    ] {
        let mut bad = wire::encode(&[], &forms[form..=form], &mut budget()?)?;
        bad[16 + offset..20 + offset].copy_from_slice(&u32::MAX.to_le_bytes());
        let fault = wire::decode(&bad, &[], &mut budget()?).expect_err("oversized field");
        assert!(matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind));
    }
    let mut extra = bytes;
    extra.push(0);
    assert!(wire::decode(&extra, &[], &mut budget()?).is_err());
    Ok(())
}

/// Admission pays only the reached prefix, including all declared form slots.
/// ´test:unit:lc-joint-wire-admission-order´
#[test]
fn joint_wire_admission_order() -> TestResult {
    let forms = [Form::CoveredUnion {
        children: Vec::new(),
        coverage: None,
        direction: Direction::OriginalToCover,
    }];
    let bytes = wire::encode(&[], &forms, &mut budget()?)?;
    assert_eq!(bytes.len(), 23);
    let width = u64::try_from(size_of::<Form>())?;
    let run = |input: &[u8], limits: Limits| {
        let mut caller = Budget::new(limits)?;
        caller.work(7, super::AT)?;
        let result = wire::decode(input, &[], &mut caller).map_err(|fault| fault.kind);
        Ok::<_, Fault>((result, caller.usage().work, caller.usage().condition_steps))
    };
    let exact = Limits {
        staged_payload_bytes: width,
        work: 31,
        witness_bytes: 23,
        ..Limits::default()
    };
    let mut malformed = bytes.clone();
    malformed[16] = 255;
    let mut oversized = bytes.clone();
    oversized[12..16].copy_from_slice(&u32::MAX.to_le_bytes());
    let refuse = |kind, limit, needed| Fault::exhausted(kind, limit, needed, super::AT).kind;
    let storage = Limits {
        staged_payload_bytes: width - 1,
        work: 23,
        ..exact
    };
    for (input, limits, expected, spent) in [
        (&bytes[..], exact.clone(), Ok(forms.to_vec()), 31),
        (
            &bytes,
            Limits {
                witness_bytes: 22,
                ..exact
            },
            Err(refuse(BudgetKind::WitnessBytes, 22, 23)),
            7,
        ),
        (
            &oversized,
            Limits {
                proof_nodes: 1,
                ..storage
            },
            Err(refuse(BudgetKind::ProofNodes, 1, u64::from(u32::MAX))),
            23,
        ),
        (
            &bytes[..22],
            storage.clone(),
            Err(crate::wire_read::invalid().kind),
            23,
        ),
        (
            &bytes,
            storage,
            Err(refuse(BudgetKind::StagedPayloadBytes, width - 1, width)),
            23,
        ),
        (
            &bytes,
            Limits { work: 23, ..exact },
            Err(refuse(BudgetKind::Work, 23, 24)),
            23,
        ),
        (&malformed, exact, Err(super::invalid().kind), 25),
    ] {
        let (observed, _) =
            crate::testing::work_trace::observed(1024, || run(input, limits.clone()));
        let plain = crate::testing::work_trace::without_observation(|| run(input, limits))?;
        assert_eq!(observed?, plain);
        assert_eq!(plain.0, expected);
        assert_eq!(plain.1, spent);
    }
    Ok(())
}

/// A short certificate keeps caller spend and permits another decode on the same ledger.
/// ´test:unit:lc-joint-wire-certificate-retry´
#[test]
fn joint_wire_certificate_retry() -> TestResult {
    let forms = [leaf(0, &[0], &[0], Direction::OriginalToCover)];
    let bytes = wire::encode(&[], &forms, &mut budget()?)?;
    let mut caller = budget()?;
    caller.work(7, super::AT)?;
    assert!(wire::decode(&bytes[..30], &[], &mut caller).is_err());
    assert_eq!(caller.usage().work, 34);
    assert_eq!(wire::decode(&bytes, &[], &mut caller)?, forms);
    assert_eq!(caller.usage().work, 34 + 65 + 31);
    let width = u64::try_from(size_of::<Form>())?;
    for staged_payload_bytes in [width + 29, width + 30] {
        let mut bounded = Budget::new(Limits {
            staged_payload_bytes,
            ..Limits::default()
        })?;
        bounded.work(7, super::AT)?;
        let decoded = wire::decode(&bytes, &[], &mut bounded);
        if staged_payload_bytes == width + 30 {
            assert_eq!(decoded?, forms);
        } else {
            assert!(decoded.is_err_and(|fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                }
            )));
            // The final index count is paid before checking its four staged bytes.
            assert_eq!(bounded.usage().work, 94);
        }
    }
    Ok(())
}

/// ´test:unit:lc-joint-original-scope-and-wire´
#[test]
fn original_scope_and_wire() -> TestResult {
    let (cas, question) = original_fixture()?;
    original::authenticate(&cas, &question, &mut budget()?)?;
    let scope = wire::scope(&cas, &question, &mut budget()?)?;
    let forms = [leaf(0, &[0], &[0], Direction::OriginalToCover)];
    let encoded = wire::encode(&scope, &forms, &mut budget()?)?;
    assert_eq!(encoded.len(), 1036);
    for work in [1073, 1074] {
        let mut caller = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        caller.work(7, super::AT)?;
        let result = wire::decode(&encoded, &scope, &mut caller);
        if work == 1074 {
            assert_eq!(result?, forms);
        } else {
            assert!(result.is_err_and(|fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            )));
        }
        assert_eq!(caller.usage().work, work);
    }
    let mut wrong = question;
    wrong.variables[0] = wrong.constraints[0].clone();
    let fault = original::authenticate(&cas, &wrong, &mut budget()?)
        .expect_err("Boolean cannot be an original coordinate");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let mut bytes = encoded;
    bytes[0] ^= 1;
    let fault = wire::decode(&bytes, &scope, &mut budget()?).expect_err("wrong wire category");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-leaf-direction-authority´
#[test]
fn self_asserted_leaf_direction_refuses() -> TestResult {
    let leaves = [authority(&[0], &[0], Direction::OriginalToCover)];
    let claimed = [leaf(0, &[0], &[0], Direction::ParameterToOriginal)];
    refusal(&claimed, &leaves, 1, 1, 1)
}

/// ´test:unit:lc-joint-leaf-premise-closure´
#[test]
fn altered_child_premise_refuses() -> TestResult {
    let leaves = [authority(&[0], &[0], Direction::OriginalToCover)];
    let mut claimed = [leaf(0, &[0], &[0], Direction::OriginalToCover)];
    let Form::Leaf { premise, .. } = &mut claimed[0] else {
        return Err("leaf fixture".into());
    };
    premise[0] ^= 1;
    refusal(&claimed, &leaves, 1, 1, 1)
}

/// ´test:unit:lc-joint-reverse-recovery-authority´
#[test]
fn missing_reverse_recovery_refuses() -> TestResult {
    let leaves = [authority(&[0], &[0], Direction::OriginalToCover)];
    let forms = [
        leaf(0, &[0], &[0], Direction::OriginalToCover),
        Form::ChangeOfCoordinates {
            child: 0,
            forward: vec![0],
            reverse: vec![0],
            theorem: None,
            direction: Direction::ReverseRecovery,
        },
    ];
    refusal(&forms, &leaves, 1, 1, 1)
}

/// ´test:unit:lc-joint-expected-root-scope´
#[test]
fn producer_root_mismatch_refuses() -> TestResult {
    let (cas, question) = original_fixture()?;
    let expected = wire::scope(&cas, &question, &mut budget()?)?;
    let forms = [leaf(0, &[0], &[0], Direction::OriginalToCover)];
    let proposal = wire::encode(&expected, &forms, &mut budget()?)?;
    let mut different = question;
    different.queries[0] = different.constraints[0].clone();
    let rebuilt = wire::scope(&cas, &different, &mut budget()?)?;
    let fault = wire::decode(&proposal, &rebuilt, &mut budget()?)
        .expect_err("producer root scope cannot replace expected original");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-outer-join-converse´
#[test]
fn outer_join_cannot_claim_exact() -> TestResult {
    let leaves = [
        authority(&[0], &[0], Direction::OriginalToCover),
        authority(&[1], &[], Direction::OriginalToCover),
    ];
    let forms = [
        leaf(0, &[0], &[0], Direction::OriginalToCover),
        leaf(1, &[1], &[], Direction::OriginalToCover),
        Form::Join {
            left: 0,
            right: 1,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: Vec::new(),
            direction: Direction::ParameterToOriginal,
        },
    ];
    refusal(&forms, &leaves, 2, 1, 1)
}

/// ´test:unit:lc-joint-shared-coordinate-agreement´
#[test]
fn join_shared_coordinate_agreement() -> TestResult {
    let leaves = [
        authority(&[0, 1], &[0], Direction::OriginalToCover),
        authority(&[1, 2], &[1], Direction::OriginalToCover),
    ];
    let mut forms = vec![
        leaf(0, &[0, 1], &[0], Direction::OriginalToCover),
        Form::ChangeOfCoordinates {
            child: 0,
            forward: vec![1, 0],
            reverse: vec![1, 0],
            theorem: None,
            direction: Direction::OriginalToCover,
        },
        leaf(1, &[1, 2], &[1], Direction::OriginalToCover),
        Form::Join {
            left: 1,
            right: 2,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: vec![[0, 0]],
            direction: Direction::OriginalToCover,
        },
    ];
    assert_eq!(
        replay(3, 2, 2, &leaves, &forms, 16, &mut budget()?)?,
        Direction::OriginalToCover
    );
    let joined = replay_relation(3, 2, 2, &leaves, &forms, 16, &mut budget()?)?;
    assert_eq!(joined.parameter_map, [1, 0, 1, 2]);
    assert_eq!(joined.agreements, [[0, 2]]);
    forms[3] = Form::Join {
        left: 1,
        right: 2,
        omitted: Vec::new(),
        residuals: Vec::new(),
        shared: Vec::new(),
        direction: Direction::OriginalToCover,
    };
    refusal(&forms, &leaves, 3, 2, 2)?;
    Ok(())
}

/// ´test:unit:lc-joint-agreement-coordinate-transport´
#[test]
fn join_agreement_survives_coordinates() -> TestResult {
    let leaves = [
        authority(&[0, 1], &[0], Direction::OriginalToCover),
        authority(&[1, 2], &[1], Direction::OriginalToCover),
    ];
    let forms = [
        leaf(0, &[0, 1], &[0], Direction::OriginalToCover),
        leaf(1, &[1, 2], &[1], Direction::OriginalToCover),
        Form::Join {
            left: 0,
            right: 1,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: vec![[1, 0]],
            direction: Direction::OriginalToCover,
        },
        Form::ChangeOfCoordinates {
            child: 2,
            forward: vec![0, 1, 3, 2],
            reverse: vec![0, 1, 3, 2],
            theorem: None,
            direction: Direction::OriginalToCover,
        },
    ];
    let relation = replay_relation(3, 2, 2, &leaves, &forms, 16, &mut budget()?)?;
    assert_eq!(relation.parameter_map, [0, 1, 2, 1]);
    assert_eq!(relation.agreements, [[1, 3]]);
    Ok(())
}

/// ´test:unit:lc-joint-reused-child-tuple-limit´
#[test]
fn reused_child_tuple_limit_refuses() -> TestResult {
    let leaves = [authority(&[0], &[], Direction::OriginalToCover)];
    let mut forms = vec![leaf(0, &[0], &[], Direction::OriginalToCover)];
    for left in 0..4 {
        forms.push(Form::Join {
            left,
            right: 0,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: vec![[0, 0]],
            direction: Direction::OriginalToCover,
        });
    }
    let limits = Limits {
        matrix_entries: 4,
        ..Limits::default()
    };
    let fault = replay(1, 0, 0, &leaves, &forms, 16, &mut Budget::new(limits)?)
        .expect_err("the fifth retained parameter must refuse before replay");
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::MatrixEntries,
            needed: 5,
            ..
        }
    ));
    Ok(())
}

/// ´test:unit:lc-joint-marginal-existence-refusal´
#[test]
fn marginal_existence_cannot_join() -> TestResult {
    let leaves = [
        authority(&[0, 1], &[0], Direction::Existence),
        authority(&[1, 2], &[1], Direction::Existence),
    ];
    let forms = [
        leaf(0, &[0, 1], &[0], Direction::Existence),
        leaf(1, &[1, 2], &[1], Direction::Existence),
        Form::Join {
            left: 0,
            right: 1,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: vec![[1, 0]],
            direction: Direction::Existence,
        },
    ];
    refusal(&forms, &leaves, 3, 2, 2)
}

/// Synthetic authority records are used only to test refusal before publication.
/// ´test:unit:lc-joint-unproved-converse-forms-refuse´
#[test]
fn unproved_converse_forms_refuse() -> TestResult {
    let converse = Direction::ParameterToOriginal;
    let leaves = [authority(&[0], &[], converse)];
    let restricted = [
        leaf(0, &[0], &[], converse),
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: true,
            },
            original_constraint: false,
            direction: converse,
        },
        Form::Restriction {
            child: 0,
            guard: Guard {
                predicate: 0,
                positive: false,
            },
            original_constraint: false,
            direction: converse,
        },
        Form::CoveredUnion {
            children: vec![1, 2],
            coverage: None,
            direction: converse,
        },
    ];
    refusal(&restricted, &leaves, 1, 0, 1)?;

    let coordinate_leaves = [authority(&[0, 1], &[], converse)];
    let permuted = [
        leaf(0, &[0, 1], &[], converse),
        Form::ChangeOfCoordinates {
            child: 0,
            forward: vec![1, 0],
            reverse: vec![1, 0],
            theorem: None,
            direction: converse,
        },
    ];
    refusal(&permuted, &coordinate_leaves, 2, 0, 0)?;

    let joined = [
        leaf(0, &[0], &[], converse),
        Form::Join {
            left: 0,
            right: 0,
            omitted: Vec::new(),
            residuals: Vec::new(),
            shared: vec![[0, 0]],
            direction: converse,
        },
    ];
    refusal(&joined, &leaves, 1, 0, 0)
}

/// Admit one source theorem with its original root and no substituted marginal authority.
#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs one complete original graph and both checked receipts"
)]
fn checked_source_fixture()
-> Result<(Cas, original::Question, lc_source_substitution::Receipt), Box<dyn std::error::Error>> {
    fn term(
        cas: &mut Cas,
        header: &Handle,
        operator: Operator,
        operands: &[Handle],
    ) -> Result<Handle, Box<dyn std::error::Error>> {
        let [term]: [Handle; 1] = cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    operator,
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    binding: None,
                    operands: operands.iter().cloned().map(Reference::Existing).collect(),
                })],
                &mut budget()?,
            )?
            .try_into()
            .map_err(|_| "one original term")?;
        Ok(term)
    }
    let names = ["l", "c", "pl", "pu", "tl", "tu", "al", "au"];
    let mut environment = Environment::default();
    for name in names {
        environment.declarations.push(Declaration {
            key: name.into(),
            display_name: name.into(),
            sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
        });
    }
    let mut cas = Cas::new(Limits::default())?;
    let [header, region]: [Handle; 2] = cas
        .admit(
            &[
                Draft::Header(HeaderDraft::Core(environment)),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
            ],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "root header")?;
    let [context]: [Handle; 1] = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(region),
                assumptions: Vec::new(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "root context")?;
    let mut values = Vec::new();
    for name in names {
        values.push(term(&mut cas, &header, Operator::Free(name.into()), &[])?);
    }
    let variables = values[..2].to_vec();
    let endpoints: [Handle; 6] = values[2..].to_vec().try_into().map_err(|_| "endpoints")?;
    let product = term(&mut cas, &header, Operator::Mul, &variables)?;
    let half = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(1, 2, &mut budget()?)?),
        &[],
    )?;
    let root = term(
        &mut cas,
        &header,
        Operator::GeneralPower(Branch::StrictReal),
        &[product.clone(), half],
    )?;
    let one = term(&mut cas, &header, Operator::Rational(Rational::one()), &[])?;
    let reciprocal = term(&mut cas, &header, Operator::Div, &[one, root.clone()])?;
    let square = term(
        &mut cas,
        &header,
        Operator::Mul,
        &[root.clone(), root.clone()],
    )?;
    let reverse = term(&mut cas, &header, Operator::Sub, &[square, product.clone()])?;
    let targets = [product, root, reciprocal, reverse];
    let root_request = lc_root::Request {
        context: context.clone(),
        inputs: variables.clone(),
        constraints: Vec::new(),
        positions: [0, 1],
        endpoints,
        targets: targets.clone(),
        arithmetic: 1,
    };
    let root_receipt = cas.construct_lc_root(&root_request, &mut budget()?)?;
    let source_request = lc_source_substitution::Request {
        root: root_request,
        context: context.clone(),
        sources: variables.clone(),
        constraints: Vec::new(),
        substitution: variables.clone(),
        targets: targets.clone(),
        tag: lc_source_substitution::Tag::Box,
        revision: 1,
    };
    let source_receipt =
        cas.construct_lc_source_substitution(&source_request, &root_receipt, &mut budget()?)?;
    Ok((
        cas,
        original::Question {
            context,
            variables,
            constraints: Vec::new(),
            predicates: Vec::new(),
            denominators: Vec::new(),
            queries: targets.to_vec(),
            solve_problem: None,
            solve_domain: None,
        },
        source_receipt,
    ))
}

/// ´test:unit:lc-joint-checked-source-authority´
#[test]
fn checked_source_only_supplies_forward_coverage() -> TestResult {
    let (cas, question, receipt) = checked_source_fixture()?;
    let premise = receipt
        .certificate(&cas, &mut budget()?)?
        .to_bytes(&mut budget()?)?;
    let mut forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::SourceSubstitution,
        premise,
        variables: vec![0, 1],
        constraints: Vec::new(),
        direction: Direction::OriginalToCover,
    }];
    let authorities = [Authority::SourceSubstitution(&receipt)];
    assert_eq!(
        check(&cas, &question, &authorities, &forms, 16, &mut budget()?)?,
        Direction::OriginalToCover
    );
    if let Form::Leaf { direction, .. } = &mut forms[0] {
        *direction = Direction::ParameterToOriginal;
    }
    let fault = check(&cas, &question, &authorities, &forms, 16, &mut budget()?)
        .expect_err("source forward theorem has no converse");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    if let Form::Leaf { direction, .. } = &mut forms[0] {
        *direction = Direction::OriginalToCover;
    }
    let mut changed = question;
    changed.queries.swap(0, 1);
    let fault = check(&cas, &changed, &authorities, &forms, 16, &mut budget()?)
        .expect_err("checked child targets must match the expected query tuple");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-checked-source-subquestions´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "two live receipts establish different original hypotheses before their join"
)]
fn checked_source_subquestions_join() -> TestResult {
    let (mut cas, mut question, receipt) = checked_source_fixture()?;
    let context = cas.state.context(
        cas.checked(&question.context, &mut budget()?)?,
        &mut budget()?,
    )?;
    let header = cas.handle(context.header_id);
    let pairs = [[0, 0], [1, 1], [0, 1]];
    let mut predicates = Vec::new();
    for pair in pairs {
        let [predicate]: [Handle; 1] = cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    operator: Operator::Predicate(crate::model::PredicateKind::Equal),
                    sort: Sort::Value(AtomicSort::Boolean),
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    binding: None,
                    operands: pair
                        .into_iter()
                        .map(|index| Reference::Existing(question.variables[index].clone()))
                        .collect(),
                })],
                &mut budget()?,
            )?
            .try_into()
            .map_err(|_| "one original predicate")?;
        predicates.push(predicate);
    }
    question.constraints = predicates.clone();
    question.predicates = predicates.clone();
    let original_request = receipt.request(&cas, &mut budget()?)?.clone();
    let root = &receipt.root;
    let left_request = lc_source_substitution::Request {
        constraints: vec![predicates[0].clone()],
        ..original_request.clone()
    };
    let right_request = lc_source_substitution::Request {
        sources: vec![question.variables[1].clone(), question.variables[0].clone()],
        constraints: vec![predicates[1].clone()],
        ..original_request
    };
    let left = cas.construct_lc_source_substitution(&left_request, root, &mut budget()?)?;
    let right = cas.construct_lc_source_substitution(&right_request, root, &mut budget()?)?;
    let left_premise = left
        .certificate(&cas, &mut budget()?)?
        .to_bytes(&mut budget()?)?;
    let right_premise = right
        .certificate(&cas, &mut budget()?)?
        .to_bytes(&mut budget()?)?;
    let authorities = [
        Authority::SourceSubstitution(&left),
        Authority::SourceSubstitution(&right),
    ];
    let leaves = checked_leaves(&cas, &question, &authorities, &mut budget()?)?;
    assert_eq!(leaves[0].constraints, vec![0]);
    assert_eq!(leaves[1].constraints, vec![1]);
    assert_eq!(leaves[1].parameter_map, vec![1, 0]);
    let nodes = [
        Form::Leaf {
            authority: 0,
            recipe: Recipe::SourceSubstitution,
            premise: left_premise,
            variables: vec![0, 1],
            constraints: vec![0],
            direction: Direction::OriginalToCover,
        },
        Form::Leaf {
            authority: 1,
            recipe: Recipe::SourceSubstitution,
            premise: right_premise,
            variables: vec![0, 1],
            constraints: vec![1],
            direction: Direction::OriginalToCover,
        },
        Form::Join {
            left: 0,
            right: 1,
            omitted: Vec::new(),
            residuals: vec![2],
            shared: vec![[0, 1], [1, 0]],
            direction: Direction::OriginalToCover,
        },
    ];
    let checked = check(&cas, &question, &authorities, &nodes, 4, &mut budget()?)
        .expect("checked reordered child slots must agree on original coordinates");
    assert_eq!(checked, Direction::OriginalToCover);
    let mut measured_budget = budget()?;
    measured_budget.work(7, super::AT)?;
    assert_eq!(
        check(
            &cas,
            &question,
            &authorities,
            &nodes,
            4,
            &mut measured_budget
        )?,
        Direction::OriginalToCover
    );
    let exact_work = measured_budget.usage().work;
    let mut exact_budget = Budget::new(Limits {
        work: exact_work,
        ..Limits::default()
    })?;
    exact_budget.work(7, super::AT)?;
    assert_eq!(
        check(&cas, &question, &authorities, &nodes, 4, &mut exact_budget)?,
        Direction::OriginalToCover
    );
    let mut below_budget = Budget::new(Limits {
        work: exact_work - 1,
        ..Limits::default()
    })?;
    below_budget.work(7, super::AT)?;
    assert!(
        check(&cas, &question, &authorities, &nodes, 4, &mut below_budget).is_err_and(
            |fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            )
        )
    );
    assert!(below_budget.usage().work >= 8);
    let measured = super::intake::typed(&cas, &question, &authorities, &nodes, &mut budget()?)?;
    let transcripts = left.authenticated_transcript_byte_len(&cas, &mut budget()?)?
        + right.authenticated_transcript_byte_len(&cas, &mut budget()?)?;
    assert_eq!((measured.a, measured.f, measured.i), (2, 3, 15));
    assert_eq!(measured.b, 2 * transcripts);
    let joined = replay_relation(2, 3, 3, &leaves, &nodes, 4, &mut budget()?)?;
    assert_eq!(joined.constraints, vec![0, 1, 2]);
    assert_eq!(
        joined.guards,
        vec![Guard {
            predicate: 2,
            positive: true
        }]
    );
    let uncited = [
        Authority::SourceSubstitution(&left),
        Authority::SourceSubstitution(&right),
        Authority::SourceSubstitution(&right),
    ];
    assert_eq!(
        check(&cas, &question, &uncited, &nodes, 4, &mut budget()?)?,
        Direction::OriginalToCover
    );
    let (observed_acceptance, _) = crate::testing::work_trace::observed(1024, || {
        let mut caller = budget()?;
        let result = check(&cas, &question, &authorities, &nodes, 4, &mut caller)?;
        Ok::<_, Fault>((result, caller.usage()))
    });
    let observed_acceptance = observed_acceptance?;
    let disabled_acceptance = crate::testing::work_trace::without_observation(|| {
        let mut caller = budget()?;
        let result = check(&cas, &question, &authorities, &nodes, 4, &mut caller)?;
        Ok::<_, Fault>((result, caller.usage()))
    })?;
    assert_eq!(observed_acceptance.0, disabled_acceptance.0);
    assert_eq!(observed_acceptance.1.work, disabled_acceptance.1.work);
    assert_eq!(
        observed_acceptance.1.condition_steps,
        disabled_acceptance.1.condition_steps
    );
    let mut byte_limited = Budget::new(Limits {
        staged_payload_bytes: 1,
        ..Limits::default()
    })?;
    assert!(
        cas.check_lc_joint(&question, &authorities, &nodes, 4, &mut byte_limited)
            .is_err_and(|fault| matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes,
                    ..
                }
            ))
    );
    let scope = wire::scope(&cas, &question, &mut budget()?)?;
    let proposal = wire::encode(&scope, &nodes, &mut budget()?)?;
    let output = u64::try_from(proposal.len())?;
    let mut limited = Budget::new(Limits {
        output_bytes: output,
        ..Limits::default()
    })?;
    let refused =
        cas.check_lc_joint_certificate(&question, &authorities, &proposal, 4, &mut limited);
    let FaultKind::Exhausted {
        budget: BudgetKind::OutputBytes,
        needed,
        ..
    } = refused.err().ok_or("expected output refusal")?.kind
    else {
        return Err("wrong publication ceiling".into());
    };
    let mut below = Budget::new(Limits {
        output_bytes: needed - 1,
        ..Limits::default()
    })?;
    assert!(
        cas.check_lc_joint_certificate(&question, &authorities, &proposal, 4, &mut below)
            .is_err()
    );
    let mut full = Budget::new(Limits {
        output_bytes: needed,
        ..Limits::default()
    })?;
    let receipt = cas.check_lc_joint(&question, &authorities, &nodes, 4, &mut full)?;
    let repeated = cas.check_lc_joint(&question, &authorities, &nodes, 4, &mut budget()?)?;
    assert_eq!(
        repeated.judgment().logical_id(),
        receipt.judgment().logical_id()
    );
    let (retained_root, retained_direction, retained_relation) =
        receipt.claim(&cas, &mut budget()?)?;
    assert_eq!(retained_root, &question);
    assert_eq!(retained_direction, Direction::OriginalToCover);
    assert_eq!(retained_relation, &joined);
    let (cited_root, cited_direction, cited_relation) =
        cas.lc_joint_claim(receipt.judgment(), &mut budget()?)?;
    assert_eq!(cited_root, &question);
    assert_eq!(cited_direction, Direction::OriginalToCover);
    assert_eq!(cited_relation, &joined);
    let foreign = Cas::new(Limits::default())?;
    assert!(
        receipt
            .authenticated_transcript_byte_len(&foreign, &mut budget()?)
            .is_err()
    );
    let certificate = receipt.certificate(&cas, &mut budget()?)?;
    assert_eq!(
        receipt.authenticated_transcript_byte_len(&cas, &mut budget()?)?,
        u64::try_from(certificate.len())?
    );
    assert_eq!(certificate.len(), 21_943);
    let initial_nodes = cas.state.graph.node_count();
    let mut short = Budget::new(Limits {
        work: 401_158,
        ..Limits::default()
    })?;
    short.work(7, super::AT)?;
    let refused =
        cas.check_lc_joint_certificate(&question, &authorities, &certificate, 4, &mut short);
    assert!(refused.is_err_and(|fault| matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    )));
    assert!(short.usage().work > 7);
    assert_eq!(cas.state.graph.node_count(), initial_nodes);
    let mut exact = Budget::new(Limits {
        work: 401_159,
        ..Limits::default()
    })?;
    exact.work(7, super::AT)?;
    let replayed =
        cas.check_lc_joint_certificate(&question, &authorities, &certificate, 4, &mut exact)?;
    assert_eq!(exact.usage().work, 401_159);
    assert_eq!(
        replayed.claim(&cas, &mut budget()?)?.1,
        Direction::OriginalToCover
    );
    let mut changed_scope = question.clone();
    changed_scope.predicates.push(predicates[0].clone());
    assert_eq!(
        check(
            &cas,
            &changed_scope,
            &authorities,
            &nodes,
            4,
            &mut budget()?
        )?,
        Direction::OriginalToCover
    );
    let before_rollback = cas.state.graph.node_count();
    let rolled_back: Result<(), Fault> = cas.transaction(&mut budget()?, |cas, budget| {
        cas.check_lc_joint(&changed_scope, &authorities, &nodes, 4, budget)?;
        Err(Fault::invalid(
            InvalidCode::UnsupportedCertificate,
            super::AT,
        ))
    });
    assert!(rolled_back.is_err());
    assert_eq!(cas.state.graph.node_count(), before_rollback);
    let fault = cas
        .check_lc_joint_certificate(
            &changed_scope,
            &authorities,
            &certificate,
            4,
            &mut budget()?,
        )
        .expect_err("portable relation scope must bind even unused original predicates");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let before_nodes = cas.state.graph.node_count();
    let (observed_run, _) = crate::testing::work_trace::observed(1024, || {
        let mut caller = budget()?;
        caller.work(7, super::AT)?;
        let fault = cas
            .check_lc_joint_certificate(&changed_scope, &authorities, &certificate, 4, &mut caller)
            .expect_err("changed portable scope refuses");
        Ok::<_, Fault>((fault.kind, caller.usage()))
    });
    let observed_run = observed_run?;
    let disabled_run = crate::testing::work_trace::without_observation(|| {
        let mut caller = budget()?;
        caller.work(7, super::AT)?;
        let fault = cas
            .check_lc_joint_certificate(&changed_scope, &authorities, &certificate, 4, &mut caller)
            .expect_err("changed portable scope refuses");
        Ok::<_, Fault>((fault.kind, caller.usage()))
    })?;
    assert_eq!(observed_run.0, disabled_run.0);
    assert_eq!(observed_run.1.work, disabled_run.1.work);
    assert_eq!(
        observed_run.1.condition_steps,
        disabled_run.1.condition_steps
    );
    assert_eq!(cas.state.graph.node_count(), before_nodes);
    let reversed_request = lc_source_substitution::Request {
        constraints: vec![predicates[1].clone(), predicates[0].clone()],
        ..left_request
    };
    let reversed = cas.construct_lc_source_substitution(&reversed_request, root, &mut budget()?)?;
    let reversed_authority = [Authority::SourceSubstitution(&reversed)];
    let refused = checked_leaves(&cas, &question, &reversed_authority, &mut budget()?);
    assert!(
        refused.is_err(),
        "child constraint occurrences must keep root order"
    );
    let mut wrong = question;
    wrong.constraints[1] = predicates[2].clone();
    wrong.predicates[1] = predicates[2].clone();
    let refused = checked_leaves(&cas, &wrong, &authorities, &mut budget()?);
    assert!(
        refused.is_err(),
        "child hypothesis must occur in the expected original question"
    );
    let fault = refused
        .err()
        .ok_or("child hypothesis must occur in the expected original question")?;
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let fault = cas
        .check_lc_joint_certificate(&wrong, &authorities, &certificate, 4, &mut budget()?)
        .expect_err("a portable relation cannot change its independently expected root");
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
    );
    let citation = cas
        .state
        .graph
        .node_weights()
        .find_map(|vertex| {
            let crate::graph::Vertex::AnonymousLemma(node) = vertex else {
                return None;
            };
            let crate::graph::AnonymousLemma::LcJoint(node) = node.as_ref() else {
                return None;
            };
            Some(node.citation)
        })
        .ok_or("checked joint citation")?;
    *cas.state
        .graph
        .edge_weight_mut(citation)
        .ok_or("joint citation edge")? = crate::graph::Edge::Coordinates;
    let fault = receipt
        .claim(&cas, &mut budget()?)
        .expect_err("a non-evidence graph edge cannot authenticate a relation");
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Reference));
    Ok(())
}
