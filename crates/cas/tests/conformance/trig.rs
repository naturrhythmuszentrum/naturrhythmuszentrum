// SPDX-License-Identifier: AGPL-3.0-only
//! Closed Real trigonometric syntax and its checked symbolic rule authority.

use crate::testing::common::{TestResult, default_budget, real};
use crate::testing::trig::{Fixture, operators};
use nrz_cas::syntax::{AtomicSort, Binding, Draft, Field, Operator, Sort};
use nrz_cas::{FaultKind, InvalidCode, Rational};

/// Checked projections and integer embeddings preserve their original typed operands.
/// ´test:integration:trig-real-admission´
#[test]
fn trig_real_admission() -> TestResult {
    let mut f = Fixture::new()?;
    let mut inputs = vec![
        f.x.clone(),
        f.term(Operator::Rational(Rational::zero()), &[])?,
    ];
    for projection in [Operator::RealPart, Operator::ImagPart] {
        let projected = f.term(projection, &[f.z.clone()])?;
        assert_eq!(
            f.cas.operands(&projected, &mut default_budget()?)?,
            [f.z.clone()]
        );
        inputs.push(projected);
    }
    let mut integer = f.draft(Operator::Rational(Rational::one()), &[]);
    integer.sort = Sort::Value(AtomicSort::Integer);
    let integer = f
        .cas
        .admit(&[Draft::Expression(integer)], &mut default_budget()?)?
        .pop()
        .ok_or("integer")?;
    let embedded = f.term(Operator::IntegerEmbed, std::slice::from_ref(&integer))?;
    assert_eq!(
        f.cas.operands(&embedded, &mut default_budget()?)?,
        [integer]
    );
    inputs.push(embedded);
    let ambient = f
        .cas
        .scalar_ambient(&f.x, &mut crate::testing::budgets::graph_budget()?)?;
    let scope = vec![vec![AtomicSort::Scalar(Field::Real)]];
    let bound = f.scoped(Operator::Bound { depth: 0, slot: 0 }, scope.clone(), &[])?;
    assert!(ambient.is_some());
    assert_ne!(
        ambient,
        f.cas
            .scalar_ambient(&f.z, &mut crate::testing::budgets::graph_budget()?)?
    );
    for (operator, name) in operators() {
        f.scoped(
            operator.clone(),
            scope.clone(),
            std::slice::from_ref(&bound),
        )?;
        for input in &inputs {
            let node = f.term(operator.clone(), std::slice::from_ref(input))?;
            let again = f.term(operator.clone(), std::slice::from_ref(input))?;
            let opaque = f.term(Operator::Call(name.into()), std::slice::from_ref(input))?;
            assert_eq!(node, again);
            assert_ne!(node, opaque);
            assert_eq!(
                f.cas
                    .expression(&node, &mut crate::testing::budgets::graph_budget()?)?,
                (&operator, &real())
            );
            assert_eq!(
                f.cas
                    .scalar_ambient(&node, &mut crate::testing::budgets::graph_budget()?)?,
                ambient
            );
            assert_eq!(
                f.cas.operands(&node, &mut default_budget()?)?,
                std::slice::from_ref(input)
            );
        }
    }
    Ok(())
}

/// Wrong arity, scope, and Complex inputs fail atomically at structural admission.
/// ´test:integration:trig-invalid-admission´
#[test]
fn trig_invalid_admission() -> TestResult {
    let mut f = Fixture::new()?;
    let mut zero = f.draft(Operator::Rational(Rational::zero()), &[]);
    zero.sort = Sort::Value(AtomicSort::Scalar(Field::Complex));
    let zero = f
        .cas
        .admit(&[Draft::Expression(zero)], &mut default_budget()?)?
        .pop()
        .ok_or("complex zero")?;
    let mut non_real = vec![f.z.clone(), zero];
    for sort in [AtomicSort::Integer, AtomicSort::Scalar(Field::Rational)] {
        let mut literal = f.draft(Operator::Rational(Rational::one()), &[]);
        literal.sort = Sort::Value(sort);
        non_real.push(
            f.cas
                .admit(&[Draft::Expression(literal)], &mut default_budget()?)?
                .pop()
                .ok_or("non-Real literal")?,
        );
    }
    for (operator, _) in operators() {
        let valid = f.draft(operator.clone(), &[f.x.clone()]);
        let mut cases = Vec::new();
        for operand in &non_real {
            cases.push((
                f.draft(operator.clone(), std::slice::from_ref(operand)),
                InvalidCode::Sort,
            ));
            let mut complex_result = f.draft(operator.clone(), std::slice::from_ref(operand));
            complex_result.sort = Sort::Value(AtomicSort::Scalar(Field::Complex));
            cases.push((complex_result, InvalidCode::Sort));
        }
        cases.push((f.draft(operator.clone(), &[]), InvalidCode::Sort));
        cases.push((
            f.draft(operator, &[f.x.clone(), f.x.clone()]),
            InvalidCode::Sort,
        ));
        let mut scope = valid.clone();
        scope.scope = vec![vec![AtomicSort::Scalar(Field::Real)]];
        cases.push((scope, InvalidCode::Scope));
        let mut result = valid.clone();
        result.sort = Sort::Value(AtomicSort::Scalar(Field::Complex));
        cases.push((result, InvalidCode::Sort));
        let mut binding = valid.clone();
        binding.binding = Some(Binding {
            sorts: vec![AtomicSort::Scalar(Field::Real)],
            body_operands: vec![0],
        });
        cases.push((binding, InvalidCode::Scope));
        for (invalid, code) in cases {
            let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
            let counts = f.cas.counts();
            let fault = f
                .cas
                .admit(
                    &[Draft::Expression(valid.clone()), Draft::Expression(invalid)],
                    &mut default_budget()?,
                )
                .err()
                .ok_or("invalid trig node admitted")?;
            assert_eq!(fault.kind, FaultKind::Invalid(code));
            assert_eq!(f.cas.counts(), counts);
            assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
        }
    }
    Ok(())
}

/// Closed trigonometric syntax has no chain rule and retains its exact pending derivative blocker.
/// ´test:integration:trig-derivative-remains-pending´
#[test]
fn trig_derivative_remains_pending() -> TestResult {
    use nrz_cas::request::{Outcome, Task};

    let mut f = crate::testing::requests::Fixture::new(&["x"])?;
    let x = f.variable("x")?;
    for (operator, _) in operators() {
        let sine = f.term(operator, std::slice::from_ref(&x))?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&sine),
        )?;
        let outcome = f.cas.run(&request);
        let Outcome::Unresolved {
            blocker: Some(fault),
            ..
        } = outcome
        else {
            return Err(format!("expected pending trig derivative: {outcome:?}").into());
        };
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::UnsupportedFragment)
        );
        assert_eq!(fault.location.logical_id, Some(sine.logical_id().serial));
    }
    Ok(())
}

/// Closed trig syntax refuses enclosure before evaluation Work or evidence publication.
/// ´test:integration:trig-enclosure-preflight-refusal´
#[test]
fn trig_enclosure_preflight_refusal() -> TestResult {
    use nrz_cas::enclosure::{
        CoordinateBound, EnclosureGoal, EnclosureOutcome, EnclosureRequest, Interval,
        RefinementPolicy,
    };

    let mut f = crate::testing::requests::Fixture::new(&["x"])?;
    let x = f.variable("x")?;
    for (operator, _) in operators() {
        let target = f.term(operator, std::slice::from_ref(&x))?;
        let request = EnclosureRequest {
            target,
            context: f.context.clone(),
            coordinates: vec![CoordinateBound {
                coordinate: x.clone(),
                interval: Interval::new(Rational::zero(), Rational::one(), &mut default_budget()?)?,
            }],
            goal: EnclosureGoal::Width,
        };
        let policy = RefinementPolicy {
            version: 1,
            precision: 4,
            grid_ceiling: 64,
            rounds: 2,
            reduction_ceiling: 16,
            term_ceiling: 64,
            checking_work: 50_000,
        };
        let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
        let mut budget = default_budget()?;
        let report = f
            .cas
            .enclose(&request, policy, &mut budget, &mut |_| false)?;
        assert_eq!(report.outcome, EnclosureOutcome::Unsupported);
        assert_eq!(report.work, 0);
        assert_eq!(budget.usage().work, 0);
        assert_eq!(report.completed_rounds, 0);
        assert!(report.checked.is_none());
        assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
    }
    Ok(())
}

/// The original common-argument circular law is a consumable equality on its exact domain.
/// ´test:integration:trig-pythagorean-original-equality´
#[test]
fn trig_pythagorean_original_equality() -> TestResult {
    use crate::testing::half_pi::{joint_terms, prepared};
    use nrz_cas::limits::{Budget, BudgetKind, Limits};
    use nrz_cas::proof::{DomainContract, Statement};

    let mut f = prepared("0", "0", true, false)?;
    let Statement::HalfPiWitness { u, .. } = &f.expected.statement else {
        return Err("original Real argument".into());
    };
    let argument = u.clone();
    let (sum, one) = joint_terms(&mut f.cas, &f.header, &argument)?;
    let guard = f
        .cas
        .check_proof(&f.context, &f.steps[..1], &mut default_budget()?)?;
    let witness = f
        .cas
        .trig_joint(&argument, guard.proof(), &mut default_budget()?)?;
    assert_eq!(
        witness.judgment().statement,
        Statement::Equality {
            left: sum,
            right: one,
            domain: f.domain,
            domain_contract: DomainContract::DefinedAndEqual,
        }
    );
    let bytes = f.cas.export_witness(&witness, &mut default_budget()?)?;
    assert_eq!(bytes.len(), 781); // Measured complete canonical witness.
    for (allowance, succeeds) in [(780, false), (781, true)] {
        let mut budget = Budget::new(Limits {
            witness_bytes: allowance,
            ..Limits::default()
        })?;
        let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = f.cas.export_witness(&witness, &mut budget);
        if succeeds {
            assert_eq!(result?, bytes);
        } else {
            let fault = result.err().ok_or("witness byte N-1 accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::WitnessBytes,
                    ..
                }
            ));
            assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
        }
    }
    joint_producer_work_neighbours()?;
    joint_receiving_store_replay(&bytes)?;
    Ok(())
}

fn joint_producer_work_neighbours() -> TestResult {
    use crate::testing::half_pi::{joint_terms, prepared};
    use nrz_cas::{
        Location,
        limits::{Budget, BudgetKind, Limits},
        proof::Statement,
    };

    for (allowance, consumed, succeeds) in
        [(34_183, 7, true), (34_182, 7, false), (34_183, 8, false)]
    {
        let mut producer = prepared("0", "0", true, false)?;
        let Statement::HalfPiWitness { u, .. } = &producer.expected.statement else {
            return Err("producer Real argument".into());
        };
        let argument = u.clone();
        joint_terms(&mut producer.cas, &producer.header, &argument)?;
        let guard = producer.cas.check_proof(
            &producer.context,
            &producer.steps[..1],
            &mut default_budget()?,
        )?;
        let mut budget = Budget::new(Limits {
            work: allowance,
            ..Limits::default()
        })?;
        budget.work(consumed, Location::new("prior joint Work"))?;
        let before = producer.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = producer
            .cas
            .trig_joint(&argument, guard.proof(), &mut budget);
        if succeeds {
            assert!(result.is_ok());
            assert_eq!(budget.usage().work, allowance);
        } else {
            let fault = result.err().ok_or("joint Work N-1 accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(
                producer.cas.canonical_snapshot(&mut default_budget()?)?,
                before
            );
        }
    }
    Ok(())
}

fn joint_receiving_store_replay(bytes: &[u8]) -> TestResult {
    use crate::testing::half_pi::{joint_terms, prepared};
    use nrz_cas::{
        limits::{Budget, BudgetKind, Limits},
        proof::{DomainContract, Statement},
    };

    let mut receiver = prepared("0", "0", true, true)?;
    let Statement::HalfPiWitness { u, .. } = &receiver.expected.statement else {
        return Err("receiving Real argument".into());
    };
    let argument = u.clone();
    let (sum, one) = joint_terms(&mut receiver.cas, &receiver.header, &argument)?;
    receiver.expected.statement = Statement::Equality {
        left: sum,
        right: one,
        domain: receiver.domain.clone(),
        domain_contract: DomainContract::DefinedAndEqual,
    };
    for (allowance, succeeds) in [(780, false), (781, true)] {
        let mut budget = Budget::new(Limits {
            work: allowance,
            ..Limits::default()
        })?;
        let before = receiver.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = receiver.cas.replay(bytes, &receiver.expected, &mut budget);
        if succeeds {
            assert_eq!(result?.judgment(), &receiver.expected);
            assert_eq!(budget.usage().work, allowance);
        } else {
            let fault = result.err().ok_or("replay Work N-1 accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(budget.usage().work, 0);
            assert_eq!(
                receiver.cas.canonical_snapshot(&mut default_budget()?)?,
                before
            );
        }
    }
    Ok(())
}

// Concrete quadrant evidence and independent receiving-store replay.

use crate::testing::half_pi::{Fixture as HalfPiFixture, prepared, term};
use nrz_cas::Reference;
use nrz_cas::domain::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Primitive, Statement};

fn equality(
    f: &HalfPiFixture,
    rule: Primitive,
    left: nrz_cas::Handle,
    right: nrz_cas::Handle,
    premises: Vec<u32>,
) -> ApplicationDraft {
    ApplicationDraft {
        rule,
        context: f.context.clone(),
        conclusion: Statement::Equality {
            left,
            right,
            domain: f.domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        },
        premises,
        substitutions: Vec::new(),
        certificate: Certificate::None,
    }
}

fn fixture() -> TestResult<HalfPiFixture> {
    let mut f = prepared("0", "0", true, false)?;
    let Statement::HalfPiWitness { u, .. } = &f.expected.statement else {
        return Err("original".into());
    };
    let original = u.clone();
    let sum = term(
        &mut f.cas,
        &f.header,
        nrz_cas::syntax::Operator::Add,
        &[original.clone(), original.clone()],
    )?;
    let function = term(
        &mut f.cas,
        &f.header,
        nrz_cas::syntax::Operator::Sine,
        std::slice::from_ref(&original),
    )?;
    f.steps.push(equality(
        &f,
        Primitive::AddZero,
        sum.clone(),
        original.clone(),
        vec![],
    ));
    f.steps.push(equality(
        &f,
        Primitive::Symmetry,
        original.clone(),
        sum,
        vec![4],
    ));
    f.expected.statement = Statement::Equality {
        left: function.clone(),
        right: function,
        domain: f.domain.clone(),
        domain_contract: DomainContract::DefinedAndEqual,
    };
    f.steps.push(ApplicationDraft {
        rule: Primitive::TrigReduction,
        context: f.context.clone(),
        conclusion: f.expected.statement.clone(),
        premises: vec![0, 3, 5],
        substitutions: Vec::new(),
        certificate: Certificate::None,
    });
    Ok(f)
}

/// Literal producer and receiver costs are measured with a fixed prior debit.
/// ´test:integration:trig-reduction-work-neighbours´
#[expect(
    clippy::too_many_lines,
    reason = "one boundary covers producer, replay and export atomically"
)]
#[test]
fn trig_reduction_work_neighbours() -> TestResult {
    let mut source = fixture()?;
    let mut budget = default_budget()?;
    budget.work(37, nrz_cas::Location::new("reduction prior Work"))?;
    let witness = source
        .cas
        .check_proof(&source.context, &source.steps, &mut budget)?;
    let produced_work = budget.usage().work;
    let bytes = source
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let mut receiver = fixture()?;
    let mut replay_budget = default_budget()?;
    replay_budget.work(37, nrz_cas::Location::new("reduction prior Work"))?;
    let replayed = receiver
        .cas
        .replay(&bytes, &receiver.expected, &mut replay_budget)?;
    assert_eq!(replayed.judgment(), &receiver.expected);
    let replay_work = replay_budget.usage().work;
    // The retained prefix is part of both exact literal caps.
    assert_eq!(
        (produced_work, replay_work, bytes.len()),
        (96_305, 1_142, 1_105)
    );
    for (allowance, succeeds) in [(1_104, false), (1_105, true)] {
        let mut limits = default_budget()?.limits().clone();
        limits.witness_bytes = allowance;
        let mut capped = nrz_cas::limits::Budget::new(limits)?;
        let before = source.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = source.cas.export_witness(&witness, &mut capped);
        if succeeds {
            assert_eq!(result?, bytes);
        } else {
            let fault = result.err().ok_or("short witness cap accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::WitnessBytes,
                    ..
                }
            ));
            assert_eq!(
                source.cas.canonical_snapshot(&mut default_budget()?)?,
                before
            );
        }
    }
    for short in [0, 1] {
        let mut limits = default_budget()?.limits().clone();
        limits.work = 96_305 - short;
        let mut capped = nrz_cas::limits::Budget::new(limits)?;
        capped.work(37, nrz_cas::Location::new("reduction prior Work"))?;
        let mut candidate = fixture()?;
        let before = candidate.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = candidate
            .cas
            .check_proof(&candidate.context, &candidate.steps, &mut capped);
        if short == 0 {
            assert!(result.is_ok());
            assert_eq!(capped.usage().work, 96_305);
        } else {
            let fault = result.err().ok_or("short producer cap accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(capped.usage().work, 96_301);
            assert_eq!(
                candidate.cas.canonical_snapshot(&mut default_budget()?)?,
                before
            );
        }
        let mut limits = default_budget()?.limits().clone();
        limits.work = 1_142 - short;
        let mut capped = nrz_cas::limits::Budget::new(limits)?;
        capped.work(37, nrz_cas::Location::new("reduction prior Work"))?;
        let mut candidate = fixture()?;
        let before = candidate.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = candidate
            .cas
            .replay(&bytes, &candidate.expected, &mut capped);
        if short == 0 {
            assert!(result.is_ok());
            assert_eq!(capped.usage().work, 1_142);
        } else {
            let fault = result.err().ok_or("short replay cap accepted")?;
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: nrz_cas::limits::BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(capped.usage().work, 37);
            assert_eq!(
                candidate.cas.canonical_snapshot(&mut default_budget()?)?,
                before
            );
        }
    }
    Ok(())
}

fn reduction_case(
    k: &str,
    coefficient: &str,
) -> TestResult<(HalfPiFixture, nrz_cas::Handle, nrz_cas::Handle)> {
    let mut f = prepared(k, coefficient, false, false)?;
    let Statement::HalfPiWitness { u, .. } = &f.expected.statement else {
        return Err("half-Pi argument".into());
    };
    let shift = u.clone();
    let zero = term(
        &mut f.cas,
        &f.header,
        Operator::Rational(Rational::zero()),
        &[],
    )?;
    let sum = term(
        &mut f.cas,
        &f.header,
        Operator::Add,
        &[zero.clone(), shift.clone()],
    )?;
    let reverse = term(
        &mut f.cas,
        &f.header,
        Operator::Add,
        &[shift.clone(), zero.clone()],
    )?;
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::AddCommute,
        sum.clone(),
        reverse.clone(),
        vec![],
    ));
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::AddZero,
        reverse,
        shift.clone(),
        vec![],
    ));
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::Transitivity,
        sum.clone(),
        shift.clone(),
        vec![3, 4],
    ));
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::Symmetry,
        shift.clone(),
        sum,
        vec![5],
    ));
    Ok((f, shift, zero))
}

/// The public producer computes every signed quadrant, including negative and large integers.
/// ´test:integration:trig-reduction-public-quadrants´
#[test]
fn trig_reduction_public_quadrants() -> TestResult {
    for (k, coefficient, sine, expected, negative) in [
        ("0", "0", true, Operator::Sine, false),
        ("1", "1/2", true, Operator::Cosine, false),
        ("2", "1", true, Operator::Sine, true),
        ("3", "3/2", true, Operator::Cosine, true),
        ("0", "0", false, Operator::Cosine, false),
        ("1", "1/2", false, Operator::Sine, true),
        ("2", "1", false, Operator::Cosine, true),
        ("3", "3/2", false, Operator::Sine, false),
        ("-5", "-5/2", true, Operator::Cosine, true),
        (
            "1000000000000000000000001",
            "1000000000000000000000001/2",
            false,
            Operator::Sine,
            true,
        ),
    ] {
        let (mut f, shift, base) = reduction_case(k, coefficient)?;
        let guard = f
            .cas
            .check_proof(&f.context, &f.steps[..1], &mut default_budget()?)?;
        let integer = f
            .cas
            .check_proof(&f.context, &f.steps[..3], &mut default_budget()?)?;
        let mut equality_steps = f.steps[3..].to_vec();
        equality_steps[2].premises = vec![0, 1];
        equality_steps[3].premises = vec![2];
        let original_equality =
            f.cas
                .check_proof(&f.context, &equality_steps, &mut default_budget()?)?;
        let function = term(
            &mut f.cas,
            &f.header,
            if sine {
                Operator::Sine
            } else {
                Operator::Cosine
            },
            &[shift],
        )?;
        let inner = term(&mut f.cas, &f.header, expected, std::slice::from_ref(&base))?;
        let right = if negative {
            term(&mut f.cas, &f.header, Operator::Neg, &[inner])?
        } else {
            inner
        };
        let witness = f.cas.trig_reduction(
            &function,
            &base,
            guard.proof(),
            integer.proof(),
            original_equality.proof(),
            &mut default_budget()?,
        )?;
        assert_eq!(
            witness.judgment().statement,
            Statement::Equality {
                left: function,
                right,
                domain: f.domain,
                domain_contract: DomainContract::DefinedAndEqual
            }
        );
    }
    Ok(())
}

/// Valid premises refuse a stale sign or swap, changed scope, and a different shift.
/// ´test:integration:trig-reduction-public-mutation-twins´
#[expect(
    clippy::too_many_lines,
    reason = "independent public mutation controls"
)]
#[test]
fn trig_reduction_public_mutation_twins() -> TestResult {
    for (k, coefficient, wrong_operator) in [
        ("1", "1/2", Operator::Sine),
        ("2", "1", Operator::Sine),
        ("3", "3/2", Operator::Sine),
    ] {
        let (mut f, shift, base) = reduction_case(k, coefficient)?;
        let function = term(
            &mut f.cas,
            &f.header,
            Operator::Sine,
            std::slice::from_ref(&shift),
        )?;
        let right = term(
            &mut f.cas,
            &f.header,
            wrong_operator,
            std::slice::from_ref(&base),
        )?;
        let mut draft = equality(
            &f,
            nrz_cas::proof::Primitive::TrigReduction,
            function,
            right,
            vec![0, 2, 6],
        );
        let mut steps = f.steps.clone();
        steps.push(draft.clone());
        let fault = f
            .cas
            .check_proof(&f.context, &steps, &mut default_budget()?)
            .err()
            .ok_or("stale quadrant accepted")?;
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule));
        let correct_inner = term(
            &mut f.cas,
            &f.header,
            if k == "2" {
                Operator::Sine
            } else {
                Operator::Cosine
            },
            std::slice::from_ref(&base),
        )?;
        let correct_right = if k == "1" {
            correct_inner
        } else {
            term(&mut f.cas, &f.header, Operator::Neg, &[correct_inner])?
        };
        let Statement::Equality { right, .. } = &mut draft.conclusion else {
            return Err("equality".into());
        };
        *right = correct_right;
        steps[7] = draft.clone();
        f.cas
            .check_proof(&f.context, &steps, &mut default_budget()?)?;
        let other_context = crate::testing::builders::admit(
            &mut f.cas,
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(f.header.clone()),
                admissible: Reference::Existing(f.domain.clone()),
                assumptions: Vec::new(),
            }),
            &mut default_budget()?,
        )?;
        draft.context = other_context.clone();
        steps[7] = draft.clone();
        let fault = f
            .cas
            .check_proof(&other_context, &steps, &mut default_budget()?)
            .err()
            .ok_or("changed context accepted")?;
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::EndpointMismatch)
        );
        assert_eq!(fault.location.operation, "trigonometric reduction");
        draft.context = f.context.clone();
        let other_domain = crate::testing::builders::admit(
            &mut f.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(f.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression: RegionExpr::Empty,
            }),
            &mut default_budget()?,
        )?;
        let Statement::Equality { domain, .. } = &mut draft.conclusion else {
            return Err("equality".into());
        };
        *domain = other_domain;
        steps[7] = draft;
        let fault = f
            .cas
            .check_proof(&f.context, &steps, &mut default_budget()?)
            .err()
            .ok_or("changed domain accepted")?;
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::EndpointMismatch)
        );
        assert_eq!(fault.location.operation, "trigonometric reduction");
    }
    let (mut f, shift, base) = reduction_case("1", "1/2")?;
    f.steps.truncate(3);
    let other = term(&mut f.cas, &f.header, Operator::Add, &[shift.clone(), base])?;
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::AddZero,
        other.clone(),
        shift.clone(),
        vec![],
    ));
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::Symmetry,
        shift.clone(),
        other,
        vec![3],
    ));
    let function = term(
        &mut f.cas,
        &f.header,
        Operator::Sine,
        std::slice::from_ref(&shift),
    )?;
    let right = term(&mut f.cas, &f.header, Operator::Cosine, &[shift])?;
    f.steps.push(equality(
        &f,
        nrz_cas::proof::Primitive::TrigReduction,
        function,
        right,
        vec![0, 2, 4],
    ));
    let fault = f
        .cas
        .check_proof(&f.context, &f.steps, &mut default_budget()?)
        .err()
        .ok_or("different shift accepted")?;
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::EndpointMismatch)
    );
    assert_eq!(fault.location.operation, "trigonometric reduction");
    Ok(())
}

fn support_case() -> TestResult<(HalfPiFixture, nrz_cas::WaveformSupport)> {
    use nrz_cas::pi_bounds::PiBoundCertificate;
    use nrz_cas::{CriticalIndexRange, SupportInterval, WaveformSupport};
    let f = prepared("0", "0", true, false)?;
    let Statement::HalfPiWitness { u, .. } = &f.expected.statement else {
        return Err("support argument".into());
    };
    let parse = |s| Rational::parse(s, &mut default_budget()?);
    let pi = PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [parse("74/375")?, parse("1/239")?],
        lower: parse("640/205")?,
        upper: parse("640/203")?,
    };
    let index = |first: i64, last: i64| -> TestResult<CriticalIndexRange> {
        Ok(CriticalIndexRange {
            first: Rational::from_ratio(first, 1, &mut default_budget()?)?,
            last: Rational::from_ratio(last, 1, &mut default_budget()?)?,
        })
    };
    let domain = f.domain.clone();
    let argument = u.clone();
    Ok((
        f,
        WaveformSupport {
            argument,
            domain,
            intervals: vec![SupportInterval {
                lower: Rational::zero(),
                upper: parse("4")?,
                lower_closed: true,
                upper_closed: true,
            }],
            sine: vec![index(0, 0)?],
            cosine: vec![index(0, 1)?],
            pi,
        },
    ))
}

/// The support producer and receiver retain the exact supplied interval in the judgment.
/// ´test:integration:trig-support-public-replay-claim´
#[test]
fn trig_support_public_replay_claim() -> TestResult {
    let (mut source, support) = support_case()?;
    let guard =
        source
            .cas
            .check_proof(&source.context, &source.steps[..1], &mut default_budget()?)?;
    let witness = source
        .cas
        .trig_support(support, guard.proof(), &mut default_budget()?)?;
    let bytes = source
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let (mut receiver, expected_support) = support_case()?;
    let mut expected = receiver.expected.clone();
    expected.statement = Statement::WaveformSupport(Box::new(expected_support));
    expected.layer = nrz_cas::domain::Layer::Logic;
    let replayed = receiver
        .cas
        .replay(&bytes, &expected, &mut default_budget()?)?;
    assert_eq!(replayed.judgment(), &expected);
    let (mut other_receiver, mut other_support) = support_case()?;
    other_support.intervals[0].upper = Rational::one();
    let guard = other_receiver.cas.check_proof(
        &other_receiver.context,
        &other_receiver.steps[..1],
        &mut default_budget()?,
    )?;
    other_receiver.cas.trig_support(
        other_support.clone(),
        guard.proof(),
        &mut default_budget()?,
    )?;
    let mut other_expected = other_receiver.expected.clone();
    other_expected.statement = Statement::WaveformSupport(Box::new(other_support));
    other_expected.layer = nrz_cas::domain::Layer::Logic;
    let fault = other_receiver
        .cas
        .replay(&bytes, &other_expected, &mut default_budget()?)
        .err()
        .ok_or("different valid support matched")?;
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::EndpointMismatch)
    );
    Ok(())
}
