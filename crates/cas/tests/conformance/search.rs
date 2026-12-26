// SPDX-License-Identifier: AGPL-3.0-only
//! Public-contract checks for search.

use nrz_cas::limits::{Budget, BudgetKind, Limits};
use nrz_cas::proof::{Judgment, Primitive, Statement};
use nrz_cas::request::{CostPolicy, Outcome, SearchPolicy, Task};
use nrz_cas::syntax::{
    AtomicSort, Branch, Declaration, Draft, Environment, Field, Operator, PredicateKind, Sort,
};
use nrz_cas::{Fault, FaultKind, InvalidCode, Rational, Reference};

use crate::testing::budgets::derivation_budget as budget;
use crate::testing::builders::at;
use crate::testing::common::{TestResult, real};
use crate::testing::requests::Fixture;
use crate::testing::witness::{completed, equal, equality, replay};

fn root_derivative_task(domain: &nrz_cas::Handle) -> Task {
    Task::Differentiate {
        coordinate: "x".into(),
        order: 1,
        layer: nrz_cas::domain::Layer::Pointwise,
        domain: domain.clone(),
    }
}

/// Ordinary requests over a root end conditional, alone or inside a product or a sum;
/// a one-third power stays pending and names its own node.
/// ´test:integration:ordinary-square-root-composites´
#[test]
fn ordinary_square_root_composites() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let x = fixture.variable("x")?;
    let half = fixture.number("1/2")?;
    let root = fixture.term(
        Operator::GeneralPower(Branch::StrictReal),
        &[x.clone(), half],
    )?;
    let three = fixture.number("3")?;
    let product = fixture.term(Operator::Mul, &[three, root.clone()])?;
    let sum = fixture.term(Operator::Add, &[root.clone(), x.clone()])?;
    for input in [root, product, sum] {
        let request = fixture.request(root_derivative_task(&fixture.domain), &[input])?;
        assert!(matches!(
            fixture.cas.run(&request),
            Outcome::Conditional { .. }
        ));
    }
    let third = fixture.number("1/3")?;
    let pending = fixture.term(Operator::GeneralPower(Branch::StrictReal), &[x, third])?;
    let request = fixture.request(
        root_derivative_task(&fixture.domain),
        std::slice::from_ref(&pending),
    )?;
    let outcome = fixture.cas.run(&request);
    let Outcome::Unresolved {
        blocker: Some(fault),
        ..
    } = outcome
    else {
        return Err(format!("expected pending one-third power: {outcome:?}").into());
    };
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedFragment)
    );
    assert_eq!(fault.location.logical_id, Some(pending.logical_id().serial));
    Ok(())
}

/// Both assumed root guards discharge an otherwise conditional ordinary derivative.
/// ´test:integration:ordinary-square-root-guarded´
#[test]
fn ordinary_square_root_guarded() -> TestResult {
    use nrz_cas::domain::AssumptionDraft;

    let mut fixture = Fixture::new(&["x"])?;
    let x = fixture.variable("x")?;
    let half = fixture.number("1/2")?;
    let root = fixture.term(Operator::GeneralPower(Branch::StrictReal), &[x, half])?;
    let header = fixture
        .cas
        .context_header(&fixture.context, &mut budget()?)?;
    let mut assumptions = Vec::new();
    for (key, kind) in [
        ("root-defined", PredicateKind::Defined),
        ("root-nonzero", PredicateKind::NonZero),
    ] {
        let condition = crate::testing::builders::admit(
            &mut fixture.cas,
            Draft::Condition {
                kind,
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                arguments: vec![Reference::Existing(root.clone())],
            },
            &mut budget()?,
        )?;
        assumptions.push(AssumptionDraft {
            key: key.into(),
            condition: Reference::Existing(condition),
        });
    }
    fixture.context = crate::testing::builders::core_context(
        &mut fixture.cas,
        crate::testing::builders::environment(Field::Real, &["x"]),
        assumptions,
        &mut budget()?,
    )?;
    fixture.domain = fixture
        .cas
        .admissible_region(&fixture.context, &mut budget()?)?;
    let request = fixture.request(root_derivative_task(&fixture.domain), &[root])?;
    assert!(matches!(fixture.cas.run(&request), Outcome::Proved { .. }));
    Ok(())
}

/// All elementary formulas are tested against hand-derived rational expressions.
/// ´test:integration:generated-calculus-laws´
#[test]
fn generated_calculus_laws() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let variable = fixture.variable("x")?;
    let other = fixture.variable("y")?;
    let one = fixture.number("1")?;
    let two = fixture.number("2")?;
    let square = fixture.term(Operator::IntegerPower(2), std::slice::from_ref(&variable))?;
    let twice = fixture.term(Operator::Mul, &[two, variable.clone()])?;
    let denominator = fixture.term(Operator::IntegerPower(2), std::slice::from_ref(&other))?;
    let quotient = fixture.term(Operator::Div, &[variable.clone(), other.clone()])?;
    let reciprocal = fixture.term(Operator::Div, &[one.clone(), other.clone()])?;
    let negative = fixture.term(Operator::Neg, std::slice::from_ref(&variable))?;
    let minus_one = fixture.number("-1")?;
    let added = fixture.term(Operator::Add, &[square.clone(), variable.clone()])?;
    let added_derivative = fixture.term(Operator::Add, &[twice.clone(), one.clone()])?;
    let product = fixture.term(Operator::Mul, &[variable, other.clone()])?;
    for (input, expected) in [
        (square, twice),
        (quotient, reciprocal),
        (negative, minus_one),
        (added, added_derivative),
        (product, other),
    ] {
        let request = fixture.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: fixture.domain.clone(),
            },
            &[input],
        )?;
        let result = completed(fixture.cas.run(&request))?;
        equal(
            &mut fixture,
            crate::testing::witness::right(result.witness.judgment())?,
            &expected,
        )?;
        replay(&fixture, &result)?;
    }
    let reciprocal_square = fixture.term(Operator::Div, &[one, denominator])?;
    let request = fixture.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: fixture.domain.clone(),
        },
        &[reciprocal_square],
    )?;
    let result = completed(fixture.cas.run(&request))?;
    assert!(matches!(
            fixture.cas.expression(crate::testing::witness::right(result.witness.judgment())?, &mut crate::testing::budgets::graph_budget()?)?.0,
        Operator::Rational(value) if value.is_zero()));
    Ok(())
}

/// Strict zero and negative powers retain nonzero while exponent one adds no guard.
/// ´test:integration:generated-power-domains´
#[test]
fn generated_power_domains() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    for exponent in [-2, 0, 1] {
        let power = fixture.term(
            Operator::IntegerPower(exponent),
            std::slice::from_ref(&variable),
        )?;
        let request = fixture.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: fixture.domain.clone(),
            },
            &[power],
        )?;
        let result = completed(fixture.cas.run(&request))?;
        assert_eq!(
            result.witness.judgment().residuals.is_empty(),
            exponent == 1
        );
        if exponent != 1 {
            assert_eq!(
                result.witness.judgment().residuals,
                vec![crate::testing::witness::guarded(
                    &mut fixture.cas,
                    &fixture.context,
                    nrz_cas::proof::GuardKind::NonZero,
                    &variable
                )?],
            );
        }
        replay(&fixture, &result)?;
    }
    Ok(())
}

/// Definedness is retained even when the formal derivative or simplified expression is zero.
/// ´test:integration:generated-zero-domain´
#[test]
fn generated_zero_domain() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let zero = fixture.number("0")?;
    let invalid = fixture.term(Operator::Div, &[variable, zero.clone()])?;
    let input = fixture.term(Operator::Mul, &[zero, invalid])?;
    for operation in [
        Task::Simplify,
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: fixture.domain.clone(),
        },
    ] {
        let request = fixture.request(operation, std::slice::from_ref(&input))?;
        assert!(matches!(
            fixture.cas.run(&request),
            Outcome::Refused {
                fault: Fault {
                    kind: FaultKind::Invalid(InvalidCode::RefutedDomain),
                    ..
                },
                ..
            }
        ));
    }
    Ok(())
}

/// Duplicate independent variables are refused before publishing a partial Jacobian.
/// ´test:integration:generated-jacobian-order´
#[test]
fn generated_jacobian_order() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let variable = fixture.variable("x")?;
    let other = fixture.variable("y")?;
    let request = fixture.request(
        Task::Jacobian(vec!["y".into(), "x".into()]),
        &[variable.clone(), other],
    )?;
    let result = completed(fixture.cas.run(&request))?;
    let cells = fixture.cas.operands(
        crate::testing::witness::right(result.witness.judgment())?,
        &mut budget()?,
    )?;
    for (cell, expected) in cells.iter().zip([0, 1, 1, 0]) {
        let (operator, _) = fixture
            .cas
            .expression(cell, &mut crate::testing::budgets::graph_budget()?)?;
        assert_eq!(
            *operator,
            Operator::Rational(Rational::from_ratio(expected, 1, &mut budget()?)?),
        );
    }
    replay(&fixture, &result)?;
    let repeated = fixture.request(Task::Jacobian(vec!["x".into(), "x".into()]), &[variable])?;
    let before = fixture.cas.counts();
    assert!(matches!(
        fixture.cas.run(&repeated),
        Outcome::Invalid { .. }
    ));
    assert_eq!(fixture.cas.counts(), before);
    Ok(())
}

/// Frozen certification ignores syntax edges and changes only when a checked cheaper route lands.
/// ´test:integration:frozen-cost-snapshots´
#[test]
fn frozen_cost_snapshots() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let zero = fixture.number("0")?;
    let sum = fixture.term(Operator::Add, &[variable.clone(), zero])?;
    let proof = fixture.cas.check_proof(
        &fixture.context,
        &[equality(
            &fixture.context,
            &fixture.domain,
            Primitive::Jets,
            &sum,
            &variable,
        )],
        &mut budget()?,
    )?;
    let first = fixture.cas.certify_frozen_cost(
        proof.judgment(),
        &CostPolicy::default(),
        &mut budget()?,
    )?;
    assert_eq!(first.shortest_cost(), Some(4));
    assert_eq!(first.settled(), 2);
    fixture.cas.register_derived_with_policy(
        &proof,
        proof.judgment(),
        &CostPolicy::default(),
        1,
        &mut budget()?,
    )?;
    let second = fixture.cas.certify_frozen_cost(
        proof.judgment(),
        &CostPolicy::default(),
        &mut budget()?,
    )?;
    assert_eq!(second.shortest_cost(), Some(1));
    assert_ne!(first.manifest(), second.manifest());
    assert_eq!(first.shortest_cost(), Some(4));
    assert!(
        fixture
            .cas
            .register_derived_with_policy(
                &proof,
                proof.judgment(),
                &CostPolicy::default(),
                1,
                &mut budget()?
            )
            .is_err()
    );
    let mut tiny = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(
        fixture
            .cas
            .certify_frozen_cost(proof.judgment(), &CostPolicy::default(), &mut tiny,)
            .is_err()
    );
    Ok(())
}

/// Policy changes discard old improvement records while the underlying theorem stays reusable.
/// ´test:integration:versioned-cost-policies´
#[test]
fn versioned_cost_policies() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let zero = fixture.number("0")?;
    let sum = fixture.term(Operator::Add, &[variable.clone(), zero])?;
    let proof = fixture.cas.check_proof(
        &fixture.context,
        &[equality(
            &fixture.context,
            &fixture.domain,
            Primitive::Jets,
            &sum,
            &variable,
        )],
        &mut budget()?,
    )?;
    fixture
        .cas
        .register_derived(&proof, proof.judgment(), 1, &mut budget()?)?;
    let mut rules: Vec<_> = CostPolicy::default().rules().to_vec();
    for rule in &mut rules {
        rule.weight = 7;
    }
    let policy = fixture
        .cas
        .admit_cost_policy("fixture".into(), 1, &rules, &mut budget()?)?;
    let certificate = fixture
        .cas
        .certify_frozen_cost(proof.judgment(), &policy, &mut budget()?)?;
    assert_eq!(certificate.shortest_cost(), Some(7));
    fixture.cas.register_derived_with_policy(
        &proof,
        proof.judgment(),
        &policy,
        2,
        &mut budget()?,
    )?;
    assert_eq!(
        fixture
            .cas
            .certify_frozen_cost(proof.judgment(), &policy, &mut budget()?)?
            .shortest_cost(),
        Some(2),
    );
    let old = fixture.cas.counts();
    rules.first_mut().ok_or("missing policy rule")?.weight = 8;
    assert!(
        fixture
            .cas
            .admit_cost_policy("fixture".into(), 1, &rules, &mut budget()?)
            .is_err()
    );
    assert_eq!(fixture.cas.counts(), old);
    rules.first_mut().ok_or("missing policy rule")?.weight = 7;
    let policy = fixture
        .cas
        .admit_cost_policy("fixture".into(), 2, &rules, &mut budget()?)?;
    assert_eq!(
        fixture
            .cas
            .certify_frozen_cost(proof.judgment(), &policy, &mut budget()?)?
            .shortest_cost(),
        Some(7),
    );
    Ok(())
}

fn retain_unrelated_proof(fixture: &mut Fixture, jets: bool, shortcut: bool) -> TestResult {
    let foreign_context = crate::testing::builders::core_context(
        &mut fixture.cas,
        crate::testing::builders::environment(Field::Real, &["y"]),
        Vec::new(),
        &mut budget()?,
    )?;
    let foreign_domain = fixture
        .cas
        .admissible_region(&foreign_context, &mut budget()?)?;
    let variable = crate::testing::builders::expression(
        &mut fixture.cas,
        &foreign_context,
        Operator::Free("y".into()),
        real(),
        &[],
        &mut budget()?,
    )?;
    let zero =
        crate::testing::builders::number(&mut fixture.cas, &foreign_context, real(), "0", budget)?;
    let sum = crate::testing::builders::expression(
        &mut fixture.cas,
        &foreign_context,
        Operator::Add,
        real(),
        &[variable.clone(), zero],
        &mut budget()?,
    )?;
    let unrelated = fixture.cas.check_proof(
        &foreign_context,
        &[equality(
            &foreign_context,
            &foreign_domain,
            if jets {
                Primitive::Jets
            } else {
                Primitive::Reflexivity
            },
            if jets { &sum } else { &variable },
            &variable,
        )],
        &mut budget()?,
    )?;
    if shortcut {
        fixture.cas.register_derived_with_policy(
            &unrelated,
            unrelated.judgment(),
            &CostPolicy::default(),
            1,
            &mut budget()?,
        )?;
    }
    Ok(())
}

fn measured_unrelated(
    large: bool,
    jets: bool,
    shortcut: bool,
) -> TestResult<(u64, u64, Option<u64>)> {
    let mut fixture = Fixture::new(&["x"])?;
    let one = fixture.number("1")?;
    let local = fixture.cas.check_proof(
        &fixture.context,
        &[equality(
            &fixture.context,
            &fixture.domain,
            Primitive::Reflexivity,
            &one,
            &one,
        )],
        &mut budget()?,
    )?;
    retain_unrelated_proof(&mut fixture, jets, shortcut)?;
    let rules = if large {
        CostPolicy::default().rules().to_vec()
    } else {
        CostPolicy::default()
            .rules()
            .iter()
            .copied()
            .filter(|rule| {
                matches!(
                    rule.primitive,
                    Primitive::Reflexivity | Primitive::RationalIdentity
                )
            })
            .collect()
    };
    let costs = fixture.cas.admit_cost_policy(
        if large { "large-ids" } else { "small-ids" }.into(),
        1,
        &rules,
        &mut budget()?,
    )?;
    let mut frozen_budget = budget()?;
    let certificate =
        fixture
            .cas
            .certify_frozen_cost(local.judgment(), &costs, &mut frozen_budget)?;
    let request = fixture.request(Task::Simplify, &[one])?;
    let work = match fixture.cas.run_with_policy(
        &request,
        &SearchPolicy {
            costs,
            ..SearchPolicy::default()
        },
    ) {
        Outcome::Proved { usage, .. } => usage.work,
        other => return Err(format!("unrelated proof affected search: {other:?}").into()),
    };
    Ok((
        work,
        frozen_budget.usage().work,
        certificate.shortest_cost(),
    ))
}

/// An unrelated retained rule omitted from a catalog changes neither search nor frozen Work.
/// The same store shape, retained proof and shortcut hold the whole-store scan fixed.
/// ´test:integration:omitted-rule-unrelated-retained-proof´
#[test]
fn omitted_rule_unrelated_retained_proof() -> TestResult {
    assert_eq!(
        measured_unrelated(false, true, true)?,
        measured_unrelated(true, true, true)?
    );
    Ok(())
}

/// A proof using an omitted rule may be added without changing this request's Work.
/// The absent side retains one different-context proof, fixing whole-store scan cost.
/// ´test:integration:omitted-rule-proof-present-absent´
#[test]
fn omitted_rule_proof_present_absent() -> TestResult {
    assert_eq!(
        measured_unrelated(false, false, false)?,
        measured_unrelated(false, true, false)?
    );
    Ok(())
}

/// Same-context omitted proofs and their shortcuts cannot enter a frozen cost or search route.
/// An eligible proof still proves the request, while the omitted search action stays unavailable.
/// ´test:integration:omitted-rule-same-context-filters´
#[expect(
    clippy::too_many_lines,
    reason = "both policy outcomes share the same proof and request fixture"
)]
#[test]
fn omitted_rule_same_context_filters() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let x = fixture.variable("x")?;
    let zero = fixture.number("0")?;
    let sum = fixture.term(Operator::Add, &[x.clone(), zero])?;
    let rules: Vec<_> = CostPolicy::default()
        .rules()
        .iter()
        .copied()
        .filter(|rule| rule.primitive == Primitive::Reflexivity)
        .collect();
    let costs =
        fixture
            .cas
            .admit_cost_policy("reflexive-only".into(), 1, &rules, &mut budget()?)?;
    let eligible = fixture.cas.check_proof(
        &fixture.context,
        &[equality(
            &fixture.context,
            &fixture.domain,
            Primitive::Reflexivity,
            &x,
            &x,
        )],
        &mut budget()?,
    )?;
    let absent = fixture
        .cas
        .certify_frozen_cost(eligible.judgment(), &costs, &mut budget()?)?;
    let omitted = fixture.cas.check_proof(
        &fixture.context,
        &[equality(
            &fixture.context,
            &fixture.domain,
            Primitive::Jets,
            &sum,
            &x,
        )],
        &mut budget()?,
    )?;
    let after_proof =
        fixture
            .cas
            .certify_frozen_cost(eligible.judgment(), &costs, &mut budget()?)?;
    assert_eq!(after_proof.shortest_cost(), absent.shortest_cost());
    assert_eq!(after_proof.manifest(), absent.manifest());
    let target = fixture
        .cas
        .certify_frozen_cost(omitted.judgment(), &costs, &mut budget()?)?;
    assert_eq!(target.shortest_cost(), None);
    assert_eq!(target.settled(), 1);
    fixture.cas.register_derived_with_policy(
        &omitted,
        omitted.judgment(),
        &costs,
        1,
        &mut budget()?,
    )?;
    let after_shortcut =
        fixture
            .cas
            .certify_frozen_cost(eligible.judgment(), &costs, &mut budget()?)?;
    assert_eq!(after_shortcut.shortest_cost(), absent.shortest_cost());
    assert_eq!(after_shortcut.manifest(), absent.manifest());
    let target_after_shortcut =
        fixture
            .cas
            .certify_frozen_cost(omitted.judgment(), &costs, &mut budget()?)?;
    assert_eq!(target_after_shortcut.shortest_cost(), None);
    assert_eq!(target_after_shortcut.manifest(), target.manifest());
    let request = fixture.request(Task::Simplify, std::slice::from_ref(&x))?;
    assert!(matches!(
        fixture.cas.run_with_policy(
            &request,
            &SearchPolicy {
                costs: costs.clone(),
                ..SearchPolicy::default()
            }
        ),
        Outcome::Proved { .. }
    ));
    let request = fixture.request(
        Task::Equal {
            domain: fixture.domain.clone(),
            domain_contract: nrz_cas::proof::DomainContract::DefinedAndEqual,
        },
        &[sum, x],
    )?;
    assert!(!matches!(
        fixture.cas.run_with_policy(
            &request,
            &SearchPolicy {
                costs,
                ..SearchPolicy::default()
            }
        ),
        Outcome::Proved { .. } | Outcome::Conditional { .. } | Outcome::Invalid { .. }
    ));
    let default = fixture
        .cas
        .run_with_policy(&request, &SearchPolicy::default());
    assert!(matches!(default, Outcome::Proved { .. }));
    Ok(())
}

/// No match or replay allowance can silently mint a successful new derivation.
/// ´test:integration:search-resource-refusals´
#[test]
fn search_resource_refusals() -> TestResult {
    for (kind, no_replay) in [
        (BudgetKind::MatchAttempts, false),
        (BudgetKind::ReplayWork, true),
    ] {
        let mut fixture = Fixture::new(&["x"])?;
        let variable = fixture.variable("x")?;
        let one = fixture.number("1")?;
        let quotient = fixture.term(Operator::Div, &[variable.clone(), variable])?;
        let mut request = fixture.request(
            Task::Equal {
                domain: fixture.domain.clone(),
                domain_contract: nrz_cas::proof::DomainContract::DefinedAndEqual,
            },
            &[quotient, one],
        )?;
        if no_replay {
            request.limits.replay_work = Some(0);
        } else {
            request.limits.match_attempts = Some(0);
        }
        let outcome = fixture.cas.run(&request);
        let Outcome::Exhausted { fault, .. } = outcome else {
            return Err(format!("expected named exhaustion: {outcome:?}").into());
        };
        assert!(matches!(fault.kind, FaultKind::Exhausted { budget, .. } if budget == kind));
    }
    Ok(())
}

/// The output boundary preserves an in-store verified handle and marks it `NotExported`.
/// ´test:integration:generated-output-boundary´
#[test]
fn generated_output_boundary() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let mut request = fixture.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: fixture.domain.clone(),
        },
        &[variable],
    )?;
    request.limits.output_bytes = Some(0);
    let result = completed(fixture.cas.run(&request))?;
    assert!(result.response.is_none());
    assert!(result.witness.is_discharged());
    assert_ne!(
        fixture
            .cas
            .export_witness(&result.witness, &mut budget()?)?,
        [] as [u8; 0]
    );
    Ok(())
}

/// Conditional-result refusal does not erase a denominator obligation.
/// ´test:integration:search-requires-discharged-domain´
#[test]
fn search_requires_discharged_domain() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let one = fixture.number("1")?;
    let quotient = fixture.term(Operator::Div, &[variable.clone(), variable])?;
    let request = fixture.request(
        Task::Equal {
            domain: fixture.domain.clone(),
            domain_contract: nrz_cas::proof::DomainContract::DefinedAndEqual,
        },
        &[quotient, one],
    )?;
    let outcome = fixture.cas.run_with_policy(
        &request,
        &SearchPolicy {
            allow_conditional: false,
            ..SearchPolicy::default()
        },
    );
    assert!(matches!(outcome, Outcome::Unresolved { .. }));
    Ok(())
}

/// Independent stores with identical request order emit identical response and witness bytes.
/// ´test:integration:generated-request-determinism´
#[test]
fn generated_request_determinism() -> TestResult {
    let build = || -> TestResult<(Vec<u8>, Vec<u8>)> {
        let mut fixture = Fixture::new(&["x"])?;
        let variable = fixture.variable("x")?;
        let cubic = fixture.term(Operator::IntegerPower(3), &[variable])?;
        let request = fixture.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: fixture.domain.clone(),
            },
            &[cubic],
        )?;
        let result = completed(fixture.cas.run(&request))?;
        let bytes = replay(&fixture, &result)?;
        Ok((bytes, result.response.ok_or("response was not exported")?))
    };
    assert_eq!(build()?, build()?);
    Ok(())
}

/// A missing elementary function rule reports its exact pending expression, without a whole result.
/// ´test:integration:generated-function-remains-pending´
#[test]
fn generated_function_remains_pending() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let handles = fixture.cas.admit(
        &[
            Draft::Header(nrz_cas::domain::HeaderDraft::Core(Environment {
                declarations: vec![
                    Declaration {
                        key: "x".into(),
                        display_name: "x".into(),
                        sort: real(),
                    },
                    Declaration {
                        key: "f".into(),
                        display_name: "f".into(),
                        sort: Sort::Function {
                            inputs: vec![AtomicSort::Scalar(Field::Real)],
                            output: AtomicSort::Scalar(Field::Real),
                        },
                    },
                ],
                ..Environment::default()
            })),
            Draft::Region(nrz_cas::domain::RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: nrz_cas::domain::AmbientDomain::Assignments,
                expression: nrz_cas::domain::RegionExpr::Ambient,
            }),
            Draft::Context(nrz_cas::domain::ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
        ],
        &mut budget()?,
    )?;
    fixture.context = at(&handles, 2)?;
    fixture.domain = fixture.cas.admissible_region(
        &fixture.context,
        &mut crate::testing::budgets::graph_budget()?,
    )?;
    let variable = fixture.variable("x")?;
    let call = fixture.term(Operator::Call("f".into()), &[variable])?;
    let request = fixture.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: fixture.domain.clone(),
        },
        std::slice::from_ref(&call),
    )?;
    let outcome = fixture.cas.run(&request);
    let Outcome::Unresolved {
        blocker: Some(fault),
        ..
    } = outcome
    else {
        return Err(format!("expected pending function: {outcome:?}").into());
    };
    assert_eq!(
        fault.kind,
        FaultKind::Invalid(InvalidCode::UnsupportedFragment)
    );
    assert_eq!(fault.location.logical_id, Some(call.logical_id().serial));
    Ok(())
}

/// A different caller endpoint still fails portable replay after automatic generation.
/// ´test:integration:generated-expected-claim-refusal´
#[test]
fn generated_expected_claim_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let zero = fixture.number("0")?;
    let request = fixture.request(
        Task::Differentiate {
            coordinate: "x".into(),
            order: 1,
            layer: nrz_cas::domain::Layer::Pointwise,
            domain: fixture.domain.clone(),
        },
        std::slice::from_ref(&variable),
    )?;
    let result = completed(fixture.cas.run(&request))?;
    let bytes = fixture
        .cas
        .export_witness(&result.witness, &mut budget()?)?;
    let wrong = Judgment {
        context: fixture.context.clone(),
        layer: nrz_cas::domain::Layer::Pointwise,
        space: None,
        statement: Statement::DerivativeOn {
            function: variable,
            derivative: zero,
            coordinate: "x".into(),
            domain: fixture.domain.clone(),
        },
        residuals: Vec::new(),
    };
    assert!(fixture.cas.replay(&bytes, &wrong, &mut budget()?).is_err());
    Ok(())
}

/// Even an empty frozen path cannot discard a nonzero domain requirement.
/// ´test:integration:frozen-domain-refusal´
#[test]
fn frozen_domain_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let variable = fixture.variable("x")?;
    let quotient = fixture.term(Operator::Div, &[variable.clone(), variable])?;
    let claim = Judgment {
        context: fixture.context.clone(),
        layer: nrz_cas::domain::Layer::Pointwise,
        space: None,
        statement: Statement::Equality {
            left: quotient.clone(),
            right: quotient,
            domain: fixture.domain.clone(),
            domain_contract: nrz_cas::proof::DomainContract::DefinedAndEqual,
        },
        residuals: Vec::new(),
    };
    let before = fixture.cas.counts();
    assert!(
        fixture
            .cas
            .certify_frozen_cost(&claim, &CostPolicy::default(), &mut budget()?,)
            .is_err()
    );
    assert_eq!(fixture.cas.counts(), before);
    Ok(())
}

/// An unrelated same-context equality leaves the scalar search receipt unchanged.
/// ´test:integration:scalar-search-unrelated-known-work´
#[test]
fn scalar_search_unrelated_known_work() -> TestResult {
    let run = |retained: bool| -> TestResult<(u64, u64, u64)> {
        let mut fixture = Fixture::new(&["x"])?;
        let one = fixture.number("1")?;
        let variable = fixture.variable("x")?;
        let request = fixture.request(Task::Simplify, &[one])?;
        if retained {
            fixture.cas.check_proof(
                &fixture.context,
                &[equality(
                    &fixture.context,
                    &fixture.domain,
                    Primitive::Reflexivity,
                    &variable,
                    &variable,
                )],
                &mut budget()?,
            )?;
        }
        let Outcome::Proved { usage, result, .. } = fixture
            .cas
            .run_with_policy(&request, &SearchPolicy::default())
        else {
            return Err("scalar search did not prove the request".into());
        };
        Ok((usage.work, result.cost, result.primitive_steps))
    };
    assert_eq!(run(false)?, run(true)?);
    Ok(())
}

/// A matching retained proof that is never attempted adds no search Work.
/// ´test:integration:scalar-search-unattempted-known-work´
#[test]
fn scalar_search_unattempted_known_work() -> TestResult {
    let run = |retained: bool| -> TestResult<u64> {
        let mut fixture = Fixture::new(&["x"])?;
        let variable = fixture.variable("x")?;
        let zero = fixture.number("0")?;
        let sum = fixture.term(Operator::Add, &[variable.clone(), zero])?;
        let request = fixture.request(
            Task::Equal {
                domain: fixture.domain.clone(),
                domain_contract: nrz_cas::proof::DomainContract::DefinedAndEqual,
            },
            &[sum.clone(), sum.clone()],
        )?;
        if retained {
            fixture.cas.check_proof(
                &fixture.context,
                &[equality(
                    &fixture.context,
                    &fixture.domain,
                    Primitive::Jets,
                    &sum,
                    &variable,
                )],
                &mut budget()?,
            )?;
        }
        let Outcome::Proved { usage, .. } = fixture
            .cas
            .run_with_policy(&request, &SearchPolicy::default())
        else {
            return Err("equal endpoints were not proved".into());
        };
        Ok(usage.work)
    };
    assert_eq!(run(false)?, run(true)?);
    Ok(())
}
