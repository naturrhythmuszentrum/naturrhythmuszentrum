// SPDX-License-Identifier: AGPL-3.0-only
//! Public checked chain-step identities and refusal boundaries.

use crate::test_api::Handle;
use crate::test_api::limits::{Budget, BudgetKind};
use crate::test_api::proof::Primitive;
use crate::test_api::proof::{ChainCell, VerifiedWitness};
use crate::test_api::syntax::Operator;
use crate::test_api::{FaultKind, InvalidCode};
use crate::testing::budgets::derivation_budget as budget;
use crate::testing::common::TestResult;
use crate::testing::requests::Fixture;
use crate::testing::witness;

const FIRST: ChainCell = ChainCell { row: 0, column: 0 };

fn variable_derivative(fixture: &mut Fixture, key: &str) -> TestResult<(Handle, VerifiedWitness)> {
    let variable = fixture.variable(key)?;
    let one = fixture.number("1")?;
    let premise = witness::derivative(
        &fixture.context,
        &fixture.domain,
        Primitive::DifferentiateVariable,
        &variable,
        &one,
        &[],
    );
    let checked = fixture
        .cas
        .check_proof(&fixture.context, &[premise], &mut budget()?)?;
    Ok((variable, checked))
}

fn power_formula(
    fixture: &mut Fixture,
    base: &Handle,
    incoming: &Handle,
    exponent: i64,
) -> TestResult<(Handle, Handle)> {
    let function = fixture.term(Operator::IntegerPower(exponent), std::slice::from_ref(base))?;
    let coefficient = fixture.number(&exponent.to_string())?;
    let power = fixture.term(
        Operator::IntegerPower(exponent - 1),
        std::slice::from_ref(base),
    )?;
    let local = fixture.term(Operator::Mul, &[coefficient, power])?;
    let derivative = fixture.term(Operator::Mul, &[local, incoming.clone()])?;
    Ok((function, derivative))
}

fn reciprocal_formula(
    fixture: &mut Fixture,
    base: &Handle,
    incoming: &Handle,
    coordinate: &str,
) -> TestResult<(Handle, Handle, VerifiedWitness)> {
    let one = fixture.number("1")?;
    let zero = fixture.number("0")?;
    let mut draft = witness::derivative(
        &fixture.context,
        &fixture.domain,
        Primitive::DifferentiateConstant,
        &one,
        &zero,
        &[],
    );
    if let crate::test_api::proof::Statement::DerivativeOn {
        coordinate: key, ..
    } = &mut draft.conclusion
    {
        *key = coordinate.into();
    }
    let constant = fixture
        .cas
        .check_proof(&fixture.context, &[draft], &mut budget()?)?;
    let function = fixture.term(Operator::Div, &[one, base.clone()])?;
    let square = fixture.term(Operator::IntegerPower(2), std::slice::from_ref(&function))?;
    let local = fixture.term(Operator::Neg, &[square])?;
    let derivative = fixture.term(Operator::Mul, &[local, incoming.clone()])?;
    Ok((function, derivative, constant))
}

fn derivative_of(witness: &VerifiedWitness) -> TestResult<Handle> {
    let crate::test_api::proof::Statement::DerivativeOn { derivative, .. } =
        &witness.judgment().statement
    else {
        return Err("expected derivative judgment".into());
    };
    Ok(derivative.clone())
}

/// Two local steps prove the expected fourth-power derivative independently.
/// ´test:integration:cas-chain-square-after-square´
#[test]
fn cas_chain_square_after_square() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, first_derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let first = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &first_derivative,
        "x",
        &[(&seed, FIRST)],
        &mut budget()?,
    )?;
    let (fourth, fourth_derivative) = power_formula(&mut fixture, &square, &first_derivative, 2)?;
    let second = fixture.cas.check_chain_step(
        &fixture.context,
        &fourth,
        &fourth_derivative,
        "x",
        &[(&first, FIRST)],
        &mut budget()?,
    )?;
    let four = fixture.number("4")?;
    let cube = fixture.term(Operator::IntegerPower(3), &[x])?;
    let expected = fixture.term(Operator::Mul, &[four, cube])?;
    fixture.cas.check_proof(
        &fixture.context,
        &[witness::equality(
            &fixture.context,
            &fixture.domain,
            Primitive::RationalIdentity,
            &fourth_derivative,
            &expected,
        )],
        &mut budget()?,
    )?;
    assert_eq!(second.judgment().residuals, []);
    Ok(())
}

/// A binary local product consumes two cells in operand order.
/// ´test:integration:cas-chain-two-ordered-premises´
#[test]
fn cas_chain_two_ordered_premises() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let (x, dx) = variable_derivative(&mut fixture, "x")?;
    let y = fixture.variable("y")?;
    let one = derivative_of(&dx)?;
    let zero = fixture.number("0")?;
    let mut draft = witness::derivative(
        &fixture.context,
        &fixture.domain,
        Primitive::DifferentiateVariable,
        &y,
        &zero,
        &[],
    );
    if let crate::test_api::proof::Statement::DerivativeOn { coordinate, .. } =
        &mut draft.conclusion
    {
        *coordinate = "x".into();
    }
    let dy = fixture
        .cas
        .check_proof(&fixture.context, &[draft], &mut budget()?)?;
    let product = fixture.term(Operator::Mul, &[x.clone(), y.clone()])?;
    let first = fixture.term(Operator::Mul, &[one, y])?;
    let second = fixture.term(Operator::Mul, &[x, zero])?;
    let derivative = fixture.term(Operator::Add, &[first, second])?;
    let checked = fixture.cas.check_chain_step(
        &fixture.context,
        &product,
        &derivative,
        "x",
        &[(&dx, FIRST), (&dy, FIRST)],
        &mut budget()?,
    )?;
    assert_eq!(derivative_of(&checked)?, derivative);
    let swapped = fixture.cas.check_chain_step(
        &fixture.context,
        &product,
        &derivative,
        "x",
        &[(&dy, FIRST), (&dx, FIRST)],
        &mut budget()?,
    );
    assert!(
        matches!(swapped, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    Ok(())
}

/// A truncated ordered-cell certificate cannot replay as a complete theorem.
/// ´test:integration:cas-chain-truncated-cell-list-refusal´
#[test]
fn cas_chain_truncated_cell_list_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let checked = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &derivative,
        "x",
        &[(&seed, FIRST)],
        &mut budget()?,
    )?;
    let mut bytes = fixture.cas.export_witness(&checked, &mut budget()?)?;
    bytes.pop().ok_or("empty chain witness")?;
    assert!(fixture.cas.inspect(&bytes, &mut budget()?).is_err());
    Ok(())
}

/// Reciprocal after Square retains the original nonzero value-node guard.
/// ´test:integration:cas-chain-reciprocal-after-square-guard´
#[test]
fn cas_chain_reciprocal_after_square_guard() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, first_derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let first = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &first_derivative,
        "x",
        &[(&seed, FIRST)],
        &mut budget()?,
    )?;
    let (reciprocal, partial, constant) =
        reciprocal_formula(&mut fixture, &square, &first_derivative, "x")?;
    let second = fixture.cas.check_chain_step(
        &fixture.context,
        &reciprocal,
        &partial,
        "x",
        &[(&constant, FIRST), (&first, FIRST)],
        &mut budget()?,
    )?;
    let minus_two = fixture.number("-2")?;
    let cube = fixture.term(Operator::IntegerPower(3), std::slice::from_ref(&x))?;
    let expected = fixture.term(Operator::Div, &[minus_two, cube])?;
    fixture.cas.check_proof(
        &fixture.context,
        &[witness::equality(
            &fixture.context,
            &fixture.domain,
            Primitive::RationalIdentity,
            &partial,
            &expected,
        )],
        &mut budget()?,
    )?;
    let guards = &second.judgment().residuals;
    assert_ne!(guards.as_slice(), &[]);
    // CAS keeps the exact `square != 0` requirement in the proof and reduces
    // the unresolved condition to `x != 0` for this positive integer power.
    let mut retained = false;
    for guard in guards {
        let arguments = fixture
            .cas
            .predicate_arguments(&guard.predicate, &mut budget()?)?;
        retained |= arguments.contains(&x);
    }
    assert!(retained);
    Ok(())
}

/// A zero incoming derivative cannot erase a reciprocal value-domain guard.
/// ´test:integration:cas-chain-zero-seed-keeps-reciprocal-guard´
#[test]
fn cas_chain_zero_seed_keeps_reciprocal_guard() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let x = fixture.variable("x")?;
    let zero = fixture.number("0")?;
    let mut seed_draft = witness::derivative(
        &fixture.context,
        &fixture.domain,
        Primitive::DifferentiateVariable,
        &x,
        &zero,
        &[],
    );
    if let crate::test_api::proof::Statement::DerivativeOn { coordinate, .. } =
        &mut seed_draft.conclusion
    {
        *coordinate = "y".into();
    }
    let seed = fixture
        .cas
        .check_proof(&fixture.context, &[seed_draft], &mut budget()?)?;
    let (square, first_derivative) = power_formula(&mut fixture, &x, &zero, 2)?;
    let first = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &first_derivative,
        "y",
        &[(&seed, FIRST)],
        &mut budget()?,
    )?;
    let (reciprocal, derivative, constant) =
        reciprocal_formula(&mut fixture, &square, &first_derivative, "y")?;
    let second = fixture.cas.check_chain_step(
        &fixture.context,
        &reciprocal,
        &derivative,
        "y",
        &[(&constant, FIRST), (&first, FIRST)],
        &mut budget()?,
    )?;
    assert_ne!(second.judgment().residuals.as_slice(), &[]);
    Ok(())
}

/// A selected cell outside its checked judgment's shape refuses.
/// ´test:integration:cas-chain-premise-out-of-shape-refusal´
#[test]
fn cas_chain_premise_out_of_shape_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let out_of_shape = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &derivative,
        "x",
        &[(&seed, ChainCell { row: 1, column: 0 })],
        &mut budget()?,
    );
    assert!(
        matches!(out_of_shape, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    Ok(())
}

/// A multi-column Jacobian cannot supply a nonexistent selected column.
/// ´test:integration:cas-chain-jacobian-column-refusal´
#[test]
fn cas_chain_jacobian_column_refusal() -> TestResult {
    let (mut fixture, original, _) = crate::testing::jacobians::product()?;
    let coordinates = crate::testing::jacobians::coordinates();
    let key = fixture.cas.source_jacobian_key(
        &fixture.context,
        &original,
        &coordinates,
        &mut crate::testing::map_inverses::ledger()?,
    )?;
    let jacobian = fixture
        .cas
        .source_jacobian(&key, &mut crate::testing::map_inverses::ledger()?)?;
    let function = fixture.term(
        Operator::IntegerPower(2),
        crate::testing::common::real(),
        std::slice::from_ref(&original),
    )?;
    let refused = fixture.cas.check_chain_step(
        &fixture.context,
        &function,
        &original,
        "x",
        &[(jacobian.witness(), ChainCell { row: 0, column: 2 })],
        &mut budget()?,
    );
    assert!(
        matches!(refused, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    Ok(())
}

/// An equality cell cannot stand in for a checked derivative.
/// ´test:integration:cas-chain-premise-wrong-kind-refusal´
#[test]
fn cas_chain_premise_wrong_kind_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let equality = fixture.cas.check_proof(
        &fixture.context,
        &[witness::equality(
            &fixture.context,
            &fixture.domain,
            Primitive::Reflexivity,
            &x,
            &x,
        )],
        &mut budget()?,
    )?;
    let wrong_kind = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &derivative,
        "x",
        &[(&equality, FIRST)],
        &mut budget()?,
    );
    assert!(
        matches!(wrong_kind, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    Ok(())
}

/// The selected cell's variable must match the new local partial by identity.
/// ´test:integration:cas-chain-premise-variable-refusal´
#[test]
fn cas_chain_premise_variable_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let different_variable = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &derivative,
        "y",
        &[(&seed, FIRST)],
        &mut budget()?,
    );
    assert!(
        matches!(different_variable, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    Ok(())
}

/// Ordered operands cannot alias until an admitted alias contract exists.
/// ´test:integration:cas-chain-repeated-source-refusal´
#[test]
fn cas_chain_repeated_source_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let product = fixture.term(Operator::Mul, &[x.clone(), x])?;
    let two = fixture.number("2")?;
    let derivative = fixture.term(Operator::Mul, &[two, one])?;
    let result = fixture.cas.check_chain_step(
        &fixture.context,
        &product,
        &derivative,
        "x",
        &[(&seed, FIRST), (&seed, FIRST)],
        &mut budget()?,
    );
    assert!(
        matches!(result, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    Ok(())
}

/// Foreign and changed predecessor evidence cannot authorize a local step.
/// ´test:integration:cas-chain-foreign-and-changed-predecessor-refusal´
#[test]
fn cas_chain_foreign_and_changed_predecessor_refusal() -> TestResult {
    let mut fixture = Fixture::new(&["x", "y"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let y = fixture.variable("y")?;
    let (changed, derivative) = power_formula(&mut fixture, &y, &one, 2)?;
    let changed_result = fixture.cas.check_chain_step(
        &fixture.context,
        &changed,
        &derivative,
        "x",
        &[(&seed, FIRST)],
        &mut budget()?,
    );
    assert!(
        matches!(changed_result, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)))
    );
    let mut foreign = Fixture::new(&["x", "y"])?;
    let (_, foreign_seed) = variable_derivative(&mut foreign, "x")?;
    let (square, derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let foreign_result = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &derivative,
        "x",
        &[(&foreign_seed, FIRST)],
        &mut budget()?,
    );
    assert!(
        matches!(foreign_result, Err(error) if matches!(error.kind, FaultKind::Invalid(InvalidCode::ForeignHandle)))
    );
    Ok(())
}

struct StepAttempt {
    result: Result<VerifiedWitness, crate::test_api::Fault>,
    work: u64,
    bytes: u64,
    registration: Option<Result<(), crate::test_api::Fault>>,
}

fn one_step(work: Option<u64>, retained: Option<u64>) -> TestResult<StepAttempt> {
    let mut fixture = Fixture::new(&["x"])?;
    let (x, seed) = variable_derivative(&mut fixture, "x")?;
    let one = derivative_of(&seed)?;
    let (square, derivative) = power_formula(&mut fixture, &x, &one, 2)?;
    let mut limits = budget()?.limits().clone();
    if let Some(work) = work {
        limits.work = work;
    }
    let mut ledger = Budget::new(limits)?;
    let result = fixture.cas.check_chain_step(
        &fixture.context,
        &square,
        &derivative,
        "x",
        &[(&seed, FIRST)],
        &mut ledger,
    );
    let bytes = fixture.cas.counts().payload_bytes;
    let registration = if result.is_ok() {
        let mut limits = budget()?.limits().clone();
        if let Some(retained) = retained {
            limits.staged_payload_bytes = retained;
        }
        let mut registration = Budget::new(limits)?;
        Some(
            fixture
                .cas
                .with_retained_graph(&mut registration, |_| Ok::<(), crate::test_api::Fault>(())),
        )
    } else {
        None
    };
    Ok(StepAttempt {
        result,
        work: ledger.usage().work,
        bytes,
        registration,
    })
}

/// One local step has exact Work and registered fixture-graph boundaries.
/// ´test:integration:cas-chain-step-work-and-retained-bytes´
#[test]
fn cas_chain_step_work_and_retained_bytes() -> TestResult {
    // One checked local rule: 35,060 Work. The registered fixture graph after
    // one step includes declarations and the seed proof: 7,568 payload bytes
    // plus one 128-byte owner registration header.
    const WORK: u64 = 35_060;
    const GRAPH_BYTES: u64 = 7_568;
    const RETAINED_BYTES: u64 = GRAPH_BYTES + 128;
    let ordinary = one_step(None, None)?;
    ordinary.result?;
    ordinary.registration.ok_or("missing registration")??;
    assert_eq!(ordinary.work, WORK);
    assert_eq!(ordinary.bytes, GRAPH_BYTES);
    let exact = one_step(Some(WORK), Some(RETAINED_BYTES))?;
    exact.result?;
    exact.registration.ok_or("missing exact registration")??;
    assert_eq!(exact.work, WORK);
    assert_eq!(exact.bytes, GRAPH_BYTES);
    let below = one_step(Some(WORK - 1), None)?;
    assert!(
        matches!(below.result, Err(error) if matches!(error.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
    );
    assert!(below.work > 0);
    let below_bytes = one_step(None, Some(RETAINED_BYTES - 1))?;
    below_bytes.result?;
    assert!(
        matches!(below_bytes.registration.ok_or("missing below registration")?, Err(error) if matches!(error.kind, FaultKind::Exhausted { budget: BudgetKind::StagedPayloadBytes, .. }))
    );
    Ok(())
}
