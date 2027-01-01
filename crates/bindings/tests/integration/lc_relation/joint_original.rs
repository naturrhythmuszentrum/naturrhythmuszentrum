// SPDX-License-Identifier: AGPL-3.0-only
//! Independent plain timing original and refusal controls.

use super::support::{TestResult, input, number};
use nrz_bindings::{
    Budget, LcInterval, LcJointBranchBridgeRequest, LcJointBridgeDirection,
    LcJointFiniteUnionBranch, LcJointFiniteUnionRequest, LcJointOriginal, LcJointOriginalError,
    LcJointOriginalRequest, LcJointOriginalSource, LcJointUnionBranchRequest, LcQuantity as Q,
    LcRelation, LcRelationError, LcSampleTimes, LcSharedClock, LcSharedClockPhase, LcSharedTiming,
    Limits,
};
use nrz_cas::{
    Cas, FaultKind, Handle, InvalidCode, Location, Rational,
    enclosure::UnionQuestion,
    limits::BudgetKind,
    pi_bounds::PiBoundCertificate,
    syntax::{Operator, PredicateKind},
};

#[expect(
    clippy::needless_pass_by_value,
    reason = "each call supplies a small operator assertion literal"
)]
fn assert_operator(cas: &Cas, handle: &Handle, expected: Operator) -> TestResult<Vec<Handle>> {
    let mut budget = joint_ledger()?;
    assert_eq!(cas.expression(handle, &mut budget)?.0, &expected);
    Ok(cas.operands(handle, &mut budget)?)
}

fn assert_bound(
    cas: &Cas,
    constraint: &Handle,
    value: &Handle,
    endpoint: Rational,
    lower: bool,
) -> TestResult {
    let predicate = assert_operator(
        cas,
        constraint,
        Operator::Predicate(PredicateKind::NonNegative),
    )?;
    assert_eq!(predicate.len(), 1);
    let difference = assert_operator(cas, &predicate[0], Operator::Sub)?;
    assert_eq!(difference.len(), 2);
    let literal = if lower {
        &difference[1]
    } else {
        &difference[0]
    };
    assert_eq!(
        if lower {
            &difference[0]
        } else {
            &difference[1]
        },
        value
    );
    assert_operator(cas, literal, Operator::Rational(endpoint))?;
    Ok(())
}

fn joint_ledger() -> TestResult<Budget> {
    let limits = Limits {
        work: 100_000_000,
        ..Limits::default()
    };
    Ok(Budget::new(limits)?)
}

fn rational(value: &str) -> TestResult<Rational> {
    Ok(Rational::parse(value, &mut joint_ledger()?)?)
}

fn interval([lower, upper]: [&str; 2]) -> TestResult<LcInterval> {
    Ok(LcInterval::new(
        Some(number(lower)?),
        Some(number(upper)?),
        &mut joint_ledger()?,
    )?)
}

/// ´test:integration:lc-joint-original-shared-source-refusals´
#[test]
fn shared_source_refusals() -> TestResult {
    const FIRST: usize = 0;
    const SECOND: usize = 1;
    let rows = vec![
        input(Q::Rate, Some(number("1")?), Some(number("3")?))?,
        input(Q::Time(0), Some(number("9/10")?), Some(number("11/10")?))?,
        input(Q::Time(1), Some(number("19/10")?), Some(number("21/10")?))?,
        input(
            Q::Phase(FIRST),
            Some(number("17/10")?),
            Some(number("23/10")?),
        )?,
        input(
            Q::Phase(SECOND),
            Some(number("37/10")?),
            Some(number("43/10")?),
        )?,
    ];
    let relation = LcRelation::new("shared epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let offset = interval(["-1/10", "1/10"])?;
    let clock = LcSharedClock::new(
        relation.clone(),
        vec![rational("1")?, rational("2")?],
        &offset,
        &mut joint_ledger()?,
    )?;
    let phase = LcSharedClockPhase::new(
        clock,
        vec![interval(["2", "2"])?, interval(["4", "4"])?],
        &interval(["-1/5", "1/5"])?,
        &mut joint_ledger()?,
    )?;
    let timing = LcSharedTiming::new(
        relation,
        vec![rational("1")?, rational("2")?],
        &[interval(["-1/10", "1/10"])?, interval(["-1/10", "1/10"])?],
        &offset,
        &mut joint_ledger()?,
    )?;
    let plain = fixture()?;
    let mut phase_request = request(&plain)?;
    phase_request.source = LcJointOriginalSource::SharedClockPhase(&phase);
    assert!(matches!(
        LcJointOriginal::new(phase_request, &mut joint_ledger()?),
        Err(LcJointOriginalError::Unsupported)
    ));
    let mut timing_request = request(&plain)?;
    timing_request.source = LcJointOriginalSource::SharedTiming(&timing);
    assert!(matches!(
        LcJointOriginal::new(timing_request, &mut joint_ledger()?),
        Err(LcJointOriginalError::Unsupported)
    ));
    Ok(())
}

fn fixture() -> TestResult<LcSampleTimes> {
    let first_phase = 0;
    let second_phase = 1;
    let rows = vec![
        input(Q::Rate, Some(number("1")?), Some(number("2")?))?,
        input(Q::InitialPhase, Some(number("0")?), Some(number("1")?))?,
        input(Q::Time(0), Some(number("0")?), Some(number("1")?))?,
        input(Q::Time(1), Some(number("2")?), Some(number("6")?))?,
        input(
            Q::Phase(first_phase),
            Some(number("0")?),
            Some(number("2")?),
        )?,
        input(
            Q::Phase(second_phase),
            Some(number("0")?),
            Some(number("2")?),
        )?,
    ];
    let root = LcRelation::new("epoch".into(), 2, rows, &mut joint_ledger()?)?;
    Ok(LcSampleTimes::new(
        root,
        vec![Rational::zero(), Rational::one()],
        &mut joint_ledger()?,
    )?)
}

fn request(source: &LcSampleTimes) -> TestResult<LcJointOriginalRequest<'_>> {
    const TURNS: [i64; 2] = [0, 0];
    const DOMAINS: [[i64; 2]; 2] = [[0, 1], [0, 2]];
    const VERSIONS: [u64; 6] = [1, 2, 3, 4, 5, 6];
    Ok(LcJointOriginalRequest {
        source: LcJointOriginalSource::Plain(source),
        turns: &TURNS,
        turn_domains: &DOMAINS,
        source_versions: &VERSIONS,
        pi: PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::parse("74/375", &mut joint_ledger()?)?,
                Rational::parse("1/239", &mut joint_ledger()?)?,
            ],
            lower: Rational::parse("31/10", &mut joint_ledger()?)?,
            upper: Rational::parse("22/7", &mut joint_ledger()?)?,
        },
        reference: Rational::one(),
        complete: true,
        deterministic: true,
    })
}

/// ´test:integration:lc-joint-original-plain-timing´
#[test]
fn plain_timing_original() -> TestResult {
    let source = fixture()?;
    let original = LcJointOriginal::new(request(&source)?, &mut joint_ledger()?)?;
    assert_eq!(original.occurrence_count(), 6);
    assert_eq!(original.question().constraints.len(), 15);
    let cas = original.store();
    let q = original.question();
    assert_eq!(q.variables.len(), 6);
    for (variable, name) in q
        .variables
        .iter()
        .zip(["a", "alpha", "t_0", "k_0", "t_1", "k_1"])
    {
        assert_operator(cas, variable, Operator::Free(name.to_owned()))?;
    }
    assert_eq!(q.predicates, q.constraints);
    assert_eq!(q.denominators, vec![q.variables[0].clone()]);
    assert_eq!(q.queries.len(), 1);
    assert_eq!(
        assert_operator(
            cas,
            &q.constraints[0],
            Operator::Predicate(PredicateKind::Positive)
        )?,
        vec![q.variables[0].clone()]
    );
    let bounds = [(0, "1", "2"), (1, "0", "1"), (2, "0", "1"), (4, "2", "6")];
    for (index, (variable, low, high)) in bounds.into_iter().enumerate() {
        assert_bound(
            cas,
            &q.constraints[1 + 2 * index],
            &q.variables[variable],
            rational(low)?,
            true,
        )?;
        assert_bound(
            cas,
            &q.constraints[2 + 2 * index],
            &q.variables[variable],
            rational(high)?,
            false,
        )?;
    }
    for (observation, index) in [0, 1].into_iter().zip([9, 11]) {
        let predicate = assert_operator(
            cas,
            &q.constraints[index],
            Operator::Predicate(PredicateKind::NonNegative),
        )?;
        let difference = assert_operator(cas, &predicate[0], Operator::Sub)?;
        assert_operator(cas, &difference[1], Operator::Rational(Rational::zero()))?;
        let phase = assert_operator(cas, &difference[0], Operator::Sub)?;
        let physical = assert_operator(cas, &phase[0], Operator::Add)?;
        assert_eq!(physical[0], q.variables[1]);
        let product = assert_operator(cas, &physical[1], Operator::Mul)?;
        assert_eq!(
            product,
            vec![
                q.variables[0].clone(),
                q.variables[2 + 2 * observation].clone()
            ]
        );
        let shift = assert_operator(cas, &phase[1], Operator::Mul)?;
        let tau = assert_operator(cas, &shift[0], Operator::Mul)?;
        assert_operator(cas, &tau[0], Operator::Rational(rational("2")?))?;
        assert_operator(
            cas,
            &tau[1],
            Operator::Constant(nrz_cas::syntax::Constant::Pi),
        )?;
        assert_eq!(
            assert_operator(cas, &shift[1], Operator::IntegerEmbed)?,
            vec![q.variables[3 + 2 * observation].clone()]
        );
        assert_bound(
            cas,
            &q.constraints[index + 1],
            &difference[0],
            rational("2")?,
            false,
        )?;
    }
    for (index, (turn, end)) in [(3, "2"), (5, "3")].into_iter().enumerate() {
        let range = assert_operator(
            cas,
            &q.constraints[13 + index],
            Operator::Predicate(PredicateKind::IntegerRange),
        )?;
        assert_eq!(range[0], q.variables[turn]);
        assert_operator(cas, &range[1], Operator::Rational(Rational::zero()))?;
        assert_operator(cas, &range[2], Operator::Rational(rational(end)?))?;
    }
    let query = assert_operator(cas, &q.queries[0], Operator::Add)?;
    assert_eq!(query[0], q.variables[1]);
    let product = assert_operator(cas, &query[1], Operator::Mul)?;
    assert_eq!(product[0], q.variables[0]);
    assert_operator(cas, &product[1], Operator::Free("r".into()))?;
    original.check_graph(original.store(), original.question(), &mut joint_ledger()?)?;
    original.check_expected(&request(&source)?, &mut joint_ledger()?)?;
    Ok(())
}

/// ´test:integration:lc-joint-original-repeated-occurrences´
#[test]
fn repeated_occurrences() -> TestResult {
    let first = fixture()?;
    let mut rows = first.relation().inputs().to_vec();
    rows.push(rows[2].clone());
    let root = LcRelation::new("epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let source = LcSampleTimes::new(
        root,
        vec![Rational::zero(), Rational::one()],
        &mut joint_ledger()?,
    )?;
    let versions = [1, 2, 3, 4, 5, 6, 7];
    let mut req = request(&source)?;
    req.source_versions = &versions;
    let original = LcJointOriginal::new(req, &mut joint_ledger()?)?;
    assert_eq!(original.occurrence_count(), 7);
    assert_eq!(original.question().constraints.len(), 17);
    assert_eq!(
        original.question().constraints[5],
        original.question().constraints[13]
    );
    let mut stale = request(&source)?;
    stale.source_versions = &[1, 2, 3, 4, 5, 6, 6];
    assert!(matches!(
        original.check_expected(&stale, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut reordered = request(&source)?;
    reordered.source_versions = &[1, 2, 7, 4, 5, 6, 3];
    assert!(matches!(
        original.check_expected(&reordered, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}

fn graph_refusal(
    original: &LcJointOriginal,
    cas: &Cas,
    question: &UnionQuestion,
) -> TestResult<FaultKind> {
    match original.check_graph(cas, question, &mut joint_ledger()?) {
        Err(LcJointOriginalError::Graph(fault)) => Ok(fault.kind),
        other => Err(format!("expected a graph refusal: {other:?}").into()),
    }
}

/// Distinct original stores cannot exchange graph handles or physical authority.
/// `test:integration:lc-joint-original-cross-store-graph`
#[test]
fn cross_store_graph_and_mutations() -> TestResult {
    let source = fixture()?;
    let other_source = fixture()?;
    let original = LcJointOriginal::new(request(&source)?, &mut joint_ledger()?)?;
    let other = LcJointOriginal::new(request(&other_source)?, &mut joint_ledger()?)?;
    assert!(matches!(
        original.check_expected(&request(&other_source)?, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    for (cas, question) in [
        (other.store(), original.question()),
        (original.store(), other.question()),
        (other.store(), other.question()),
    ] {
        assert_eq!(
            graph_refusal(&original, cas, question)?,
            FaultKind::Invalid(InvalidCode::ForeignHandle)
        );
    }
    let foreign: [fn(&mut UnionQuestion, &UnionQuestion); 5] = [
        |q, o| q.context = o.context.clone(),
        |q, o| q.variables[0] = o.variables[0].clone(),
        |q, o| {
            q.constraints[0] = o.constraints[0].clone();
            q.predicates[0] = o.predicates[0].clone();
        },
        |q, o| q.denominators[0] = o.denominators[0].clone(),
        |q, o| q.queries[0] = o.queries[0].clone(),
    ];
    for substitute in foreign {
        let mut changed = original.question().clone();
        substitute(&mut changed, other.question());
        assert_eq!(
            graph_refusal(&original, original.store(), &changed)?,
            FaultKind::Invalid(InvalidCode::ForeignHandle)
        );
    }
    // Each question remains well formed, so only the complete comparison can refuse it.
    let mutations: [fn(&mut UnionQuestion); 7] = [
        |q| {
            q.constraints.swap(1, 3);
            q.predicates.swap(1, 3);
        },
        |q| {
            q.constraints.pop();
            q.predicates.pop();
        },
        |q| q.predicates.push(q.predicates[0].clone()),
        |q| q.denominators.clear(),
        |q| q.queries.clear(),
        |q| q.variables.swap(0, 1),
        |q| {
            q.solve_problem = Some(q.context.clone());
            q.solve_domain = Some(q.context.clone());
        },
    ];
    for mutate in mutations {
        let mut changed = original.question().clone();
        mutate(&mut changed);
        original
            .store()
            .authenticate_lc_joint_question(&changed, &mut joint_ledger()?)?;
        assert_eq!(
            graph_refusal(&original, original.store(), &changed)?,
            FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
    }
    Ok(())
}

/// ´test:integration:lc-joint-original-unsupported-quantity´
#[test]
fn unsupported_quantity() -> TestResult {
    let first = fixture()?;
    for quantity in [Q::Inductance, Q::Energy, Q::VoltageAmplitude] {
        let mut rows = first.relation().inputs().to_vec();
        rows.push(input(quantity, Some(number("1")?), Some(number("2")?))?);
        let root = LcRelation::new("epoch".into(), 2, rows, &mut joint_ledger()?)?;
        let source = LcSampleTimes::new(
            root,
            vec![Rational::zero(), Rational::one()],
            &mut joint_ledger()?,
        )?;
        let versions = [1, 2, 3, 4, 5, 6, 7];
        let mut req = request(&source)?;
        req.source_versions = &versions;
        assert!(matches!(
            LcJointOriginal::new(req, &mut joint_ledger()?),
            Err(LcJointOriginalError::Unsupported)
        ));
    }
    Ok(())
}

/// ´test:integration:lc-joint-original-identity-refusals´
#[test]
fn identity_refusals() -> TestResult {
    let source = fixture()?;
    let original = LcJointOriginal::new(request(&source)?, &mut joint_ledger()?)?;
    let mut changed = request(&source)?;
    changed.complete = false;
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = request(&source)?;
    changed.deterministic = false;
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = request(&source)?;
    changed.source_versions = &[6, 5, 4, 3, 2, 1];
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = request(&source)?;
    changed.reference = rational("2")?;
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = request(&source)?;
    changed.pi.version += 1;
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = request(&source)?;
    changed.turns = &[1, 0];
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = request(&source)?;
    changed.turn_domains = &[[0, 0], [0, 2]];
    assert!(matches!(
        original.check_expected(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut invalid = request(&source)?;
    invalid.turn_domains = &[[0, i64::MAX], [0, 2]];
    assert!(matches!(
        LcJointOriginal::new(invalid, &mut joint_ledger()?),
        Err(LcJointOriginalError::Unsupported)
    ));
    let foreign = Cas::new(Limits::default())?;
    assert!(matches!(
        original.check_graph(&foreign, original.question(), &mut joint_ledger()?),
        Err(LcJointOriginalError::Graph(_))
    ));
    let mut changed_graph = original.question().clone();
    changed_graph.constraints.reverse();
    assert!(matches!(
        original.check_graph(original.store(), &changed_graph, &mut joint_ledger()?),
        Err(LcJointOriginalError::Graph(_))
    ));
    let root = source.relation();
    let unsupported = LcJointOriginalRequest {
        source: LcJointOriginalSource::Relation(root),
        ..request(&source)?
    };
    assert!(matches!(
        LcJointOriginal::new(unsupported, &mut joint_ledger()?),
        Err(LcJointOriginalError::Unsupported)
    ));
    let rows = source.relation().inputs().to_vec();
    let changed_epoch =
        LcRelation::new("other epoch".into(), 2, rows.clone(), &mut joint_ledger()?)?;
    let changed_epoch = LcSampleTimes::new(
        changed_epoch,
        vec![Rational::zero(), Rational::one()],
        &mut joint_ledger()?,
    )?;
    assert!(!source.shares_allocation(&changed_epoch));
    assert!(matches!(
        original.check_expected(&request(&changed_epoch)?, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut reordered = rows;
    reordered.swap(2, 3);
    let reordered = LcRelation::new("epoch".into(), 2, reordered, &mut joint_ledger()?)?;
    let reordered = LcSampleTimes::new(
        reordered,
        vec![Rational::zero(), Rational::one()],
        &mut joint_ledger()?,
    )?;
    assert!(!source.shares_allocation(&reordered));
    assert!(matches!(
        original.check_expected(&request(&reordered)?, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}

/// ´test:integration:lc-joint-original-work-boundary´
#[test]
fn work_boundary() -> TestResult {
    let source = fixture()?;
    let mut measured = joint_ledger()?;
    measured.work(17, Location::new("prior work"))?;
    LcJointOriginal::new(request(&source)?, &mut measured)?;
    let exact = measured.usage().work;
    assert_eq!(exact, 2_552_016);
    let exact_limits = Limits {
        work: exact,
        ..Limits::default()
    };
    let mut exact_budget = Budget::new(exact_limits)?;
    exact_budget.work(17, Location::new("prior work"))?;
    LcJointOriginal::new(request(&source)?, &mut exact_budget)?;
    assert_eq!(exact_budget.usage().work, exact);
    let below_limits = Limits {
        work: exact - 1,
        ..Limits::default()
    };
    let mut below = Budget::new(below_limits)?;
    below.work(17, Location::new("prior work"))?;
    let error = LcJointOriginal::new(request(&source)?, &mut below)
        .expect_err("one-below Work must refuse");
    assert_eq!(exhaustion(&error), Some(BudgetKind::Work));
    assert!(below.usage().work >= 17);
    let mut spare = Vec::with_capacity(64);
    spare.extend_from_slice(&[1, 2, 3, 4, 5, 6]);
    let mut req = request(&source)?;
    req.source_versions = &spare;
    let mut spare_budget = joint_ledger()?;
    spare_budget.work(17, Location::new("prior work"))?;
    LcJointOriginal::new(req, &mut spare_budget)?;
    assert_eq!(spare_budget.usage().work, exact);
    Ok(())
}

fn minimum_bytes(source: &LcSampleTimes, staged: bool) -> TestResult<u64> {
    let mut low = 0;
    let mut high = 10_000_000;
    while low + 1 < high {
        let middle = u64::midpoint(low, high);
        let mut limits = Limits {
            work: 100_000_000,
            ..Limits::default()
        };
        if staged {
            limits.staged_payload_bytes = middle;
        } else {
            limits.output_bytes = middle;
        }
        let mut budget = Budget::new(limits)?;
        budget.work(17, Location::new("prior work"))?;
        if LcJointOriginal::new(request(source)?, &mut budget).is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    Ok(high)
}

const fn exhaustion(error: &LcJointOriginalError) -> Option<BudgetKind> {
    let (LcJointOriginalError::Graph(fault)
    | LcJointOriginalError::Timing(LcRelationError::Algebra(fault))) = error
    else {
        return None;
    };
    match fault.kind {
        FaultKind::Exhausted { budget, .. } => Some(budget),
        FaultKind::Invalid(_) => None,
    }
}

fn run_check(
    source: &LcSampleTimes,
    original: &LcJointOriginal,
    expected: bool,
    limits: Limits,
) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior work"))?;
    let result = if expected {
        original.check_expected(&request(source)?, &mut budget)
    } else {
        original.check_graph(original.store(), original.question(), &mut budget)
    };
    Ok((result, budget.usage().work))
}

fn minimum_check_bytes(
    source: &LcSampleTimes,
    original: &LcJointOriginal,
    expected: bool,
    staged: bool,
) -> TestResult<u64> {
    let mut zero = Limits {
        work: 100_000_000,
        ..Limits::default()
    };
    if staged {
        zero.staged_payload_bytes = 0;
    } else {
        zero.output_bytes = 0;
    }
    if run_check(source, original, expected, zero)?.0.is_ok() {
        return Ok(0);
    }
    let mut low = 0;
    let mut high = 10_000_000;
    while low + 1 < high {
        let middle = u64::midpoint(low, high);
        let mut limits = Limits {
            work: 100_000_000,
            ..Limits::default()
        };
        if staged {
            limits.staged_payload_bytes = middle;
        } else {
            limits.output_bytes = middle;
        }
        if run_check(source, original, expected, limits)?.0.is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    Ok(high)
}

/// ´test:integration:lc-joint-original-check-boundaries´
#[test]
fn check_boundaries() -> TestResult {
    let source = fixture()?;
    let original = LcJointOriginal::new(request(&source)?, &mut joint_ledger()?)?;
    for expected in [true, false] {
        let exact = run_check(
            &source,
            &original,
            expected,
            Limits {
                work: 100_000_000,
                ..Limits::default()
            },
        )?
        .1;
        let staged = minimum_check_bytes(&source, &original, expected, true)?;
        let output = minimum_check_bytes(&source, &original, expected, false)?;
        assert_eq!(
            (exact, staged, output),
            if expected {
                (4_175, 10_924, 10_924)
            } else {
                (96, 0, 0)
            }
        );
        for (limit, success) in [(exact, true), (exact - 1, false)] {
            let (result, spent) = run_check(
                &source,
                &original,
                expected,
                Limits {
                    work: limit,
                    ..Limits::default()
                },
            )?;
            assert_eq!(result.is_ok(), success);
            assert!(spent >= 17);
            if !success {
                assert_eq!(
                    exhaustion(&result.expect_err("work refusal")),
                    Some(BudgetKind::Work)
                );
            }
        }
        for (staged_kind, exact) in [(true, staged), (false, output)] {
            let cases = if exact == 0 {
                vec![(0, true)]
            } else {
                vec![(exact, true), (exact - 1, false)]
            };
            for (limit, success) in cases {
                let mut limits = Limits {
                    work: 100_000_000,
                    ..Limits::default()
                };
                if staged_kind {
                    limits.staged_payload_bytes = limit;
                } else {
                    limits.output_bytes = limit;
                }
                let (result, spent) = run_check(&source, &original, expected, limits)?;
                assert_eq!(result.is_ok(), success);
                assert!(spent >= 17);
                if !success {
                    assert_eq!(
                        exhaustion(&result.expect_err("byte refusal")),
                        Some(if staged_kind {
                            BudgetKind::StagedPayloadBytes
                        } else {
                            BudgetKind::OutputBytes
                        })
                    );
                }
            }
        }
    }
    Ok(())
}

/// ´test:integration:lc-joint-original-byte-boundaries´
#[test]
fn byte_boundary_probe() -> TestResult {
    let source = fixture()?;
    let staged = minimum_bytes(&source, true)?;
    let output = minimum_bytes(&source, false)?;
    assert_eq!((staged, output), (106_647, 81_092));
    for (staged_kind, exact) in [(true, staged), (false, output)] {
        for (limit, success) in [(exact, true), (exact - 1, false)] {
            let mut limits = Limits {
                work: 100_000_000,
                ..Limits::default()
            };
            if staged_kind {
                limits.staged_payload_bytes = limit;
            } else {
                limits.output_bytes = limit;
            }
            let mut budget = Budget::new(limits)?;
            budget.work(17, Location::new("prior work"))?;
            let result = LcJointOriginal::new(request(&source)?, &mut budget);
            assert_eq!(result.is_ok(), success);
            if !success {
                assert_eq!(
                    exhaustion(&result.expect_err("byte refusal")),
                    Some(if staged_kind {
                        BudgetKind::StagedPayloadBytes
                    } else {
                        BudgetKind::OutputBytes
                    })
                );
            }
            assert!(budget.usage().work >= 17);
        }
    }
    Ok(())
}

fn bridge_source(turn: i64) -> TestResult<LcSampleTimes> {
    const FIRST: usize = 0;
    const SECOND: usize = 1;
    let (first, second) = if turn == 0 {
        (["0", "1"], ["2", "5"])
    } else {
        (["-7", "-5"], ["-5", "-1"])
    };
    let rows = vec![
        input(Q::Rate, Some(number("1")?), Some(number("2")?))?,
        input(Q::InitialPhase, Some(number("0")?), Some(number("1")?))?,
        input(Q::Time(0), Some(number("0")?), Some(number("0")?))?,
        input(
            Q::Phase(FIRST),
            Some(number(first[0])?),
            Some(number(first[1])?),
        )?,
        input(Q::Time(1), Some(number("2")?), Some(number("2")?))?,
        input(
            Q::Phase(SECOND),
            Some(number(second[0])?),
            Some(number(second[1])?),
        )?,
    ];
    let root = LcRelation::new("bridge epoch".into(), 2, rows, &mut joint_ledger()?)?;
    Ok(LcSampleTimes::new(
        root,
        vec![Rational::zero(), rational("2")?],
        &mut joint_ledger()?,
    )?)
}

fn bridge_request(source: &LcSampleTimes, turn: i64) -> TestResult<LcJointOriginalRequest<'_>> {
    let mut result = request(source)?;
    if turn == 0 {
        result.turns = &[0, 0];
        result.turn_domains = &[[0, 0], [0, 0]];
    } else {
        result.turns = &[1, 1];
        result.turn_domains = &[[1, 1], [1, 1]];
    }
    result.reference = rational("3")?;
    Ok(result)
}

/// A public owner prepares both directions for initial and noninitial turns.
/// ´test:integration:lc-joint-original-branch-bridge´
#[test]
fn branch_bridge_owner() -> TestResult {
    for turn in [0, 1] {
        let source = bridge_source(turn)?;
        let mut original =
            LcJointOriginal::new(bridge_request(&source, turn)?, &mut joint_ledger()?)?;
        let current = bridge_request(&source, turn)?;
        for direction in [
            LcJointBridgeDirection::Forward,
            LcJointBridgeDirection::Lifting,
        ] {
            let request = LcJointBranchBridgeRequest {
                original: &current,
                branch_turns: &[turn, turn],
                branch_id: 7,
                direction,
            };
            let bridge = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
            assert_eq!(bridge.branch_id(), 7);
            assert_eq!(bridge.direction(), direction);
            bridge.check_owner(&original, &mut joint_ledger()?)?;
            let foreign =
                LcJointOriginal::new(bridge_request(&source, turn)?, &mut joint_ledger()?)?;
            assert!(matches!(
                bridge.check_owner(&foreign, &mut joint_ledger()?),
                Err(LcJointOriginalError::Mismatch)
            ));
        }
    }
    Ok(())
}

/// Changed physical identity and out-of-domain turns refuse before graph staging.
/// ´test:integration:lc-joint-original-branch-refusals´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one owner tests physical identity refusals"
)]
fn branch_bridge_refusals() -> TestResult {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let invalid_turn = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 1],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_branch_bridge(&invalid_turn, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed = bridge_request(&source, 0)?;
    changed.reference = rational("4")?;
    let stale = LcJointBranchBridgeRequest {
        original: &changed,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_branch_bridge(&stale, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed_versions = bridge_request(&source, 0)?;
    changed_versions.source_versions = &[6, 5, 4, 3, 2, 1];
    let stale = LcJointBranchBridgeRequest {
        original: &changed_versions,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_branch_bridge(&stale, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let other = bridge_source(0)?;
    let foreign = bridge_request(&other, 0)?;
    let stale = LcJointBranchBridgeRequest {
        original: &foreign,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_branch_bridge(&stale, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let rows = source.relation().inputs().to_vec();
    let other_epoch = LcRelation::new(
        "other bridge epoch".into(),
        2,
        rows.clone(),
        &mut joint_ledger()?,
    )?;
    let other_epoch = LcSampleTimes::new(
        other_epoch,
        vec![Rational::zero(), rational("2")?],
        &mut joint_ledger()?,
    )?;
    let other_epoch_request = bridge_request(&other_epoch, 0)?;
    let changed = LcJointBranchBridgeRequest {
        original: &other_epoch_request,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_branch_bridge(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut reordered = rows;
    reordered.swap(2, 4);
    let reordered = LcRelation::new("bridge epoch".into(), 2, reordered, &mut joint_ledger()?)?;
    let reordered = LcSampleTimes::new(
        reordered,
        vec![Rational::zero(), rational("2")?],
        &mut joint_ledger()?,
    )?;
    let reordered_request = bridge_request(&reordered, 0)?;
    let changed = LcJointBranchBridgeRequest {
        original: &reordered_request,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_branch_bridge(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let timing_source = fixture()?;
    let mut timing_owner_request = request(&timing_source)?;
    timing_owner_request.reference = rational("7")?;
    let mut timing_owner = LcJointOriginal::new(timing_owner_request, &mut joint_ledger()?)?;
    let mut changed_turn = request(&timing_source)?;
    changed_turn.reference = rational("7")?;
    changed_turn.turns = &[1, 0];
    let changed = LcJointBranchBridgeRequest {
        original: &changed_turn,
        branch_turns: &[1, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        timing_owner.prepare_branch_bridge(&changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}

fn branch_attempt(limits: Limits) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior work"))?;
    let result = original
        .prepare_branch_bridge(&request, &mut budget)
        .map(|_| ());
    Ok((result, budget.usage().work))
}

/// A branch bridge honors cumulative Work and concrete byte ceilings.
/// ´test:integration:lc-joint-original-bridge-boundaries´
#[test]
fn branch_bridge_boundaries() -> TestResult {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::default()
    };
    let (result, exact_work) = branch_attempt(wide.clone())?;
    result?;
    assert_eq!(exact_work, 6_958_484);
    let (result, spent) = branch_attempt(Limits {
        work: exact_work,
        ..wide
    })?;
    result?;
    assert_eq!(spent, exact_work);
    let (result, spent) = branch_attempt(Limits {
        work: exact_work - 1,
        ..wide
    })?;
    assert_eq!(
        exhaustion(&result.expect_err("one-below Work")),
        Some(BudgetKind::Work)
    );
    assert!(spent >= 17);
    for kind in [BudgetKind::StagedPayloadBytes, BudgetKind::OutputBytes] {
        let mut low = 0;
        let mut high = 10_000_000;
        while low + 1 < high {
            let middle = u64::midpoint(low, high);
            let limits = if kind == BudgetKind::StagedPayloadBytes {
                Limits {
                    staged_payload_bytes: middle,
                    ..wide
                }
            } else {
                Limits {
                    output_bytes: middle,
                    ..wide
                }
            };
            if branch_attempt(limits)?.0.is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        assert_eq!(
            high,
            if kind == BudgetKind::StagedPayloadBytes {
                155_735
            } else {
                85_923
            }
        );
        let exact = if kind == BudgetKind::StagedPayloadBytes {
            Limits {
                staged_payload_bytes: high,
                ..wide
            }
        } else {
            Limits {
                output_bytes: high,
                ..wide
            }
        };
        branch_attempt(exact)?.0?;
        let below = if kind == BudgetKind::StagedPayloadBytes {
            Limits {
                staged_payload_bytes: high - 1,
                ..wide
            }
        } else {
            Limits {
                output_bytes: high - 1,
                ..wide
            }
        };
        let (result, spent) = branch_attempt(below)?;
        assert_eq!(
            exhaustion(&result.expect_err("one-below bytes")),
            Some(kind)
        );
        assert!(spent >= 17);
    }
    Ok(())
}

/// A failed staged output check preserves the owner for a later valid call.
/// ´test:integration:lc-joint-original-bridge-rollback´
#[test]
fn branch_bridge_rollback_and_early_reference() -> TestResult {
    let source = bridge_source(0)?;
    let mut early = bridge_request(&source, 0)?;
    early.reference = rational("1")?;
    let mut early_owner = LcJointOriginal::new(early, &mut joint_ledger()?)?;
    let mut early_current = bridge_request(&source, 0)?;
    early_current.reference = rational("1")?;
    let early_request = LcJointBranchBridgeRequest {
        original: &early_current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    let early_counts = early_owner.store().counts();
    assert!(matches!(
        early_owner.prepare_branch_bridge(&early_request, &mut joint_ledger()?),
        Err(LcJointOriginalError::Graph(_))
    ));
    assert_eq!(early_owner.store().counts(), early_counts);

    let mut owner = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    let before = owner.store().counts();
    let mut below = Budget::new(Limits {
        work: 100_000_000,
        output_bytes: 85_922,
        ..Limits::default()
    })?;
    below.work(17, Location::new("prior work"))?;
    let error = owner
        .prepare_branch_bridge(&request, &mut below)
        .expect_err("one-below output must refuse");
    assert_eq!(exhaustion(&error), Some(BudgetKind::OutputBytes));
    assert_eq!(owner.store().counts(), before);
    let bridge = owner.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    bridge.check_owner(&owner, &mut joint_ledger()?)?;
    Ok(())
}

/// A noninitial tuple inside complete finite domains retains its owner.
/// ´test:integration:lc-joint-original-multiturn-bridge´
#[test]
fn branch_bridge_multiturn_selection() -> TestResult {
    let source = bridge_source(1)?;
    let domains = [[0, 1], [0, 2]];
    let mut initial = bridge_request(&source, 1)?;
    initial.turn_domains = &domains;
    let mut original = LcJointOriginal::new(initial, &mut joint_ledger()?)?;
    let mut current = bridge_request(&source, 1)?;
    current.turn_domains = &domains;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[1, 1],
        branch_id: 19,
        direction: LcJointBridgeDirection::Forward,
    };
    let bridge = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    assert_eq!(bridge.branch_id(), 19);
    bridge.check_owner(&original, &mut joint_ledger()?)?;
    Ok(())
}

/// Owner checking consumes only read-only Work with no new byte allowance.
/// ´test:integration:lc-joint-original-bridge-owner-boundaries´
#[test]
fn branch_bridge_owner_boundaries() -> TestResult {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    let bridge = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    let limits = Limits {
        work: 1000,
        staged_payload_bytes: 0,
        output_bytes: 0,
        ..Limits::default()
    };
    let mut exact = Budget::new(limits.clone())?;
    exact.work(17, Location::new("prior work"))?;
    bridge.check_owner(&original, &mut exact)?;
    assert_eq!(exact.usage().work, 97);
    let mut below = Budget::new(Limits { work: 96, ..limits })?;
    below.work(17, Location::new("prior work"))?;
    assert_eq!(
        exhaustion(
            &bridge
                .check_owner(&original, &mut below)
                .expect_err("one below owner Work")
        ),
        Some(BudgetKind::Work)
    );
    Ok(())
}

/// A prepared plain timing branch proves each requested direction.
/// ´test:integration:lc-joint-original-proved-branch´
#[test]
fn proved_branch_directions() -> TestResult {
    for turn in [0, 1] {
        let source = bridge_source(turn)?;
        let mut original =
            LcJointOriginal::new(bridge_request(&source, turn)?, &mut joint_ledger()?)?;
        let current = bridge_request(&source, turn)?;
        for direction in [
            LcJointBridgeDirection::Forward,
            LcJointBridgeDirection::Lifting,
        ] {
            let request = LcJointBranchBridgeRequest {
                original: &current,
                branch_turns: &[turn, turn],
                branch_id: 7,
                direction,
            };
            let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
            let proved = original.prove_branch_bridge(&prepared, &request, &mut joint_ledger()?)?;
            assert_eq!(proved.branch_id(), 7);
            assert_eq!(proved.direction(), direction);
            proved.check_owner(&original, &mut joint_ledger()?)?;
        }
    }
    Ok(())
}

fn prove_attempt(
    direction: LcJointBridgeDirection,
    limits: Limits,
) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction,
    };
    let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior work"))?;
    let result = original
        .prove_branch_bridge(&prepared, &request, &mut budget)
        .map(|_| ());
    Ok((result, budget.usage().work))
}

/// A proved branch respects cumulative symbolic work and byte ceilings.
/// ´test:integration:lc-joint-original-proved-bridge-boundaries´
#[test]
fn proved_branch_boundaries() -> TestResult {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::default()
    };
    for direction in [
        LcJointBridgeDirection::Forward,
        LcJointBridgeDirection::Lifting,
    ] {
        let (result, work) = prove_attempt(direction, wide.clone())?;
        result?;
        let (expected_work, expected_staged, expected_output) = match direction {
            LcJointBridgeDirection::Forward => (4_459_926, 143_140, 141_703),
            LcJointBridgeDirection::Lifting => (5_020_572, 146_468, 155_581),
        };
        assert_eq!(work, expected_work);
        prove_attempt(
            direction,
            Limits {
                work,
                ..wide.clone()
            },
        )?
        .0?;
        let (result, _) = prove_attempt(
            direction,
            Limits {
                work: work - 1,
                ..wide.clone()
            },
        )?;
        assert_eq!(
            exhaustion(&result.expect_err("one-below Work")),
            Some(BudgetKind::Work)
        );
        for kind in [BudgetKind::StagedPayloadBytes, BudgetKind::OutputBytes] {
            let mut low = 0;
            let mut high = 10_000_000;
            while low + 1 < high {
                let middle = u64::midpoint(low, high);
                let limits = if kind == BudgetKind::StagedPayloadBytes {
                    Limits {
                        staged_payload_bytes: middle,
                        ..wide.clone()
                    }
                } else {
                    Limits {
                        output_bytes: middle,
                        ..wide.clone()
                    }
                };
                if prove_attempt(direction, limits)?.0.is_ok() {
                    high = middle;
                } else {
                    low = middle;
                }
            }
            assert_eq!(
                high,
                if kind == BudgetKind::StagedPayloadBytes {
                    expected_staged
                } else {
                    expected_output
                }
            );
            let exact = if kind == BudgetKind::StagedPayloadBytes {
                Limits {
                    staged_payload_bytes: high,
                    ..wide.clone()
                }
            } else {
                Limits {
                    output_bytes: high,
                    ..wide.clone()
                }
            };
            prove_attempt(direction, exact)?.0?;
            let below = if kind == BudgetKind::StagedPayloadBytes {
                Limits {
                    staged_payload_bytes: high - 1,
                    ..wide.clone()
                }
            } else {
                Limits {
                    output_bytes: high - 1,
                    ..wide.clone()
                }
            };
            let (result, _) = prove_attempt(direction, below)?;
            assert_eq!(
                exhaustion(&result.expect_err("one-below bytes")),
                Some(kind)
            );
        }
    }
    Ok(())
}

/// A distinct branch is proved inside wider complete finite turn domains.
/// ´test:integration:lc-joint-original-proved-multiturn´
#[test]
fn proved_multiturn_branch() -> TestResult {
    let base = bridge_source(0)?;
    let mut rows = base.relation().inputs().to_vec();
    let phase_index = 1;
    rows[5] = input(
        Q::Phase(phase_index),
        Some(number("-11")?),
        Some(number("-7")?),
    )?;
    let relation = LcRelation::new("wide bridge epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let source = LcSampleTimes::new(
        relation,
        base.nominal_times().to_vec(),
        &mut joint_ledger()?,
    )?;
    let mut initial = bridge_request(&source, 0)?;
    initial.turn_domains = &[[0, 1], [0, 2]];
    initial.turns = &[0, 2];
    let mut original = LcJointOriginal::new(initial, &mut joint_ledger()?)?;
    let mut current = bridge_request(&source, 0)?;
    current.turn_domains = &[[0, 1], [0, 2]];
    current.turns = &[0, 2];
    for direction in [
        LcJointBridgeDirection::Forward,
        LcJointBridgeDirection::Lifting,
    ] {
        let request = LcJointBranchBridgeRequest {
            original: &current,
            branch_turns: &[0, 2],
            branch_id: 29,
            direction,
        };
        let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
        let proved = original.prove_branch_bridge(&prepared, &request, &mut joint_ledger()?)?;
        proved.check_owner(&original, &mut joint_ledger()?)?;
    }
    Ok(())
}

/// Repeated declarations retain separate correspondence occurrences in proof.
/// ´test:integration:lc-joint-original-proved-repeat´
#[test]
fn proved_repeated_declaration() -> TestResult {
    const VERSIONS: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
    let base = bridge_source(0)?;
    let mut rows = base.relation().inputs().to_vec();
    rows.insert(1, rows[0].clone());
    let relation = LcRelation::new(
        "repeated bridge epoch".into(),
        2,
        rows,
        &mut joint_ledger()?,
    )?;
    let source = LcSampleTimes::new(
        relation,
        base.nominal_times().to_vec(),
        &mut joint_ledger()?,
    )?;
    let mut initial = bridge_request(&source, 0)?;
    initial.source_versions = &VERSIONS;
    let mut original = LcJointOriginal::new(initial, &mut joint_ledger()?)?;
    assert_eq!(original.occurrence_count(), 7);
    let mut current = bridge_request(&source, 0)?;
    current.source_versions = &VERSIONS;
    for direction in [
        LcJointBridgeDirection::Forward,
        LcJointBridgeDirection::Lifting,
    ] {
        let request = LcJointBranchBridgeRequest {
            original: &current,
            branch_turns: &[0, 0],
            branch_id: 31,
            direction,
        };
        let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
        let proved = original.prove_branch_bridge(&prepared, &request, &mut joint_ledger()?)?;
        proved.check_owner(&original, &mut joint_ledger()?)?;
    }
    Ok(())
}

/// A proved branch owner check uses read-only Work and no byte allowance.
/// ´test:integration:lc-joint-original-proved-owner-boundaries´
#[test]
fn proved_branch_owner_boundaries() -> TestResult {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    let proved = original.prove_branch_bridge(&prepared, &request, &mut joint_ledger()?)?;
    let limits = Limits {
        work: 1000,
        staged_payload_bytes: 0,
        output_bytes: 0,
        ..Limits::default()
    };
    let mut exact = Budget::new(limits.clone())?;
    exact.work(17, Location::new("prior work"))?;
    proved.check_owner(&original, &mut exact)?;
    assert_eq!(exact.usage().work, 97);
    let mut below = Budget::new(Limits { work: 96, ..limits })?;
    below.work(17, Location::new("prior work"))?;
    assert_eq!(
        exhaustion(
            &proved
                .check_owner(&original, &mut below)
                .expect_err("one below proved owner Work")
        ),
        Some(BudgetKind::Work)
    );
    let other = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    assert!(matches!(
        proved.check_owner(&other, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}

/// A prepared bridge rejects changed physical and branch identity before proof.
/// ´test:integration:lc-joint-original-proved-refusals´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one retained owner checks every physical refusal"
)]
fn proved_branch_refusals() -> TestResult {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 7,
        direction: LcJointBridgeDirection::Forward,
    };
    let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    let before = original.store().counts();
    let changed_id = LcJointBranchBridgeRequest {
        branch_id: 8,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed_id, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let changed_direction = LcJointBranchBridgeRequest {
        direction: LcJointBridgeDirection::Lifting,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed_direction, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let changed_turns = LcJointBranchBridgeRequest {
        branch_turns: &[0, 1],
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed_turns, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed_reference = bridge_request(&source, 0)?;
    changed_reference.reference = rational("4")?;
    let changed = LcJointBranchBridgeRequest {
        original: &changed_reference,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed_versions = bridge_request(&source, 0)?;
    changed_versions.source_versions = &[6, 5, 4, 3, 2, 1];
    let changed = LcJointBranchBridgeRequest {
        original: &changed_versions,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed_selected = bridge_request(&source, 0)?;
    changed_selected.turns = &[1, 0];
    let changed = LcJointBranchBridgeRequest {
        original: &changed_selected,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Timing(LcRelationError::CycleCover))
    ));
    let other_source = bridge_source(0)?;
    let other_request = bridge_request(&other_source, 0)?;
    let changed = LcJointBranchBridgeRequest {
        original: &other_request,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let epoch_relation = LcRelation::new(
        "different epoch".into(),
        2,
        source.relation().inputs().to_vec(),
        &mut joint_ledger()?,
    )?;
    let epoch_source = LcSampleTimes::new(
        epoch_relation,
        source.nominal_times().to_vec(),
        &mut joint_ledger()?,
    )?;
    let epoch_request = bridge_request(&epoch_source, 0)?;
    let changed = LcJointBranchBridgeRequest {
        original: &epoch_request,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut rows = source.relation().inputs().to_vec();
    rows.swap(0, 1);
    let reordered = LcRelation::new("bridge epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let reordered_source = LcSampleTimes::new(
        reordered,
        source.nominal_times().to_vec(),
        &mut joint_ledger()?,
    )?;
    let reordered_request = bridge_request(&reordered_source, 0)?;
    let changed = LcJointBranchBridgeRequest {
        original: &reordered_request,
        ..request
    };
    assert!(matches!(
        original.prove_branch_bridge(&prepared, &changed, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut foreign_owner =
        LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let foreign_prepared = foreign_owner.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    assert!(matches!(
        original.prove_branch_bridge(&foreign_prepared, &request, &mut joint_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    assert_eq!(original.store().counts(), before);
    original.prove_branch_bridge(&prepared, &request, &mut joint_ledger()?)?;
    Ok(())
}

/// Failed combined output publication rolls back and permits a valid retry.
/// ´test:integration:lc-joint-original-proved-rollback´
#[test]
fn proved_branch_output_rollback() -> TestResult {
    let source = bridge_source(0)?;
    let mut original = LcJointOriginal::new(bridge_request(&source, 0)?, &mut joint_ledger()?)?;
    let current = bridge_request(&source, 0)?;
    let request = LcJointBranchBridgeRequest {
        original: &current,
        branch_turns: &[0, 0],
        branch_id: 0,
        direction: LcJointBridgeDirection::Forward,
    };
    let prepared = original.prepare_branch_bridge(&request, &mut joint_ledger()?)?;
    let before = original.store().counts();
    let mut below = Budget::new(Limits {
        work: 100_000_000,
        output_bytes: 141_702,
        ..Limits::default()
    })?;
    below.work(17, Location::new("prior work"))?;
    assert_eq!(
        exhaustion(
            &original
                .prove_branch_bridge(&prepared, &request, &mut below)
                .expect_err("one below combined output")
        ),
        Some(BudgetKind::OutputBytes)
    );
    assert_eq!(original.store().counts(), before);
    let proved = original.prove_branch_bridge(&prepared, &request, &mut joint_ledger()?)?;
    proved.check_owner(&original, &mut joint_ledger()?)?;
    Ok(())
}

fn union_source(initial: [&str; 2], first_phase: [&str; 2]) -> TestResult<LcSampleTimes> {
    union_source_with_second(initial, first_phase, ["-2", "2"])
}

fn union_source_with_second(
    initial: [&str; 2],
    first_phase: [&str; 2],
    second_phase: [&str; 2],
) -> TestResult<LcSampleTimes> {
    let first_observation = 0;
    let second_observation = 1;
    let rows = vec![
        input(Q::Rate, Some(number("1")?), Some(number("1")?))?,
        input(
            Q::InitialPhase,
            Some(number(initial[0])?),
            Some(number(initial[1])?),
        )?,
        input(Q::Time(0), Some(number("1")?), Some(number("1")?))?,
        input(Q::Time(1), Some(number("1")?), Some(number("1")?))?,
        input(
            Q::Phase(first_observation),
            Some(number(first_phase[0])?),
            Some(number(first_phase[1])?),
        )?,
        input(
            Q::Phase(second_observation),
            Some(number(second_phase[0])?),
            Some(number(second_phase[1])?),
        )?,
    ];
    let relation = LcRelation::new("union epoch".into(), 2, rows, &mut joint_ledger()?)?;
    Ok(LcSampleTimes::new(
        relation,
        vec![Rational::one(), Rational::one()],
        &mut joint_ledger()?,
    )?)
}

fn union_ledger() -> TestResult<Budget> {
    Ok(Budget::new(Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    })?)
}

/// A complete two-observation root selects and proves either turn branch.
/// ´test:integration:lc-joint-original-complete-root-directions´
#[test]
fn complete_root_directions() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    for (turns, index) in [([0, 0], 0), ([0, 1], 1)] {
        for direction in [
            LcJointBridgeDirection::Forward,
            LcJointBridgeDirection::Lifting,
        ] {
            let mut original_request = request(&source)?;
            original_request.turn_domains = &DOMAINS;
            original_request.reference = rational("2")?;
            let request = LcJointUnionBranchRequest {
                original: &original_request,
                selected_turns: &turns,
                direction,
            };
            let prepared = original.prepare_union_branch_bridge(&request, &mut union_ledger()?)?;
            assert_eq!(prepared.claim().branch, [index, 0]);
            prepared.check_owner(&original, &mut union_ledger()?)?;
            let proved =
                original.prove_union_branch_bridge(&prepared, &request, &mut union_ledger()?)?;
            assert_eq!(proved.claim().branch, [index, 0]);
            proved.check_owner(&original, &mut union_ledger()?)?;
        }
    }
    Ok(())
}

/// Signed and singleton Cartesian inventories retain their exact root positions.
/// ´test:integration:lc-joint-original-complete-root-signed´
#[test]
fn complete_root_signed_and_singleton() -> TestResult {
    const SIGNED: [[i64; 2]; 2] = [[-1, 0], [1, 2]];
    const SINGLETON: [[i64; 2]; 2] = [[1, 1], [2, 2]];
    for (initial, phase, domains, turns, expected_index) in [
        (["6", "12"], ["7", "13"], &SIGNED, [0, 2], 3),
        (["8", "12"], ["1", "7"], &SINGLETON, [1, 2], 0),
    ] {
        let source = union_source(initial, phase)?;
        let mut original_request = request(&source)?;
        original_request.turns = &turns;
        original_request.turn_domains = domains;
        original_request.reference = rational("2")?;
        let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
        for direction in [
            LcJointBridgeDirection::Forward,
            LcJointBridgeDirection::Lifting,
        ] {
            let mut original_request = request(&source)?;
            original_request.turns = &turns;
            original_request.turn_domains = domains;
            original_request.reference = rational("2")?;
            let request = LcJointUnionBranchRequest {
                original: &original_request,
                selected_turns: &turns,
                direction,
            };
            let prepared = original.prepare_union_branch_bridge(&request, &mut union_ledger()?)?;
            assert_eq!(prepared.root_index(), expected_index);
            let proved =
                original.prove_union_branch_bridge(&prepared, &request, &mut union_ledger()?)?;
            assert_eq!(proved.root_index(), expected_index);
        }
    }
    Ok(())
}

/// An in-domain empty turn tuple refuses before graph mutation and permits retry.
/// ´test:integration:lc-joint-original-complete-root-empty-tuple´
#[test]
fn complete_root_empty_tuple_retry() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 2]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let before = original.store().counts();
    let mut budget = union_ledger()?;
    budget.work(17, Location::new("test prior"))?;
    let bad = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 2],
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_union_branch_bridge(&bad, &mut budget),
        Err(LcJointOriginalError::Unsupported)
    ));
    assert!(budget.usage().work > 17);
    assert_eq!(original.store().counts(), before);
    let good = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    let prepared = original.prepare_union_branch_bridge(&good, &mut union_ledger()?)?;
    assert_eq!(prepared.root_index(), 1);
    original.prove_union_branch_bridge(&prepared, &good, &mut union_ledger()?)?;
    Ok(())
}

/// Complete-root requests reject changed owners, directions and turn tuples.
/// ´test:integration:lc-joint-original-complete-root-refusals´
#[test]
fn complete_root_refusals() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let forward = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    let prepared = original.prepare_union_branch_bridge(&forward, &mut union_ledger()?)?;
    let before = original.store().counts();
    for (turns, direction) in [
        ([0, 0], LcJointBridgeDirection::Forward),
        ([0, 1], LcJointBridgeDirection::Lifting),
    ] {
        let changed = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: &turns,
            direction,
        };
        assert!(matches!(
            original.prove_union_branch_bridge(&prepared, &changed, &mut union_ledger()?),
            Err(LcJointOriginalError::Mismatch)
        ));
    }
    let outside = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[1, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_union_branch_bridge(&outside, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut changed_request = request(&source)?;
    changed_request.turn_domains = &DOMAINS;
    changed_request.reference = rational("3")?;
    let changed = LcJointUnionBranchRequest {
        original: &changed_request,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_union_branch_bridge(&changed, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let foreign_source = union_source(["0", "6"], ["1", "7"])?;
    let mut foreign_request = request(&foreign_source)?;
    foreign_request.turn_domains = &DOMAINS;
    foreign_request.reference = rational("2")?;
    let foreign = LcJointUnionBranchRequest {
        original: &foreign_request,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    assert!(matches!(
        original.prepare_union_branch_bridge(&foreign, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let mut other_request = request(&source)?;
    other_request.turn_domains = &DOMAINS;
    other_request.reference = rational("2")?;
    let other = LcJointOriginal::new(other_request, &mut union_ledger()?)?;
    assert!(matches!(
        prepared.check_owner(&other, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    let proved = original.prove_union_branch_bridge(&prepared, &forward, &mut union_ledger()?)?;
    assert!(matches!(
        proved.check_owner(&other, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    assert_ne!(original.store().counts(), before);
    Ok(())
}

/// Cartesian branch limits refuse before allocating or mutating the store.
/// ´test:integration:lc-joint-original-complete-root-inventory-limits´
#[test]
fn complete_root_inventory_limits() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let selected = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    let before = original.store().counts();
    let mut limited = Budget::new(Limits {
        matrix_entries: 1,
        work: 100_000_000,
        ..Limits::blind_cubic()
    })?;
    assert_eq!(
        exhaustion(
            &original
                .prepare_union_branch_bridge(&selected, &mut limited)
                .expect_err("one below Cartesian size")
        ),
        Some(BudgetKind::MatrixEntries)
    );
    assert_eq!(original.store().counts(), before);
    let huge = [[i64::MIN, i64::MAX], [i64::MIN, i64::MAX]];
    let mut huge_request = request(&source)?;
    huge_request.turn_domains = &huge;
    huge_request.reference = rational("2")?;
    let huge_selected = LcJointUnionBranchRequest {
        original: &huge_request,
        selected_turns: &[0, 0],
        direction: LcJointBridgeDirection::Forward,
    };
    let mut limited = Budget::new(Limits {
        matrix_entries: 100,
        work: 100_000_000,
        ..Limits::blind_cubic()
    })?;
    assert_eq!(
        exhaustion(
            &original
                .prepare_union_branch_bridge(&huge_selected, &mut limited)
                .expect_err("overflowing Cartesian size")
        ),
        Some(BudgetKind::MatrixEntries)
    );
    assert_eq!(original.store().counts(), before);
    let prepared = original.prepare_union_branch_bridge(&selected, &mut union_ledger()?)?;
    assert_eq!(prepared.root_index(), 1);
    Ok(())
}

/// Repeated physical declarations retain distinct root occurrences in a proof.
/// ´test:integration:lc-joint-original-complete-root-repeats´
#[test]
fn complete_root_repeated_occurrences() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    const VERSIONS: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
    let first_observation = 0;
    let mut rows = union_source(["0", "6"], ["1", "7"])?
        .relation()
        .inputs()
        .to_vec();
    rows.push(input(
        Q::Phase(first_observation),
        Some(number("1")?),
        Some(number("7")?),
    )?);
    let relation = LcRelation::new("union epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let source = LcSampleTimes::new(
        relation,
        vec![Rational::one(), Rational::one()],
        &mut joint_ledger()?,
    )?;
    let mut retained = request(&source)?;
    retained.source_versions = &VERSIONS;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    for direction in [
        LcJointBridgeDirection::Forward,
        LcJointBridgeDirection::Lifting,
    ] {
        let mut current = request(&source)?;
        current.source_versions = &VERSIONS;
        current.turn_domains = &DOMAINS;
        current.reference = rational("2")?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: &[0, 1],
            direction,
        };
        let prepared = original.prepare_union_branch_bridge(&selection, &mut union_ledger()?)?;
        assert_eq!(prepared.claim().occurrences.len(), VERSIONS.len() + 2);
        assert_ne!(
            prepared.claim().occurrences[4],
            prepared.claim().occurrences[6]
        );
        original.prove_union_branch_bridge(&prepared, &selection, &mut union_ledger()?)?;
    }
    Ok(())
}

fn complete_prepare_attempt(limits: Limits) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let selected = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("test prior"))?;
    let result = original
        .prepare_union_branch_bridge(&selected, &mut budget)
        .map(|_| ());
    Ok((result, budget.usage().work))
}

fn complete_prove_attempt(
    direction: LcJointBridgeDirection,
    limits: Limits,
) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let selected = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction,
    };
    let prepared = original.prepare_union_branch_bridge(&selected, &mut union_ledger()?)?;
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("test prior"))?;
    let result = original
        .prove_union_branch_bridge(&prepared, &selected, &mut budget)
        .map(|_| ());
    Ok((result, budget.usage().work))
}

fn complete_byte_pin(
    kind: BudgetKind,
    attempt: impl Fn(Limits) -> TestResult<(Result<(), LcJointOriginalError>, u64)>,
) -> TestResult<u64> {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    };
    let mut low = 0;
    let mut high = 20_000_000;
    while low + 1 < high {
        let middle = u64::midpoint(low, high);
        let limits = if kind == BudgetKind::StagedPayloadBytes {
            Limits {
                staged_payload_bytes: middle,
                ..wide.clone()
            }
        } else {
            Limits {
                output_bytes: middle,
                ..wide.clone()
            }
        };
        if attempt(limits)?.0.is_ok() {
            high = middle;
        } else {
            low = middle;
        }
    }
    let exact = if kind == BudgetKind::StagedPayloadBytes {
        Limits {
            staged_payload_bytes: high,
            ..wide
        }
    } else {
        Limits {
            output_bytes: high,
            ..wide
        }
    };
    attempt(exact)?.0?;
    let below = if kind == BudgetKind::StagedPayloadBytes {
        Limits {
            staged_payload_bytes: high - 1,
            ..wide
        }
    } else {
        Limits {
            output_bytes: high - 1,
            ..wide
        }
    };
    assert_eq!(
        exhaustion(&attempt(below)?.0.expect_err("one-below bytes")),
        Some(kind)
    );
    Ok(high)
}

/// Complete-root preparation charges exact cumulative Work and byte ceilings.
/// ´test:integration:lc-joint-original-complete-root-prepare-boundaries´
#[test]
fn complete_root_prepare_boundaries() -> TestResult {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    };
    let (result, work) = complete_prepare_attempt(wide.clone())?;
    result?;
    complete_prepare_attempt(Limits { work, ..wide })?.0?;
    assert_eq!(
        exhaustion(
            &complete_prepare_attempt(Limits {
                work: work - 1,
                ..wide
            })?
            .0
            .expect_err("one-below Work")
        ),
        Some(BudgetKind::Work)
    );
    let staged = complete_byte_pin(BudgetKind::StagedPayloadBytes, complete_prepare_attempt)?;
    let output = complete_byte_pin(BudgetKind::OutputBytes, complete_prepare_attempt)?;
    assert_eq!((work, staged, output), (13_637_083, 165_072, 95_547));
    Ok(())
}

/// Complete-root proof charges exact Work and byte ceilings in both directions.
/// ´test:integration:lc-joint-original-complete-root-proof-boundaries´
#[test]
fn complete_root_proof_boundaries() -> TestResult {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    };
    for direction in [
        LcJointBridgeDirection::Forward,
        LcJointBridgeDirection::Lifting,
    ] {
        let attempt = |limits| complete_prove_attempt(direction, limits);
        let (result, work) = attempt(wide.clone())?;
        result?;
        attempt(Limits {
            work,
            ..wide.clone()
        })?
        .0?;
        assert_eq!(
            exhaustion(
                &attempt(Limits {
                    work: work - 1,
                    ..wide.clone()
                })?
                .0
                .expect_err("one-below Work")
            ),
            Some(BudgetKind::Work)
        );
        let staged = complete_byte_pin(BudgetKind::StagedPayloadBytes, attempt)?;
        let output = complete_byte_pin(BudgetKind::OutputBytes, attempt)?;
        assert_eq!(
            (work, staged, output),
            match direction {
                LcJointBridgeDirection::Forward => (1_297_957, 151_852, 175_661),
                LcJointBridgeDirection::Lifting => (1_594_568, 135_440, 173_557),
            }
        );
    }
    Ok(())
}

/// Complete-root owner checks charge read-only Work with no new byte allowance.
/// ´test:integration:lc-joint-original-complete-root-owner-boundaries´
#[test]
fn complete_root_owner_boundaries() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let selected = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    let prepared = original.prepare_union_branch_bridge(&selected, &mut union_ledger()?)?;
    let proved = original.prove_union_branch_bridge(&prepared, &selected, &mut union_ledger()?)?;
    for is_prepared in [true, false] {
        let check = |budget: &mut Budget| {
            if is_prepared {
                prepared.check_owner(&original, budget)
            } else {
                proved.check_owner(&original, budget)
            }
        };
        let mut exact = Budget::new(Limits {
            work: 97,
            staged_payload_bytes: 0,
            output_bytes: 0,
            ..Limits::blind_cubic()
        })?;
        exact.work(17, Location::new("test prior"))?;
        check(&mut exact)?;
        assert_eq!(exact.usage().work, 97);
        let mut below = Budget::new(Limits {
            work: 96,
            staged_payload_bytes: 0,
            output_bytes: 0,
            ..Limits::blind_cubic()
        })?;
        below.work(17, Location::new("test prior"))?;
        assert_eq!(
            exhaustion(&check(&mut below).expect_err("one-below Work")),
            Some(BudgetKind::Work)
        );
    }
    Ok(())
}

/// Output refusal rolls back complete-root preparation and proof before retry.
/// ´test:integration:lc-joint-original-complete-root-rollback´
#[test]
fn complete_root_output_rollback() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let selected = LcJointUnionBranchRequest {
        original: &current,
        selected_turns: &[0, 1],
        direction: LcJointBridgeDirection::Forward,
    };
    let before = original.store().counts();
    let mut below = Budget::new(Limits {
        work: 100_000_000,
        output_bytes: 94_010,
        ..Limits::blind_cubic()
    })?;
    below.work(17, Location::new("test prior"))?;
    assert_eq!(
        exhaustion(
            &original
                .prepare_union_branch_bridge(&selected, &mut below)
                .expect_err("one-below complete-root preparation")
        ),
        Some(BudgetKind::OutputBytes)
    );
    assert_eq!(original.store().counts(), before);
    let prepared = original.prepare_union_branch_bridge(&selected, &mut union_ledger()?)?;
    let before_proof = original.store().counts();
    let mut below = Budget::new(Limits {
        work: 100_000_000,
        output_bytes: 175_660,
        ..Limits::blind_cubic()
    })?;
    below.work(17, Location::new("test prior"))?;
    assert_eq!(
        exhaustion(
            &original
                .prove_union_branch_bridge(&prepared, &selected, &mut below)
                .expect_err("one-below complete-root proof")
        ),
        Some(BudgetKind::OutputBytes)
    );
    assert_eq!(original.store().counts(), before_proof);
    let proved = original.prove_union_branch_bridge(&prepared, &selected, &mut union_ledger()?)?;
    proved.check_owner(&original, &mut union_ledger()?)?;
    Ok(())
}

/// A non-unit time endpoint and varying rate keep both branch directions valid.
/// ´test:integration:lc-joint-original-complete-root-nonunit-time´
#[test]
fn complete_root_nonunit_time() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let first_observation = 0;
    let second_observation = 1;
    let rows = vec![
        input(Q::Rate, Some(number("1")?), Some(number("11/10")?))?,
        input(Q::InitialPhase, Some(number("0")?), Some(number("6")?))?,
        input(
            Q::Time(first_observation),
            Some(number("1")?),
            Some(number("1")?),
        )?,
        input(
            Q::Time(second_observation),
            Some(number("3/2")?),
            Some(number("3/2")?),
        )?,
        input(
            Q::Phase(first_observation),
            Some(number("1")?),
            Some(number("7")?),
        )?,
        input(
            Q::Phase(second_observation),
            Some(number("-2")?),
            Some(number("2")?),
        )?,
    ];
    let relation = LcRelation::new("union epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let source = LcSampleTimes::new(
        relation,
        vec![Rational::one(), rational("3/2")?],
        &mut joint_ledger()?,
    )?;
    let mut retained = request(&source)?;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    for turns in [[0, 0], [0, 1]] {
        for direction in [
            LcJointBridgeDirection::Forward,
            LcJointBridgeDirection::Lifting,
        ] {
            let mut current = request(&source)?;
            current.turn_domains = &DOMAINS;
            current.reference = rational("2")?;
            let selection = LcJointUnionBranchRequest {
                original: &current,
                selected_turns: &turns,
                direction,
            };
            let prepared =
                original.prepare_union_branch_bridge(&selection, &mut union_ledger()?)?;
            let proved =
                original.prove_union_branch_bridge(&prepared, &selection, &mut union_ledger()?)?;
            proved.check_owner(&original, &mut union_ledger()?)?;
        }
    }
    Ok(())
}

/// Equal repeated initial declarations keep distinct restriction positions.
/// ´test:integration:lc-joint-original-complete-root-repeated-initial´
#[test]
fn complete_root_repeated_initial() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    const VERSIONS: [u64; 7] = [1, 2, 3, 4, 5, 6, 7];
    let mut rows = union_source(["0", "6"], ["1", "7"])?
        .relation()
        .inputs()
        .to_vec();
    rows.push(input(
        Q::InitialPhase,
        Some(number("0")?),
        Some(number("6")?),
    )?);
    let relation = LcRelation::new("union epoch".into(), 2, rows, &mut joint_ledger()?)?;
    let source = LcSampleTimes::new(
        relation,
        vec![Rational::one(), Rational::one()],
        &mut joint_ledger()?,
    )?;
    let mut retained = request(&source)?;
    retained.source_versions = &VERSIONS;
    retained.turn_domains = &DOMAINS;
    retained.reference = rational("2")?;
    let mut original = LcJointOriginal::new(retained, &mut union_ledger()?)?;
    for direction in [
        LcJointBridgeDirection::Forward,
        LcJointBridgeDirection::Lifting,
    ] {
        let mut current = request(&source)?;
        current.source_versions = &VERSIONS;
        current.turn_domains = &DOMAINS;
        current.reference = rational("2")?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: &[0, 1],
            direction,
        };
        let prepared = original.prepare_union_branch_bridge(&selection, &mut union_ledger()?)?;
        let proved =
            original.prove_union_branch_bridge(&prepared, &selection, &mut union_ledger()?)?;
        proved.check_owner(&original, &mut union_ledger()?)?;
    }
    let turns = [[0_i64, 0_i64], [0_i64, 1_i64]];
    let mut prepared = Vec::new();
    let mut forward = Vec::new();
    for tuple in &turns {
        let mut current = request(&source)?;
        current.source_versions = &VERSIONS;
        current.turn_domains = &DOMAINS;
        current.reference = rational("2")?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: tuple,
            direction: LcJointBridgeDirection::Forward,
        };
        let item = original.prepare_union_branch_bridge(&selection, &mut union_ledger()?)?;
        let proof = original.prove_union_branch_bridge(&item, &selection, &mut union_ledger()?)?;
        prepared.push(item);
        forward.push(proof);
    }
    let entries: Vec<_> = turns
        .iter()
        .zip(&prepared)
        .zip(&forward)
        .map(|((turns, prepared), forward)| LcJointFiniteUnionBranch {
            turns,
            prepared,
            forward,
            lifting: None,
        })
        .collect();
    let mut current = request(&source)?;
    current.source_versions = &VERSIONS;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let union = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;
    union.check_owner(&original, &mut union_ledger()?)?;
    Ok(())
}

fn finite_proofs(
    original: &mut LcJointOriginal,
    source: &LcSampleTimes,
    domains: &[[i64; 2]; 2],
    turns: &[[i64; 2]],
    direction: LcJointBridgeDirection,
) -> TestResult<(
    Vec<nrz_bindings::LcJointUnionBranchBridge>,
    Vec<nrz_bindings::LcJointProvedUnionBranchBridge>,
)> {
    let mut prepared = Vec::new();
    let mut proved = Vec::new();
    for tuple in turns {
        let mut current = request(source)?;
        current.turn_domains = domains;
        current.reference = rational("2")?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: tuple,
            direction,
        };
        let item = original.prepare_union_branch_bridge(&selection, &mut union_ledger()?)?;
        let proof = original.prove_union_branch_bridge(&item, &selection, &mut union_ledger()?)?;
        prepared.push(item);
        proved.push(proof);
    }
    Ok((prepared, proved))
}

fn finite_entries<'a>(
    turns: &'a [[i64; 2]],
    prepared: &'a [nrz_bindings::LcJointUnionBranchBridge],
    forward: &'a [nrz_bindings::LcJointProvedUnionBranchBridge],
) -> Vec<LcJointFiniteUnionBranch<'a>> {
    turns
        .iter()
        .zip(prepared)
        .zip(forward)
        .map(|((turns, prepared), forward)| LcJointFiniteUnionBranch {
            turns,
            prepared,
            forward,
            lifting: None,
        })
        .collect()
}

/// Complete selected branches construct and replay a checked finite inventory.
/// ´test:integration:lc-joint-original-finite-union-two-leaves´
#[test]
fn finite_union_two_leaves() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let turns = [[0_i64, 0_i64], [0_i64, 1_i64]];
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let entries = finite_entries(&turns, &prepared, &forward);
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let result = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;
    let wire = result.certificate(&original, &mut union_ledger()?)?;
    let mut receiver_request = request(&source)?;
    receiver_request.turn_domains = &DOMAINS;
    receiver_request.reference = rational("2")?;
    let mut receiver = LcJointOriginal::new(receiver_request, &mut union_ledger()?)?;
    let (receiver_prepared, receiver_forward) = finite_proofs(
        &mut receiver,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let receiver_entries = finite_entries(&turns, &receiver_prepared, &receiver_forward);
    let expected_owner = receiver.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &receiver_entries,
        },
        &mut union_ledger()?,
    )?;
    let replayed = expected_owner.replay_certificate(&mut receiver, &wire, &mut union_ledger()?)?;
    assert_eq!(
        replayed.claim(receiver.store(), &mut union_ledger()?)?,
        expected_owner.expected()
    );
    Ok(())
}

/// Incomplete, reordered, changed, and foreign proposals refuse without publication.
/// ´test:integration:lc-joint-original-finite-union-refusals´
#[test]
fn finite_union_refusals() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let turns = [[0_i64, 0_i64], [0_i64, 1_i64]];
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let entries = finite_entries(&turns, &prepared, &forward);
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let reversed = [entries[1], entries[0]];
    let duplicate = [entries[0], entries[0]];
    for wrong in [&entries[..1], &reversed[..], &duplicate[..]] {
        assert!(matches!(
            original.construct_finite_union(
                &LcJointFiniteUnionRequest {
                    original: &current,
                    branches: wrong
                },
                &mut union_ledger()?,
            ),
            Err(LcJointOriginalError::Mismatch)
        ));
    }
    let mut changed = request(&source)?;
    changed.turn_domains = &DOMAINS;
    changed.reference = rational("3")?;
    assert!(matches!(
        original.construct_finite_union(
            &LcJointFiniteUnionRequest {
                original: &changed,
                branches: &entries
            },
            &mut union_ledger()?,
        ),
        Err(LcJointOriginalError::Mismatch)
    ));
    let before = original.store().counts();
    let mut below_output = Budget::new(Limits {
        work: 100_000_000,
        output_bytes: 553_873,
        ..Limits::blind_cubic()
    })?;
    below_output.work(17, Location::new("prior work"))?;
    assert_eq!(
        exhaustion(
            &original
                .construct_finite_union(
                    &LcJointFiniteUnionRequest {
                        original: &current,
                        branches: &entries
                    },
                    &mut below_output,
                )
                .expect_err("one-below union output")
        ),
        Some(BudgetKind::OutputBytes)
    );
    assert_eq!(original.store().counts(), before);
    let result = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;
    let mut foreign_request = request(&source)?;
    foreign_request.turn_domains = &DOMAINS;
    foreign_request.reference = rational("2")?;
    let foreign = LcJointOriginal::new(foreign_request, &mut union_ledger()?)?;
    assert!(matches!(
        result.check_owner(&foreign, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}

/// Optional reverse proofs and owner checks retain exact branch order.
/// ´test:integration:lc-joint-original-finite-union-lifting´
#[test]
fn finite_union_lifting_and_owner() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let turns = [[0_i64, 0_i64], [0_i64, 1_i64]];
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let (_, lifting) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Lifting,
    )?;
    let entries: Vec<_> = turns
        .iter()
        .zip(&prepared)
        .zip(&forward)
        .zip(&lifting)
        .map(
            |(((turns, prepared), forward), lifting)| LcJointFiniteUnionBranch {
                turns,
                prepared,
                forward,
                lifting: Some(lifting),
            },
        )
        .collect();
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let result = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;
    assert_eq!(result.lifting().len(), turns.len());
    assert!(result.lifting().iter().all(Option::is_some));
    let mut owner_budget = Budget::new(Limits {
        staged_payload_bytes: 0,
        output_bytes: 0,
        ..Limits::blind_cubic()
    })?;
    owner_budget.work(17, Location::new("prior work"))?;
    result.check_owner(&original, &mut owner_budget)?;
    assert_eq!(owner_budget.usage().work, 97);
    let mut below_owner = Budget::new(Limits {
        work: 96,
        staged_payload_bytes: 0,
        output_bytes: 0,
        ..Limits::blind_cubic()
    })?;
    below_owner.work(17, Location::new("prior work"))?;
    assert_eq!(
        exhaustion(
            &result
                .check_owner(&original, &mut below_owner)
                .expect_err("one-below owner Work")
        ),
        Some(BudgetKind::Work)
    );
    Ok(())
}

fn finite_union_attempt(limits: Limits) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let turns = [[0_i64, 0_i64], [0_i64, 1_i64]];
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let entries = finite_entries(&turns, &prepared, &forward);
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let before = original.store().counts();
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior work"))?;
    let result = original
        .construct_finite_union(
            &LcJointFiniteUnionRequest {
                original: &current,
                branches: &entries,
            },
            &mut budget,
        )
        .map(|_| ());
    if result.is_err() {
        assert_eq!(original.store().counts(), before);
    }
    Ok((result, budget.usage().work))
}

fn finite_union_lifting_attempt(
    limits: Limits,
) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [0, 1]];
    let source = union_source(["0", "6"], ["1", "7"])?;
    let mut original_request = request(&source)?;
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let turns = [[0_i64, 0_i64], [0_i64, 1_i64]];
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let (_, lifting) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Lifting,
    )?;
    let entries: Vec<_> = turns
        .iter()
        .zip(&prepared)
        .zip(&forward)
        .zip(&lifting)
        .map(
            |(((turns, prepared), forward), lifting)| LcJointFiniteUnionBranch {
                turns,
                prepared,
                forward,
                lifting: Some(lifting),
            },
        )
        .collect();
    let mut current = request(&source)?;
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let before = original.store().counts();
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior work"))?;
    let result = original
        .construct_finite_union(
            &LcJointFiniteUnionRequest {
                original: &current,
                branches: &entries,
            },
            &mut budget,
        )
        .map(|_| ());
    if result.is_err() {
        assert_eq!(original.store().counts(), before);
    }
    Ok((result, budget.usage().work))
}

/// Finite construction honors exact cumulative work and byte ceilings.
/// ´test:integration:lc-joint-original-finite-union-boundaries´
#[test]
fn finite_union_boundaries() -> TestResult {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    };
    let (result, work) = finite_union_attempt(wide.clone())?;
    result?;
    finite_union_attempt(Limits { work, ..wide })?.0?;
    assert_eq!(
        exhaustion(
            &finite_union_attempt(Limits {
                work: work - 1,
                ..wide
            })?
            .0
            .expect_err("one-below Work")
        ),
        Some(BudgetKind::Work)
    );
    let staged = complete_byte_pin(BudgetKind::StagedPayloadBytes, finite_union_attempt)?;
    let output = complete_byte_pin(BudgetKind::OutputBytes, finite_union_attempt)?;
    assert_eq!((work, staged, output), (32_601_887, 1_688_652, 553_874));
    Ok(())
}

/// Retained reverse proofs have exact cumulative Work and byte ceilings.
/// ´test:integration:lc-joint-original-finite-union-lifting-boundaries´
#[test]
fn finite_union_lifting_boundaries() -> TestResult {
    let wide = Limits {
        work: 100_000_000,
        ..Limits::blind_cubic()
    };
    let (result, work) = finite_union_lifting_attempt(wide.clone())?;
    result?;
    finite_union_lifting_attempt(Limits { work, ..wide })?.0?;
    assert_eq!(
        exhaustion(
            &finite_union_lifting_attempt(Limits {
                work: work - 1,
                ..wide
            })?
            .0
            .expect_err("one-below Lifting Work")
        ),
        Some(BudgetKind::Work)
    );
    let staged = complete_byte_pin(BudgetKind::StagedPayloadBytes, finite_union_lifting_attempt)?;
    let output = complete_byte_pin(BudgetKind::OutputBytes, finite_union_lifting_attempt)?;
    assert_eq!((work, staged, output), (32_662_200, 1_819_158, 718_800));
    Ok(())
}

/// Signed two-branch inventories construct in both evidence modes and replay.
/// ´test:integration:lc-joint-original-finite-union-signed-two-branches´
#[test]
fn finite_union_signed_two_branches() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[0, 0], [-1, 0]];
    let source = union_source_with_second(["0", "6"], ["1", "7"], ["4", "8"])?;
    let turns = [[0_i64, -1_i64], [0_i64, 0_i64]];
    let mut original_request = request(&source)?;
    original_request.turns = &[0, 0];
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let mut current = request(&source)?;
    current.turns = &[0, 0];
    current.turn_domains = &DOMAINS;
    current.reference = rational("2")?;
    let forward_entries = finite_entries(&turns, &prepared, &forward);
    original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &forward_entries,
        },
        &mut union_ledger()?,
    )?;
    let (_, lifting) = finite_proofs(
        &mut original,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Lifting,
    )?;
    let entries: Vec<_> = turns
        .iter()
        .zip(&prepared)
        .zip(&forward)
        .zip(&lifting)
        .map(
            |(((turns, prepared), forward), lifting)| LcJointFiniteUnionBranch {
                turns,
                prepared,
                forward,
                lifting: Some(lifting),
            },
        )
        .collect();
    let result = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;
    assert_eq!(result.lifting().len(), turns.len());
    let wire = result.certificate(&original, &mut union_ledger()?)?;
    let mut receiver_request = request(&source)?;
    receiver_request.turns = &[0, 0];
    receiver_request.turn_domains = &DOMAINS;
    receiver_request.reference = rational("2")?;
    let mut receiver = LcJointOriginal::new(receiver_request, &mut union_ledger()?)?;
    let (receiver_prepared, receiver_forward) = finite_proofs(
        &mut receiver,
        &source,
        &DOMAINS,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let receiver_entries = finite_entries(&turns, &receiver_prepared, &receiver_forward);
    let expected_owner = receiver.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &receiver_entries,
        },
        &mut union_ledger()?,
    )?;
    let replayed = expected_owner.replay_certificate(&mut receiver, &wire, &mut union_ledger()?)?;
    assert_eq!(
        replayed.claim(receiver.store(), &mut union_ledger()?)?,
        expected_owner.expected()
    );
    Ok(())
}

/// Signed Cartesian leaves expose unsupported unsplit corner tuples.
/// ´test:integration:lc-joint-original-finite-union-signed-corners´
#[test]
fn finite_union_signed_corners() -> TestResult {
    const DOMAINS: [[i64; 2]; 2] = [[-1, 0], [1, 2]];
    let source = union_source(["6", "12"], ["7", "13"])?;
    let mut original_request = request(&source)?;
    original_request.turns = &[0, 2];
    original_request.turn_domains = &DOMAINS;
    original_request.reference = rational("2")?;
    let mut original = LcJointOriginal::new(original_request, &mut union_ledger()?)?;
    let mut successes = 0;
    let mut refusals = 0;
    for turns in [[-1, 1], [-1, 2], [0, 1], [0, 2]] {
        let mut current = request(&source)?;
        current.turns = &[0, 2];
        current.turn_domains = &DOMAINS;
        current.reference = rational("2")?;
        let selection = LcJointUnionBranchRequest {
            original: &current,
            selected_turns: &turns,
            direction: LcJointBridgeDirection::Forward,
        };
        let before = original.store().counts();
        match original.prepare_union_branch_bridge(&selection, &mut union_ledger()?) {
            Ok(_) => successes += 1,
            Err(LcJointOriginalError::Unsupported) => {
                refusals += 1;
                assert_eq!(original.store().counts(), before);
            }
            Err(other) => return Err(format!("unexpected signed refusal: {other:?}").into()),
        }
    }
    assert!(successes > 0);
    assert!(refusals > 0);
    Ok(())
}

#[derive(Clone, Default)]
struct FiniteLayoutObserver(
    std::sync::Arc<std::sync::Mutex<Vec<std::collections::BTreeMap<String, String>>>>,
);

struct FiniteFields(std::collections::BTreeMap<String, String>);

impl tracing::field::Visit for FiniteFields {
    fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
        self.0.insert(field.name().to_owned(), format!("{value:?}"));
    }
    fn record_u64(&mut self, field: &tracing::field::Field, value: u64) {
        self.0.insert(field.name().to_owned(), value.to_string());
    }
    fn record_bool(&mut self, field: &tracing::field::Field, value: bool) {
        self.0.insert(field.name().to_owned(), value.to_string());
    }
    fn record_str(&mut self, field: &tracing::field::Field, value: &str) {
        self.0.insert(field.name().to_owned(), value.to_owned());
    }
}

impl tracing::Subscriber for FiniteLayoutObserver {
    fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
        true
    }
    fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
        tracing::span::Id::from_u64(1)
    }
    fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
    fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
    fn event(&self, event: &tracing::Event<'_>) {
        if event.metadata().name() != "nrz.layout" || event.metadata().target() != "nrz::work" {
            return;
        }
        let mut fields = FiniteFields(std::collections::BTreeMap::new());
        event.record(&mut fields);
        if fields.0.get("operation").is_some_and(|value| {
            value.contains("construct finite union")
                || value.contains("check union ")
                || value.ends_with(" union verdict")
        }) && let Ok(mut seen) = self.0.lock()
        {
            seen.push(fields.0);
        }
    }
    fn enter(&self, _: &tracing::span::Id) {}
    fn exit(&self, _: &tracing::span::Id) {}
}

/// Finite construction reports one bounded layout event on either outcome.
/// ´test:integration:lc-joint-original-finite-union-layout´
#[test]
fn finite_union_layout() -> TestResult {
    let observer = FiniteLayoutObserver::default();
    crate::observer_dispatch::with_observer(observer.clone(), || {
        finite_union_attempt(Limits {
            work: 100_000_000,
            ..Limits::blind_cubic()
        })?
        .0?;
        let (refused, _) = finite_union_attempt(Limits {
            work: 100_000_000,
            output_bytes: 553_873,
            ..Limits::blind_cubic()
        })?;
        assert_eq!(
            exhaustion(&refused.expect_err("one-below union output")),
            Some(BudgetKind::OutputBytes)
        );
        let (entry_refused, _) = finite_union_attempt(Limits {
            work: 17,
            ..Limits::blind_cubic()
        })?;
        assert_eq!(
            exhaustion(&entry_refused.expect_err("entry Work refusal")),
            Some(BudgetKind::Work)
        );
        Ok::<(), Box<dyn std::error::Error>>(())
    })?;
    let seen = observer.0.lock().map_err(|_| "layout observer lock")?;
    assert_eq!(seen.len(), 3);
    let expected = [
        "family",
        "operation",
        "tariff_revision",
        "phase",
        "action",
        "count",
        "unit",
        "outcome",
        "complete",
        "loss",
    ];
    for (fields, outcome) in seen.iter().zip(["completed", "refused", "refused"]) {
        assert_eq!(fields.len(), expected.len());
        assert!(expected.iter().all(|field| fields.contains_key(*field)));
        assert_eq!(
            fields["family"].trim_matches('"'),
            "bindings.lc-joint-finite-union"
        );
        assert_eq!(
            fields["operation"].trim_matches('"'),
            "construct finite union"
        );
        assert_eq!(fields["tariff_revision"], "1");
        assert_eq!(fields["phase"].trim_matches('"'), "build");
        assert_eq!(fields["action"].trim_matches('"'), "record-visit");
        assert_eq!(fields["unit"].trim_matches('"'), "records");
        assert_eq!(fields["outcome"].trim_matches('"'), outcome);
        assert_eq!(fields["complete"], "true");
        assert_eq!(fields["loss"], "false");
    }
    drop(seen);
    Ok(())
}
use nrz_bindings::{
    LcHorizonCoordinate, LcJointFiniteUnion, LcJointRelativeClaim, LcJointRelativeOutcome,
    LcJointUnionScope, LcJointWindowClaim, Role,
};
use nrz_cas::enclosure::{
    CheckedUnionRayConclusion, CheckedUnionWindowConclusion, UnionGapSelector, UnionGrowthProposal,
    UnionRelativePeriodProposal, UnionWindowProposal, UnionWrapRange, lc_affine_fibre::PiAffine,
};

/// Time zero separates turn selection from growth. Fixed rate uses the two-turn source.
fn verdict_fixture(
    growing: bool,
    lifts: usize,
) -> TestResult<(LcJointOriginal, LcJointFiniteUnion)> {
    verdict_with_identity(growing, lifts, "verdict epoch", "6")
}

/// Keep the numerical width and the source identity independently variable.
fn verdict_with_identity(
    growing: bool,
    lifts: usize,
    epoch: &str,
    phase: &str,
) -> TestResult<(LcJointOriginal, LcJointFiniteUnion)> {
    let source = if growing {
        let first_observation = 0;
        let second_observation = 1;
        let rows = vec![
            input(Q::Rate, Some(number("1")?), Some(number("5")?))?,
            input(Q::InitialPhase, Some(number("0")?), Some(number(phase)?))?,
            input(Q::Time(0), Some(number("0")?), Some(number("0")?))?,
            input(Q::Time(1), Some(number("0")?), Some(number("0")?))?,
            input(
                Q::Phase(first_observation),
                Some(number("0")?),
                Some(number("6")?),
            )?,
            input(
                Q::Phase(second_observation),
                Some(number("-3")?),
                Some(number("1")?),
            )?,
        ];
        let relation = LcRelation::new(epoch.into(), 2, rows, &mut joint_ledger()?)?;
        LcSampleTimes::new(
            relation,
            vec![Rational::zero(), Rational::zero()],
            &mut joint_ledger()?,
        )?
    } else {
        union_source(["0", "6"], ["1", "7"])?
    };
    let domains = [[0, 0], [0, 1]];
    let turns = [[0, 0], [0, 1]];
    let mut current = request(&source)?;
    current.turn_domains = &domains;
    current.reference = rational("2")?;
    let mut original = LcJointOriginal::new(current, &mut union_ledger()?)?;
    let mut current = request(&source)?;
    current.turn_domains = &domains;
    current.reference = rational("2")?;
    let (prepared, forward) = finite_proofs(
        &mut original,
        &source,
        &domains,
        &turns,
        LcJointBridgeDirection::Forward,
    )?;
    let mut entries = finite_entries(&turns, &prepared, &forward);
    let proofs;
    if lifts > 0 {
        proofs = finite_proofs(
            &mut original,
            &source,
            &domains,
            &turns,
            LcJointBridgeDirection::Lifting,
        )?;
        for (entry, proof) in entries.iter_mut().zip(&proofs.1).take(lifts) {
            entry.lifting = Some(proof);
        }
    }
    let inventory = original.construct_finite_union(
        &LcJointFiniteUnionRequest {
            original: &current,
            branches: &entries,
        },
        &mut union_ledger()?,
    )?;

    Ok((original, inventory))
}

fn verdict_window(growing: bool) -> TestResult<UnionWindowProposal> {
    let start = PiAffine::rational(rational("2")?);
    let end = PiAffine::rational(rational(if growing { "201/100" } else { "21/10" })?);
    Ok(UnionWindowProposal {
        start: start.clone(),
        end: end.clone(),
        cuts: vec![start, end],
        wraps: vec![
            UnionWrapRange {
                first: Rational::zero(),
                last: if growing {
                    Rational::one()
                } else {
                    Rational::zero()
                },
            },
            UnionWrapRange {
                first: Rational::zero(),
                last: rational(if growing { "2" } else { "1" })?,
            },
        ],
        max_copies: 5,
    })
}

fn periodic_exclusion() -> TestResult<UnionRelativePeriodProposal> {
    Ok(UnionRelativePeriodProposal {
        fundamental: verdict_window(false)?,
        period: PiAffine::rational(rational("1/10")?),
        drift: PiAffine::rational(Rational::one()),
        windings: vec![Rational::zero(); 2],
    })
}

/// A growing image spans at least nine radians from the original reference.
/// ´test:integration:lc-joint-original-growth-coverage´
#[test]
fn verdict_growth() -> TestResult {
    let (mut original, inventory) = verdict_fixture(true, 2)?;
    let proposal = UnionGrowthProposal {
        window: verdict_window(true)?,
        tail_leaf: 0,
    };
    for scope in [LcJointUnionScope::Outer, LcJointUnionScope::Physical] {
        let mut ledger = union_ledger()?;
        let window = inventory.check_window(
            &mut original,
            &proposal.window,
            LcJointWindowClaim::Full(scope),
            &mut ledger,
        )?;
        assert_eq!(window.checked().start, proposal.window.start);
        assert_eq!(window.checked().end, proposal.window.end);
        assert_eq!(window.coordinate(), LcHorizonCoordinate::ActualTime);
        assert_eq!(window.descriptor(), &Q::NaturalTime.descriptor()?);
        assert_eq!(window.descriptor().role(), Role::Difference);
        assert_eq!(window.source().relation().epoch(), "verdict epoch");
        assert_eq!(
            window.checked().conclusion,
            match scope {
                LcJointUnionScope::Outer => CheckedUnionWindowConclusion::OuterFull,
                LcJointUnionScope::Physical => CheckedUnionWindowConclusion::PhysicalFull,
            }
        );
        let ray =
            inventory.check_growth_ray(&mut original, &proposal, scope, &mut union_ledger()?)?;
        assert_eq!(ray.checked().join, proposal.window.end);
        assert_eq!(
            ray.checked().conclusion,
            match scope {
                LcJointUnionScope::Outer => CheckedUnionRayConclusion::OuterFullRay,
                LcJointUnionScope::Physical => CheckedUnionRayConclusion::PhysicalFullRay,
            }
        );
    }
    Ok(())
}

/// A rotating pair of arcs excludes phases once and periodically.
/// ´test:integration:lc-joint-original-periodic-exclusion´
#[test]
fn verdict_gap() -> TestResult {
    let (mut original, inventory) = verdict_fixture(false, 0)?;
    let proposal = periodic_exclusion()?;
    let witness = UnionGapSelector::Singleton(0);
    let window = inventory.check_window(
        &mut original,
        &proposal.fundamental,
        LcJointWindowClaim::Gap(witness),
        &mut union_ledger()?,
    )?;
    assert!(matches!(
        window.checked().conclusion,
        CheckedUnionWindowConclusion::OuterGap(_)
    ));
    let ray = inventory.check_relative_period(
        &mut original,
        &proposal,
        LcJointRelativeClaim::RecurringGap(witness),
        &mut union_ledger()?,
    )?;
    assert_eq!(ray.period(), &proposal.period);
    assert!(matches!(
        ray.outcome(),
        LcJointRelativeOutcome::RecurringGap(_)
    ));
    Ok(())
}

/// Measure each checked operation with a shared prefix.
/// ´test:integration:lc-joint-original-verdict-admission´
#[test]
fn verdict_admission() -> TestResult {
    let (mut owner, inventory) = verdict_fixture(true, 2)?;
    let (mut fixed, periodic) = verdict_fixture(false, 0)?;
    let growth = UnionGrowthProposal {
        window: verdict_window(true)?,
        tail_leaf: 0,
    };
    let law = periodic_exclusion()?;
    for index in 0..3 {
        let mut attempt = |limits: Limits| -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
            let mut budget = Budget::new(limits)?;
            budget.work(17, Location::new("prior verdict work"))?;
            let scope = LcJointUnionScope::Physical;
            let result = match index {
                0 => inventory
                    .check_window(
                        &mut owner,
                        &growth.window,
                        LcJointWindowClaim::Full(scope),
                        &mut budget,
                    )
                    .map(drop),
                1 => inventory
                    .check_growth_ray(&mut owner, &growth, scope, &mut budget)
                    .map(drop),
                _ => periodic
                    .check_relative_period(
                        &mut fixed,
                        &law,
                        LcJointRelativeClaim::RecurringGap(UnionGapSelector::Singleton(0)),
                        &mut budget,
                    )
                    .map(drop),
            };
            Ok((result, budget.usage().work))
        };
        let (work, output_bytes, staged_payload_bytes, operation) = match index {
            0 => (43_104_916, 23_765, 2_016_913, "check union window"),
            1 => (70_765_869, 23_765, 2_016_913, "check union growth ray"),
            _ => (64_102_311, 32_630, 1_897_455, "check union relative period"),
        };
        let exact = Limits {
            work,
            output_bytes,
            staged_payload_bytes,
            ..Limits::blind_cubic()
        };
        let (result, spent) = attempt(exact.clone())?;
        result?;
        assert_eq!(spent, work);
        let observer = FiniteLayoutObserver::default();
        crate::observer_dispatch::with_observer(observer.clone(), || -> TestResult {
            let (checked, usage) = attempt(exact.clone())?;
            checked?;
            assert_eq!(usage, spent);
            for (kind, below) in [
                (
                    BudgetKind::Work,
                    Limits {
                        work: work - 1,
                        ..exact.clone()
                    },
                ),
                (
                    BudgetKind::OutputBytes,
                    Limits {
                        output_bytes: output_bytes - 1,
                        ..exact.clone()
                    },
                ),
                (
                    BudgetKind::StagedPayloadBytes,
                    Limits {
                        staged_payload_bytes: staged_payload_bytes - 1,
                        ..exact.clone()
                    },
                ),
            ] {
                let (refusal, prefix) = attempt(below.clone())?;
                let (plain, retained) = crate::observer_dispatch::with_observer(
                    tracing::subscriber::NoSubscriber::new(),
                    || attempt(below),
                )?;
                assert_eq!(retained, prefix);
                assert_eq!(exhaustion(&plain.expect_err("plain refusal")), Some(kind));
                assert_eq!(
                    exhaustion(&refusal.expect_err("one below admission")),
                    Some(kind)
                );
                assert!(prefix > 17);
                attempt(exact.clone())?.0?;
            }
            Ok(())
        })?;
        assert_verdict_layout(&observer, operation)?;
    }
    Ok(())
}

/// Both malformed period laws and false outer coverage reach the exact checker.
fn assert_invalid_verdict<T>(result: &Result<T, LcJointOriginalError>) {
    assert!(matches!(
        result,
        Err(LcJointOriginalError::Graph(nrz_cas::Fault {
            kind: FaultKind::Invalid(InvalidCode::UnsupportedCertificate),
            ..
        }))
    ));
}

/// Independent authenticated owners and incomplete lifts refuse before coverage.
/// ´test:integration:lc-joint-original-verdict-refusals´
#[test]
fn verdict_refusals() -> TestResult {
    let (mut owner, inventory) = verdict_fixture(true, 0)?;
    let (mut foreign, _) = verdict_fixture(true, 2)?;
    let (mut partial_owner, partial) = verdict_fixture(true, 1)?;
    let view = inventory.check_window(
        &mut owner,
        &verdict_window(true)?,
        LcJointWindowClaim::Full(LcJointUnionScope::Outer),
        &mut union_ledger()?,
    )?;
    let mut duplicate = request(view.source())?;
    duplicate.turn_domains = &[[0, 0], [0, 1]];
    duplicate.reference = rational("2")?;
    let mut same = LcJointOriginal::new(duplicate, &mut union_ledger()?)?;
    let mut proposal = UnionGrowthProposal {
        window: verdict_window(true)?,
        tail_leaf: 0,
    };
    let physical = LcJointUnionScope::Physical;
    let outer = LcJointUnionScope::Outer;
    assert!(matches!(
        inventory.check_growth_ray(&mut same, &proposal, outer, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    assert!(matches!(
        partial.check_window(
            &mut partial_owner,
            &proposal.window,
            LcJointWindowClaim::Full(physical),
            &mut union_ledger()?
        ),
        Err(LcJointOriginalError::Mismatch)
    ));
    assert!(matches!(
        inventory.check_window(
            &mut foreign,
            &proposal.window,
            LcJointWindowClaim::Full(outer),
            &mut union_ledger()?
        ),
        Err(LcJointOriginalError::Mismatch)
    ));
    assert!(matches!(
        inventory.check_growth_ray(&mut owner, &proposal, physical, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    inventory.check_growth_ray(&mut owner, &proposal, outer, &mut union_ledger()?)?;
    proposal.tail_leaf = 2;
    assert!(
        inventory
            .check_growth_ray(&mut owner, &proposal, outer, &mut union_ledger()?)
            .is_err()
    );
    proposal.window.cuts.pop();
    assert!(
        inventory
            .check_window(
                &mut owner,
                &proposal.window,
                LcJointWindowClaim::Full(outer),
                &mut union_ledger()?
            )
            .is_err()
    );
    let (mut fixed, periodic) = verdict_fixture(false, 0)?;
    let law = periodic_exclusion()?;
    let gap = LcJointRelativeClaim::RecurringGap(UnionGapSelector::Singleton(0));
    for i in 0..4 {
        let mut bad = law.clone();
        match i {
            0 => bad.period = PiAffine::rational(Rational::zero()),
            1 => bad.drift = PiAffine::rational(Rational::zero()),
            2 => bad.windings[0] = Rational::one(),
            _ => bad.fundamental.end = bad.fundamental.start.clone(),
        }
        assert_invalid_verdict(&periodic.check_relative_period(
            &mut fixed,
            &bad,
            gap,
            &mut union_ledger()?,
        ));
    }
    assert_invalid_verdict(&periodic.check_relative_period(
        &mut fixed,
        &law,
        LcJointRelativeClaim::Full(outer),
        &mut union_ledger()?,
    ));
    assert!(matches!(
        periodic.check_relative_period(
            &mut fixed,
            &law,
            LcJointRelativeClaim::Full(physical),
            &mut union_ledger()?
        ),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}

/// A seven-radian chart at unit rate overlaps a neighbouring turn.
/// ´test:integration:lc-joint-original-unsplit-periodic-coverage´
#[test]
fn verdict_unsplit_periodic_coverage() -> TestResult {
    let source = union_source_with_second(["0", "7"], ["1", "8"], ["1", "8"])?;
    let domains = [[0, 0], [0, 0]];
    let mut current = request(&source)?;
    current.turn_domains = &domains;
    current.reference = rational("2")?;
    let refusal = LcJointOriginal::new(current, &mut union_ledger()?)
        .expect_err("overlapping unwrapped turns");
    assert!(matches!(
        refusal,
        LcJointOriginalError::Graph(nrz_cas::Fault {
            kind: FaultKind::Invalid(InvalidCode::UnsupportedCertificate),
            ..
        })
    ));
    Ok(())
}

/// Check the scoped identifying fields independently of the measured visit count.
fn assert_verdict_layout(observer: &FiniteLayoutObserver, operation: &str) -> TestResult {
    let seen = observer.0.lock().map_err(|_| "verdict observer lock")?;
    for outcome in ["completed", "refused"] {
        assert!(seen.iter().any(|fields| fields.len() == 10
            && fields["family"] == "bindings.lc-joint-finite-union"
            && fields["operation"] == operation
            && fields["phase"] == "check"
            && fields["action"] == "record-visit"
            && fields["unit"] == "records"
            && fields["outcome"] == outcome
            && fields["complete"] == "true"
            && fields["loss"] == "false"
            && fields.contains_key("count")
            && fields.contains_key("tariff_revision")));
    }
    drop(seen);
    Ok(())
}

use nrz_bindings::LcJointVerdictRequest as Portable;

/// One attempt uses a fresh receiving graph so admitted judgments never subsidize retry.
fn portable_attempt(
    request: Portable<'_>,
    route: usize,
    wire: &[u8],
    limits: Limits,
) -> TestResult<(Result<(), LcJointOriginalError>, u64)> {
    let growing = !matches!(request, Portable::RelativePeriod(..));
    let (mut original, inventory) = verdict_fixture(growing, if growing { 2 } else { 0 })?;
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior portable work"))?;
    let before = original.store().counts();
    let result = match route {
        0 => inventory
            .construct_verdict(&mut original, request, &mut budget)
            .map(drop),
        1 => inventory
            .construct_verdict(&mut original, request, &mut union_ledger()?)?
            .export(&original, &mut budget)
            .map(|bytes| assert_eq!(bytes, wire)),
        _ => inventory
            .replay_verdict(&mut original, request, wire, &mut budget)
            .map(|receipt| {
                assert!(std::ptr::eq(receipt.inventory(), &raw const inventory));
                assert_eq!(receipt.coordinate(), LcHorizonCoordinate::ActualTime);
                assert_eq!(
                    receipt.source().relation().epoch(),
                    if growing {
                        "verdict epoch"
                    } else {
                        "union epoch"
                    }
                );
            }),
    };
    if result.is_err() && route != 1 {
        assert_eq!(original.store().counts(), before);
        if route == 0 {
            inventory.construct_verdict(&mut original, request, &mut union_ledger()?)?;
        } else {
            inventory.replay_verdict(&mut original, request, wire, &mut union_ledger()?)?;
        }
    }
    Ok((result, budget.usage().work))
}

/// Check every projection independently of the available proof fixtures.
/// ´test:integration:lc-joint-original-portable-domains´
#[test]
fn portable_domains() {
    use nrz_bindings::{
        LcJointPortableAssurance as Assurance, LcJointPortableConclusion as Conclusion,
        LcJointPortableDomain as Domain, LcJointPortableRoute as Route,
    };

    for (claim, route, domain, assurance) in [
        (
            Conclusion::WindowOuterFull,
            Route::Window,
            Domain::Window,
            Assurance::OuterFull,
        ),
        (
            Conclusion::WindowPhysicalFull,
            Route::Window,
            Domain::Window,
            Assurance::PhysicalFull,
        ),
        (
            Conclusion::WindowGap,
            Route::Window,
            Domain::Window,
            Assurance::OuterGap,
        ),
        (
            Conclusion::GrowthRayOuterFull,
            Route::GrowthRay,
            Domain::Ray,
            Assurance::OuterFull,
        ),
        (
            Conclusion::GrowthRayPhysicalFull,
            Route::GrowthRay,
            Domain::Ray,
            Assurance::PhysicalFull,
        ),
        (
            Conclusion::RelativePeriodOuterFull,
            Route::RelativePeriod,
            Domain::Ray,
            Assurance::OuterFull,
        ),
        (
            Conclusion::RelativePeriodPhysicalFull,
            Route::RelativePeriod,
            Domain::Ray,
            Assurance::PhysicalFull,
        ),
        (
            Conclusion::RelativePeriodRecurringGap,
            Route::RelativePeriod,
            Domain::Ray,
            Assurance::OuterGap,
        ),
    ] {
        assert_eq!(claim.route(), route);
        assert_eq!(claim.domain(), domain);
        assert_eq!(claim.assurance(), assurance);
    }
}

/// Preserve independently valid proposals while changing the receiving claim.
fn opposite<'a>(
    request: Portable<'a>,
    growth: &'a UnionGrowthProposal,
    law: &'a UnionRelativePeriodProposal,
    gap: UnionGapSelector,
) -> Portable<'a> {
    let window = |scope| Portable::Window(&growth.window, LcJointWindowClaim::Full(scope));
    match request {
        Portable::Window(_, LcJointWindowClaim::Full(LcJointUnionScope::Outer)) => {
            window(LcJointUnionScope::Physical)
        }
        Portable::Window(_, LcJointWindowClaim::Full(LcJointUnionScope::Physical)) => {
            window(LcJointUnionScope::Outer)
        }
        Portable::GrowthRay(_, LcJointUnionScope::Outer) => {
            Portable::GrowthRay(growth, LcJointUnionScope::Physical)
        }
        Portable::GrowthRay(_, LcJointUnionScope::Physical) => {
            Portable::GrowthRay(growth, LcJointUnionScope::Outer)
        }
        Portable::Window(_, LcJointWindowClaim::Gap(_)) => {
            Portable::RelativePeriod(law, LcJointRelativeClaim::RecurringGap(gap))
        }
        Portable::RelativePeriod(..) => {
            Portable::Window(&law.fundamental, LcJointWindowClaim::Gap(gap))
        }
    }
}

/// Receiving proposals determine the typed conclusion only after canonical agreement.
/// ´test:integration:lc-joint-original-portable-conclusions´
#[test]
fn lc_joint_original_portable_conclusions() -> TestResult {
    use nrz_bindings::{
        LcJointPortableAssurance as Assurance, LcJointPortableConclusion as Conclusion,
        LcJointPortableDomain as Domain, LcJointPortableRoute as Route,
    };

    let growth = UnionGrowthProposal {
        window: verdict_window(true)?,
        tail_leaf: 0,
    };
    let law = periodic_exclusion()?;
    let gap = UnionGapSelector::Singleton(0);
    let outer = LcJointUnionScope::Outer;
    let physical = LcJointUnionScope::Physical;
    let window = |scope| Portable::Window(&growth.window, LcJointWindowClaim::Full(scope));
    let cases = [
        (
            window(outer),
            Conclusion::WindowOuterFull,
            Route::Window,
            Domain::Window,
            Assurance::OuterFull,
        ),
        (
            window(physical),
            Conclusion::WindowPhysicalFull,
            Route::Window,
            Domain::Window,
            Assurance::PhysicalFull,
        ),
        (
            Portable::GrowthRay(&growth, outer),
            Conclusion::GrowthRayOuterFull,
            Route::GrowthRay,
            Domain::Ray,
            Assurance::OuterFull,
        ),
        (
            Portable::GrowthRay(&growth, physical),
            Conclusion::GrowthRayPhysicalFull,
            Route::GrowthRay,
            Domain::Ray,
            Assurance::PhysicalFull,
        ),
        (
            Portable::Window(&law.fundamental, LcJointWindowClaim::Gap(gap)),
            Conclusion::WindowGap,
            Route::Window,
            Domain::Window,
            Assurance::OuterGap,
        ),
        (
            Portable::RelativePeriod(&law, LcJointRelativeClaim::RecurringGap(gap)),
            Conclusion::RelativePeriodRecurringGap,
            Route::RelativePeriod,
            Domain::Ray,
            Assurance::OuterGap,
        ),
    ];
    for (request, expected, route, domain, assurance) in cases {
        let growing = assurance != Assurance::OuterGap;
        let lifts = if growing { 2 } else { 0 };
        let (mut owner, inventory) = verdict_fixture(growing, lifts)?;
        let verdict = inventory.construct_verdict(&mut owner, request, &mut union_ledger()?)?;
        let wire = verdict.export(&owner, &mut union_ledger()?)?;
        let (mut receiver, local) = verdict_fixture(growing, lifts)?;
        let mismatch = opposite(request, &growth, &law, gap);
        let before = receiver.store().counts();
        // Fresh physical growth replay exceeds the ordinary fixture limit.
        let replay_budget = || {
            Budget::new(Limits {
                work: 110_000_000,
                ..Limits::blind_cubic()
            })
        };
        let mut reject = |wrong| -> TestResult {
            assert_invalid_verdict(&local.replay_verdict(
                &mut receiver,
                wrong,
                &wire,
                &mut replay_budget()?,
            ));
            assert_eq!(receiver.store().counts(), before);
            Ok(())
        };
        reject(mismatch)?;
        if matches!(request, Portable::GrowthRay(..)) {
            reject(window(physical))?;
        }
        let mut budget = replay_budget()?;
        let replay = local.replay_verdict(&mut receiver, request, &wire, &mut budget)?;
        for conclusion in [verdict.conclusion(), replay.conclusion()] {
            assert_eq!(conclusion, expected);
            assert_eq!(conclusion.route(), route);
            assert_eq!(conclusion.domain(), domain);
            assert_eq!(conclusion.assurance(), assurance);
        }
    }
    Ok(())
}

/// Portable admission across three independently reconstructed inventory requests.
/// ´test:integration:lc-joint-original-portable-admission´
#[test]
fn portable_admission() -> TestResult {
    let growth = UnionGrowthProposal {
        window: verdict_window(true)?,
        tail_leaf: 0,
    };
    let law = periodic_exclusion()?;
    let physical = LcJointUnionScope::Physical;
    let requests = [
        Portable::Window(&growth.window, LcJointWindowClaim::Full(physical)),
        Portable::GrowthRay(&growth, physical),
        Portable::RelativePeriod(
            &law,
            LcJointRelativeClaim::RecurringGap(UnionGapSelector::Singleton(0)),
        ),
    ];
    // Construct, authenticated export and fresh-store replay, each including prior spend.
    assert_eq!(size_of::<nrz_bindings::LcJointPortableVerdict<'_>>(), 776);
    let pins = [
        [
            (44_227_832, 690_291, 2_350_100),
            (151_726, 839_093, 151_626),
            (72_046_287, 690_291, 2_350_100),
        ],
        [
            (71_888_833, 690_307, 2_350_100),
            (151_734, 839_117, 151_634),
            (99_707_288, 690_307, 2_350_100),
        ],
        [
            (64_723_753, 481_557, 2_163_248),
            (88_762, 567_395, 88_662),
            (94_018_983, 497_614, 2_163_248),
        ],
    ];
    for (index, request) in requests.into_iter().enumerate() {
        let (mut owner, inventory) = verdict_fixture(index != 2, if index == 2 { 0 } else { 2 })?;
        let receipt = inventory.construct_verdict(&mut owner, request, &mut union_ledger()?)?;
        assert_eq!(receipt.descriptor(), &Q::NaturalTime.descriptor()?);
        assert_eq!(receipt.descriptor().role(), Role::Difference);
        let wire = receipt.export(&owner, &mut union_ledger()?)?;
        for (route, (work, output_bytes, staged_payload_bytes)) in
            pins[index].into_iter().enumerate()
        {
            let exact = Limits {
                work,
                output_bytes,
                staged_payload_bytes,
                ..Limits::blind_cubic()
            };
            let attempt = |limits| portable_attempt(request, route, &wire, limits);
            let (result, spent) = attempt(exact.clone())?;
            result?;
            assert_eq!(spent, work);
            let observer = FiniteLayoutObserver::default();
            crate::observer_dispatch::with_observer(observer.clone(), || -> TestResult {
                let (checked, usage) = attempt(exact.clone())?;
                checked?;
                assert_eq!(usage, spent);
                for kind in [
                    BudgetKind::Work,
                    BudgetKind::OutputBytes,
                    BudgetKind::StagedPayloadBytes,
                ] {
                    let mut below = exact.clone();
                    match kind {
                        BudgetKind::Work => below.work -= 1,
                        BudgetKind::OutputBytes => below.output_bytes -= 1,
                        _ => below.staged_payload_bytes -= 1,
                    }
                    let (refusal, prefix) = attempt(below.clone())?;
                    let (plain, retained) = crate::observer_dispatch::with_observer(
                        tracing::subscriber::NoSubscriber::new(),
                        || attempt(below),
                    )?;
                    assert_eq!(retained, prefix);
                    assert_eq!(exhaustion(&plain.expect_err("plain refusal")), Some(kind));
                    assert_eq!(
                        exhaustion(&refusal.expect_err("one below portable admission")),
                        Some(kind)
                    );
                    assert!(prefix > 17);
                }
                Ok(())
            })?;
            assert_verdict_layout(
                &observer,
                [
                    "construct union verdict",
                    "export union verdict",
                    "replay union verdict",
                ][route],
            )?;
        }
    }
    Ok(())
}

/// Use the same allocation with a different declaration in the receiving graph.
fn portable_identity_refusals(
    source: &LcSampleTimes,
    inventory: &LcJointFiniteUnion,
    request: Portable<'_>,
    wire: &[u8],
) -> TestResult {
    for stale_version in [true, false] {
        let mut declaration = self::request(source)?;
        declaration.reference = rational("2")?;
        declaration.turn_domains = &[[0, 0], [0, 1]];
        if stale_version {
            declaration.source_versions = &[1, 2, 3, 4, 5, 7];
        } else {
            declaration.turn_domains = &[[0, 0], [0, 2]];
        }
        let mut changed = LcJointOriginal::new(declaration, &mut union_ledger()?)?;
        let prior = changed.store().counts();
        assert!(
            inventory
                .check_owner(&changed, &mut union_ledger()?)
                .is_err()
        );
        assert!(
            inventory
                .replay_verdict(&mut changed, request, wire, &mut union_ledger()?)
                .is_err()
        );
        assert_eq!(changed.store().counts(), prior);
    }
    Ok(())
}

/// Foreign stores cannot authorize local export. Late canonical mismatch rolls back.
/// ´test:integration:lc-joint-original-portable-refusals´
#[test]
fn portable_refusals() -> TestResult {
    let (mut owner, inventory) = verdict_fixture(true, 2)?;
    let (mut receiver, local) = verdict_fixture(true, 2)?;
    let proposal = verdict_window(true)?;
    let physical = LcJointWindowClaim::Full(LcJointUnionScope::Physical);
    let request = Portable::Window(&proposal, physical);
    let receipt = inventory.construct_verdict(&mut owner, request, &mut union_ledger()?)?;
    assert!(receipt.export(&receiver, &mut union_ledger()?).is_err());
    let wire = receipt.export(&owner, &mut union_ledger()?)?;
    assert!(wire.starts_with(b"NRZLFUV1"));
    assert!(
        inventory
            .replay_verdict(&mut receiver, request, &wire, &mut union_ledger()?)
            .is_err()
    );
    for (epoch, phase) in [("later epoch", "6"), ("verdict epoch", "59/10")] {
        let (mut changed, other) = verdict_with_identity(true, 2, epoch, phase)?;
        let prior = changed.store().counts();
        assert!(
            other
                .replay_verdict(&mut changed, request, &wire, &mut union_ledger()?)
                .is_err()
        );
        assert_eq!(changed.store().counts(), prior);
    }
    portable_identity_refusals(receipt.source(), &inventory, request, &wire)?;
    let (mut partial, missing) = verdict_fixture(true, 1)?;
    let prefix = partial.store().counts();
    assert!(matches!(
        missing.replay_verdict(&mut partial, request, &wire, &mut union_ledger()?),
        Err(LcJointOriginalError::Mismatch)
    ));
    assert_eq!(partial.store().counts(), prefix);
    let before = receiver.store().counts();
    let prior = local.certificate(&receiver, &mut union_ledger()?)?;
    let mut reversed = wire.clone();
    // Two distinct five-byte Lift references finish the counted dependency frame.
    let proof = 16 + usize::try_from(u64::from_le_bytes(wire[8..16].try_into()?))?;
    let end = proof + 4 + usize::try_from(u32::from_le_bytes(wire[proof..proof + 4].try_into()?))?;
    let (left, right) = reversed[..end].split_at_mut(end - 5);
    left[end - 10..].swap_with_slice(right);
    assert_ne!(wire, reversed);
    let mut late = wire.clone();
    *late.last_mut().ok_or("missing conclusion")? ^= 1;
    let mut trailing = wire.clone();
    trailing.push(0);
    let mut substituted = wire.clone();
    substituted[16] ^= 1;
    for bytes in [
        &wire[..7],
        &wire[..wire.len() - 1],
        &substituted,
        &reversed,
        &trailing,
        &late,
    ] {
        let mut budget = union_ledger()?;
        assert!(
            local
                .replay_verdict(&mut receiver, request, bytes, &mut budget)
                .is_err()
        );
        assert!(budget.usage().work > 0);
        assert_eq!(receiver.store().counts(), before);
    }
    let mut changed = verdict_window(true)?;
    changed.max_copies += 1;
    for other in [
        Portable::Window(&changed, physical),
        Portable::Window(
            &proposal,
            LcJointWindowClaim::Full(LcJointUnionScope::Outer),
        ),
    ] {
        assert!(
            local
                .replay_verdict(&mut receiver, other, &wire, &mut union_ledger()?)
                .is_err()
        );
        assert_eq!(receiver.store().counts(), before);
    }
    assert_eq!(local.certificate(&receiver, &mut union_ledger()?)?, prior);
    let retry = local.replay_verdict(&mut receiver, request, &wire, &mut union_ledger()?)?;
    assert_eq!(retry.export(&receiver, &mut union_ledger()?)?, wire);
    assert_eq!(receipt.export(&owner, &mut union_ledger()?)?, wire);
    Ok(())
}

/// Every input must keep its declared kind, position and receiving authority.
/// ´test:integration:lc-joint-original-source-bindings´
#[test]
fn lc_joint_original_source_bindings() -> TestResult {
    use nrz_bindings::{BindingSymbols, LcJointSourceBinding, ManagedSymbol};

    let source = fixture()?;
    let make = || -> TestResult<Vec<LcJointSourceBinding>> {
        let mut bindings = Vec::new();
        for input in source.relation().inputs() {
            let pair = BindingSymbols::declare(
                input.descriptor(),
                [1, 1],
                [false, false],
                &mut joint_ledger()?,
            )?;
            bindings.push(LcJointSourceBinding {
                role: input.quantity(),
                symbol: ManagedSymbol::Quantity(pair.value().clone()),
                entry: 0,
            });
        }
        Ok(bindings)
    };
    let admit = |bindings| -> TestResult<_> {
        Ok(LcJointOriginal::new_with_sources(
            request(&source)?,
            bindings,
            &mut union_ledger()?,
        )?)
    };
    for index in 0..6 {
        let mut bindings = make()?;
        match index {
            0 => {
                bindings.pop();
            }
            1 => bindings[3].symbol = bindings[2].symbol.clone(),
            2 => bindings[0].entry = 1,
            3 => bindings[0].role = Q::InitialPhase,
            4 => bindings[0].symbol = bindings[1].symbol.clone(),
            _ => {
                let symbols = BindingSymbols::declare(
                    source.relation().inputs()[0].descriptor(),
                    [1, 1],
                    [true, true],
                    &mut joint_ledger()?,
                )?;
                bindings[0].symbol =
                    ManagedSymbol::Quantity(symbols.error().ok_or("missing error")?.clone());
            }
        }
        let Err(error) = admit(bindings) else {
            return Err("unqualified declaration admitted".into());
        };
        assert!(matches!(
            error.downcast_ref::<LcJointOriginalError>(),
            Some(LcJointOriginalError::Mismatch)
        ));
    }
    let mut owner = admit(make()?)?;
    let (other, inventory) = verdict_fixture(true, 2)?;
    *owner.original_mut() = other;
    let proposal = UnionGrowthProposal {
        window: verdict_window(true)?,
        tail_leaf: 0,
    };
    assert!(matches!(
        owner.into_verdict(
            inventory,
            Portable::GrowthRay(&proposal, LcJointUnionScope::Outer),
            &mut union_ledger()?,
        ),
        Err(LcJointOriginalError::Mismatch)
    ));
    Ok(())
}
