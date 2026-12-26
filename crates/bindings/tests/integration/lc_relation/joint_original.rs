// SPDX-License-Identifier: AGPL-3.0-only
//! Independent plain timing original and refusal controls.

use super::support::{TestResult, input, number};
use nrz_bindings::{
    Budget, LcInterval, LcJointOriginal, LcJointOriginalError, LcJointOriginalRequest,
    LcJointOriginalSource, LcQuantity as Q, LcRelation, LcRelationError, LcSampleTimes,
    LcSharedClock, LcSharedClockPhase, LcSharedTiming, Limits,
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
    assert_eq!(exact, 2_588_998);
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
                (4_599, 10_924, 10_924)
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
