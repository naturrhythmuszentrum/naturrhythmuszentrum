// SPDX-License-Identifier: AGPL-3.0-only
//! Independent brackets and original syntax in disjoint stores.
use super::{
    AT, Budget, Cas, Cell, Certificate, Derivative, Disposition, Face, FiniteSumRecipe, Interval,
    Leaf, Node, Operator, Order, PiBoundCertificate, Predicate, Quantifier, Question, Rational,
    Reduction, SincosTaylorClaim, Status, ValueEvidence, Window,
};
use crate::enclosure::sinusoid_derivative::Mode;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::{prepared, term};

/// ´test:unit:sinusoid-isolation-period´
#[test]
fn sinusoid_isolation_period() -> TestResult {
    original(Signal::Pair, simple)?;
    for signal in [
        Signal::Pair,
        Signal::Inflection,
        Signal::Cancellation,
        Signal::Zero,
        Signal::Single,
    ] {
        exercise(signal)?;
    }
    Ok(())
}

/// Coefficient families with independently known event counts.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Signal {
    /// Unit cosine pair.
    Pair,
    /// Two sine terms with cubic vanishing at pi.
    Inflection,
    /// Equal frequencies with opposite weights.
    Cancellation,
    /// Both rates and weights zero.
    Zero,
    /// One active cosine and one zero term.
    Single,
}

/// Verify unresolved multiplicities and a forged contact against the same source.
fn degenerate(
    cas: &mut Cas,
    q: &mut Question<'_>,
    c: &Certificate,
    signal: Signal,
    b: &mut Budget,
) -> TestResult {
    let center = Face {
        a: Rational::zero(),
        b: Rational::one(),
    };
    q.window = Window {
        lower: Face {
            a: value("-1/8")?,
            b: Rational::one(),
        },
        upper: Face {
            a: value("1/8")?,
            b: Rational::one(),
        },
        owned: [true, false],
    };
    q.predicate = Predicate::Touch;
    let mut plan = bounded(q, c)?;
    if signal == Signal::Inflection {
        plan.nodes = 3;
        plan.depth = 1;
        plan.anchor_limit = 1;
        plan.anchors.push(super::SuppliedAnchor {
            face: center.clone(),
            equality: super::anchors::prove(cas, q, &center, 0, 2, b)?,
            stationary: Some(super::anchors::prove(cas, q, &center, 1, 2, b)?),
            neighborhood: Some(q.window.clone()),
        });
    }
    let mut partial = cas.isolate_sinusoid(q, plan, b)?.certificate;
    assert!(!partial.complete);
    for node in &partial.nodes {
        if let Status::Terminal(leaf) = &node.status {
            assert!(matches!(leaf.as_ref(), Leaf::Unresolved(1, Some(_))));
        }
    }
    let wire = cas.encode_sinusoid_isolation(q, &partial, b)?;
    cas.replay_sinusoid_isolation(q, &wire, b)?;
    if signal == Signal::Inflection {
        let equality = super::anchors::prove(cas, q, &center, 0, 2, b)?;
        let stationary = super::anchors::prove(cas, q, &center, 1, 2, b)?;
        partial.nodes[2].status = Status::Terminal(Box::new(Leaf::Endpoint(
            false,
            equality,
            super::Anchor::Quadratic(q.window.clone(), stationary),
            recipe([2, 4], "-6", "-1")?,
            Disposition::Emit,
        )));
        let forged = cas.encode_sinusoid_isolation(q, &partial, b)?;
        mismatch(cas.replay_sinusoid_isolation(q, &forged, b));
    }
    Ok(())
}

/// A simple maximum at the lower face needs only the first two derivative rows.
fn simple(cas: &mut Cas, q: &mut Question<'_>, c: &Certificate, b: &mut Budget) -> TestResult {
    q.predicate = Predicate::Maximum;
    q.window = Window {
        lower: Face {
            a: Rational::zero(),
            b: Rational::one(),
        },
        upper: Face {
            a: value("1/32")?,
            b: Rational::one(),
        },
        owned: [true, true],
    };
    let mut simple = bounded(q, c)?;
    simple.anchor_limit = 1;
    simple.anchors.push(super::SuppliedAnchor {
        face: q.window.lower.clone(),
        equality: super::anchors::prove(cas, q, &q.window.lower, 1, 2, b)?,
        stationary: None,
        neighborhood: Some(Window {
            lower: Face {
                a: value("-1/32")?,
                b: Rational::one(),
            },
            ..q.window.clone()
        }),
    });
    let mut owner = super::IsolationContinuation::begin(q, simple, b)?;
    let checked = std::cell::Cell::new(false);
    let screen =
        |_: &[Interval], _: &Interval, (_, order, count): (usize, u8, usize), _: &mut Budget| {
            assert!(usize::from(order) + count <= 3);
            checked.set(true);
            Ok(Some([-1; 3]))
        };
    assert!(
        owner
            .advance_screened(cas, q, 1, b, Some(&screen))?
            .is_none()
    );
    assert!(checked.get());
    assert!(owner.checkpoint().complete);
    Ok(())
}

/// Check exact face ownership and a strict stationary point without subdivision.
fn single(cas: &mut Cas, q: &mut Question<'_>, c: &Certificate, b: &mut Budget) -> TestResult {
    q.window = Window {
        lower: face("-1/32")?,
        upper: face("1/32")?,
        owned: [true, true],
    };
    for predicate in [Predicate::Maximum, Predicate::Minimum] {
        q.predicate = predicate;
        let forest = cas.isolate_sinusoid(q, bounded(q, c)?, b)?.certificate;
        assert!(forest.complete);
        let Status::Terminal(item) = &forest.nodes[0].status else {
            return Err("expected extremum".into());
        };
        assert!(
            matches!(item.as_ref(),Leaf::Isolated(_, action) if (*action == Disposition::Emit) == (predicate == Predicate::Maximum))
        );
        let wire = cas.encode_sinusoid_isolation(q, &forest, b)?;
        cas.replay_sinusoid_isolation(q, &wire, b)?;
    }
    let half = Face {
        a: Rational::zero(),
        b: value("1/2")?,
    };
    q.predicate = Predicate::Falling;
    q.window.lower = half.clone();
    q.window.upper = Face {
        a: value("1/16")?,
        b: value("1/2")?,
    };
    let equality = super::anchors::prove(cas, q, &half, 0, 1, b)?;
    let mut interior = bounded(q, c)?;
    interior.depth = 1;
    interior.nodes = 3;
    interior.anchor_limit = 1;
    interior.anchors.push(super::SuppliedAnchor {
        face: half.clone(),
        equality: equality.clone(),
        stationary: None,
        neighborhood: None,
    });
    let original = interior.admission(q, b)?;
    let initial = interior.anchors[0].equality.capacity();
    interior.anchors[0].equality.reserve_exact(4096);
    let additional = interior.anchors[0].equality.capacity() - initial;
    assert_eq!(
        interior.admission(q, b)?,
        original + u64::try_from(additional)?
    );
    q.window.lower.a = value("-1/32")?;
    let settled = cas.isolate_sinusoid(q, interior, b)?.certificate;
    assert!(settled.complete);
    assert_eq!(settled.nodes.len(), 1);
    q.window.lower = half.clone();
    for (owned, wider, settled) in [
        (true, false, false),
        (true, true, true),
        (false, false, true),
    ] {
        q.window.owned[0] = owned;
        let mut plan = bounded(q, c)?;
        let mut region = q.window.clone();
        region.lower.a = value("-1/16")?;
        region.upper.a = value("1/32")?;
        plan.anchor_limit = 1;
        plan.anchors.push(super::SuppliedAnchor {
            face: half.clone(),
            equality: equality.clone(),
            stationary: None,
            neighborhood: wider.then_some(region),
        });
        let result = cas.isolate_sinusoid(q, plan, b)?.certificate;
        assert_eq!(result.complete, settled);
        if settled {
            let Status::Terminal(item) = &result.nodes[0].status else {
                return Err("missing face".into());
            };
            let expected = if owned {
                Disposition::Emit
            } else {
                Disposition::Excluded
            };
            assert!(
                matches!(item.as_ref(), Leaf::Endpoint(false, _, super::Anchor::Simple(_), _, disposition) if *disposition == expected)
            );
        }
        let wire = cas.encode_sinusoid_isolation(q, &result, b)?;
        cas.replay_sinusoid_isolation(q, &wire, b)?;
    }
    Ok(())
}

/// Use one original graph for proposal and authentication.
fn exercise(signal: Signal) -> TestResult {
    original(signal, |cas, q, forest, budget| match signal {
        Signal::Pair => {
            proposal_limits(cas, q, forest)?;
            // The full requests, planned stops and interrupted sibling share one graph.
            cas.limits.output_bytes = 2_097_152;
            period(cas, q, forest, budget)
        }
        Signal::Single => single(cas, q, forest, budget),
        _ => degenerate(cas, q, forest, signal, budget),
    })
}

/// Share the original derivative evidence while varying the traversal controls.
fn original(
    signal: Signal,
    inspect: impl FnOnce(&mut Cas, &mut Question<'_>, &Certificate, &mut Budget) -> TestResult,
) -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::ContextDraft;
    use crate::test_api::syntax::Draft;
    let fixture = prepared("0", "0", true, false)?;
    let mut cas = fixture.cas;
    cas.limits.work = 1_000_000_000;
    cas.limits.arithmetic_steps = 1_000_000_000;
    cas.limits.condition_steps = 10_000_000;
    let first = signal_terms(signal, &mut cas, &fixture.header, Order::First)?;
    let second = signal_terms(signal, &mut cas, &fixture.header, Order::Second)?;
    let cells = [Cell {
        bounds: Vec::new(),
        point: None,
    }];
    let context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(fixture.header.clone()),
                admissible: Reference::Existing(fixture.domain.clone()),
                assumptions: Vec::new(),
            })],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("missing root")?;
    let mut q = Question {
        first: Derivative {
            context: &context,
            time: &first.time,
            epoch: &first.zero,
            offset: &first.zero,
            level: &first.zero,
            modes: &first.modes,
            source: &first.source,
            target: &first.target,
            order: Order::First,
        },
        second: &second.target,
        cells: &cells,
        window: crossing(false)?,
        predicate: Predicate::Falling,
        quantifier: Quantifier::PerFibre,
        tau: value("1/8")?,
        epsilon: value("1/1000")?,
        versions: &[1, 1],
    };
    let mut budget = Budget::new(cas.limits.clone())?;
    let forest = Certificate {
        pi: pi()?,
        derivatives: [
            cas.prove_sinusoid_derivative(&q.first, &mut budget)?,
            cas.prove_sinusoid_derivative(
                &Derivative {
                    order: Order::Second,
                    target: q.second,
                    ..q.first
                },
                &mut budget,
            )?,
        ],
        parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        nodes: Vec::new(),
        complete: false,
    };
    inspect(&mut cas, &mut q, &forest, &mut budget)
}

/// ´test:unit:isolation-continuation-order´
#[test]
fn isolation_continuation_order() -> TestResult {
    original(Signal::Single, |cas, q, c, b| {
        q.window = Window {
            lower: face("-1/32")?,
            upper: face("1/32")?,
            owned: [true, true],
        };
        q.predicate = Predicate::Maximum;
        let cells = [
            Cell {
                bounds: Vec::new(),
                point: None,
            },
            Cell {
                bounds: Vec::new(),
                point: None,
            },
        ];
        let pair = Question {
            first: Derivative {
                context: q.first.context,
                ..q.first
            },
            cells: &cells,
            window: q.window.clone(),
            tau: q.tau.clone(),
            epsilon: q.epsilon.clone(),
            ..*q
        };
        let mut plan = bounded(&pair, c)?;
        plan.evidence = 6;
        let mut owner = super::IsolationContinuation::begin(&pair, plan, b)?;
        for index in 0..=2_usize {
            let cover = owner.checkpoint();
            assert_eq!(cover.complete, index == 2);
            for (position, node) in cover.nodes.iter().enumerate() {
                let Status::Terminal(item) = &node.status else {
                    return Err("unexpected cut".into());
                };
                assert_eq!(
                    matches!(item.as_ref(), Leaf::Unresolved(..)),
                    position >= index
                );
            }
            if index > 0 {
                let frame = cas.encode_sinusoid_isolation(&pair, cover, b)?;
                cas.replay_sinusoid_isolation(&pair, &frame, b)?;
            }
            assert!(owner.advance(cas, &pair, 1, b)?.is_none());
        }
        Ok(())
    })
}

/// ´test:unit:isolation-continuation-stops´
#[test]
fn isolation_continuation_stops() -> TestResult {
    original(Signal::Single, |cas, q, c, b| {
        // Numerical absence leaves the cell open even with a ready exact law.
        let mut screened = super::IsolationContinuation::begin(q, bounded(q, c)?, b)?;
        let calls = std::cell::Cell::new(0);
        let wrong = |values: &[Interval], _: &Interval, shape, _: &mut Budget| {
            assert_eq!(shape, (0, 0, 2));
            assert_eq!(values.len(), 3 + q.first.modes.len() * 3);
            calls.set(calls.get() + 1);
            Ok(None)
        };
        assert!(
            screened
                .advance_screened(cas, q, 1, b, Some(&wrong))?
                .is_none()
        );
        assert!(calls.get() > 0);
        assert!(!screened.checkpoint().complete);
        let wire = cas.encode_sinusoid_isolation(q, screened.checkpoint(), b)?;
        cas.replay_sinusoid_isolation(q, &wire, b)?;
        let mut twice = bounded(q, c)?;
        twice.attempts = 2;
        twice.schedule.push(twice.schedule[0].clone());
        twice.schedule[0].radius = Rational::zero();
        let mut retry = super::IsolationContinuation::begin(q, twice, b)?;
        let first = std::cell::Cell::new(true);
        let once = |_: &[Interval], _: &Interval, _, _: &mut Budget| {
            Ok(first.replace(false).then_some([1; 3]))
        };
        assert!(retry.advance_screened(cas, q, 1, b, Some(&once))?.is_none());
        let Status::Terminal(item) = &retry.checkpoint().nodes[0].status else {
            return Err("missing unresolved leaf".into());
        };
        assert!(matches!(item.as_ref(), Leaf::Unresolved(2, Some(_))));
        let mut plan = bounded(q, c)?;
        plan.evidence = 1;
        let mut owner = super::IsolationContinuation::begin(q, plan, b)?;
        let mut limits = cas.limits.clone();
        let compare = std::mem::size_of_val(q.versions) as u64;
        limits.work = 4 + compare;
        let mut short = Budget::new(limits)?;
        assert!(owner.advance(cas, q, 1, &mut short)?.is_some());
        assert_eq!(short.usage().work, 4 + compare);
        let pending = owner.checkpoint();
        assert!(!pending.complete);
        assert_eq!(pending.nodes[0].window, q.window);
        let frame = cas.encode_sinusoid_isolation(q, pending, b)?;
        cas.replay_sinusoid_isolation(q, &frame, b)?;
        let changed = Question {
            first: Derivative {
                context: q.first.context,
                ..q.first
            },
            window: q.window.clone(),
            tau: q.tau.clone(),
            epsilon: q.epsilon.clone(),
            versions: &[1, 2],
            ..*q
        };
        assert!(owner.advance(cas, &changed, 1, b).is_err());
        assert!(owner.advance(cas, q, 1, b)?.is_none());
        // A replayed live terminal needs space for more than its original owner.
        assert!(owner.checkpoint().complete);
        let mut narrow = cas.limits.clone();
        narrow.proof_nodes = 2;
        limited(
            owner.stage(&[], &mut Budget::new(narrow)?),
            super::BudgetKind::ProofNodes,
        );
        owner.stage(&[], b)?;
        let mut disabled = bounded(q, c)?;
        disabled.attempts = 0;
        disabled.schedule.clear();
        let mut stopped = super::IsolationContinuation::begin(q, disabled, b)?;
        assert!(stopped.advance(cas, q, 1, b)?.is_none());
        assert!(!stopped.checkpoint().complete);
        Ok(())
    })
}

/// ´test:unit:isolation-controller-accounts´
#[test]
fn isolation_controller_accounts() -> TestResult {
    original(Signal::Single, |_, q, c, b| {
        let plan = bounded(q, c)?;
        let bytes = plan.admission(q, b)?;
        let before = b.usage().work;
        let owner = super::IsolationContinuation::begin(q, plan, b)?;
        assert_eq!(owner.retained_bytes(), bytes);
        // Entry plus two request inspections, a nine-value row, stack and root,
        // four vectors and a box, one root and three expression edges, two revisions.
        let work = 1 + (2 + 9) + 2 + 2 * 5 + 2 * 4 + 16;
        assert_eq!(b.usage().work - before, work);
        let mut exact = b.limits().clone();
        exact.work = work;
        exact.staged_payload_bytes = bytes;
        let mut funded = Budget::new(exact.clone())?;
        let admitted = super::IsolationContinuation::begin(q, bounded(q, c)?, &mut funded)?;
        assert_eq!(admitted.retained_bytes(), bytes);
        exact.work -= 1;
        let mut prefix = Budget::new(exact)?;
        limited(
            super::IsolationContinuation::begin(q, bounded(q, c)?, &mut prefix),
            super::BudgetKind::Work,
        );
        assert!(prefix.usage().work >= work - 6);
        assert!(prefix.usage().work < work);
        let mut limits = b.limits().clone();
        limits.staged_payload_bytes = bytes - 1;
        let mut short = Budget::new(limits)?;
        limited(
            super::IsolationContinuation::begin(q, bounded(q, c)?, &mut short),
            super::BudgetKind::StagedPayloadBytes,
        );
        let mut empty = bounded(q, c)?;
        empty.nodes = 0;
        assert!(super::IsolationContinuation::begin(q, empty, b).is_err());
        Ok(())
    })
}

/// Exercise whole-period subdivision with externally constructed substitutions.
fn period(cas: &mut Cas, q: &mut Question<'_>, c: &Certificate, b: &mut Budget) -> TestResult {
    use super::{IsolationPlan, SuppliedAnchor, anchors};
    let center = Face {
        a: Rational::zero(),
        b: Rational::one(),
    };
    q.window = Window {
        lower: face("0")?,
        upper: Face {
            a: Rational::zero(),
            b: value("2")?,
        },
        owned: [true, false],
    };
    q.tau = value("1/32")?;
    q.predicate = Predicate::Level;
    let zero = anchors::prove(cas, q, &center, 0, 2, b)?;
    let stationary = anchors::prove(cas, q, &center, 1, 2, b)?;
    let neighborhood = Window {
        lower: Face {
            a: value("-1/4")?,
            b: Rational::one(),
        },
        upper: Face {
            a: value("1/4")?,
            b: Rational::one(),
        },
        owned: [true, true],
    };
    let plan = |include: bool| -> TestResult<IsolationPlan> {
        let bound = value("1/1000")?;
        Ok(IsolationPlan {
            nodes: 127,
            depth: 9,
            attempts: 1,
            anchor_limit: 1,
            evidence: 128,
            anchors: if include {
                vec![SuppliedAnchor {
                    face: center.clone(),
                    equality: zero.clone(),
                    stationary: Some(stationary.clone()),
                    neighborhood: Some(neighborhood.clone()),
                }]
            } else {
                Vec::new()
            },
            pi: pi()?,
            schedule: vec![SincosTaylorClaim {
                degree: 2,
                radius: value("99/100")?,
                sine_tail: bound,
                cosine_tail: value("1/500")?,
            }],
            derivatives: c.derivatives.clone(),
            parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        })
    };
    for predicate in [
        Predicate::Level,
        Predicate::Falling,
        Predicate::Rising,
        Predicate::Touch,
    ] {
        q.predicate = predicate;
        let mut limits = cas.limits.clone();
        limits.work = 180_000_000;
        let mut ledger = Budget::new(limits)?;
        ledger.work(17, AT)?;
        let mut configured = plan(true)?;
        configured.anchor_limit = 2;
        configured.anchors.insert(
            0,
            SuppliedAnchor {
                face: center.clone(),
                equality: zero.clone(),
                stationary: None,
                neighborhood: None,
            },
        );
        let result = cas
            .isolate_sinusoid(q, configured, &mut ledger)?
            .certificate;

        let wire = cas.encode_sinusoid_isolation(q, &result, &mut ledger)?;
        let handle = cas.replay_sinusoid_isolation(q, &wire, &mut ledger)?;
        let checked = cas.sinusoid_isolation_claim(&handle, q, &result, &mut ledger)?;
        assert!(checked.forest().complete);
        assert!(matches!(&result.nodes[0].status, Status::Split(z, _) if z == &center));
        verify_period(&result, predicate, &mut ledger)?;
        assert!(ledger.usage().work < ledger.limits().work);
    }
    let mut ledger = Budget::new(cas.limits.clone())?;
    planned_stops(cas, q, plan, &mut ledger)?;
    let partial = cas
        .isolate_sinusoid(q, plan(false)?, &mut ledger)?
        .certificate;
    assert!(!partial.complete);
    pending_contact(&partial, &center, &mut ledger)?;
    let bytes = cas.encode_sinusoid_isolation(q, &partial, &mut ledger)?;
    cas.replay_sinusoid_isolation(q, &bytes, &mut ledger)?;
    interrupted_period(cas, q, plan(true)?)
}

/// Authenticate a proper subdivision after shared publication and a numerical stop.
fn interrupted_period(cas: &mut Cas, q: &Question<'_>, plan: super::IsolationPlan) -> TestResult {
    let mut limits = cas.limits.clone();
    limits.work = 55_000_000;
    let mut short = Budget::new(limits)?;
    let result = cas.isolate_sinusoid(q, plan, &mut short)?;
    limited::<()>(
        Err(result.exhausted.ok_or("missing stop")?),
        super::BudgetKind::Work,
    );
    assert!(!result.certificate.complete);
    assert!(matches!(
        result.certificate.nodes[0].status,
        Status::Split(..)
    ));
    let mut fresh = Budget::new(cas.limits.clone())?;
    let frame = cas.encode_sinusoid_isolation(q, &result.certificate, &mut fresh)?;
    cas.replay_sinusoid_isolation(q, &frame, &mut fresh)?;
    Ok(())
}

/// Exercise interruption inside the last preparation, face comparison and pair acquisition.
fn resume_cut(
    cas: &mut Cas,
    q: &Question<'_>,
    build: impl Fn() -> TestResult<super::IsolationPlan>,
) -> TestResult {
    let mut full = Budget::new(cas.limits.clone())?;
    let mut original = super::IsolationContinuation::begin(q, build()?, &mut full)?;
    let entry = full.usage().work;
    assert!(original.advance(cas, q, 1, &mut full)?.is_none());
    let cost = full.usage().work;
    let uninterrupted = cost - entry;
    let expected = cas.encode_sinusoid_isolation(q, original.checkpoint(), &mut full)?;
    // The pair costs fourteen. Interrupt the preceding comparison only
    // when the cut requires an interior proof against pi.
    let gaps: &[u64] = if q.window.lower.b.is_zero() && q.window.upper.b.is_zero() {
        &[1]
    } else {
        &[1, 15, 100_000]
    };
    for &gap in gaps {
        let mut limits = cas.limits.clone();
        limits.work = cost - gap;
        let mut short = Budget::new(limits)?;
        let mut paused = super::IsolationContinuation::begin(q, build()?, &mut short)?;
        let stop = paused.advance(cas, q, 1, &mut short)?;
        limited::<()>(
            Err(stop.ok_or("missing cut interruption")?),
            super::BudgetKind::Work,
        );
        if gap == 1 {
            let mut proof = cas.limits.clone();
            proof.proof_nodes = 0;
            limited(
                paused.stage(&[], &mut Budget::new(proof.clone())?),
                super::BudgetKind::ProofNodes,
            );
            proof.proof_nodes = 1;
            paused.stage(&[], &mut Budget::new(proof)?)?;
        }
        assert_eq!(paused.checkpoint().nodes.len(), 1);
        let prior = full.usage().work;
        assert!(paused.advance(cas, q, 1, &mut full)?.is_none());
        if gap == 100_000 {
            assert!(full.usage().work - prior < uninterrupted);
        }
        let actual = cas.encode_sinusoid_isolation(q, paused.checkpoint(), &mut full)?;
        assert_eq!(expected, actual);
    }
    Ok(())
}

/// Each planned stop preserves the unsplit owner.
fn planned_stops(
    cas: &mut Cas,
    q: &Question<'_>,
    plan: impl Fn(bool) -> TestResult<super::IsolationPlan>,
    ledger: &mut Budget,
) -> TestResult {
    resume_cut(cas, q, || plan(true))?;
    resume_cut(cas, q, || plan(false))?;
    let mut rational = Question {
        window: Window {
            lower: face("-1/4")?,
            upper: face("1/4")?,
            owned: [true, true],
        },
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        ..*q
    };
    rational.predicate = Predicate::Level;
    resume_cut(cas, &rational, || plan(false))?;
    for choice in 0..3 {
        let mut limit = plan(false)?;
        match choice {
            0 => limit.nodes = 1,
            1 => limit.depth = 0,
            _ => {
                limit.attempts = 0;
                limit.schedule.clear();
            }
        }
        let stopped = cas.isolate_sinusoid(q, limit, ledger)?.certificate;
        assert!(!stopped.complete);
        assert_eq!(stopped.nodes.len(), 1);
        assert_eq!(stopped.nodes[0].window, q.window);
        let wire = cas.encode_sinusoid_isolation(q, &stopped, ledger)?;
        cas.replay_sinusoid_isolation(q, &wire, ledger)?;
    }
    Ok(())
}

/// Locate the exact omitted contact in the pending complement.
fn pending_contact(partial: &Certificate, center: &Face, ledger: &mut Budget) -> TestResult {
    let bounds = pi()?;
    let circle = Interval::new(bounds.lower, bounds.upper, ledger)?;
    for node in &partial.nodes {
        if let Status::Terminal(leaf) = &node.status
            && matches!(leaf.as_ref(), Leaf::Unresolved(..))
            && !super::checker::before(center, &node.window.lower, &circle, ledger)?
            && !super::checker::before(&node.window.upper, center, &circle, ledger)?
        {
            return Ok(());
        }
    }
    Err("lost contact".into())
}

/// Use a single unresolved controller stop to isolate admission from refinement.
fn bounded(q: &Question<'_>, c: &Certificate) -> TestResult<super::IsolationPlan> {
    Ok(super::IsolationPlan {
        nodes: q.cells.len(),
        depth: 0,
        attempts: 1,
        anchor_limit: 0,
        evidence: 3,
        anchors: Vec::new(),
        pi: pi()?,
        schedule: vec![SincosTaylorClaim {
            degree: 4,
            radius: value("9/10")?,
            sine_tail: value("1/1000000")?,
            cosine_tail: value("1/1000000")?,
        }],
        derivatives: c.derivatives.clone(),
        parameters: (0..q.cells.len())
            .map(|_| {
                (0..3 + 3 * q.first.modes.len())
                    .map(|_| ValueEvidence::Literal)
                    .collect()
            })
            .collect(),
    })
}

/// Measure an already populated store on the caller's original prefix.
fn proposal_limits(cas: &mut Cas, q: &Question<'_>, c: &Certificate) -> TestResult {
    use crate::testing::work_trace::{observed, without_observation};
    let limits = cas.limits.clone();
    let before = snapshot(cas);
    let mut cold = limits.clone();
    // The first closure is staged before the second replay runs out.
    cold.work = 800_000;
    let mut start = Budget::new(cold)?;
    start.work(17, AT)?;
    let pending = cas.isolate_sinusoid(q, bounded(q, c)?, &mut start)?;
    limited::<()>(
        Err(pending.exhausted.ok_or("lost preparation stop")?),
        super::BudgetKind::Work,
    );
    assert!(!pending.certificate.complete);
    drop(pending.certificate);
    assert_eq!(snapshot(cas), before);
    assert!(start.usage().work > 700_000);
    let mut run = |budget: &mut Budget| -> TestResult {
        budget.work(17, AT)?;
        cas.isolate_sinusoid(q, bounded(q, c)?, budget)?;
        Ok(())
    };
    let mut warm = Budget::new(limits.clone())?;
    run(&mut warm)?;
    let mut untraced = Budget::new(limits.clone())?;
    without_observation(|| run(&mut untraced))?;
    let cost = untraced.usage().work;
    let mut traced = Budget::new(limits.clone())?;
    let (result, report) = observed(4096, || run(&mut traced));
    result?;
    assert!(report.complete);
    assert_eq!(traced.usage().work, cost);
    assert_eq!(cost, 10_475_346);
    let mut plans = (0..3)
        .map(|_| bounded(q, c))
        .collect::<TestResult<Vec<_>>>()?;
    let run = |ledger: &mut Budget| {
        ledger.work(17, AT)?;
        let plan = plans.pop().ok_or_else(super::invalid)?;
        let proposal = cas.isolate_sinusoid(q, plan, ledger)?;
        assert!(ledger.usage().work > 17);
        if let Some(reason) = proposal.exhausted {
            return Err(reason);
        }
        assert!(proposal.certificate.complete);
        Ok(())
    };
    adjacent(&limits, run, cost, None, 1_386_202, None)?;
    resume_terminal(cas, q, c, cost)?;
    search_stops(cas, q, c, cost)?;
    Ok(())
}

/// Extend the same pending leaf after stopping one unit before recipe retention.
fn resume_terminal(cas: &mut Cas, q: &Question<'_>, c: &Certificate, cost: u64) -> TestResult {
    let mut limits = cas.limits.clone();
    let mut full = Budget::new(limits.clone())?;
    let mut measured = Budget::new(limits.clone())?;
    let reference = cas.isolate_sinusoid(q, bounded(q, c)?, &mut measured)?;
    limits.work = cost - 1;
    let mut short = Budget::new(limits)?;
    short.work(17, AT)?;
    let mut retry = super::IsolationContinuation::begin(q, bounded(q, c)?, &mut short)?;
    assert!(retry.advance(cas, q, 1, &mut short)?.is_some());
    assert!(!retry.checkpoint().complete);
    assert!(retry.advance(cas, q, 1, &mut full)?.is_none());
    assert_eq!(
        cas.encode_sinusoid_isolation(q, retry.checkpoint(), &mut full)?,
        cas.encode_sinusoid_isolation(q, &reference.certificate, &mut full)?
    );
    Ok(())
}

/// Distinguish retained evidence limits from exhausted execution.
fn search_stops(cas: &mut Cas, q: &Question<'_>, c: &Certificate, cost: u64) -> TestResult {
    let limits = cas.limits.clone();
    let mut b = Budget::new(limits.clone())?;
    let mut disabled = bounded(q, c)?;
    disabled.evidence = 0;
    let pending = cas.isolate_sinusoid(q, disabled, &mut b)?;
    assert!(pending.exhausted.is_none());
    assert!(!pending.certificate.complete);
    assert_eq!(pending.certificate.nodes.len(), 1);
    let bytes = cas.encode_sinusoid_isolation(q, &pending.certificate, &mut b)?;
    cas.replay_sinusoid_isolation(q, &bytes, &mut b)?;
    let cells = std::array::from_fn::<_, 2, _>(|_| Cell {
        bounds: Vec::new(),
        point: None,
    });
    let pair = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        cells: &cells,
        ..*q
    };
    let mixed = cas.isolate_sinusoid(&pair, bounded(&pair, c)?, &mut b)?;
    assert!(!mixed.certificate.complete);
    assert!(mixed.exhausted.is_none());
    let [first, second] = mixed.certificate.nodes.as_slice() else {
        return Err("missing cell".into());
    };
    assert!(
        matches!(&first.status, Status::Terminal(x) if matches!(x.as_ref(), Leaf::Isolated(..)))
    );
    assert!(
        matches!(&second.status, Status::Terminal(x) if matches!(x.as_ref(), Leaf::Unresolved(0,None)))
    );
    let bytes = cas.encode_sinusoid_isolation(&pair, &mixed.certificate, &mut b)?;
    cas.replay_sinusoid_isolation(&pair, &bytes, &mut b)?;
    let mut retry = bounded(q, c)?;
    retry.attempts = 2;
    let mut coarse = retry.schedule[0].clone();
    coarse.radius = Rational::zero();
    retry.schedule.insert(0, coarse);
    let mut once = bounded(q, c)?;
    once.schedule[0] = retry.schedule[0].clone();
    assert!(!cas.isolate_sinusoid(q, once, &mut b)?.certificate.complete);
    let mut scarce = bounded(q, c)?;
    scarce.evidence = 1;
    scarce.attempts = 2;
    scarce.schedule.push(scarce.schedule[0].clone());
    let shortage = cas.isolate_sinusoid(q, scarce, &mut b)?;
    assert!(
        matches!(&shortage.certificate.nodes[0].status, Status::Terminal(x) if matches!(x.as_ref(), Leaf::Unresolved(1,None)))
    );
    let finished = cas.isolate_sinusoid(q, retry, &mut b)?;
    assert!(finished.certificate.complete);
    let mut low = limits.clone();
    low.output_bytes = 1;
    limited(
        cas.encode_sinusoid_isolation(q, &finished.certificate, &mut Budget::new(low)?),
        super::BudgetKind::OutputBytes,
    );
    let wire = cas.encode_sinusoid_isolation(q, &finished.certificate, &mut b)?;
    cas.replay_sinusoid_isolation(q, &wire, &mut b)?;
    let mut short = limits;
    short.work = cost - 1;
    let mut ledger = Budget::new(short)?;
    ledger.work(17, AT)?;
    let interrupted = cas.isolate_sinusoid(q, bounded(q, c)?, &mut ledger)?;
    limited::<()>(
        Err(interrupted.exhausted.ok_or("missing stop")?),
        super::BudgetKind::Work,
    );
    assert!(!interrupted.certificate.complete);
    let frame = cas.encode_sinusoid_isolation(q, &interrupted.certificate, &mut b)?;
    cas.replay_sinusoid_isolation(q, &frame, &mut b)?;
    Ok(())
}

/// Repeated pending rows have a larger decoded owner than their compact frame.
fn dense(cas: &Cas, q: &Question<'_>, c: &mut Certificate, b: &mut Budget) -> TestResult {
    let saved = std::mem::take(&mut c.nodes);
    c.nodes = (0..255)
        .map(|_| Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Terminal(Box::new(Leaf::Unresolved(0, None))),
        })
        .collect();
    let wire = cas.encode_sinusoid_isolation(q, c, b)?;
    let n = u64::try_from(wire.len())?;
    let (_, retained) = super::decode::read(cas, q, &wire, b)?;
    assert!(retained > n);
    let run = |ledger: &mut Budget| {
        ledger.work(17, AT)?;
        cas.decode_sinusoid_isolation(q, &wire, ledger).map(drop)
    };
    let mut baseline = Budget::new(cas.limits.clone())?;
    run(&mut baseline)?;
    let cost = baseline.usage().work;
    assert_eq!((n, retained, cost), (99_038, 481_468, 1_398_606));
    let high = 714_466;
    adjacent(&cas.limits, run, cost, Some(n), high, Some(n))?;
    c.nodes = saved;
    Ok(())
}

/// Check directions independently of proposed brackets.
fn verify_period(result: &Certificate, predicate: Predicate, ledger: &mut Budget) -> TestResult {
    let mut counts = [0; 4];
    for node in &result.nodes {
        let Status::Terminal(leaf) = &node.status else {
            continue;
        };
        match leaf.as_ref() {
            Leaf::Isolated(_, action) => {
                let rising = node.window.lower.a.compare(&value("3")?, ledger)?.is_gt();
                let bracket = crossing(rising)?;
                assert!(
                    !node
                        .window
                        .lower
                        .a
                        .compare(&bracket.lower.a, ledger)?
                        .is_lt()
                );
                assert!(
                    !node
                        .window
                        .upper
                        .a
                        .compare(&bracket.upper.a, ledger)?
                        .is_gt()
                );
                let requested = if rising {
                    Predicate::Rising
                } else {
                    Predicate::Falling
                };
                assert_eq!(
                    *action == Disposition::Emit,
                    predicate == Predicate::Level || predicate == requested
                );
                counts[usize::from(rising)] += 1;
            }
            Leaf::Endpoint(right, _, super::Anchor::Quadratic(_, _), recipe, action) => {
                assert!(recipe.claimed.upper().is_negative());
                assert_eq!(*right, *action == Disposition::Excluded);
                if !right {
                    assert_eq!(
                        *action == Disposition::Emit,
                        matches!(predicate, Predicate::Level | Predicate::Touch)
                    );
                }
                counts[2 + usize::from(*right)] += 1;
            }
            Leaf::RootFree(_) => {}
            _ => return Err("unclassified period".into()),
        }
    }
    assert_eq!(counts, [1; 4]);
    Ok(())
}

/// Independent graph endpoints and erased inputs for mutations.
struct Example {
    /// Scalar zero.
    zero: crate::Handle,
    /// Free declaration.
    time: crate::Handle,
    /// Original occurrences.
    modes: Vec<Mode>,
    /// Original fold.
    source: crate::Handle,
    /// Analytic fold.
    target: crate::Handle,
}

/// Construct coefficients independently of the proposal code.
fn endpoints(cas: &mut Cas, header: &crate::Handle, order: Order) -> TestResult<Example> {
    signal_terms(Signal::Pair, cas, header, order)
}

/// Preserve ordered erased coefficients and literal zero frequencies.
fn signal_terms(
    signal: Signal,
    cas: &mut Cas,
    header: &crate::Handle,
    order: Order,
) -> TestResult<Example> {
    let mut node = |op, args: &[crate::Handle]| term(cas, header, op, args);
    let time = node(Operator::Free("x".into()), &[])?;
    let mut number = |n: &str| {
        node(
            Operator::Rational(crate::Rational::parse(n, &mut default_budget()?)?),
            &[],
        )
    };
    let zero = number("0")?;
    let one = number("1")?;
    let two = number("2")?;
    let nil = &zero;
    let unit = &one;
    let minus_one = if signal == Signal::Cancellation {
        number("-1")?
    } else {
        zero.clone()
    };
    let rows = match signal {
        Signal::Pair => [(unit, unit, nil), (&two, unit, nil)],
        Signal::Inflection => [(unit, nil, &two), (&two, nil, unit)],
        Signal::Cancellation => [(unit, unit, nil), (unit, &minus_one, nil)],
        Signal::Zero => [(nil, nil, nil), (nil, nil, nil)],
        Signal::Single => [(unit, unit, nil), (&two, nil, nil)],
    };
    let modes = rows
        .into_iter()
        .map(|(rate, cosine, sine)| Mode {
            rate: rate.clone(),
            cosine: cosine.clone(),
            sine: sine.clone(),
        })
        .collect::<Vec<_>>();
    let delta = node(Operator::Sub, &[time.clone(), zero.clone()])?;
    let mut source = zero.clone();
    let mut target = zero.clone();
    for mode in &modes {
        let a = &mode.rate;
        let phase = node(Operator::Mul, &[a.clone(), delta.clone()])?;
        let cos = node(Operator::Cosine, std::slice::from_ref(&phase))?;
        let sin = node(Operator::Sine, &[phase])?;
        let ac = node(Operator::Mul, &[a.clone(), mode.cosine.clone()])?;
        let az = node(Operator::Mul, &[a.clone(), mode.sine.clone()])?;
        let minus = node(Operator::Neg, &[ac])?;
        let (c, s) = if order == Order::First {
            (az, minus)
        } else {
            let c = node(Operator::Mul, &[a.clone(), minus])?;
            let product = node(Operator::Mul, &[a.clone(), az])?;
            (c, node(Operator::Neg, &[product])?)
        };
        for (sum, left, right) in [
            (&mut source, mode.cosine.clone(), mode.sine.clone()),
            (&mut target, c, s),
        ] {
            let first = node(Operator::Mul, &[left, cos.clone()])?;
            let second = node(Operator::Mul, &[right, sin.clone()])?;
            let prefix = node(Operator::Add, &[sum.clone(), first])?;
            *sum = node(Operator::Add, &[prefix, second])?;
        }
    }
    Ok(Example {
        zero,
        time,
        modes,
        source,
        target,
    })
}

fn value(text: &str) -> TestResult<Rational> {
    Ok(Rational::parse(text, &mut default_budget()?)?)
}

fn pi() -> TestResult<PiBoundCertificate> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [value("74/375")?, value("1/239")?],
        lower: value("157/50")?,
        upper: value("1571/500")?,
    })
}

fn face(x: &str) -> TestResult<Face> {
    Ok(Face {
        a: value(x)?,
        b: Rational::zero(),
    })
}

fn recipe(indices: [i64; 2], low: &str, high: &str) -> TestResult<FiniteSumRecipe> {
    let claim = SincosTaylorClaim {
        degree: 4,
        radius: value("9/10")?,
        sine_tail: value("1/1000000")?,
        cosine_tail: value("1/1000000")?,
    };
    Ok(FiniteSumRecipe {
        reductions: indices
            .into_iter()
            .map(|k| Reduction::Taylor(k, Box::new(claim.clone())))
            .collect(),
        claimed: Interval::new(value(low)?, value(high)?, &mut default_budget()?)?,
    })
}

/// The two independent brackets contain opposite directions.
fn crossing(right: bool) -> TestResult<Window> {
    let (a, z) = if right {
        ("26/5", "53/10")
    } else {
        ("1", "11/10")
    };
    Ok(Window {
        lower: face(a)?,
        upper: face(z)?,
        owned: [true, false],
    })
}

fn bracket(right: bool) -> TestResult<Leaf> {
    let shifts = if right { [3, 7] } else { [1, 1] };
    let positive = recipe(shifts, "1/1000", "3")?;
    let negative = recipe(shifts, "-3", "-1/1000")?;
    let premises = if right {
        [negative, positive, recipe(shifts, "1", "4")?]
    } else {
        [positive, negative, recipe(shifts, "-4", "-1")?]
    };
    Ok(Leaf::Isolated(premises, Disposition::Emit))
}

/// Supply both derivative closures before comparing component widths.
fn receiving_bracket(
    cas: &mut Cas,
    q: &Question<'_>,
    budget: &mut Budget,
) -> TestResult<Certificate> {
    let mut forest = Certificate {
        pi: pi()?,
        derivatives: [
            cas.prove_sinusoid_derivative(&q.first, budget)?,
            cas.prove_sinusoid_derivative(
                &Derivative {
                    order: Order::Second,
                    target: q.second,
                    ..q.first
                },
                budget,
            )?,
        ],
        parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        nodes: vec![Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Terminal(Box::new(bracket(false)?)),
        }],
        complete: true,
    };
    component_storage(cas, q, &mut forest, budget)?;
    forest.nodes[0].status = Status::Terminal(Box::new(bracket(false)?));
    Ok(forest)
}

/// Exercise canonical limb widths independently of the range checker.
fn component_storage(
    cas: &Cas,
    q: &Question<'_>,
    forest: &mut Certificate,
    b: &mut Budget,
) -> TestResult {
    let measure = |proposal: &Certificate, ledger: &mut Budget| -> TestResult<u64> {
        let wire = cas.encode_sinusoid_isolation(q, proposal, ledger)?;
        Ok(cas.decode_sinusoid_isolation_measured(q, &wire, ledger)?.1)
    };
    let small = measure(forest, b)?;
    let borrowed = forest.backing_bytes(b)?;
    let wide =
        value("340282366920938463463374607431768211457/340282366920938463463374607431768211459")?;
    assert_eq!(wide.limb_bytes(), 48);
    assert_eq!(Rational::zero().limb_bytes(), 8);
    let node = forest.nodes.first_mut().ok_or("missing bracket")?;
    let old = std::mem::replace(&mut node.window.lower.a, wide.clone());
    let face_delta = wide.limb_bytes() - old.limb_bytes();
    assert_eq!(measure(forest, b)?, small + face_delta);
    let node = forest.nodes.first_mut().ok_or("missing bracket")?;
    node.window.lower.a = old;
    let Status::Terminal(leaf) = &mut node.status else {
        return Err("missing terminal".into());
    };
    let Leaf::Isolated(recipes, _) = leaf.as_mut() else {
        return Err("missing recipe".into());
    };
    let Some(Reduction::Taylor(_, claim)) = recipes[0].reductions.first_mut() else {
        return Err("missing reduction".into());
    };
    let delta = wide.limb_bytes() - claim.radius.limb_bytes();
    claim.radius = wide;
    assert_eq!(measure(forest, b)?, small + delta);
    assert_eq!(forest.backing_bytes(b)?, borrowed + delta);
    Ok(())
}

/// ´test:unit:sinusoid-isolation-replay´
#[test]
fn sinusoid_isolation_replay() -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::ContextDraft;
    use crate::test_api::syntax::Draft;
    let mut portable = None;
    for fresh in [false, true] {
        let fixture = prepared("0", "0", true, fresh)?;
        let mut cas = fixture.cas;
        cas.limits.work = 1_000_000_000;
        cas.limits.arithmetic_steps = 20_000_000;
        cas.limits.condition_steps = 10_000_000;
        let first = endpoints(&mut cas, &fixture.header, Order::First)?;
        let second = endpoints(&mut cas, &fixture.header, Order::Second)?;
        let cells = [Cell {
            bounds: Vec::new(),
            point: None,
        }];
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(fixture.header.clone()),
                    admissible: Reference::Existing(fixture.domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut default_budget()?,
            )?
            .pop()
            .ok_or("missing root")?;
        let mut q = Question {
            first: Derivative {
                context: &context,
                time: &first.time,
                epoch: &first.zero,
                offset: &first.zero,
                level: &first.zero,
                modes: &first.modes,
                source: &first.source,
                target: &first.target,
                order: Order::First,
            },
            second: &second.target,
            cells: &cells,
            window: crossing(false)?,
            predicate: Predicate::Falling,
            quantifier: Quantifier::PerFibre,
            tau: value("1/8")?,
            epsilon: value("1/1000")?,
            versions: &[1, 1],
        };
        let mut budget = Budget::new(cas.limits.clone())?;
        let mut forest = receiving_bracket(&mut cas, &q, &mut budget)?;
        let bytes = cas.encode_sinusoid_isolation(&q, &forest, &mut budget)?;
        if let Some(original) = &portable {
            assert_eq!(original, &bytes);
        }
        portable = Some(bytes.clone());
        let root = q.first.context;
        q.first.context = &fixture.context;
        mismatch(super::checker::membership(&cas, &q, &cells[0], &mut budget));
        q.first.context = root;
        controls(&mut cas, &mut q, &mut forest, &bytes, fresh)?;
        if !fresh {
            dense(&cas, &q, &mut forest, &mut budget)?;
        }
        refused_coordinates(&mut cas, &q)?;
        if !fresh {
            forest.complete = true;
            forest.nodes[0].status = Status::Terminal(Box::new(bracket(false)?));
            cases(&mut cas, &mut q, &mut forest)?;
        }
        forest.complete = true;
        q.window = crossing(true)?;
        q.predicate = Predicate::Rising;
        forest.nodes[0].window = q.window.clone();
        forest.nodes[0].status = Status::Terminal(Box::new(bracket(true)?));
        let rising = cas.encode_sinusoid_isolation(&q, &forest, &mut budget)?;
        cas.replay_sinusoid_isolation(&q, &rising, &mut budget)?;
        ownership(&mut cas, &mut q, &mut forest)?;
    }
    Ok(())
}

/// Check exact hit admission after prior spend and late rollback.
fn controls(
    cas: &mut Cas,
    q: &mut Question<'_>,
    forest: &mut Certificate,
    bytes: &[u8],
    reordered: bool,
) -> TestResult {
    use super::BudgetKind::{OutputBytes, WitnessBytes, Work};
    let limits = cas.limits.clone();
    let ledger = || Budget::new(limits.clone());
    let before = snapshot(cas);
    stage_limit(cas, q, bytes, if reordered { 1_361_322 } else { 1_360_876 })?;
    for (work, witness, output, ceiling) in [
        (10_951_020, 83_432, 160_866, Work),
        (10_951_021, 83_431, 160_866, WitnessBytes),
        (10_951_021, 83_432, 160_865, OutputBytes),
    ] {
        let mut short = limits.clone();
        short.work = work;
        short.witness_bytes = witness;
        short.output_bytes = output;
        let mut refusal = Budget::new(short)?;
        refusal.work(17, AT)?;
        limited(
            cas.replay_sinusoid_isolation(q, bytes, &mut refusal),
            ceiling,
        );
        assert_eq!(snapshot(cas), before);
    }
    assert_eq!(before.1, 0);
    let mut exact = limits.clone();
    exact.work = 10_951_021;
    exact.witness_bytes = 83_432;
    exact.output_bytes = 160_866;
    let mut budget = Budget::new(exact)?;
    budget.work(17, AT)?;
    let handle = cas.replay_sinusoid_isolation(q, bytes, &mut budget)?;
    assert_eq!(cas.retained_judgment_bytes(), 160_866);
    let mut baseline = ledger()?;
    baseline.work(17, AT)?;
    crate::testing::work_trace::without_observation(|| {
        cas.replay_sinusoid_isolation(q, bytes, &mut baseline)
    })?;
    let spent = baseline.usage().work;
    stage_limit(cas, q, bytes, if reordered { 1_630_588 } else { 1_630_142 })?;
    let length = u64::try_from(bytes.len())?;
    assert_eq!(
        (budget.usage().work, spent, length),
        (10_951_021, 10_951_015, 83_432)
    );
    let receipt = cas.sinusoid_isolation_claim(&handle, q, forest, &mut ledger()?)?;
    assert!(std::ptr::eq(receipt.question(), q));
    assert!(std::ptr::eq(receipt.forest(), forest));
    boundaries(cas, q, forest, bytes, &handle)?;
    for (work, witness, accepted) in [
        (spent, length, true),
        (spent - 1, length, false),
        (spent, length - 1, false),
    ] {
        let mut policy = limits.clone();
        policy.work = work;
        policy.witness_bytes = witness;
        policy.output_bytes = 160_866;
        let mut receiver = Budget::new(policy)?;
        receiver.work(17, AT)?;
        let (result, report) = crate::testing::work_trace::observed(4096, || {
            cas.replay_sinusoid_isolation(q, bytes, &mut receiver)
        });
        if !accepted {
            let category = if work < spent { Work } else { WitnessBytes };
            limited(result, category);
            continue;
        }
        assert!(receiver.usage().work >= 17);
        assert_eq!(result?, handle);
        assert_eq!(receiver.usage().work, spent);
        assert!(report.complete);
    }
    cas.sinusoid_isolation_claim(&handle, q, forest, &mut ledger()?)?;
    let mut short = limits.clone();
    short.output_bytes = 160_865;
    let mut refused = Budget::new(short)?;
    refused.work(17, AT)?;
    let settled = snapshot(cas);
    limited(
        cas.replay_sinusoid_isolation(q, bytes, &mut refused),
        OutputBytes,
    );
    assert_eq!(snapshot(cas), settled);
    mutations(cas, q, forest, bytes, &handle)
}

/// Mutations operate on the expected request and the original terminal evidence.
fn mutations(
    cas: &mut Cas,
    q: &mut Question<'_>,
    forest: &mut Certificate,
    bytes: &[u8],
    handle: &crate::Handle,
) -> TestResult {
    let limits = cas.limits.clone();
    let ledger = || Budget::new(limits.clone());
    let mut window = q.window.clone();
    window.owned[0] = false;
    let foreign = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window,
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        ..*q
    };
    mismatch(cas.decode_sinusoid_isolation(&foreign, bytes, &mut ledger()?));
    for end in [0, 7] {
        let mut changed = bytes.to_vec();
        changed[end] ^= 1;
        mismatch(cas.replay_sinusoid_isolation(q, &changed, &mut ledger()?));
    }
    q.versions = &[1, 2];
    mismatch(cas.sinusoid_isolation_claim(handle, q, forest, &mut ledger()?));
    q.versions = &[1, 1];
    q.quantifier = Quantifier::Existential;
    let missing = cas.encode_sinusoid_isolation(q, forest, &mut ledger()?)?;
    mismatch(cas.replay_sinusoid_isolation(q, &missing, &mut ledger()?));
    q.quantifier = Quantifier::PerFibre;
    forest.nodes[0].status = Status::Terminal(Box::new(Leaf::Unresolved(0, None)));
    let forged = cas.encode_sinusoid_isolation(q, forest, &mut ledger()?)?;
    mismatch(cas.replay_sinusoid_isolation(q, &forged, &mut ledger()?));
    forest.complete = false;
    let partial = cas.encode_sinusoid_isolation(q, forest, &mut ledger()?)?;
    let mut stale = None;
    let result: Result<(), _> = cas.transaction(&mut ledger()?, |cas, b| {
        stale = Some(cas.replay_sinusoid_isolation(q, &partial, b)?);
        Err(super::invalid())
    });
    mismatch(result);
    stale_refusal(cas.sinusoid_isolation_claim(
        &stale.ok_or("missing citation")?,
        q,
        forest,
        &mut ledger()?,
    ));
    Ok(())
}

/// Check the two closed hulls independently of face ownership.
fn ownership(cas: &mut Cas, q: &mut Question<'_>, forest: &mut Certificate) -> TestResult {
    let pi = Face {
        a: Rational::zero(),
        b: Rational::one(),
    };
    let mut policy = cas.limits.clone();
    policy.arithmetic_steps = 10_000_000;
    let mut budget = Budget::new(policy)?;
    let at = |a| -> TestResult<Face> {
        Ok(Face {
            a: value(a)?,
            b: Rational::one(),
        })
    };
    q.window = Window {
        lower: at("-1/8")?,
        upper: at("1/8")?,
        owned: [true, false],
    };
    q.predicate = Predicate::Touch;
    let pending = || Status::Terminal(Box::new(Leaf::Unresolved(0, None)));
    forest.complete = false;
    forest.nodes = vec![
        Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Split(pi.clone(), [1, 2]),
        },
        Node {
            parent: Some(0),
            depth: 1,
            window: Window {
                lower: q.window.lower.clone(),
                upper: pi.clone(),
                owned: [true, false],
            },
            status: pending(),
        },
        Node {
            parent: Some(0),
            depth: 1,
            window: Window {
                lower: pi.clone(),
                upper: q.window.upper.clone(),
                owned: [true, false],
            },
            status: pending(),
        },
    ];
    let verify = |store: &mut Cas, c: &Certificate, b: &mut Budget| {
        let wire = store.encode_sinusoid_isolation(q, c, b)?;
        store.replay_sinusoid_isolation(q, &wire, b)
    };
    verify(cas, forest, &mut budget)?;
    touches(cas, q, forest, &pi, &mut budget)?;
    crossing_anchor(cas, q, &mut budget)?;
    forest.nodes[1].window.owned[1] = true;
    mismatch(verify(cas, forest, &mut budget));
    forest.nodes[1].window.owned[1] = false;
    forest.nodes[2].parent = Some(2);
    mismatch(verify(cas, forest, &mut budget));
    forest.nodes[2].parent = Some(0);
    forest.nodes[0].status = Status::Split(pi, [1, 1]);
    mismatch(verify(cas, forest, &mut budget));
    curvature(&mut budget)?;
    Ok(())
}

/// Strict negative curvature alone cannot discharge an omitted equality.
fn curvature(b: &mut Budget) -> TestResult {
    let bounds = pi()?;
    bounds.check(b)?;
    let circle = Interval::new(bounds.lower, bounds.upper, b)?;
    let constants = [0, 0, 0, 1, 1, 0, 2, 1, 0]
        .into_iter()
        .map(|n| Interval::singleton(&Rational::from_ratio(n, 1, b)?, b))
        .collect::<Result<Vec<_>, _>>()?;
    let scope = super::range::Scope {
        pi: &circle,
        values: &constants,
    };
    let neighborhood = Interval::new(value("3")?, value("33/10")?, b)?;
    assert_eq!(
        scope.sign(&neighborhood, 2, &recipe([2, 4], "-6", "-1")?, b)?,
        -1
    );
    assert_eq!(scope.sign(&circle, 0, &recipe([2, 4], "-1", "1")?, b)?, 0);
    assert_eq!(scope.sign(&circle, 1, &recipe([2, 4], "-1", "1")?, b)?, 0);
    mismatch(scope.sign(&circle, 2, &recipe([2, 4], "1", "6")?, b));
    Ok(())
}

/// Graph shape, publication and canonical map before a refusal.
fn snapshot(cas: &Cas) -> (crate::syntax::GraphCounts, u64, usize, usize, String) {
    (
        cas.counts(),
        cas.retained_judgment_bytes(),
        cas.retained_judgment_count(),
        cas.state.indices.len(),
        format!("{:?}", cas.state.intern),
    )
}

/// Probe independently typed public operations on the same ledger prefix.
fn boundaries(
    cas: &Cas,
    q: &Question<'_>,
    forest: &Certificate,
    bytes: &[u8],
    handle: &crate::Handle,
) -> TestResult {
    let n = u64::try_from(bytes.len())?;
    for action in 0..3 {
        let run = |budget: &mut Budget| {
            budget.work(17, AT)?;
            match action {
                0 => cas.encode_sinusoid_isolation(q, forest, budget).map(drop),
                1 => cas.decode_sinusoid_isolation(q, bytes, budget).map(drop),
                _ => cas
                    .sinusoid_isolation_claim(handle, q, forest, budget)
                    .map(|_| ()),
            }
        };
        let mut baseline = Budget::new(cas.limits.clone())?;
        run(&mut baseline)?;
        let cost = baseline.usage().work;
        let (expected, high) = [(251_468, 83_432), (761_952, 298_636), (334_906, 217_392)][action];
        assert_eq!(cost, expected);
        adjacent(&cas.limits, run, cost, Some(n), high, Some(n))?;
    }
    let mut wrong_version = bytes.to_vec();
    wrong_version[7] = b'9';
    mismatch(cas.decode_sinusoid_isolation(q, &wrong_version, &mut default_budget()?));
    let mut excessive = bytes.to_vec();
    let n = excessive.len();
    excessive[n - 4..].fill(u8::MAX);
    limited(
        cas.decode_sinusoid_isolation(q, &excessive, &mut default_budget()?),
        super::BudgetKind::WitnessBytes,
    );
    let mut extended = bytes.to_vec();
    extended.push(0);
    for malformed in [&bytes[..bytes.len() - 1], &extended] {
        framing(cas.decode_sinusoid_isolation(q, malformed, &mut default_budget()?));
    }
    Ok(())
}

/// Independently vary predicate, cell and numerical event shape.
fn cases(cas: &mut Cas, q: &mut Question<'_>, c: &mut Certificate) -> TestResult {
    let mut generous = cas.limits.clone();
    generous.arithmetic_steps = 10_000_000;
    let mut budget = Budget::new(generous)?;
    let admit = |store: &mut Cas, request: &Question<'_>, proof: &Certificate, b: &mut Budget| {
        let wire = store.encode_sinusoid_isolation(request, proof, b)?;
        store.replay_sinusoid_isolation(request, &wire, b)
    };
    q.predicate = Predicate::Rising;
    mismatch(admit(cas, q, c, &mut budget));
    q.predicate = Predicate::Falling;
    q.tau = value("1/100")?;
    mismatch(admit(cas, q, c, &mut budget));
    q.tau = value("1/8")?;
    let Status::Terminal(leaf) = &mut c.nodes[0].status else {
        return Err("missing crossing".into());
    };
    let Leaf::Isolated(_, disposition) = leaf.as_mut() else {
        return Err("missing bracket".into());
    };
    *disposition = Disposition::Opposite;
    mismatch(admit(cas, q, c, &mut budget));
    same_faces(cas, q, c, &mut budget)?;
    q.predicate = Predicate::Maximum;
    q.tau = value("1/2")?;
    q.window.lower = face("3")?;
    q.window.upper = face("33/10")?;
    q.window.owned = [true, true];
    c.nodes[0].window = q.window.clone();
    c.nodes[0].status = Status::Terminal(Box::new(Leaf::Isolated(
        [
            recipe([2, 4], "1/100", "2")?,
            recipe([2, 4], "-2", "-1/100")?,
            recipe([2, 4], "-6", "-1")?,
        ],
        Disposition::Emit,
    )));
    admit(cas, q, c, &mut budget)?;
    q.predicate = Predicate::Level;
    q.window.lower = face("0")?;
    q.window.upper = face("1/8")?;
    c.nodes[0].window = q.window.clone();
    c.nodes[0].status = Status::Terminal(Box::new(Leaf::RootFree(recipe([0, 0], "1", "3")?)));
    let point = [Cell {
        bounds: Vec::new(),
        point: Some(Vec::new()),
    }];
    let request = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        cells: &point,
        quantifier: Quantifier::Existential,
        ..*q
    };
    admit(cas, &request, c, &mut budget)?;
    parameter(cas, &request, c, &mut budget)?;
    q.tau = value("1/8")?;
    Ok(())
}

/// Bind a nonliteral evidence route to the exact original zero coefficient.
fn parameter(cas: &mut Cas, q: &Question<'_>, c: &mut Certificate, b: &mut Budget) -> TestResult {
    use crate::enclosure::{EnclosureGoal, EnclosureRequest, RefinementPolicy};
    let request = EnclosureRequest {
        target: q.first.offset.clone(),
        context: q.first.context.clone(),
        coordinates: Vec::new(),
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
    let report = cas.enclose(&request, policy, b, &mut |_| false)?;
    let checked = report.checked.ok_or("missing offset closure")?;
    c.parameters[0][1] =
        ValueEvidence::OriginalEnclosure(policy, Box::new(checked.certificate().clone()));
    let bytes = cas.encode_sinusoid_isolation(q, c, b)?;
    cas.replay_sinusoid_isolation(q, &bytes, b)?;
    c.parameters[0][1] = ValueEvidence::Literal;
    Ok(())
}

/// Opposite ambient kinds and integer declarations cannot witness the original question.
fn refused_coordinates(cas: &mut Cas, q: &Question<'_>) -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::syntax::{Declaration, Draft, Environment};
    let mut budget = default_budget()?;
    let header = cas.handle(
        cas.state
            .context(cas.checked(q.first.context, &mut budget)?, &mut budget)?
            .header_id,
    );
    let base = cas
        .state
        .context(cas.checked(q.first.context, &mut budget)?, &mut budget)?;
    let mut projected = cas.state.region(base.admissible, &mut budget)?.clone();
    assert!(super::checker::root_region(&projected));
    projected.lies_over = Some(crate::solving::LiesOver {
        family: base.header_id,
        stratum: base.admissible,
    });
    assert!(!super::checker::root_region(&projected));
    let mut objects = cas.admit(
        &[
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Opaque("x".into()),
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Local(0),
                assumptions: Vec::new(),
            }),
        ],
        &mut budget,
    )?;
    let parent = objects.pop().ok_or("missing opaque context")?;
    let alien = cas
        .admit(
            &[Draft::Header(HeaderDraft::Core(Environment {
                declarations: vec![Declaration {
                    key: "h".into(),
                    display_name: "h".into(),
                    sort: crate::testing::common::real(),
                }],
                ..Environment::default()
            }))],
            &mut budget,
        )?
        .pop()
        .ok_or("missing foreign header")?;
    let h = term(cas, &alien, Operator::Free("h".into()), &[])?;
    let opaque = Question {
        first: Derivative {
            context: &parent,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        ..*q
    };
    let cell = Cell {
        bounds: vec![super::CoordinateBound {
            coordinate: h,
            interval: Interval::new(value("1/4")?, value("3/4")?, &mut budget)?,
        }],
        point: None,
    };
    let check = super::checker::membership;
    mismatch(check(cas, &opaque, &q.cells[0], &mut budget));
    mismatch(check(cas, q, &cell, &mut budget));

    Ok(())
}

/// Two native proofs are mandatory on each side of the owned stationary face.
fn touches(
    cas: &mut Cas,
    q: &Question<'_>,
    forest: &mut Certificate,
    pi: &Face,
    b: &mut Budget,
) -> TestResult {
    use super::{Anchor, anchors};
    let zero = anchors::prove(cas, q, pi, 0, 2, b)?;
    let stationary = anchors::prove(cas, q, pi, 1, 2, b)?;
    let anchor = || Anchor::Quadratic(q.window.clone(), stationary.clone());
    let contact = |right, sign| -> TestResult<Status> {
        Ok(Status::Terminal(Box::new(Leaf::Endpoint(
            right,
            zero.clone(),
            anchor(),
            recipe([2, 4], "-6", "-1")?,
            sign,
        ))))
    };
    forest.nodes[1].status = contact(true, Disposition::Excluded)?;
    forest.nodes[2].status = contact(false, Disposition::Emit)?;
    forest.complete = true;
    let bytes = cas.encode_sinusoid_isolation(q, forest, b)?;
    cas.replay_sinusoid_isolation(q, &bytes, b)?;
    forest.nodes[1].status = contact(true, Disposition::Emit)?;
    let duplicate = cas.encode_sinusoid_isolation(q, forest, b)?;
    mismatch(cas.replay_sinusoid_isolation(q, &duplicate, b));
    forest.nodes[1].status = contact(true, Disposition::Excluded)?;
    for wrong in [stationary.clone(), zero.clone()] {
        forest.nodes[2].status = Status::Terminal(Box::new(Leaf::Endpoint(
            false,
            wrong.clone(),
            Anchor::Quadratic(q.window.clone(), wrong),
            recipe([2, 4], "-6", "-1")?,
            Disposition::Emit,
        )));
        let forged = cas.encode_sinusoid_isolation(q, forest, b)?;
        equality_refusal(cas.replay_sinusoid_isolation(q, &forged, b));
    }
    forest.nodes[2].status = Status::Terminal(Box::new(Leaf::Unresolved(1, None)));
    forest.complete = false;
    let pending = cas.encode_sinusoid_isolation(q, forest, b)?;
    cas.replay_sinusoid_isolation(q, &pending, b)?;
    Ok(())
}

/// Prove the simple owned descending event at the exact half-pi face.
fn crossing_anchor(cas: &mut Cas, base: &Question<'_>, b: &mut Budget) -> TestResult {
    use super::{Anchor, anchors};
    let header = cas.handle(
        cas.state
            .context(cas.checked(base.first.context, b)?, b)?
            .header_id,
    );
    let level = term(cas, &header, Operator::Rational(value("-1")?), &[])?;
    let cut = |a| -> TestResult<Face> {
        Ok(Face {
            a: value(a)?,
            b: value("1/2")?,
        })
    };
    let q = Question {
        predicate: Predicate::Falling,
        first: Derivative {
            level: &level,
            ..base.first
        },
        window: Window {
            lower: cut("0")?,
            upper: cut("1/16")?,
            owned: [true, false],
        },
        tau: base.tau.clone(),
        epsilon: base.epsilon.clone(),
        ..*base
    };
    let second = Derivative {
        order: Order::Second,
        target: q.second,
        ..q.first
    };
    let proof = anchors::prove(cas, &q, &q.window.lower, 0, 1, b)?;
    let mut c = Certificate {
        pi: pi()?,
        derivatives: [
            cas.prove_sinusoid_derivative(&q.first, b)?,
            cas.prove_sinusoid_derivative(&second, b)?,
        ],
        parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        nodes: vec![Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Terminal(Box::new(Leaf::Unresolved(0, None))),
        }],
        complete: true,
    };
    let terminal = |extra| -> TestResult<Status> {
        Ok(Status::Terminal(Box::new(Leaf::Endpoint(
            false,
            proof.clone(),
            Anchor::Simple(extra),
            recipe([1, 2], "-2", "-1/4")?,
            Disposition::Emit,
        ))))
    };
    c.nodes[0].status = terminal(None)?;
    let short = cas.encode_sinusoid_isolation(&q, &c, b)?;
    mismatch(cas.replay_sinusoid_isolation(&q, &short, b));
    c.nodes[0].status = terminal(Some(Window {
        lower: cut("-1/16")?,
        upper: cut("1/16")?,
        owned: [true, true],
    }))?;
    let bytes = cas.encode_sinusoid_isolation(&q, &c, b)?;
    cas.replay_sinusoid_isolation(&q, &bytes, b)?;
    Ok(())
}

/// Check both original insertion orders at adjacent staged ceilings with rollback.
fn stage_limit(cas: &mut Cas, q: &Question<'_>, bytes: &[u8], high: u64) -> TestResult {
    let before = snapshot(cas);
    for limit in [high - 1, high] {
        let mut policy = cas.limits.clone();
        policy.staged_payload_bytes = limit;
        let mut budget = Budget::new(policy)?;
        budget.work(17, AT)?;
        let mut attempt = None;
        let result: Result<(), super::Fault> = cas.transaction(&mut budget, |store, ledger| {
            attempt = Some(store.replay_sinusoid_isolation(q, bytes, ledger));
            Err(super::invalid())
        });
        mismatch(result);
        let outcome = attempt.ok_or("transaction failed before replay")?;
        if limit == high {
            outcome?;
        } else {
            limited(outcome, super::BudgetKind::StagedPayloadBytes);
        }
        assert_eq!(snapshot(cas), before);
    }
    Ok(())
}

/// Verify that the enclosure premises succeed before asking the event checker.
fn same_faces(
    cas: &mut Cas,
    q: &mut Question<'_>,
    c: &mut Certificate,
    b: &mut Budget,
) -> TestResult {
    let shifts = [1, 1];
    let positive = || recipe(shifts, "1/1000", "3");
    q.window.upper = face("26/25")?;
    c.nodes[0].window = q.window.clone();
    c.nodes[0].status = Status::Terminal(Box::new(Leaf::Isolated(
        [positive()?, positive()?, recipe(shifts, "-4", "-1")?],
        Disposition::Emit,
    )));
    let bytes = cas.encode_sinusoid_isolation(q, c, b)?;
    mismatch(cas.replay_sinusoid_isolation(q, &bytes, b));
    Ok(())
}

/// Reject any accidental success and show the owner's complete refusal during calibration.
#[track_caller]
fn mismatch<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("mutation survived replay");
    assert_eq!(fault.kind, super::invalid().kind, "{fault:?}");
}

/// Unknown framing is classified separately from mathematical disagreement.
fn framing<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("frame accepted");
    assert_eq!(fault.kind, crate::wire_read::invalid().kind, "{fault:?}");
}

/// Pin the independent original scalar statement rejected at the anchor.
fn equality_refusal<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("forged equality accepted");
    assert_eq!(fault.kind, super::invalid().kind, "{fault:?}");
}

/// Reject a rolled back identifier before any replay.
fn stale_refusal<T>(result: Result<T, super::Fault>) {
    let fault = result.err().expect("citation survived rollback");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::Reference)
    );
}

/// Admission failure retains the name of the refused ceiling.
fn limited<T>(result: Result<T, super::Fault>, target: super::BudgetKind) {
    let fault = result.err().expect("unfunded call accepted");
    assert!(
        matches!(fault.kind, crate::FaultKind::Exhausted { budget, .. } if budget == target),
        "{fault:?} {target:?}"
    );
}

/// Change a single typed resource with all other measured ceilings fixed.
fn adjacent(
    limits: &crate::budget::Limits,
    mut run: impl FnMut(&mut Budget) -> Result<(), super::Fault>,
    cost: u64,
    witness_limit: Option<u64>,
    high: u64,
    output_limit: Option<u64>,
) -> TestResult {
    use super::BudgetKind::{OutputBytes, StagedPayloadBytes, WitnessBytes, Work};
    let n = witness_limit.unwrap_or(limits.witness_bytes);
    let output = output_limit.unwrap_or(limits.output_bytes);
    for (work, witness, stage, published, refusal) in [
        (cost, n, high, output, None),
        (cost - 1, n, high, output, Some(Work)),
        (cost, n - 1, high, output, Some(WitnessBytes)),
        (cost, n, high - 1, output, Some(StagedPayloadBytes)),
        (cost, n, high, output - 1, Some(OutputBytes)),
    ] {
        let mut policy = limits.clone();
        policy.work = work;
        policy.witness_bytes = witness;
        policy.staged_payload_bytes = stage;
        policy.output_bytes = published;
        let mut budget = Budget::new(policy)?;
        if (witness_limit.is_none() && refusal == Some(WitnessBytes))
            || (output_limit.is_none() && refusal == Some(OutputBytes))
        {
            continue;
        }
        let result = run(&mut budget);
        if let Some(kind) = refusal {
            assert!(
                result.is_err(),
                "unexpected success at {kind:?} for {work}, {witness}, {stage}, {published}"
            );
            limited(result, kind);
        } else {
            result?;
        }
    }
    Ok(())
}

/// Build the parameter and integer controls under a common declaration list.
fn cell_header(
    cas: &mut Cas,
    budget: &mut Budget,
) -> TestResult<(crate::Handle, crate::Handle, crate::Handle)> {
    use crate::test_api::Reference;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::syntax::{AtomicSort, Declaration, Draft, Environment, Sort};

    let real = |key: &str| Declaration {
        key: key.into(),
        display_name: key.into(),
        sort: crate::testing::common::real(),
    };
    let header = cas
        .admit(
            &[Draft::Header(HeaderDraft::Core(Environment {
                declarations: vec![
                    real("x"),
                    real("h"),
                    Declaration {
                        key: "n".into(),
                        display_name: "n".into(),
                        sort: Sort::Value(AtomicSort::Integer),
                    },
                ],
                ..Environment::default()
            }))],
            budget,
        )?
        .pop()
        .ok_or("missing integer header")?;
    let mut objects = cas.admit(
        &[
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Local(0),
                assumptions: Vec::new(),
            }),
        ],
        budget,
    )?;
    let context = objects.pop().ok_or("missing assignments context")?;
    let n = cas
        .admit(
            &[Draft::Expression(
                crate::test_api::syntax::ExpressionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    space: None,
                    operator: Operator::Free("n".into()),
                    sort: Sort::Value(AtomicSort::Integer),
                    binding: None,
                    operands: Vec::new(),
                },
            )],
            budget,
        )?
        .pop()
        .ok_or("missing integer coordinate")?;
    Ok((header, context, n))
}

/// ´test:unit:sinusoid-isolation-level-cell´
/// A box level changes only the original level and its ordered witness slots.
#[test]
fn sinusoid_isolation_level_cell() -> TestResult {
    level_example(|cas, q, forest, n, budget| {
        cell_controls(cas, q, forest, n, budget)?;
        varying_level(cas, q, forest, budget)
    })
}

/// A valid level proof needs its full checking allowance after prior replay debits.
/// ´test:unit:sinusoid-isolation-coefficient-work´
#[test]
fn sinusoid_isolation_coefficient_work() -> TestResult {
    level_example(|cas, q, forest, _, budget| {
        let ValueEvidence::OriginalEnclosure(policy, _) = &mut forest.parameters[0][2] else {
            return Err("missing level evidence".into());
        };
        policy.checking_work = budget.limits().work;
        let bytes = cas.encode_sinusoid_isolation(q, forest, budget)?;
        let mut short = Budget::new(budget.limits().clone())?;
        let before = cas.retained_judgment_count();
        limited(
            cas.replay_sinusoid_isolation(q, &bytes, &mut short),
            super::BudgetKind::Work,
        );
        assert_eq!(before, cas.retained_judgment_count());
        Ok(())
    })
}

/// Build a checked original level enclosure shared by the replay controls.
fn level_example(
    check: impl FnOnce(
        &mut Cas,
        &Question<'_>,
        &mut Certificate,
        crate::Handle,
        &mut Budget,
    ) -> TestResult,
) -> TestResult {
    let mut limits = default_budget()?.limits().clone();
    limits.work = 1_000_000_000;
    limits.arithmetic_steps = 10_000_000;
    limits.condition_steps = 10_000_000;
    let mut cas = Cas::new(limits.clone())?;
    let mut budget = Budget::new(limits)?;
    let (header, context, n) = cell_header(&mut cas, &mut budget)?;
    let level = term(&mut cas, &header, Operator::Free("h".into()), &[])?;
    let first = endpoints(&mut cas, &header, Order::First)?;
    let second = endpoints(&mut cas, &header, Order::Second)?;
    let cell = Cell {
        bounds: vec![super::CoordinateBound {
            coordinate: level.clone(),
            interval: Interval::new(value("-1/20")?, value("1/20")?, &mut budget)?,
        }],
        point: None,
    };
    let cells = [cell];
    let q = Question {
        first: Derivative {
            context: &context,
            time: &first.time,
            epoch: &first.zero,
            offset: &first.zero,
            level: &level,
            modes: &first.modes,
            source: &first.source,
            target: &first.target,
            order: Order::First,
        },
        second: &second.target,
        cells: &cells,
        window: crossing(false)?,
        predicate: Predicate::Falling,
        quantifier: Quantifier::PerFibre,
        tau: value("1/8")?,
        epsilon: value("1/1000")?,
        versions: &[1, 1],
    };

    let mut forest = Certificate {
        pi: pi()?,
        derivatives: [
            cas.prove_sinusoid_derivative(&q.first, &mut budget)?,
            cas.prove_sinusoid_derivative(
                &Derivative {
                    order: Order::Second,
                    target: q.second,
                    ..q.first
                },
                &mut budget,
            )?,
        ],
        parameters: vec![(0..9).map(|_| ValueEvidence::Literal).collect()],
        nodes: vec![Node {
            parent: None,
            depth: 0,
            window: q.window.clone(),
            status: Status::Terminal(Box::new(bracket(false)?)),
        }],
        complete: true,
    };
    level_proof(&mut cas, &q, &mut forest, &mut budget)?;
    check(&mut cas, &q, &mut forest, n, &mut budget)
}

/// Reuse the same box and original coefficient evidence across independent requests.
fn cell_controls(
    cas: &mut Cas,
    q: &Question<'_>,
    forest: &Certificate,
    integer: crate::Handle,
    b: &mut Budget,
) -> TestResult {
    let bound = q.cells[0].bounds[0].clone();
    let cells = [Cell {
        bounds: vec![bound.clone()],
        point: Some(vec![Rational::zero()]),
    }];
    let request = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        cells: &cells,
        quantifier: Quantifier::Existential,
        ..*q
    };
    let bytes = cas.encode_sinusoid_isolation(&request, forest, b)?;
    cas.replay_sinusoid_isolation(&request, &bytes, b)?;
    let admit = |mutated: &Cell, budget: &mut Budget| {
        super::checker::membership(cas, &request, mutated, budget)
    };
    let mut bad = Cell {
        bounds: vec![bound.clone()],
        point: Some(vec![value("1/10")?]),
    };
    mismatch(admit(&bad, b));
    bad.point = None;
    mismatch(admit(&bad, b));
    bad.point = Some(Vec::new());
    mismatch(admit(&bad, b));
    bad.point = Some(vec![Rational::zero(), Rational::zero()]);
    mismatch(admit(&bad, b));
    bad.point = Some(vec![Rational::zero()]);
    mismatch(super::checker::membership(cas, q, &bad, b));
    bad.bounds.clear();
    mismatch(admit(&bad, b));
    bad.bounds.push(bound.clone());
    bad.bounds.push(bound);
    bad.point = Some(vec![Rational::zero(), Rational::zero()]);
    mismatch(admit(&bad, b));
    let original = cas.state.context(cas.checked(q.first.context, b)?, b)?;
    let sort_only = cas.state.expression(cas.checked(&integer, b)?, b)?;
    assert_eq!(sort_only.header, original.header_id);
    bad.bounds = vec![super::CoordinateBound {
        coordinate: integer,
        interval: Interval::new(value("1/4")?, value("3/4")?, b)?,
    }];
    bad.point = Some(vec![value("1/2")?]);
    mismatch(admit(&bad, b));
    bad.point = None;
    mismatch(super::checker::membership(cas, q, &bad, b));
    Ok(())
}

/// The retained levels include both signs, hence different contact events.
fn varying_level(cas: &mut Cas, q: &Question<'_>, c: &Certificate, b: &mut Budget) -> TestResult {
    let ValueEvidence::OriginalEnclosure(policy, proof) = &c.parameters[0][2] else {
        return Err("missing level evidence".into());
    };
    let mut plan = bounded(q, c)?;
    let base_bytes = plan.admission(q, b)?;
    plan.parameters[0][2] = ValueEvidence::OriginalEnclosure(*policy, proof.clone());
    let owner = size_of::<crate::enclosure::EnclosureCertificate>() as u64;
    let backing = crate::enclosure::certificate_bytes(proof);
    assert_eq!(plan.admission(q, b)?, base_bytes + owner + backing);
    let request = Question {
        first: Derivative {
            context: q.first.context,
            ..q.first
        },
        window: Window {
            lower: face("3")?,
            upper: face("33/10")?,
            owned: [true, true],
        },
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        predicate: Predicate::Touch,
        ..*q
    };
    let forest = cas.isolate_sinusoid(&request, plan, b)?.certificate;
    assert!(!forest.complete);
    let frame = cas.encode_sinusoid_isolation(&request, &forest, b)?;
    cas.replay_sinusoid_isolation(&request, &frame, b)?;
    let missing = Question {
        quantifier: Quantifier::Existential,
        ..request
    };
    let mut incomplete = bounded(&missing, c)?;
    incomplete.parameters[0][2] = ValueEvidence::OriginalEnclosure(*policy, proof.clone());
    mismatch(cas.isolate_sinusoid(&missing, incomplete, b));
    Ok(())
}

fn level_proof(cas: &mut Cas, q: &Question<'_>, c: &mut Certificate, b: &mut Budget) -> TestResult {
    use crate::enclosure::{EnclosureGoal, EnclosureRequest, RefinementPolicy};
    let request = EnclosureRequest {
        target: q.first.level.clone(),
        context: q.first.context.clone(),
        coordinates: q.cells[0].bounds.clone(),
        goal: EnclosureGoal::Width,
    };
    let policy = RefinementPolicy {
        version: 1,
        precision: 3,
        grid_ceiling: 64,
        rounds: 2,
        reduction_ceiling: 16,
        term_ceiling: 64,
        checking_work: 50_000,
    };
    let report = cas.enclose(&request, policy, b, &mut |_| false)?;
    let checked = report.checked.ok_or("missing level enclosure")?;
    c.parameters[0][2] =
        ValueEvidence::OriginalEnclosure(policy, Box::new(checked.certificate().clone()));
    let bytes = cas.encode_sinusoid_isolation(q, c, b)?;
    cas.replay_sinusoid_isolation(q, &bytes, b)?;

    Ok(())
}
