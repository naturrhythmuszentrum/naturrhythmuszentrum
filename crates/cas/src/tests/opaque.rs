// SPDX-License-Identifier: AGPL-3.0-only
//! Independent ambient regularity fixtures and scoped replay mutations.

use crate::calculus::Deriver;
use crate::test_api::domain::{
    AmbientDomain, AssumptionDraft, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
};
use crate::test_api::syntax::{
    AtomicSort, Declaration, Draft, Environment, Field, Operator, PredicateKind, Sort,
};
use crate::test_api::{Handle, Rational, Reference};
use crate::testing::common::{TestResult, default_budget, real};
use crate::testing::half_pi::{Fixture, prepared, term};

mod controls;
mod stationary;

fn fixture(keys: &[&str]) -> TestResult<(Fixture, Handle, Handle)> {
    build(keys, false)
}

fn build(keys: &[&str], symbolic: bool) -> TestResult<(Fixture, Handle, Handle)> {
    let mut f = prepared("0", "0", true, false)?;
    coordinates(&mut f, symbolic, keys.contains(&"x-declaration"))?;
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let y = term(&mut f.cas, &f.header, Operator::Free("y".into()), &[])?;
    let one = term(
        &mut f.cas,
        &f.header,
        Operator::Rational(Rational::one()),
        &[],
    )?;
    let call = term(
        &mut f.cas,
        &f.header,
        Operator::Call("F".into()),
        &[x.clone(), y.clone()],
    )?;
    let swap = [y.clone(), x.clone()];
    let order = term(
        &mut f.cas,
        &f.header,
        Operator::Rational(Rational::parse("2", &mut default_budget()?)?),
        &[],
    )?;
    let reversed = term(&mut f.cas, &f.header, Operator::Call("F".into()), &swap)?;
    let mut assumptions = Vec::new();
    for &key in keys {
        let axis = if key.starts_with('x') { &x } else { &y };
        let terms = match key {
            "x-order" => vec![&call, axis, &order],
            "x-missing" => vec![&call, axis],
            "x-permuted" => vec![&reversed, axis, &one],
            "x-position" => vec![axis, &call, &one],
            _ => vec![&call, axis, &one],
        };
        let condition = f
            .cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(f.header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Differentiable,
                    arguments: terms
                        .into_iter()
                        .cloned()
                        .map(Reference::Existing)
                        .collect(),
                }],
                &mut default_budget()?,
            )?
            .pop()
            .ok_or("condition")?;
        assumptions.push(AssumptionDraft {
            key: key.into(),
            condition: Reference::Existing(condition),
        });
    }
    if symbolic {
        let factor = term(&mut f.cas, &f.header, Operator::Free("d".into()), &[])?;
        let sign = Draft::Condition {
            header: Reference::Existing(f.header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Positive,
            arguments: vec![Reference::Existing(factor)],
        };
        let guard = f
            .cas
            .admit(&[sign], &mut default_budget()?)?
            .pop()
            .ok_or("positive denominator")?;
        assumptions.push(AssumptionDraft {
            key: "positive".into(),
            condition: Reference::Existing(guard),
        });
    }
    f.context = f
        .cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(f.header.clone()),
                admissible: Reference::Existing(f.domain.clone()),
                assumptions,
            })],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("frame")?;
    let p = term(
        &mut f.cas,
        &f.header,
        Operator::Exponential,
        std::slice::from_ref(&call),
    )?;
    Ok((f, call, p))
}

/// ´test:crate:opaque-chain-replay´
#[test]
fn opaque_chain_replay() -> TestResult {
    let (mut f, _, root) = fixture(&["x", "y"])?;
    for (slot, key) in ["x", "y"].into_iter().enumerate() {
        let mut producer = Deriver::default();
        let context = f.context.logical_id();
        let (_, index) = producer.derive(
            &mut f.cas,
            context,
            root.logical_id(),
            key,
            &mut default_budget()?,
        )?;
        let plan = producer.plan.selected(index, &mut default_budget()?)?;
        let mut steps = plan.lower(&mut f.cas, &f.context, &mut default_budget()?)?;
        let mut ledger = default_budget()?;
        let mut limits = default_budget()?.limits().clone();
        let exact = if key == "x" { 46_069 } else { 46_070 };
        limits.work = exact;
        let mut complete = crate::budget::Budget::new(limits)?;
        plan.verify_derivative(&mut f.cas, context, &mut complete)?;
        assert_eq!(complete.usage().work, exact);
        check_limits(&mut f, &plan, &steps, exact)?;
        let proof = f.cas.check_proof(&f.context, &steps, &mut ledger)?;
        assert_eq!((ledger.usage().work, proof.exported_byte_len()), (3, 928));
        assert_eq!(proof.judgment().residuals, Vec::new());
        assert_eq!(proof.hypotheses().len(), 1);
        assert_eq!(proof.hypotheses()[0].slot, u32::try_from(slot)?);
        let (mut other, subject, p) = fixture(&["x", "y"])?;
        let v = term(
            &mut other.cas,
            &other.header,
            Operator::Derivative(key.into()),
            &[subject],
        )?;
        let derivative = term(
            &mut other.cas,
            &other.header,
            Operator::Mul,
            &[p.clone(), v],
        )?;
        let expected = crate::proof_model::Judgment {
            context: other.context.clone(),
            layer: crate::domain_model::Layer::Pointwise,
            space: None,
            statement: crate::proof_model::Statement::DerivativeOn {
                function: p,
                derivative,
                coordinate: key.into(),
                domain: other.domain.clone(),
            },
            residuals: Vec::new(),
        };
        let replay = other
            .cas
            .replay(&proof.bytes, &expected, &mut default_budget()?)?;
        assert!(!replay.is_unconditional());
        absent_replay(&mut other, &proof.bytes, &expected, key)?;
        mutations(&mut f, &mut steps, proof.bytes, key)?;
    }
    Ok(())
}

/// Verify refusal after earlier spend in an already populated store.
fn check_limits(
    f: &mut Fixture,
    plan: &crate::producer::Plan,
    steps: &[crate::proof_model::ApplicationDraft],
    request: u64,
) -> TestResult {
    use crate::budget::{Budget, BudgetKind};

    for (full, exact) in [(true, request), (false, 3)] {
        let mut limits = default_budget()?.limits().clone();
        limits.work = exact + 16;
        let mut ledger = Budget::new(limits)?;
        ledger.work(17, crate::Location::new("earlier work"))?;
        let before = f.cas.counts();
        let context = f.context.logical_id();
        let failed = f.cas.transaction(&mut ledger, |cas, budget| {
            if full {
                plan.verify_derivative(cas, context, budget)
            } else {
                cas.check_proof(&f.context, steps, budget)
            }
        });
        let fault = failed.err().ok_or("short ledger accepted")?;
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work | BudgetKind::ReplayWork,
                ..
            }
        ));
        assert_eq!(before, f.cas.counts());
    }
    Ok(())
}

/// ´test:crate:opaque-missing-coordinate´
#[test]
fn opaque_missing_coordinate() -> TestResult {
    let (mut f, _, p) = fixture(&["x"])?;
    let mut producer = Deriver::default();
    let frame = f.context.logical_id();
    let mut budget = default_budget()?;
    producer.derive(&mut f.cas, frame, p.logical_id(), "x", &mut budget)?;
    let cells = [p.logical_id()];
    let variables = ["x".to_owned(), "y".to_owned()];
    assert!(
        producer
            .jacobian(&mut f.cas, frame, &cells, &variables, &mut budget)
            .is_err()
    );
    let axis = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let x = axis.logical_id();
    let square = term(&mut f.cas, &f.header, Operator::Mul, &[axis.clone(), axis])?;
    let y = term(&mut f.cas, &f.header, Operator::Free("y".into()), &[])?;
    let function = term(&mut f.cas, &f.header, Operator::Add, &[square, y])?;
    let mut plain = Deriver::default();
    let rejected =
        crate::opaque::assumption(&f.cas, &f.context, function.logical_id(), "x", &mut budget);
    let fault = rejected.err().ok_or("computable subject accepted")?;
    assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
    plain.derive(&mut f.cas, frame, x, "x", &mut budget)?;
    let (_, root) = plain.derive(&mut f.cas, frame, function.logical_id(), "x", &mut budget)?;
    let proof = plain.plan.selected(root, &mut budget)?;
    assert!(
        proof
            .verify_derivative(&mut f.cas, frame, &mut budget)?
            .is_unconditional()
    );
    Ok(())
}

/// ´test:crate:opaque-proof-swap´
#[test]
fn opaque_proof_swap() -> TestResult {
    use crate::proof_model::{ApplicationDraft, Certificate, Statement};
    use crate::rule::Primitive;

    let (mut f, call, _) = fixture(&["x", "x-copy"])?;
    let mut budget = default_budget()?;
    let mut producer = Deriver::default();
    let context = f.context.logical_id();
    producer.derive(&mut f.cas, context, call.logical_id(), "x", &mut budget)?;
    let direct = producer.plan.lower(&mut f.cas, &f.context, &mut budget)?;
    let [slot, partial] = direct.as_slice() else {
        return Err("regularity spine".into());
    };
    let Certificate::Hypothesis(home) = &slot.certificate else {
        return Err("qualified hypothesis".into());
    };
    let mut assumed = slot.clone();
    assumed.certificate = Certificate::Hypothesis(crate::domain_model::HypothesisRef {
        context: f.context.clone(),
        slot: 1,
    });
    let base = f
        .cas
        .check_proof(&f.context, &[assumed, partial.clone()], &mut budget)?;
    let original = f.cas.state.context(context, &mut budget)?;
    let (_, fact) = original.assumptions.first().ok_or("source")?;
    let predicate = f.cas.handle(*fact);
    let header = Reference::Existing(f.header.clone());
    let admissible = Reference::Existing(f.domain.clone());
    let parent = Draft::Context(ContextDraft::Root {
        header,
        admissible,
        assumptions: vec![AssumptionDraft {
            key: "x".into(),
            condition: Reference::Existing(predicate),
        }],
    });
    let home_context = f
        .cas
        .admit(&[parent], &mut budget)?
        .pop()
        .ok_or("source context")?;
    let mut earlier = slot.clone();
    earlier.context = home_context.clone();
    earlier.certificate = Certificate::Hypothesis(crate::domain_model::HypothesisRef {
        context: home_context,
        slot: home.slot,
    });
    let conclusion = Statement::Subset {
        subset: f.domain.clone(),
        superset: f.domain.clone(),
    };
    let evidence = crate::region_check::evidence(&mut f.cas, &conclusion, &mut budget)?;
    let subset = ApplicationDraft {
        rule: Primitive::RegionDecide,
        context: f.context.clone(),
        conclusion,
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::Region(evidence),
    };
    let projected = ApplicationDraft {
        rule: Primitive::ContextWeaken,
        conclusion: slot.conclusion.clone(),
        premises: vec![0, 1],
        certificate: Certificate::None,
        ..subset.clone()
    };
    let mut result = partial.clone();
    result.premises = vec![2];
    let steps = [earlier, subset, projected, result];
    let checked = f.cas.check_proof(&f.context, &steps, &mut budget)?;
    assert_eq!(base.judgment(), checked.judgment());
    assert_ne!(base.hypotheses(), checked.hypotheses());
    for (source, expected) in [(&base, &checked), (&checked, &base)] {
        let mut bytes = source.bytes.clone();
        let payload = bytes.last_chunk_mut::<12>().ok_or("closure")?;
        let actual = u64::from(source.hypotheses()[0].slot).to_le_bytes();
        let wanted = u64::from(expected.hypotheses()[0].slot).to_le_bytes();
        let slot = payload.first_chunk_mut::<8>().ok_or("slot")?;
        assert_eq!(*slot, actual);
        *slot = wanted;
        let error = f
            .cas
            .replay(&bytes, expected.judgment(), &mut budget)
            .err()
            .ok_or("exchanged hypothesis")?;
        assert_eq!(
            error.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::ConditionMismatch)
        );
    }
    Ok(())
}

/// ´test:crate:opaque-predicate-shape´
#[test]
fn opaque_predicate_shape() -> TestResult {
    controls::forgeries()?;
    for slot in ["x-order", "x-missing", "x-permuted", "x-position"] {
        let (mut f, call, _) = fixture(&[slot])?;
        let mut budget = default_budget()?;
        let choice =
            crate::opaque::assumption(&f.cas, &f.context, call.logical_id(), "x", &mut budget)?;
        assert!(choice.is_none());
        let mut producer = Deriver::default();
        let context = f.context.logical_id();
        assert!(
            producer
                .derive(&mut f.cas, context, call.logical_id(), "x", &mut budget)
                .is_err()
        );
    }
    Ok(())
}

fn coordinates(f: &mut Fixture, symbolic: bool, second: bool) -> TestResult {
    let names = if symbolic {
        &["x", "y", "w", "d"][..]
    } else {
        &["x", "y"][..]
    };
    let mut declarations: Vec<_> = names
        .iter()
        .map(|&key| Declaration {
            key: key.into(),
            display_name: key.into(),
            sort: real(),
        })
        .collect();
    declarations.push(Declaration {
        key: "F".into(),
        display_name: "F".into(),
        sort: Sort::Function {
            inputs: vec![AtomicSort::Scalar(Field::Real); 2],
            output: AtomicSort::Scalar(Field::Real),
        },
    });
    if second {
        let mut alias = declarations.last().ok_or("signature")?.clone();
        "G".clone_into(&mut alias.key);
        "G".clone_into(&mut alias.display_name);
        declarations.push(alias);
    }
    let mut objects = f.cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(Environment {
                declarations,
                ..Environment::default()
            })),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
        ],
        &mut default_budget()?,
    )?;
    f.domain = objects.pop().ok_or("region")?;
    f.header = objects.pop().ok_or("header")?;
    Ok(())
}

fn mutations(
    f: &mut Fixture,
    steps: &mut [crate::proof_model::ApplicationDraft],
    bytes: Vec<u8>,
    key: &str,
) -> TestResult {
    let mut changed = bytes;
    let schema = b"diff.opaque";
    let offset = changed
        .windows(schema.len())
        .position(|window| window == schema)
        .ok_or("schema")?;
    *changed.get_mut(offset + schema.len()).ok_or("version")? = 255;
    let fault = f
        .cas
        .inspect(&changed, &mut default_budget()?)
        .err()
        .ok_or("future version")?;
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedVersion)
    );
    let mut wrong = steps.to_vec();
    let partial = wrong.get_mut(1).ok_or("partial")?;
    let crate::proof_model::Statement::DerivativeOn { coordinate, .. } = &mut partial.conclusion
    else {
        return Err("wrong theorem".into());
    };
    let opposite = if key == "x" { "y" } else { "x" };
    opposite.clone_into(coordinate);
    controls::reject(f, &wrong)?;
    let application = steps.get_mut(1).ok_or("partial")?;
    application.premises = vec![1];
    controls::reject(f, steps)?;
    Ok(())
}

/// Replay a previously admitted result through the real anonymous lemma cache.
fn absent_replay(
    f: &mut Fixture,
    bytes: &[u8],
    expected: &crate::proof_model::Judgment,
    key: &str,
) -> TestResult {
    let mut budget = default_budget()?;
    let mut cache = crate::lemma_cache::AnonymousLemmaCache::new();
    cache.replay(&mut f.cas, bytes, expected, &mut budget)?;
    if matches!(
        expected.statement,
        crate::proof_model::Statement::DerivativeOn { .. }
    ) {
        for amount in [23_044, 23_045] {
            let mut limits = default_budget()?.limits().clone();
            limits.work = amount + 17;
            let mut warm = crate::budget::Budget::new(limits)?;
            warm.work(17, crate::Location::new("earlier work"))?;
            let before = f.cas.counts();
            let result = cache.replay(&mut f.cas, bytes, expected, &mut warm);
            if amount == 23_045 {
                result?;
                assert_eq!(warm.usage().work, amount + 17);
            } else {
                let fault = result.err().ok_or("short hit")?;
                assert!(matches!(fault.kind, crate::FaultKind::Exhausted { .. }));
            }
            assert_eq!(before, f.cas.counts());
        }
    }
    if !matches!(
        expected.statement,
        crate::proof_model::Statement::Jacobian { .. }
    ) {
        cache.replay(&mut f.cas, bytes, expected, &mut budget)?;
    }
    let owner = f.cas.state.context(f.context.logical_id(), &mut budget)?;
    let assumptions = owner
        .assumptions
        .iter()
        .filter(|(name, _)| name != key)
        .map(|(name, id)| AssumptionDraft {
            key: name.clone(),
            condition: Reference::Existing(f.cas.handle(*id)),
        })
        .collect();
    let reduced = Draft::Context(ContextDraft::Root {
        header: Reference::Existing(f.header.clone()),
        admissible: Reference::Existing(f.cas.handle(owner.admissible)),
        assumptions,
    });
    let mut claim = expected.clone();
    claim.context = f
        .cas
        .admit(&[reduced], &mut budget)?
        .pop()
        .ok_or("reduced context")?;
    let before = f.cas.counts();
    let fault = cache
        .replay(&mut f.cas, bytes, &claim, &mut budget)
        .err()
        .ok_or("missing hypothesis accepted")?;
    assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
    assert_eq!(before, f.cas.counts());
    Ok(())
}
