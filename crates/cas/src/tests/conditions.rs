// SPDX-License-Identifier: AGPL-3.0-only
//! Whole-tuple condition identity across exact region and context boundaries.

use crate::budget::{Budget, BudgetKind, Limits};
use crate::domain::{AmbientDomain, ContextDraft, HeaderDraft, Layer, RegionDraft, RegionExpr};
use crate::error::{FaultKind, Location};
use crate::model::{AtomicSort, Field};
use crate::proof::GuardedObligation;
use crate::syntax::{Draft, Environment, ExpressionDraft, Operator, PredicateKind};
use crate::testing::common::{TestResult, default_budget, real};
use crate::{Cas, Rational, Reference};

/// Condition union keeps equal predicates separate when their home, region or layer differs.
/// ´test:crate:guarded-tuple-identity´
#[test]
fn guarded_tuple_identity() -> TestResult {
    let mut cas = Cas::new(crate::limits::Limits::default())?;
    let values = cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(Environment::default())),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Empty,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(2),
                assumptions: Vec::new(),
            }),
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Local(0),
                scope: Vec::new(),
                sort: real(),
                operator: Operator::Rational(Rational::one()),
                binding: None,
                operands: Vec::new(),
            }),
            Draft::Condition {
                header: Reference::Local(0),
                scope: Vec::new(),
                kind: PredicateKind::NonZero,
                arguments: vec![Reference::Local(5)],
            },
        ],
        &mut default_budget()?,
    )?;
    let base = GuardedObligation {
        home: values.get(3).ok_or("missing root")?.clone(),
        scope: Vec::new(),
        layer: Layer::Pointwise,
        space: None,
        region: values.get(1).ok_or("missing region")?.clone(),
        predicate: values.get(6).ok_or("missing predicate")?.clone(),
    };
    let different_region = GuardedObligation {
        region: values.get(2).ok_or("missing empty region")?.clone(),
        ..base.clone()
    };
    let different_home = GuardedObligation {
        home: values.get(4).ok_or("missing second root")?.clone(),
        ..base.clone()
    };
    let different_layer = GuardedObligation {
        layer: Layer::Logic,
        ..base.clone()
    };
    let input = vec![
        base.clone(),
        different_region,
        different_home,
        different_layer,
        base,
    ];
    let result = crate::statement::union(&cas, &input, &mut default_budget()?)?;
    assert_eq!(result.len(), 4);
    for expected in input {
        assert!(result.contains(&expected));
    }
    let mut reversed = result.clone();
    reversed.reverse();
    assert_eq!(
        crate::statement::union(&cas, &reversed, &mut default_budget()?)?,
        result
    );
    Ok(())
}

fn unequal_guard_fixture() -> TestResult<(Cas, GuardedObligation, GuardedObligation)> {
    let mut cas = Cas::new(Limits::default())?;
    let values = cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(Environment::default())),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Local(0),
                scope: Vec::new(),
                sort: real(),
                operator: Operator::Rational(Rational::one()),
                binding: None,
                operands: Vec::new(),
            }),
            Draft::Condition {
                header: Reference::Local(0),
                scope: Vec::new(),
                kind: PredicateKind::NonZero,
                arguments: vec![Reference::Local(3)],
            },
        ],
        &mut default_budget()?,
    )?;
    let home = values.get(2).ok_or("home")?.clone();
    let region = values.get(1).ok_or("region")?.clone();
    let short = GuardedObligation {
        home: home.clone(),
        scope: Vec::new(),
        layer: Layer::Pointwise,
        space: None,
        region: region.clone(),
        predicate: values.get(4).ok_or("predicate")?.clone(),
    };
    let scope = vec![vec![AtomicSort::Scalar(Field::Real)]];
    let header = values.first().ok_or("header")?.clone();
    let scoped = cas.admit(
        &[
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(header.clone()),
                scope: scope.clone(),
                sort: real(),
                operator: Operator::Bound { depth: 0, slot: 0 },
                binding: None,
                operands: Vec::new(),
            }),
            Draft::Condition {
                header: Reference::Existing(header),
                scope: scope.clone(),
                kind: PredicateKind::NonZero,
                arguments: vec![Reference::Local(0)],
            },
        ],
        &mut default_budget()?,
    )?;
    let long = GuardedObligation {
        home,
        scope,
        layer: Layer::Pointwise,
        space: None,
        region,
        predicate: scoped.get(1).ok_or("scoped predicate")?.clone(),
    };
    Ok((cas, short, long))
}

/// Union charges the supplied count for every key, independent of input order.
/// ´test:crate:guarded-union-supplied-count´
#[test]
fn guarded_union_supplied_count() -> TestResult {
    let (cas, short, long) = unequal_guard_fixture()?;
    let key_len = |value: &GuardedObligation| -> TestResult<usize> {
        let mut budget = default_budget()?;
        let mut out =
            crate::encoding::Encoder::new(&mut budget, Location::new("union key control"));
        crate::statement::guard(value, &mut out, crate::statement::handle)?;
        Ok(out.finish().len())
    };
    assert_eq!((key_len(&short)?, key_len(&long)?), (33, 39));

    let forward = [short.clone(), long.clone(), short.clone()];
    let reverse = [long.clone(), short.clone(), short.clone()];
    let mut measured = default_budget()?;
    let result = crate::statement::union(&cas, &forward, &mut measured)?;
    let work = measured.usage().work;
    let steps = measured.usage().condition_steps;
    // Three key encodings, two validation Work per input and N=3 comparison preflights.
    // (33+39+33) + 3*2 + 3*(33+39+33) = 426.
    assert_eq!(work, 426);
    assert_eq!(steps, 3);
    assert_eq!(result.len(), 2);
    assert!(result.contains(&short) && result.contains(&long));
    let mut reversed_budget = default_budget()?;
    assert_eq!(
        crate::statement::union(&cas, &reverse, &mut reversed_budget)?,
        result
    );
    assert_eq!(reversed_budget.usage().work, work);
    assert_eq!(reversed_budget.usage().condition_steps, steps);

    let mut empty = default_budget()?;
    assert_eq!(
        crate::statement::union(&cas, &[], &mut empty)?,
        Vec::<GuardedObligation>::new()
    );
    assert_eq!(empty.usage().work, 0);
    assert_eq!(empty.usage().condition_steps, 0);
    let mut singleton = default_budget()?;
    assert_eq!(
        crate::statement::union(&cas, std::slice::from_ref(&short), &mut singleton)?,
        vec![short]
    );
    assert_eq!(singleton.usage().condition_steps, 1);
    // One 33-byte encoding, two validation Work and one 33-byte comparison.
    assert_eq!(singleton.usage().work, 68);

    for (limits, expected_kind) in [
        (
            Limits {
                work,
                condition_steps: steps,
                ..Limits::default()
            },
            None,
        ),
        (
            Limits {
                work: work - 1,
                condition_steps: steps,
                ..Limits::default()
            },
            Some(BudgetKind::Work),
        ),
        (
            Limits {
                work,
                condition_steps: 2,
                ..Limits::default()
            },
            Some(BudgetKind::ConditionSteps),
        ),
    ] {
        let mut budget = Budget::new(limits)?;
        let outcome = crate::statement::union(&cas, &forward, &mut budget);
        if let Some(kind) = expected_kind {
            assert!(
                matches!(outcome, Err(crate::error::Fault { kind: FaultKind::Exhausted { budget, .. }, .. }) if budget == kind)
            );
        } else {
            assert_eq!(outcome?, result);
            assert_eq!(budget.usage().work, work);
            assert_eq!(budget.usage().condition_steps, steps);
        }
    }
    Ok(())
}
