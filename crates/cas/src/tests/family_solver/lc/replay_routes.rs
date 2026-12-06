// SPDX-License-Identifier: AGPL-3.0-only
//! Fresh default-budget replay agrees with the original independently encoded oracle.

use crate::budget::{Budget, BudgetKind, Limits};
use crate::proof_model::Judgment;
use crate::request::Outcome;
use crate::testing::common::TestResult;
use crate::testing::sorts::Fixture;
use crate::{Cas, Handle};

fn source() -> TestResult<(Fixture, Handle, Vec<u8>)> {
    let (mut fixture, request) = super::fixture::request([1, 1], true)?;
    let Outcome::Solved { answer, .. } = fixture.cas.run(&request) else {
        return Err("LC source coverage".into());
    };
    let witness = answer.coverage.as_ref().ok_or("LC coverage")?;
    let bytes = fixture.cas.export_witness(witness, &mut super::ledger()?)?;
    Ok((fixture, answer.set, bytes))
}

fn receiver(source: &Cas, set: &Handle) -> TestResult<(Fixture, Judgment)> {
    let mut budget = crate::testing::common::default_budget()?;
    let (mut fixture, request) = super::fixture::request([1, 1], true)?;
    let proposed = crate::testing::replay_answer::proposal(source, set, &mut fixture.cas)?;
    let expected = super::replay::expected(&fixture, &request, &proposed)?;
    assert_eq!(fixture.cas.state.proof_count(&mut budget)?, 0);
    Ok((fixture, expected))
}

/// Default replay and the original complete replay prove the same unspecialized two-parameter theorem.
/// ´test:crate:lc-replay-default-agrees-with-full-oracle´
#[test]
fn lc_replay_default_agrees_with_full_oracle() -> TestResult {
    let (original, set, bytes) = source()?;
    let mut costs = Vec::new();
    for full in [false, true] {
        let (mut target, expected) = receiver(&original.cas, &set)?;
        let mut budget = if full {
            super::ledger()?
        } else {
            Budget::new(Limits::default())?
        };
        let witness = if full {
            crate::testing::replay_answer::full_replay(
                &mut target.cas,
                &bytes,
                &expected,
                &mut budget,
            )?
        } else {
            target.cas.replay(&bytes, &expected, &mut budget)?
        };
        assert!(witness.is_discharged());
        assert_eq!(witness.judgment(), &expected);
        assert_eq!(
            target.cas.export_witness(&witness, &mut super::ledger()?)?,
            bytes
        );
        crate::testing::solve_blind::family_lc(&target.cas, &witness)?;
        costs.push(budget.usage().work);
    }
    assert_eq!(costs[0], bytes.len() as u64);
    Ok(())
}

fn capped_replay(
    original: &Cas,
    set: &Handle,
    bytes: &[u8],
    kind: BudgetKind,
    short: u64,
    prior: u64,
) -> TestResult {
    let mut budget = crate::testing::common::default_budget()?;
    let required = bytes.len() as u64;
    let cap = required - short;
    let (mut target, expected) = receiver(original, set)?;
    let before = target.cas.counts();
    let mut limits = Limits::default();
    match kind {
        BudgetKind::Work => limits.work = cap + prior,
        BudgetKind::ReplayWork => limits.replay_work = cap,
        _ => return Err("replay cap kind".into()),
    }
    let mut ledger = Budget::new(limits)?;
    ledger.work(prior, crate::Location::new("prior caller work"))?;
    let result = target.cas.replay(bytes, &expected, &mut ledger);
    if short == 0 {
        assert!(result?.is_discharged());
        assert_eq!(ledger.usage().work, required + prior);
    } else {
        let fault = result.err().ok_or("below-cap replay accepted")?;
        let offset = if kind == BudgetKind::Work { prior } else { 0 };
        assert!(
            matches!(fault.kind, crate::FaultKind::Exhausted { budget, limit, needed, .. }
            if budget == kind && limit == cap + offset && needed == required + offset),
            "{fault:?}"
        );
        assert_eq!(target.cas.counts(), before);
        assert_eq!(target.cas.state.proof_count(&mut budget)?, 0);
        assert_eq!(ledger.usage().work, prior);
    }
    Ok(())
}

/// Exact total and replay-only ceilings include earlier caller work and roll back an N-minus-one refusal.
/// ´test:crate:lc-replay-exact-work-boundaries´
#[test]
fn lc_replay_exact_work_boundaries() -> TestResult {
    let (original, set, bytes) = source()?;
    for kind in [BudgetKind::Work, BudgetKind::ReplayWork] {
        for prior in [0, 37] {
            for short in [0, 1] {
                capped_replay(&original.cas, &set, &bytes, kind, short, prior)?;
            }
        }
    }
    Ok(())
}

/// Equal supplied bytes prepay the same Work despite reversed prior L/C atom admission.
#[test]
fn lc_root_coverage_prior_atom_order_twin() -> TestResult {
    let (original, set, bytes) = source()?;
    let mut outcomes = Vec::new();
    for reversed in [false, true] {
        let (mut target, request) = super::fixture::request_with_history([1, 1], true, reversed)?;
        let proposed =
            crate::testing::replay_answer::proposal(&original.cas, &set, &mut target.cas)?;
        let expected = super::replay::expected(&target, &request, &proposed)?;
        let mut budget = super::ledger()?;
        let witness = target.cas.replay(&bytes, &expected, &mut budget)?;
        assert!(witness.is_discharged());
        assert_eq!(witness.judgment(), &expected);
        assert_eq!(witness.bytes, bytes);
        assert_eq!(budget.usage().work, u64::try_from(bytes.len())?);
        outcomes.push((witness.is_discharged(), budget.usage().work));
    }
    assert_eq!(outcomes[0], outcomes[1]);
    Ok(())
}

/// Distinct guard-key lengths retain the same supplied byte entry across prior atom orders.
#[test]
fn lc_root_coverage_unequal_key_order_twin() -> TestResult {
    let (mut original, request) = super::fixture::request_with_unequal_keys([1, 1], true, false)?;
    let Outcome::Solved { answer, .. } = original.cas.run(&request) else {
        return Err("unequal-key LC source coverage".into());
    };
    let bytes = original.cas.export_witness(
        answer.coverage.as_ref().ok_or("unequal-key LC coverage")?,
        &mut super::ledger()?,
    )?;
    let mut outcomes = Vec::new();
    for reversed in [false, true] {
        let (mut target, request) =
            super::fixture::request_with_unequal_keys([1, 1], true, reversed)?;
        let proposed =
            crate::testing::replay_answer::proposal(&original.cas, &answer.set, &mut target.cas)?;
        let expected = super::replay::expected(&target, &request, &proposed)?;
        let mut budget = super::ledger()?;
        let witness = target.cas.replay(&bytes, &expected, &mut budget)?;
        assert!(witness.is_discharged());
        assert_eq!(witness.judgment(), &expected);
        assert_eq!(witness.bytes, bytes);
        assert_eq!(budget.usage().work, u64::try_from(bytes.len())?);
        outcomes.push((witness.is_discharged(), budget.usage().work));
    }
    assert_eq!(outcomes[0], outcomes[1]);
    Ok(())
}

/// Empty zero-set lemmas and the retained complete search agree on the original LC judgment.
/// ´test:crate:lc-empty-exclusion-agrees-with-search´
#[test]
fn lc_empty_exclusion_agrees_with_search() -> TestResult {
    let (original, set, bytes) = source()?;
    let mut costs = Vec::new();
    for oracle in [false, true] {
        let (mut target, expected) = receiver(&original.cas, &set)?;
        let mut budget = super::ledger()?;
        let result = if oracle {
            crate::testing::exclusion_oracle::run(|| {
                target.cas.replay(&bytes, &expected, &mut budget)
            })
        } else {
            target.cas.replay(&bytes, &expected, &mut budget)
        };
        let witness = result?;
        assert!(witness.is_discharged());
        assert_eq!(witness.judgment(), &expected);
        crate::testing::solve_blind::family_lc(&target.cas, &witness)?;
        costs.push(budget.usage().work);
    }
    assert_eq!(costs, [bytes.len() as u64; 2]);
    Ok(())
}

/// ´test:crate:stable-collection-lc-oracle-work-boundaries´
#[test]
fn oracle_work_boundaries() -> TestResult {
    let (original, set, bytes) = source()?;
    for (full, required) in [(false, bytes.len() as u64)] {
        for short in [0, 1] {
            let (mut target, expected) = receiver(&original.cas, &set)?;
            let mut limits = super::ledger()?.limits().clone();
            limits.work = required - short;
            let mut budget = Budget::new(limits)?;
            let result = if full {
                crate::testing::replay_answer::full_replay(
                    &mut target.cas,
                    &bytes,
                    &expected,
                    &mut budget,
                )
            } else {
                crate::testing::exclusion_oracle::run(|| {
                    target.cas.replay(&bytes, &expected, &mut budget)
                })
            };
            if short == 0 {
                result?;
                assert_eq!(budget.usage().work, required);
            } else {
                let fault = result.err().ok_or("one-below LC oracle completed")?;
                assert!(
                    matches!(fault.kind, crate::FaultKind::Exhausted { budget: BudgetKind::Work, needed, .. } if needed == required),
                    "{fault:?}"
                );
            }
        }
    }
    Ok(())
}
