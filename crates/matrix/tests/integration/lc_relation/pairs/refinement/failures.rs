// SPDX-License-Identifier: AGPL-3.0-only
//! Changed questions, certified emptiness and failed refinement have distinct meanings.

use super::{TestResult, integer, ledger, pairs, support};
use nrz_bindings::{Budget, LcRefinementState, LcRelation, Limits, LimitsOverride};

/// A separately certified empty included family has no physical horizon and retains previous facts.
/// ´test:integration:lc-relation-refinement-impossible´
#[test]
fn lc_relation_refinement_impossible() -> TestResult {
    const FIRST: usize = 0;
    const ADDED: usize = 3;
    let previous = pairs::cover(true, "1/20")?;
    let horizon = previous.forward_horizon(&mut ledger()?)?;
    let refined = support::impossible_inputs()?;
    let inclusion = previous
        .relation()
        .refinement_inputs(&refined, &mut ledger()?)?;
    let pi = previous.pi_bounds().contract();
    let empty = refined.impossible_pair(
        [FIRST, ADDED],
        [integer(0)?, integer(0)?],
        pi,
        &mut ledger()?,
    )?;
    let attempt = previous.refine_impossible(&inclusion, &horizon, empty, &mut ledger()?)?;
    let LcRefinementState::Impossible(certificate) = attempt.state() else {
        return Err("certified impossible refinement".into());
    };
    assert!(certificate.relation().shares_allocation(&refined));
    assert!(attempt.previous().shares_allocation(&previous));
    assert!(
        attempt
            .previous_horizon()
            .relation()
            .shares_allocation(previous.relation())
    );
    assert!(attempt.refined_horizon().is_none());
    assert_eq!(
        attempt.inclusion().counterparts().len(),
        previous.relation().inputs().len()
    );
    Ok(())
}

/// Cumulative exhaustion records its new obligation while preserving cover, horizon and input proof.
/// ´test:integration:lc-relation-refinement-exhaustion´
#[test]
fn lc_relation_refinement_exhaustion() -> TestResult {
    let previous = pairs::cover(true, "1/20")?;
    let horizon = previous.forward_horizon(&mut ledger()?)?;
    let refined = support::refined(true, "1/40", true)?;
    let inclusion = previous
        .relation()
        .refinement_inputs(&refined, &mut ledger()?)?;
    let mut cycles = previous.cycles().to_vec();
    cycles.push(integer(1)?);
    let mut measured = ledger()?;
    let complete = previous.refine(&inclusion, &horizon, cycles.clone(), &mut measured)?;
    assert!(matches!(complete.state(), LcRefinementState::Refined(_)));
    let work = measured.usage().work;
    for (limit, success) in [(work + 17, true), (work + 16, false), (117, false)] {
        let limits = Limits::default().resolve(&LimitsOverride {
            work: Some(limit),
            ..LimitsOverride::default()
        })?;
        let mut budget = Budget::new(limits)?;
        budget.work(
            17,
            nrz_bindings::readings::algebra::Location::new("refinement prefix"),
        )?;
        let attempt = previous.refine(&inclusion, &horizon, cycles.clone(), &mut budget)?;
        assert_eq!(
            matches!(attempt.state(), LcRefinementState::Refined(_)),
            success
        );
        if !success {
            assert!(matches!(attempt.state(), LcRefinementState::Undecided(_)));
        }
        assert!(attempt.previous().shares_allocation(&previous));
        assert!(attempt.inclusion().refined().shares_allocation(&refined));
        assert!(
            attempt
                .previous_horizon()
                .relation()
                .shares_allocation(horizon.relation())
        );
        assert_eq!(attempt.proposed_cycles(), &cycles);
        assert!(budget.usage().work >= 17);
    }
    Ok(())
}

/// Weaker inputs, changed epochs and foreign equal-value horizons are different questions.
/// ´test:integration:lc-relation-refinement-identity-refusals´
#[test]
fn lc_relation_refinement_identity_refusals() -> TestResult {
    let previous = pairs::cover(true, "1/20")?;
    let horizon = previous.forward_horizon(&mut ledger()?)?;
    let weaker = support::refined(true, "1/10", false)?;
    assert!(
        previous
            .relation()
            .refinement_inputs(&weaker, &mut ledger()?)
            .is_err()
    );
    let changed_clock = LcRelation::new(
        "different epoch".into(),
        3,
        pairs::inputs(true, "1/40")?,
        &mut ledger()?,
    )?;
    assert!(
        previous
            .relation()
            .refinement_inputs(&changed_clock, &mut ledger()?)
            .is_err()
    );
    let mut dropped = pairs::inputs(true, "1/40")?;
    dropped.pop();
    let dropped = pairs::relation(dropped)?;
    assert!(
        previous
            .relation()
            .refinement_inputs(&dropped, &mut ledger()?)
            .is_err()
    );
    let refined = support::refined(true, "1/40", false)?;
    let inclusion = previous
        .relation()
        .refinement_inputs(&refined, &mut ledger()?)?;
    let foreign = pairs::cover(true, "1/20")?.forward_horizon(&mut ledger()?)?;
    assert!(
        previous
            .refine(
                &inclusion,
                &foreign,
                previous.cycles().to_vec(),
                &mut ledger()?
            )
            .is_err()
    );
    let mut cycles = previous.cycles().to_vec();
    cycles[0] = integer(1)?;
    let wrong_branch = previous.refine(&inclusion, &horizon, cycles, &mut ledger()?)?;
    assert!(matches!(
        wrong_branch.state(),
        LcRefinementState::Undecided(_)
    ));
    assert!(wrong_branch.previous().shares_allocation(&previous));
    assert!(previous.zero_times(&mut ledger()?).is_ok());
    assert!(
        pairs::cover(false, "1/20")?
            .zero_times(&mut ledger()?)
            .is_err()
    );
    Ok(())
}

/// Core inclusion prepays the complete request before either the epoch or candidates.
/// ´test:integration:lc-relation-core-inclusion-tariff´
#[test]
fn lc_relation_core_inclusion_tariff() -> TestResult {
    let mut one = pairs::inputs(false, "1/20")?;
    one.truncate(1);
    let original = pairs::relation(one.clone())?;
    let refined = pairs::relation(one)?;
    let mut measured = ledger()?;
    measured.work(
        17,
        nrz_bindings::readings::algebra::Location::new("caller prefix"),
    )?;
    original.refinement_inputs(&refined, &mut measured)?;
    let exact = measured.usage().work;
    for (limit, success) in [(exact, true), (exact - 1, false), (19, false)] {
        let limits = Limits::default().resolve(&LimitsOverride {
            work: Some(limit),
            ..LimitsOverride::default()
        })?;
        let mut budget = Budget::new(limits)?;
        budget.work(
            17,
            nrz_bindings::readings::algebra::Location::new("caller prefix"),
        )?;
        assert_eq!(
            original.refinement_inputs(&refined, &mut budget).is_ok(),
            success
        );
        if limit == 19 {
            assert_eq!(budget.usage().work, 17);
        }
    }
    let original = pairs::relation(pairs::inputs(true, "1/20")?)?;
    let other = LcRelation::new(
        "other epoch".into(),
        3,
        pairs::inputs(true, "1/20")?,
        &mut ledger()?,
    )?;
    let cover = pairs::cover(true, "1/20")?;
    let pi = cover.pi_bounds().contract();
    let mut invalid = ledger()?;
    invalid.work(
        17,
        nrz_bindings::readings::algebra::Location::new("caller prefix"),
    )?;
    assert!(
        original
            .impossible_pair([0, 0], [integer(0)?, integer(0)?], pi, &mut invalid)
            .is_err()
    );
    assert_eq!(invalid.usage().work, 18);
    for (limit, spent) in [(34, 34), (33, 17)] {
        let limits = Limits::default().resolve(&LimitsOverride {
            work: Some(limit),
            ..LimitsOverride::default()
        })?;
        let mut budget = Budget::new(limits)?;
        budget.work(
            17,
            nrz_bindings::readings::algebra::Location::new("caller prefix"),
        )?;
        assert!(original.refinement_inputs(&other, &mut budget).is_err());
        assert_eq!(budget.usage().work, spent);
    }
    Ok(())
}

/// Each reached impossible-pair lookup pays for the complete inventory once.
/// `test:integration:lc-relation-impossible-lookup-stops`
#[test]
fn lc_relation_impossible_lookup_stops() -> TestResult {
    use nrz_bindings::LcQuantity as Q;
    const FIRST: usize = 0;
    const ADDED: usize = 3;
    let cover = pairs::cover(true, "1/20")?;
    let pi = cover.pi_bounds().contract();
    let complete = support::impossible_inputs()?.inputs().to_vec();
    let spend = |inputs: Vec<_>, accepted: bool| -> TestResult<u64> {
        let relation = LcRelation::new("recovery epoch".into(), 4, inputs, &mut ledger()?)?;
        let mut budget = ledger()?;
        let result =
            relation.impossible_pair([FIRST, ADDED], [integer(0)?, integer(0)?], pi, &mut budget);
        assert_eq!(result.is_ok(), accepted);
        Ok(budget.usage().work)
    };
    for (missing, lookups) in [
        (Some(Q::Time(FIRST)), 1),
        (Some(Q::Time(ADDED)), 2),
        (Some(Q::Phase(FIRST)), 3),
        (Some(Q::Phase(ADDED)), 4),
        (None, 4),
    ] {
        let mut inputs = complete.clone();
        inputs.retain(|input| Some(input.quantity()) != missing);
        let mut extended = inputs.clone();
        extended.push(complete[0].clone());
        let accepted = missing.is_none();
        assert_eq!(
            spend(extended, accepted)? - spend(inputs, accepted)?,
            lookups
        );
    }
    Ok(())
}
