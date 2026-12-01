// SPDX-License-Identifier: AGPL-3.0-only
//! LC source derivatives retain the common original graph and one cumulative caller policy.

use crate::reading_testing::TestResult;
use crate::reciprocal_testing::plan_with_policy;
use nrz_bindings::readings::algebra::{Location, proof::Statement};
use nrz_bindings::readings::{
    CoordinateNormalization, EntryMeaning, PositiveReciprocalMap, ReadingError,
    ReciprocalJacobianCache, ReciprocalJacobianKey,
};
use nrz_bindings::{Budget, Limits};

/// Equivalent independent physical declarations pay one request event.
/// ´test:integration:reciprocal-jacobian-lookup-request-event´
#[test]
fn reciprocal_jacobian_lookup_request_event() -> TestResult {
    let mut prepared = plan_with_policy(policy(), false)?;
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition.clone(),
        &mut Budget::new(policy())?,
    )?;
    let key = ReciprocalJacobianKey::new(
        &mut prepared.case.cas,
        &recipe,
        &[],
        &mut Budget::new(policy())?,
    )?;
    let mut cache = ReciprocalJacobianCache::new();
    cache.get_or_derive(&mut prepared.case.cas, &key, &mut Budget::new(policy())?)?;

    let entries: Vec<_> = prepared
        .frame
        .entries()
        .iter()
        .map(|entry| {
            EntryMeaning::new(
                entry.descriptor().clone(),
                entry.reference().clone(),
                entry.origin().cloned(),
                &mut Budget::new(policy())?,
            )
        })
        .collect::<Result<_, ReadingError>>()?;
    let frame = CoordinateNormalization::new(
        &mut prepared.case.cas,
        prepared.frame.context(),
        &entries,
        &mut Budget::new(policy())?,
    )?;
    let twin_recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &frame,
        prepared.definition.clone(),
        &mut Budget::new(policy())?,
    )?;
    let twin = ReciprocalJacobianKey::new(
        &mut prepared.case.cas,
        &twin_recipe,
        &[],
        &mut Budget::new(policy())?,
    )?;
    assert_eq!(key.native().as_bytes(), twin.native().as_bytes());
    assert_eq!(
        recipe.reuse_key().as_bytes(),
        twin_recipe.reuse_key().as_bytes()
    );
    let request_work = u64::try_from(
        twin.native().as_bytes().len()
            + twin.definition().reuse_key().as_bytes().len()
            + twin.definition().inputs().len()
            + 1,
    )?;
    let mut hit = Budget::new(policy())?;
    cache.get_or_derive(&mut prepared.case.cas, &twin, &mut hit)?;
    assert_eq!(hit.usage().work, request_work);

    let mut empty_short = Budget::new(Limits {
        work: request_work - 1,
        ..policy()
    })?;
    assert!(matches!(
        ReciprocalJacobianCache::new().get_or_derive(
            &mut prepared.case.cas,
            &key,
            &mut empty_short,
        ),
        Err(ReadingError::Algebra(
            nrz_bindings::readings::algebra::Fault {
                kind: nrz_bindings::readings::algebra::FaultKind::Exhausted {
                    budget: nrz_bindings::readings::algebra::limits::BudgetKind::Work,
                    ..
                },
                ..
            }
        ))
    ));
    assert_eq!(empty_short.usage().work, 0);

    let mut short = Budget::new(Limits {
        work: request_work + 16,
        ..policy()
    })?;
    short.work(17, Location::new("prior reciprocal derivative"))?;
    assert!(matches!(
        cache.get_or_derive(&mut prepared.case.cas, &twin, &mut short),
        Err(ReadingError::Algebra(
            nrz_bindings::readings::algebra::Fault {
                kind: nrz_bindings::readings::algebra::FaultKind::Exhausted {
                    budget: nrz_bindings::readings::algebra::limits::BudgetKind::Work,
                    ..
                },
                ..
            }
        ))
    ));
    assert_eq!(short.usage().work, 17);
    Ok(())
}

/// Unrelated prior derivatives leave the request charge unchanged.
/// ´test:integration:reciprocal-jacobian-crowded-hit´
#[test]
fn reciprocal_jacobian_crowded_hit() -> TestResult {
    let mut prepared = plan_with_policy(policy(), false)?;
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition.clone(),
        &mut Budget::new(policy())?,
    )?;
    let key = ReciprocalJacobianKey::new(
        &mut prepared.case.cas,
        &recipe,
        &[],
        &mut Budget::new(policy())?,
    )?;
    let request_work = u64::try_from(
        key.native().as_bytes().len()
            + key.definition().reuse_key().as_bytes().len()
            + key.definition().inputs().len()
            + 1,
    )?;
    let twin = key.clone();
    for order in [["C", "L"], ["L", "C"]] {
        let mut crowded = ReciprocalJacobianCache::new();
        for fixed in order {
            let unrelated = ReciprocalJacobianKey::new(
                &mut prepared.case.cas,
                &recipe,
                &[fixed.into()],
                &mut Budget::new(policy())?,
            )?;
            crowded.get_or_derive(
                &mut prepared.case.cas,
                &unrelated,
                &mut Budget::new(policy())?,
            )?;
        }
        let selected =
            crowded.get_or_derive(&mut prepared.case.cas, &key, &mut Budget::new(policy())?)?;
        let mut crowded_hit = Budget::new(policy())?;
        let hit = crowded.get_or_derive(&mut prepared.case.cas, &twin, &mut crowded_hit)?;
        assert_eq!(crowded_hit.usage().work, request_work);
        assert!(std::ptr::eq(selected.native(), hit.native()));
        assert_eq!(hit.key().native().as_bytes(), key.native().as_bytes());
    }

    Ok(())
}

/// A changed reference declaration cannot reuse the same native derivative key.
/// ´test:integration:reciprocal-jacobian-reference-identity-miss´
#[test]
fn reciprocal_jacobian_reference_identity_miss() -> TestResult {
    let mut prepared = plan_with_policy(policy(), false)?;
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition.clone(),
        &mut Budget::new(policy())?,
    )?;
    let key = ReciprocalJacobianKey::new(
        &mut prepared.case.cas,
        &recipe,
        &[],
        &mut Budget::new(policy())?,
    )?;
    let mut cache = ReciprocalJacobianCache::new();
    cache.get_or_derive(&mut prepared.case.cas, &key, &mut Budget::new(policy())?)?;
    let original = &prepared.frame.entries()[0];
    let changed = EntryMeaning::new(
        original.descriptor().clone(),
        nrz_bindings::ReferenceDefinition::new(
            "alternate reference",
            original.descriptor(),
            nrz_bindings::Scale::Exact(nrz_bindings::readings::algebra::Rational::parse(
                "1/40",
                &mut Budget::new(policy())?,
            )?),
        )?,
        original.origin().cloned(),
        &mut Budget::new(policy())?,
    )?;
    assert_eq!(changed.descriptor(), original.descriptor());
    assert_ne!(changed.reference(), original.reference());
    assert_eq!(changed.origin(), original.origin());
    let changed_frame = CoordinateNormalization::new(
        &mut prepared.case.cas,
        prepared.frame.context(),
        &[changed, prepared.frame.entries()[1].clone()],
        &mut Budget::new(policy())?,
    )?;
    let changed_recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &changed_frame,
        prepared.definition,
        &mut Budget::new(policy())?,
    )?;
    let changed_key = ReciprocalJacobianKey::new(
        &mut prepared.case.cas,
        &changed_recipe,
        &[],
        &mut Budget::new(policy())?,
    )?;
    assert_eq!(key.native().as_bytes(), changed_key.native().as_bytes());
    assert_eq!(
        recipe.reuse_key().as_bytes(),
        changed_recipe.reuse_key().as_bytes()
    );
    let selected = cache.get_or_derive(
        &mut prepared.case.cas,
        &changed_key,
        &mut Budget::new(policy())?,
    )?;
    assert_eq!(cache.len(), 2);
    assert_ne!(
        selected.definition().frame().entries()[0],
        recipe.frame().entries()[0]
    );

    Ok(())
}

/// One exact operator key serves repeated uses without graph growth or proof reconstruction.
/// A cold miss and an authenticated hit each pay for the requested key.
/// ´test:integration:reciprocal-source-jacobian-reuses-original-graph´
#[test]
fn reciprocal_source_jacobian_reuses_original_graph() -> TestResult {
    let mut prepared = plan_with_policy(policy(), false)?;
    let mut budget = Budget::new(policy())?;
    budget.work(17, Location::new("earlier symbolic construction"))?;
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition,
        &mut budget,
    )?;
    let built = budget.usage();
    let key = ReciprocalJacobianKey::new(&mut prepared.case.cas, &recipe, &[], &mut budget)?;
    assert_eq!(key.usage().before, built);
    assert_eq!(key.positions(), [0, 1]);
    assert_eq!(key.native().original(), recipe.original().expression());
    let mut cache = ReciprocalJacobianCache::new();
    let prior = budget.usage();
    let first = cache.get_or_derive(&mut prepared.case.cas, &key, &mut budget)?;
    let mut expected_prior = prior;
    expected_prior.work += 4_098;
    assert_eq!(first.usage().before, expected_prior);
    assert_eq!(first.usage().after, budget.usage());
    assert!(first.native().witness().is_discharged());
    assert!(
        first
            .native()
            .representation()
            .ok_or("original representation")?
            .is_discharged()
    );
    let Statement::Jacobian { variables, .. } = &first.native().witness().judgment().statement
    else {
        return Err("source derivative statement".into());
    };
    assert_eq!(variables, &["L", "C"]);
    let counts = prepared.case.cas.counts();
    let repeated = cache.get_or_derive(&mut prepared.case.cas, &key, &mut budget)?;
    assert!(std::ptr::eq(first.native(), repeated.native()));
    assert_eq!(cache.len(), 1);
    assert_eq!(prepared.case.cas.counts(), counts);
    assert_eq!(
        (
            built.work,
            key.usage().after.work - built.work,
            first.usage().after.work - prior.work,
            budget.usage().work - first.usage().after.work,
            first.retained_payload_bytes()
        ),
        (803_339, 303_275, 4_791_817, 4_098, 99_458)
    );
    Ok(())
}

/// Fixed declarations remain original positive denominators and introduce no derivative column.
/// Both fixed derivative requests are charged by their own keys.
/// ´test:integration:reciprocal-source-jacobian-keeps-fixed-input-domains´
#[test]
fn reciprocal_source_jacobian_keeps_fixed_input_domains() -> TestResult {
    fixed_input_domains_with_limit(7_993_807)?;
    assert!(matches!(
        fixed_input_domains_with_limit(7_993_806),
        Err(error) if format!("{error:?}").contains("Exhausted")
            && format!("{error:?}").contains("Work")
    ));
    Ok(())
}

fn fixed_input_domains_with_limit(work: u64) -> TestResult {
    let limits = Limits {
        work,
        replay_work: work,
        ..Limits::default()
    };
    let mut prepared = plan_with_policy(limits.clone(), false)?;
    let mut budget = Budget::new(limits)?;
    let mut costs = Vec::new();
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition.clone(),
        &mut budget,
    )?;
    let mut cache = ReciprocalJacobianCache::new();
    for fixed in [vec!["C".into()], vec!["L".into(), "C".into()]] {
        let before = budget.usage().work;
        let key = ReciprocalJacobianKey::new(&mut prepared.case.cas, &recipe, &fixed, &mut budget)?;
        let derivative = cache.get_or_derive(&mut prepared.case.cas, &key, &mut budget)?;
        costs.push(budget.usage().work - before);
        assert_eq!(key.positions().len(), 2 - fixed.len());
        assert_eq!(derivative.definition().inputs(), recipe.inputs());
        assert_eq!(derivative.key().native().coordinates().fixed, fixed);
        assert!(
            derivative
                .native()
                .representation()
                .ok_or("fixed original")?
                .is_discharged()
        );
    }
    assert_eq!(cache.len(), 2);
    for fixed in [vec!["absent".into()], vec!["L".into(), "L".into()]] {
        assert!(
            ReciprocalJacobianKey::new(&mut prepared.case.cas, &recipe, &fixed, &mut budget)
                .is_err()
        );
    }
    let mut foreign = plan_with_policy(policy(), false)?;
    let key = ReciprocalJacobianKey::new(&mut prepared.case.cas, &recipe, &[], &mut budget)?;
    assert!(
        cache
            .get_or_derive(&mut foreign.case.cas, &key, &mut budget)
            .is_err()
    );
    assert_eq!(cache.len(), 2);
    assert_eq!(
        (costs, budget.usage().work),
        (vec![3_807_867, 2_881_592], 7_993_807)
    );
    Ok(())
}

/// Complete construction, derivation and reuse consume one allowance across requests and retries.
/// The complete caller ledger includes request-key charges for misses and reuse.
/// ´test:integration:reciprocal-source-jacobian-cumulative-boundary´
#[test]
fn reciprocal_source_jacobian_cumulative_boundary() -> TestResult {
    let mut measured = Budget::new(policy())?;
    pipeline(&mut measured)?;
    let required = measured.usage().work;
    assert_eq!(required, 5_902_529);
    for ceiling in [required, required - 1] {
        let mut budget = Budget::new(Limits {
            work: ceiling,
            ..policy()
        })?;
        let result = pipeline(&mut budget);
        assert_eq!(result.is_ok(), ceiling == required, "{result:?}");
        if result.is_err() {
            let spent = budget.usage();
            assert!(pipeline(&mut budget).is_err());
            assert!(budget.usage().work >= spent.work);
        }
    }
    Ok(())
}

/// Original fixture setup is independent; every admitted recipe and derivative shares the supplied ledger.
fn pipeline(budget: &mut Budget) -> TestResult {
    let mut prepared = plan_with_policy(policy(), false)?;
    budget.work(17, Location::new("previous operation"))?;
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition,
        budget,
    )?;
    let key = ReciprocalJacobianKey::new(&mut prepared.case.cas, &recipe, &[], budget)?;
    let mut cache = ReciprocalJacobianCache::new();
    cache.get_or_derive(&mut prepared.case.cas, &key, budget)?;
    cache.get_or_derive(&mut prepared.case.cas, &key, budget)?;
    Ok(())
}

/// Exact measured recipe, key, native derivative and one cache hit, including 17 prior Work.
fn policy() -> Limits {
    Limits {
        work: 5_902_529,
        replay_work: 5_902_529,
        ..Limits::default()
    }
}

/// Exported representation and derivative witnesses replay independently under one explicit audit ledger.
/// Representation replay: current operation Work 693,921 +54 retained counts
/// +8 first-kind insertions +70 identity insertions +70 admissions = 694,123.
/// Derivative replay: current operation Work 943,128 +166 +8 +182 +182 = 943,666. Wire lengths
/// remain 1,981 and 3,796 bytes.
/// ´test:integration:reciprocal-source-jacobian-fresh-witness-costs´
#[test]
fn reciprocal_source_jacobian_fresh_witness_costs() -> TestResult {
    let mut prepared = plan_with_policy(policy(), false)?;
    let mut budget = Budget::new(policy())?;
    let recipe = PositiveReciprocalMap::prove(
        &mut prepared.case.cas,
        &prepared.frame,
        prepared.definition,
        &mut budget,
    )?;
    let key = ReciprocalJacobianKey::new(&mut prepared.case.cas, &recipe, &[], &mut budget)?;
    let mut cache = ReciprocalJacobianCache::new();
    let value = cache.get_or_derive(&mut prepared.case.cas, &key, &mut budget)?;
    let mut audit = Budget::new(policy())?;
    let mut costs = Vec::new();
    for witness in value
        .native()
        .representation()
        .into_iter()
        .chain(std::iter::once(value.native().witness()))
    {
        let bytes = prepared.case.cas.export_witness(witness, &mut audit)?;
        let mut receiver = nrz_bindings::readings::algebra::Cas::new(policy())?;
        let before = audit.usage();
        let checked = receiver.inspect(&bytes, &mut audit)?;
        let cost = audit.usage().work - before.work;
        assert!(checked.is_discharged());
        let expected = prepared.case.cas.witness_reuse_key(witness, &mut audit)?;
        let actual = receiver.witness_reuse_key(&checked, &mut audit)?;
        assert_eq!(expected.as_bytes(), actual.as_bytes());
        costs.push((bytes.len(), cost));
    }
    assert_eq!(costs, vec![(1_981, 694_131), (3_796, 943_674)]);
    Ok(())
}
