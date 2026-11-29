// SPDX-License-Identifier: AGPL-3.0-only
//! Literal child and parent ceilings preserve prior spend and atomic output on refusal.

use super::{TestResult, fixture, ledger, pi};
use nrz_bindings::{
    Budget, Limits, LimitsOverride, Scale,
    readings::algebra::{Location, Rational},
};
use nrz_matrix::{CoordinateError, Heap, HeapLimits, PiCoordinateContract, ReadingBinding};
use nrz_scalar::{ArithmeticContext, Scalar};

/// Both formats pin cold graph owners and independent live consumer schedules.
/// ´test:integration:pi-live-coordinate-owner-boundaries´
#[test]
fn pi_live_coordinate_owner_boundaries() -> TestResult {
    let plan = fixture::plan()?;
    boundaries::<f32>(
        &plan,
        [216_805, 31_803, 5401],
        [103_575, 81_108],
        [118_776, 368],
        [81_780, 81_748, 82_244],
        [82_396, 82_388, 82_860],
        [216_805, 30_174, 38_412],
    )?;
    boundaries::<f64>(
        &plan,
        [216_805, 31_803, 5401],
        [103_575, 81_108],
        [118_936, 496],
        [82_084, 81_932, 82_708],
        [82_860, 82_756, 83_484],
        [216_805, 30_174, 38_412],
    )
}

/// The affine origin changes exact owner payload while numerical arrays keep their original schedule.
/// ´test:integration:pi-live-coordinate-point-owner-boundaries´
#[test]
fn pi_live_coordinate_point_owner_boundaries() -> TestResult {
    let plan = super::point::point_plan()?;
    boundaries::<f32>(
        &plan,
        [306_303, 34_636, 5979],
        [107_572, 83_533],
        [124_612, 368],
        [84_205, 84_173, 84_669],
        [84_821, 84_813, 85_285],
        [306_303, 33_017, 42_118],
    )?;
    boundaries::<f64>(
        &plan,
        [306_303, 34_636, 5979],
        [107_572, 83_533],
        [124_772, 496],
        [84_509, 84_357, 85_133],
        [85_285, 85_181, 85_909],
        [306_303, 33_017, 42_118],
    )
}

/// Authentication and exact coefficients are cold owners; subsequent consumers share the same arrays.
fn boundaries<P: Scalar + 'static>(
    plan: &super::state_fixture::Plan,
    exact: [u64; 3],
    evidence: [u64; 2],
    certificate: [u64; 2],
    normalization: [u64; 3],
    restoration: [u64; 3],
    failed_work: [u64; 3],
) -> TestResult {
    let context = ArithmeticContext::new()?;
    let circle = pi::<P>(&context, &mut ledger()?)?;
    boundary(
        |policy, budget| {
            let contract = PiCoordinateContract::new(
                &plan.graph,
                &plan.contract,
                &circle,
                policy,
                &context,
                budget,
            )?;
            assert_eq!(contract.owned_bytes(), certificate[1]);
            Ok(())
        },
        exact,
        [exact[0] + 1, certificate[0], certificate[1]],
        [failed_work, [failed_work[0], 1, 1]],
    )?;
    let contract = PiCoordinateContract::new(
        &plan.graph,
        &plan.contract,
        &circle,
        &policy(exact),
        &context,
        &mut ledger()?,
    )?;
    let (heap, source) = fixture::imported::<P>(plan)?;
    let normalize = [3248, normalization[0], normalization[1]];
    boundary(
        |policy, budget| {
            heap.normalize_certified_reading(&source, &contract, policy, &context, budget)?;
            Ok(())
        },
        normalize,
        [3249, normalization[2], normalization[1]],
        [[3201, 3105, 3249], [3201, 1, 1]],
    )?;
    let normalized = heap.normalize_certified_reading(
        &source,
        &contract,
        &policy(normalize),
        &context,
        &mut ledger()?,
    )?;
    boundary(
        |policy, budget| {
            heap.restore_certified_reading(&normalized, &contract, policy, &context, budget)?;
            Ok(())
        },
        [177, restoration[0], restoration[1]],
        [178, restoration[2], restoration[1]],
        [[130, 34, 178], [130, 1, 1]],
    )?;
    assert_eq!(
        plan.contract.normalization().retained_payload_bytes()
            + plan.contract.restoration().retained_payload_bytes(),
        evidence[1]
    );
    let mut authentication = ledger()?;
    for image in [plan.contract.normalization(), plan.contract.restoration()] {
        plan.graph
            .validate_reuse_key(image.reuse_key(), &mut authentication)?;
    }
    assert_eq!(authentication.usage().work, evidence[0]);
    Ok(())
}

/// Every resource has exactly one successful literal boundary and one failure immediately below it.
fn boundary(
    mut attempt: impl FnMut(&LimitsOverride, &mut Budget) -> TestResult,
    child: [u64; 3],
    parent: [u64; 3],
    failed_work: [[u64; 3]; 2],
) -> TestResult {
    let mut cumulative = parent;
    cumulative[0] += 17;
    let mut budget = prior(cumulative)?;
    attempt(&policy(child), &mut budget)?;
    assert_eq!(budget.usage().work, cumulative[0]);
    for (owner, receipts) in failed_work.into_iter().enumerate() {
        for (resource, spent) in receipts.into_iter().enumerate() {
            let mut child_limit = child;
            let mut parent_limit = cumulative;
            if owner == 0 {
                child_limit[resource] -= 1;
            } else {
                parent_limit[resource] -= 1;
            }
            let mut budget = prior(parent_limit)?;
            let before = budget.usage();
            assert!(
                attempt(&policy(child_limit), &mut budget).is_err(),
                "owner {owner}, resource {resource}, child {child:?}, parent {parent:?}"
            );
            assert_eq!(
                budget.usage().work,
                before.work + spent,
                "owner {owner}, resource {resource}"
            );
        }
    }
    Ok(())
}

/// Resolve literal explicit allowances without changing any production default.
fn policy(profile: [u64; 3]) -> LimitsOverride {
    LimitsOverride {
        work: Some(profile[0]),
        staged_payload_bytes: Some(profile[1]),
        output_bytes: Some(profile[2]),
        ..LimitsOverride::default()
    }
}

/// A nonzero caller prefix exposes accidental commits on every failed child attempt.
fn prior(profile: [u64; 3]) -> TestResult<Budget> {
    let mut budget = Budget::new(Limits::default().resolve(&policy(profile))?)?;
    budget.work(17, Location::new("prior live coordinate caller"))?;
    Ok(budget)
}

/// Constructor identity and both parent byte ceilings spend one entry unit per funded retry.
/// ´test:integration:pi-live-coordinate-constructor-retry-ledger´
#[test]
fn pi_live_coordinate_constructor_retry_ledger() -> TestResult {
    let plan = fixture::plan()?;
    let context = ArithmeticContext::new()?;
    let circle = pi::<f32>(&context, &mut ledger()?)?;
    let rational = fixture::with_scale(Scale::Exact(Rational::parse("1", &mut ledger()?)?))?;
    for (case, graph, original, parent) in [
        (0, &rational.graph, &rational.contract, [19, 118_776, 368]),
        (1, &plan.graph, &plan.contract, [19, 118_775, 368]),
        (2, &plan.graph, &plan.contract, [19, 118_776, 367]),
    ] {
        let mut budget = prior(parent)?;
        for expected in [18, 19] {
            let result = PiCoordinateContract::new(
                graph,
                original,
                &circle,
                &policy([216_805, 31_803, 5401]),
                &context,
                &mut budget,
            );
            if case == 0 {
                assert!(matches!(result, Err(CoordinateError::Identity)));
            } else {
                assert!(matches!(result, Err(CoordinateError::Exact(_))));
            }
            assert_eq!(budget.usage().work, expected, "case {case}");
        }
        let result = PiCoordinateContract::new(
            graph,
            original,
            &circle,
            &policy([216_805, 31_803, 5401]),
            &context,
            &mut budget,
        );
        assert!(matches!(result, Err(CoordinateError::Exact(_))));
        assert_eq!(budget.usage().work, 19, "case {case}");
    }
    Ok(())
}

/// Repeated consumers pay only their live schedule while both coefficient arrays stay shared.
/// ´test:integration:pi-live-coordinate-cumulative-reuse-boundary´
#[test]
fn pi_live_coordinate_cumulative_reuse_boundary() -> TestResult {
    cumulative::<f32>()?;
    cumulative::<f64>()
}

/// One cold admission, two normalizations and one restoration retain every earlier Work charge.
fn cumulative<P: Scalar + 'static>() -> TestResult {
    let plan = fixture::plan()?;
    let context = ArithmeticContext::new()?;
    let circle = pi::<P>(&context, &mut ledger()?)?;
    for limit in [223_499, 223_498] {
        let mut budget = prior([limit, 118_936, 82_756])?;
        let contract = PiCoordinateContract::new(
            &plan.graph,
            &plan.contract,
            &circle,
            &policy([216_805, 31_803, 5401]),
            &context,
            &mut budget,
        )?;
        let (heap, source) = fixture::imported::<P>(&plan)?;
        let normalized = heap.normalize_certified_reading(
            &source,
            &contract,
            &fixture::execution(),
            &context,
            &mut budget,
        )?;
        let warm = heap.normalize_certified_reading(
            &source,
            &contract,
            &fixture::execution(),
            &context,
            &mut budget,
        )?;
        assert!(std::ptr::eq(
            normalized.coefficients().as_ptr(),
            warm.coefficients().as_ptr()
        ));
        assert_eq!(budget.usage().work, 223_321);
        let before = budget.usage();
        let result = heap.restore_certified_reading(
            &normalized,
            &contract,
            &fixture::execution(),
            &context,
            &mut budget,
        );
        if limit == 223_499 {
            result?;
            assert_eq!(budget.usage().work, limit);
        } else {
            assert!(result.is_err());
            let mut expected = before;
            expected.work += 130;
            assert_eq!(budget.usage(), expected);
        }
    }
    Ok(())
}

/// Entry debits bound zero-spend refusals and transfer bounds positive-spend retries.
/// ´test:integration:pi-live-coordinate-retry-ledger´
#[test]
fn pi_live_coordinate_retry_ledger() -> TestResult {
    let plan = fixture::plan()?;
    let context = ArithmeticContext::new()?;
    let circle = pi::<f32>(&context, &mut ledger()?)?;
    let contract = PiCoordinateContract::new(
        &plan.graph,
        &plan.contract,
        &circle,
        &policy([216_805, 31_803, 5401]),
        &context,
        &mut ledger()?,
    )?;
    let (heap, source) = fixture::imported::<f32>(&plan)?;
    let mut positive = prior([17 + 2 * 3201, 82_244, 81_748])?;
    for attempt in 1..=2 {
        let result = heap.normalize_certified_reading(
            &source,
            &contract,
            &policy([3247, 81_780, 81_748]),
            &context,
            &mut positive,
        );
        assert!(matches!(result, Err(CoordinateError::Exact(_))));
        assert_eq!(positive.usage().work, 17 + attempt * 3201);
    }
    let result = heap.normalize_certified_reading(
        &source,
        &contract,
        &fixture::execution(),
        &context,
        &mut positive,
    );
    assert!(matches!(result, Err(CoordinateError::Exact(_))));
    assert_eq!(positive.usage().work, 17 + 2 * 3201);
    early_refusals(&heap, &source, &contract, &context)
}

/// Identity, live storage and parent capacity refusals still consume their entry event.
fn early_refusals(
    heap: &Heap,
    source: &ReadingBinding<f32>,
    contract: &PiCoordinateContract<f32>,
    context: &ArithmeticContext,
) -> TestResult {
    let foreign_plan = fixture::plan()?;
    let (_, foreign_source) = fixture::imported::<f32>(&foreign_plan)?;
    let mut early = prior([19, 81_780, 81_748])?;
    for expected in [18, 19] {
        let result = heap.normalize_certified_reading(
            &foreign_source,
            contract,
            &fixture::execution(),
            context,
            &mut early,
        );
        assert!(matches!(result, Err(CoordinateError::Identity)));
        assert_eq!(early.usage().work, expected);
    }
    let result = heap.normalize_certified_reading(
        &foreign_source,
        contract,
        &fixture::execution(),
        context,
        &mut early,
    );
    assert!(matches!(result, Err(CoordinateError::Exact(_))));
    assert_eq!(early.usage().work, 19);

    let empty = Heap::new(HeapLimits::default())?;
    let mut prelocal = prior([18, 82_244, 81_748])?;
    let result = empty.normalize_certified_reading(
        source,
        contract,
        &fixture::execution(),
        context,
        &mut prelocal,
    );
    assert!(matches!(result, Err(CoordinateError::Live(_))));
    assert_eq!(prelocal.usage().work, 18);

    let mut storage = prior([17 + 3249, 82_243, 81_748])?;
    let before = storage.usage().work;
    let result = heap.normalize_certified_reading(
        source,
        contract,
        &policy([3248, 81_780, 81_748]),
        context,
        &mut storage,
    );
    assert!(matches!(result, Err(CoordinateError::Exact(_))));
    assert_eq!(storage.usage().work - before, 1);

    let normalized = heap.normalize_certified_reading(
        source,
        contract,
        &fixture::execution(),
        context,
        &mut ledger()?,
    )?;
    let restored = heap.restore_certified_reading(
        &normalized,
        contract,
        &fixture::execution(),
        context,
        &mut ledger()?,
    )?;
    let foreign_pi = pi::<f32>(context, &mut ledger()?)?;
    let foreign_contract = PiCoordinateContract::new(
        &foreign_plan.graph,
        &foreign_plan.contract,
        &foreign_pi,
        &policy([216_805, 31_803, 5401]),
        context,
        &mut ledger()?,
    )?;
    let mut foreign_restore = prior([19, 82_396, 82_388])?;
    for expected in [18, 19] {
        let result = heap.restore_certified_reading(
            &normalized,
            &foreign_contract,
            &fixture::execution(),
            context,
            &mut foreign_restore,
        );
        assert!(matches!(result, Err(CoordinateError::Identity)));
        assert_eq!(foreign_restore.usage().work, expected);
    }
    let result = heap.restore_certified_reading(
        &normalized,
        &foreign_contract,
        &fixture::execution(),
        context,
        &mut foreign_restore,
    );
    assert!(matches!(result, Err(CoordinateError::Exact(_))));
    assert_eq!(foreign_restore.usage().work, 19);
    let mut identity = prior([18, 82_396, 82_388])?;
    let result = heap.restore_certified_reading(
        &restored,
        contract,
        &fixture::execution(),
        context,
        &mut identity,
    );
    assert!(matches!(result, Err(CoordinateError::Identity)));
    assert_eq!(identity.usage().work, 18);
    Ok(())
}
