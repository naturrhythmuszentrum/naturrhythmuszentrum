// SPDX-License-Identifier: AGPL-3.0-only
//! Literal caller ceilings retain consumed prefixes and atomic refusal before the connected commit.

use super::{Prepared, TestResult, inputs, prepared, prepared_with_budget, publication, shared};
use nrz_bindings::{
    Budget, Limits,
    readings::algebra::{FaultKind, Location, limits::BudgetKind},
};
use nrz_matrix::SpectralError;
use nrz_scalar::{ArithmeticContext, Scalar};

/// Cold preparation starts after the original physical law, and shares one ledger through publication.
/// ´test:integration:lc-angular-frequency-cold-warm-work-boundaries´
#[test]
fn lc_angular_frequency_cold_warm_work_boundaries() -> TestResult {
    let prepared = prepared()?;
    pipeline_boundaries::<f32>(&prepared)?;
    pipeline_boundaries::<f64>(&prepared)
}

fn pipeline_boundaries<P: Scalar + 'static>(prepared: &Prepared) -> TestResult {
    for (cold, required) in [(true, 3_201_679), (false, 129_596)] {
        for (available, prior, success, consumed) in [
            (required, 0, true, required),
            (required - 1, 0, false, required - 1),
            (required, 1, false, required),
        ] {
            let mut budget = limited(0, available)?;
            budget.work(prior, Location::new("prior angular-frequency owner"))?;
            let result = if cold {
                prepared_with_budget(&mut budget).and_then(|fresh| run::<P>(&fresh, &mut budget))
            } else {
                run::<P>(prepared, &mut budget)
            };
            assert_eq!(
                result.is_ok(),
                success,
                "{:?} cold={cold}, available={available}, prior={prior}: {result:?}",
                P::PRECISION
            );
            assert_eq!(budget.usage().work, consumed);
        }
    }
    Ok(())
}

/// Reused angular roots debit two proposed identities even after unrelated groups are retained.
/// ´test:integration:lc-angular-frequency-freshness-work-is-local´
#[test]
fn lc_angular_frequency_freshness_work_is_local() -> TestResult {
    let prepared = prepared()?;
    let context = ArithmeticContext::new()?;
    for unrelated in [false, true] {
        let mut setup = shared::policy()?;
        let mut case = inputs::nominal::<f64>(&prepared.fixture, &prepared.derivative, &mut setup)?;
        let plan = publication(&prepared, &case, &mut setup)?;
        crate::spectral_testing::unrelated_readings::<f64>(&mut case.heap, unrelated)?;
        case.heap
            .publish_lc_angular_frequency(&plan, &context, &mut setup)?;
        for (limit, identity) in [(2, true), (1, false)] {
            let mut budget = limited(0, limit)?;
            let result = case
                .heap
                .publish_lc_angular_frequency(&plan, &context, &mut budget);
            if identity {
                assert!(
                    matches!(&result, Err(SpectralError::Identity)),
                    "unrelated={unrelated}, limit={limit}: {result:?}"
                );
                assert_eq!(budget.usage().work, 2);
            } else {
                let exhausted = matches!(
                    &result,
                    Err(SpectralError::Exact(fault))
                        if matches!(
                            &fault.kind,
                            FaultKind::Exhausted {
                                budget: BudgetKind::Work,
                                ..
                            }
                        )
                );
                assert!(
                    exhausted,
                    "unrelated={unrelated}, limit={limit}: {result:?}"
                );
                assert_eq!(budget.usage().work, 0);
            }
        }
    }
    Ok(())
}

/// Final Work failure occurs after the numerical result; byte preflights retain their own prefixes.
/// ´test:integration:lc-angular-frequency-atomic-publication-boundaries´
#[test]
fn lc_angular_frequency_atomic_publication_boundaries() -> TestResult {
    let prepared = prepared()?;
    publication_boundaries::<f32>(&prepared, [275_765, 132_244])?;
    publication_boundaries::<f64>(&prepared, [276_037, 132_344])
}

fn publication_boundaries<P: Scalar + 'static>(prepared: &Prepared, bytes: [u64; 2]) -> TestResult {
    for (kind, required, prefix) in [(0, 1_915, 1_914), (1, bytes[0], 360), (2, bytes[1], 2)] {
        for (available, success) in [(required, true), (required - 1, false)] {
            publication_attempt::<P>(
                prepared,
                kind,
                available,
                0,
                success,
                if success { 1_915 } else { prefix },
            )?;
        }
    }
    publication_attempt::<P>(prepared, 0, 1_915, 1, false, 1_915)
}

fn publication_attempt<P: Scalar + 'static>(
    prepared: &Prepared,
    kind: usize,
    available: u64,
    prior: u64,
    success: bool,
    consumed: u64,
) -> TestResult {
    let mut setup = shared::policy()?;
    let mut case = inputs::nominal::<P>(&prepared.fixture, &prepared.derivative, &mut setup)?;
    let plan = publication(prepared, &case, &mut setup)?;
    let context = ArithmeticContext::new()?;
    let before = case.heap.provenance_usage();
    let original = case
        .original
        .iter()
        .map(|reading| case.heap.reading_entries(reading))
        .collect::<Result<Vec<_>, _>>()?;
    let mut budget = limited(kind, available)?;
    budget.work(prior, Location::new("prior angular-frequency publication"))?;
    let result = case
        .heap
        .publish_lc_angular_frequency(&plan, &context, &mut budget);
    assert_eq!(
        result.is_ok(),
        success,
        "{:?} resource={kind}, available={available}, prior={prior}: {result:?}",
        P::PRECISION
    );
    assert_eq!(budget.usage().work, consumed);
    let output = if let Ok(output) = result {
        output
    } else {
        assert_eq!(case.heap.provenance_usage(), before);
        for (reading, expected) in case.original.iter().zip(original) {
            assert_eq!(case.heap.reading_entries(reading)?, expected);
        }
        case.heap.compact()?;
        // The same symbols and heap remain available, proving that no prefix was published.
        case.heap
            .publish_lc_angular_frequency(&plan, &context, &mut shared::policy()?)?
    };
    assert_eq!(output.readings().bindings().len(), 2);
    assert_eq!(output.readings().bindings()[0].companions().len(), 3);
    assert_eq!(
        case.heap
            .reading_entries(&output.readings().bindings()[0])?,
        vec![output.value(&case.heap, &context)?.center]
    );
    output.covariance(&case.heap, &context)?;
    Ok(())
}

fn run<P: Scalar + 'static>(prepared: &Prepared, budget: &mut Budget) -> TestResult {
    let mut case = inputs::nominal::<P>(&prepared.fixture, &prepared.derivative, budget)?;
    let plan = publication(prepared, &case, budget)?;
    case.heap
        .publish_lc_angular_frequency(&plan, &ArithmeticContext::new()?, budget)?;
    Ok(())
}

fn limited(kind: usize, limit: u64) -> TestResult<Budget> {
    let defaults = shared::policy()?.limits().clone();
    let limits = match kind {
        0 => Limits {
            work: limit,
            ..defaults
        },
        1 => Limits {
            staged_payload_bytes: limit,
            ..defaults
        },
        _ => Limits {
            output_bytes: limit,
            ..defaults
        },
    };
    Ok(Budget::new(limits)?)
}
