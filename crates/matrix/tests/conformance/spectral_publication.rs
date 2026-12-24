// SPDX-License-Identifier: AGPL-3.0-only
//! Publication boundaries retain earlier charges and leave no partially published root family.

use crate::spectral_testing::{Fixture, TestResult, ledger};
use nrz_bindings::{
    Budget, Limits,
    readings::algebra::{FaultKind, Location, limits::BudgetKind},
};
use nrz_matrix::{Heap, LcSpectralPublication, SpectralError};
use nrz_scalar::ArithmeticContext;
type Case = (Heap, LcSpectralPublication<f64>);

fn setup(fixture: &Fixture) -> TestResult<Case> {
    let (heap, inputs) = fixture.import([[1.0_f64, 0.125, 0.0]; 2])?;
    let spectrum = fixture.plan(inputs, &mut ledger()?)?;
    let publication = fixture.publication(spectrum, &mut ledger()?)?;
    Ok((heap, publication))
}

/// N succeeds and N-1 refuses without publishing any root or component, even on a retry.
/// ´test:integration:lc-spectral-publication-work-is-atomic´
#[test]
fn lc_spectral_publication_work_is_atomic() -> TestResult {
    let fixture = Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    let context = ArithmeticContext::new()?;
    let (mut heap, publication) = setup(&fixture)?;
    let mut measured = ledger()?;
    measured.work(17, Location::new("earlier publication work"))?;
    heap.publish_lc_spectrum(&publication, &context, &mut measured)?;
    let required = measured.usage().work;
    for work in [required, required - 1] {
        let (mut heap, publication) = setup(&fixture)?;
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("earlier publication work"))?;
        let result = heap.publish_lc_spectrum(&publication, &context, &mut budget);
        assert_eq!(result.is_ok(), work == required, "{result:?}");
        if result.is_err() {
            let spent = budget.usage().work;
            assert!(
                heap.publish_lc_spectrum(&publication, &context, &mut budget)
                    .is_err()
            );
            assert!(budget.usage().work >= spent);
            let published = heap.publish_lc_spectrum(&publication, &context, &mut ledger()?)?;
            assert_eq!(published.readings().bindings().len(), 6);
        }
    }
    Ok(())
}

/// Reused output identity pays one proposed-root unit regardless of unrelated retained readings.
/// ´test:integration:lc-spectral-freshness-work-is-local´
#[test]
fn lc_spectral_freshness_work_is_local() -> TestResult {
    let fixture = Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    let context = ArithmeticContext::new()?;
    for unrelated in [false, true] {
        let (mut heap, publication) = setup(&fixture)?;
        crate::spectral_testing::unrelated_readings::<f64>(&mut heap, unrelated)?;
        heap.publish_lc_spectrum(&publication, &context, &mut ledger()?)?;
        for (limit, expected) in [(1, true), (0, false)] {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            let result = heap.publish_lc_spectrum(&publication, &context, &mut budget);
            if expected {
                assert!(
                    matches!(&result, Err(SpectralError::Identity)),
                    "unrelated={unrelated}, limit={limit}: {result:?}"
                );
                assert_eq!(budget.usage().work, 1);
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

/// Staged and output limits distinguish publication plans from execution and retain caller payload.
/// ´test:integration:lc-spectral-publication-payload-boundaries´
#[test]
fn lc_spectral_publication_payload_boundaries() -> TestResult {
    let fixture = Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    for (kind, requirements) in [
        (BudgetKind::StagedPayloadBytes, [503_608, 1_010_264]),
        (BudgetKind::OutputBytes, [503_608, 505_456]),
    ] {
        for (planning, required) in [true, false].into_iter().zip(requirements) {
            assert!(attempt(&fixture, kind, required, 0, planning)?);
            assert!(!attempt(&fixture, kind, required - 1, 0, planning)?);
            if kind == BudgetKind::StagedPayloadBytes {
                assert!(attempt(&fixture, kind, required + 23, 23, planning)?);
                assert!(!attempt(&fixture, kind, required + 22, 23, planning)?);
            }
        }
    }
    Ok(())
}

fn attempt(
    fixture: &Fixture,
    kind: BudgetKind,
    limit: u64,
    retained: u64,
    planning: bool,
) -> TestResult<bool> {
    let mut limits = Limits::default();
    match kind {
        BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = limit,
        _ => limits.output_bytes = limit,
    }
    let mut budget = Budget::new(limits)?;
    let (mut heap, inputs) = fixture.import([[1.0_f64, 0.125, 0.0]; 2])?;
    let spectrum = fixture.plan(inputs, &mut ledger()?)?;
    let context = ArithmeticContext::new()?;
    Ok(budget
        .with_retained_payload(
            retained,
            Location::new("caller retained output metadata"),
            |budget| {
                if planning {
                    fixture.publication(spectrum, budget).map(|_| ())
                } else {
                    let publication = fixture.publication(spectrum, &mut ledger()?)?;
                    heap.publish_lc_spectrum(&publication, &context, budget)?;
                    Ok(())
                }
            },
        )
        .is_ok())
}

/// Complete-header closure grows only when output declarations belong to the physical header.
/// ´test:integration:lc-spectral-construction-phase-boundaries´
#[test]
fn lc_spectral_construction_phase_boundaries() -> TestResult {
    use crate::spectral_testing::construction;
    let expected = [
        [102_986, 95_458, 122_122, 335_855, 0, 4_945, 656_421],
        [33_439, 91_512, 118_176, 247_070, 54_245, 2_972, 544_442],
        [33_439, 91_512, 118_176, 247_070, 54_245, 2_972, 544_442],
    ];
    for (mode, row) in expected.into_iter().enumerate() {
        assert_eq!(construction(mode, [Limits::default().work; 5])?, row);
    }
    for phase in 0..5 {
        let required = expected[1][phase];
        for limit in [required, required - 1] {
            let mut limits = [Limits::default().work; 5];
            limits[phase] = limit;
            assert_eq!(construction(1, limits).is_ok(), limit == required);
        }
    }
    Ok(())
}

/// The complete output definition preserves earlier Work and staged bytes at exact boundaries.
/// ´test:integration:lc-spectral-result-definition-boundaries´
#[test]
fn lc_spectral_result_definition_boundaries() -> TestResult {
    use nrz_bindings::readings::LcSpectralResultDefinition;
    let fixture = Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    let outputs = fixture.outputs.as_ref().ok_or("outputs")?;
    let definition = &outputs.definition;
    let required = outputs.definition_work;
    let bytes = definition.retained_payload_bytes();
    for (kind, need, prior) in [
        (BudgetKind::Work, required, 17),
        (BudgetKind::StagedPayloadBytes, bytes, 23),
        (BudgetKind::OutputBytes, bytes, 0),
    ] {
        for limit in [need + prior, need + prior - 1] {
            let mut limits = Limits::default();
            match kind {
                BudgetKind::Work => limits.work = limit,
                BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = limit,
                _ => limits.output_bytes = limit,
            }
            let mut budget = Budget::new(limits)?;
            if kind == BudgetKind::Work {
                budget.work(prior, Location::new("earlier definition work"))?;
            }
            let retained = if kind == BudgetKind::StagedPayloadBytes {
                prior
            } else {
                0
            };
            let result = budget.with_retained_payload(
                retained,
                Location::new("retained definition"),
                |budget| {
                    LcSpectralResultDefinition::new(
                        &fixture.graph,
                        fixture.law.clone(),
                        definition.outputs().clone(),
                        definition.components().clone(),
                        budget,
                    )
                },
            );
            assert_eq!(result.is_ok(), limit == need + prior, "{result:?}");
        }
    }
    Ok(())
}

/// Separate physical and output declarations retain their cumulative exact Work boundaries.
/// ´test:integration:lc-spectral-complete-construction-work-boundaries´
#[test]
fn lc_spectral_complete_construction_work_boundaries() {
    for (phase, required) in [490_197, 502_688].into_iter().enumerate() {
        for work in [required, required - 1] {
            let mut limits = [Limits::default().work; 2];
            limits[phase] = work;
            assert_eq!(
                Fixture::with_construction_limits(limits).is_ok(),
                work == required
            );
        }
    }
}

/// Measure each declaration kind and its native proof, separately from the immutable shared law.
/// ´test:integration:lc-spectral-output-construction-costs´
#[test]
fn lc_spectral_output_construction_costs() -> TestResult {
    let fixture = Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    let outputs = fixture.outputs.as_ref().ok_or("outputs")?;
    let definition = &outputs.definition;
    let overlaps = outputs.coverage.overlaps();
    let first = overlaps.first().ok_or("overlap proof")?;
    for relation in overlaps {
        assert_eq!(relation.witness().judgment(), first.witness().judgment());
        assert_eq!(relation.witness().proof(), first.witness().proof());
    }

    let witnesses = definition
        .outputs()
        .iter()
        .map(nrz_bindings::readings::Representation::witness)
        .chain(
            definition
                .components()
                .iter()
                .map(nrz_bindings::readings::ReadingRelation::witness),
        )
        .collect::<Vec<_>>();
    assert!(definition.law().shares_allocation(&fixture.law));
    let family = definition.outputs()[0].reading().family();
    for output in definition.outputs() {
        assert!(std::ptr::eq(
            family.original_entries().as_ptr(),
            output.reading().family().original_entries().as_ptr()
        ));
    }
    for (index, witness) in witnesses.iter().enumerate() {
        assert!(
            !witnesses[..index]
                .iter()
                .any(|prior| prior.proof() == witness.proof())
        );
    }
    assert_eq!(
        (
            &outputs.costs,
            witnesses
                .iter()
                .map(|proof| proof.exported_byte_len())
                .collect::<Vec<_>>()
        ),
        (
            &crate::spectral_testing::Costs {
                setup: 62_292,
                views: [
                    [15_149, 4_944],
                    [15_032, 4_976],
                    [13_892, 7_534],
                    [13_892, 7_534],
                    [11_915, 4_082],
                    [11_979, 4_114]
                ],
                components: [[1_307, 305], [1_307, 305], [1_307, 305], [1_307, 305]],
                overlaps: [
                    [2_557, 305],
                    [54_207, 51_955],
                    [54_207, 51_955],
                    [54_207, 51_955],
                    [54_207, 51_955],
                    [54_207, 51_955]
                ],
                companions: [
                    [8_560, 5_173],
                    [8_560, 5_173],
                    [8_592, 5_205],
                    [8_592, 5_205],
                    [7_594, 3_985],
                    [7_594, 3_985],
                    [7_626, 4_017],
                    [7_626, 4_017]
                ],
                adapters: 1_210,
            },
            vec![2741, 2741, 2644, 2644, 2651, 2651, 2768, 2774, 2768, 2774]
        )
    );
    assert_eq!(
        (
            outputs.costs.views.iter().map(|cost| cost[0]).sum::<u64>(),
            outputs
                .costs
                .overlaps
                .iter()
                .map(|cost| cost[0])
                .sum::<u64>(),
        ),
        (81_859, 273_592)
    );
    Ok(())
}

/// Publication planning retains earlier caller Work and refuses exactly one unit below its cost.
/// ´test:integration:lc-spectral-publication-planning-work-boundary´
#[test]
fn lc_spectral_publication_planning_work_boundary() -> TestResult {
    let fixture = Fixture::with_outputs(["5", "1/10", "1/2000"])?;
    let (_heap, inputs) = fixture.import([[1.0_f64, 0.0, 0.0]; 2])?;
    let spectrum = fixture.plan(inputs, &mut ledger()?)?;
    for work in [140, 139] {
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        budget.work(17, Location::new("earlier planning work"))?;
        assert_eq!(
            fixture.publication(spectrum.clone(), &mut budget).is_ok(),
            work == 140
        );
    }
    Ok(())
}
