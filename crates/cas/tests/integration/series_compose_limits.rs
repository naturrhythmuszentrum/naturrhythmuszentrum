// SPDX-License-Identifier: AGPL-3.0-only
//! Complete-operation measurements include the full independent checking lifecycle.

use crate::testing::common::TestResult;

/// The composed object has independent cold and retained admission boundaries.
/// ´test:integration:compose-object-admission-boundaries´
#[test]
fn compose_object_admission_boundaries() -> TestResult {
    use crate::testing::series_work::{KINDS, attempt_values, attempt_values_detail};
    use nrz_cas::limits::BudgetKind;
    use nrz_cas::{Exhaustion, FaultKind};
    for (warm, ceilings, prefixes) in [
        (
            false,
            [1628, 6837, 5229, 12, 21, 12, 21, 2, 3, 4, 0],
            [1626, 1622, 1622, 1622, 1622, 1622, 1622, 1441, 37, 37, 0],
        ),
        (
            true,
            [1622, 6901, 93, 0, 8, 12, 21, 2, 3, 4, 0],
            [1535, 130, 122, 0, 1449, 130, 130, 1441, 37, 37, 0],
        ),
    ] {
        for ((dimension, ceiling), prefix) in KINDS.into_iter().zip(ceilings).zip(prefixes) {
            assert_eq!(
                attempt_values(warm, dimension, ceiling, &["0", "1", "0", "-2"])?,
                (true, if warm { 1_622 } else { 1_628 })
            );
            if ceiling > 0 {
                let (success, work, fault) =
                    attempt_values_detail(warm, dimension, ceiling - 1, &["0", "1", "0", "-2"])?;
                assert_eq!((success, work), (false, prefix));
                let needed = if dimension == BudgetKind::StagedPayloadBytes {
                    ceiling - 113
                } else {
                    ceiling
                };
                assert_eq!(
                    fault.ok_or("admission fault")?.kind,
                    FaultKind::Exhausted {
                        reason: if dimension == BudgetKind::ComponentBits {
                            Exhaustion::ArithmeticRange
                        } else {
                            Exhaustion::Limit
                        },
                        budget: dimension,
                        limit: needed - 1,
                        needed,
                    }
                );
            }
        }
    }
    Ok(())
}

/// Literal full-operation ceilings retain prior spend and check exact refusal prefixes.
/// ´test:integration:compose-complete-resource-boundaries´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "Literal complete-operation resource tables remain together for audit"
)]
fn compose_complete_resource_boundaries() -> TestResult {
    use crate::testing::series_boundaries::{KINDS, attempt, attempt_detail};
    use nrz_cas::limits::BudgetKind;
    use nrz_cas::{Exhaustion, FaultKind};
    for (mode, kind, ceilings, prefixes) in [
        (
            0,
            13,
            [
                509_623, 85_514, 18_497, 21, 61, 21, 61, 3442, 8678, 1, 5409, 1, 2, 3, 98, 1, 0, 3,
            ],
            [
                509_619, 91_814, 197_235, 197_235, 191_697, 197_235, 191_697, 509_619, 191_696,
                174_180, 495_412, 174_180, 3750, 83_070, 173_955, 37, 0, 127_660,
            ],
        ),
        (
            1,
            13,
            [
                517_529, 341_290, 17_904, 20, 56, 20, 56, 3442, 8678, 1, 6252, 1, 2, 3, 149, 1, 0,
                3,
            ],
            [
                517_525, 99_720, 205_141, 205_141, 199_603, 205_141, 199_603, 517_525, 199_602,
                34_841, 503_318, 182_086, 21_463, 294, 181_861, 205_147, 0, 22_046,
            ],
        ),
        (
            2,
            13,
            [
                517_368, 350_096, 2755, 17, 62, 20, 62, 3442, 17_356, 1, 6251, 1, 2, 3, 149, 1, 0,
                3,
            ],
            [
                517_364, 99_571, 199_455, 504_347, 199_454, 34_152, 199_454, 517_364, 199_453,
                34_841, 503_157, 181_937, 21_463, 294, 181_712, 204_986, 0, 22_046,
            ],
        ),
        (
            3,
            13,
            [
                3479, 3555, 0, 0, 0, 0, 0, 3442, 3442, 0, 0, 0, 1, 0, 0, 0, 0, 1,
            ],
            [37, 37, 0, 0, 0, 0, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        (
            4,
            13,
            [
                621_018, 85_514, 21_353, 27, 73, 27, 73, 3442, 8678, 1, 6193, 1, 2, 3, 110, 1,
                620_981, 3,
            ],
            [
                620_967, 181_236, 286_657, 286_657, 281_119, 286_657, 281_119, 329, 281_118,
                15_247, 606_701, 263_602, 20_765, 38, 263_377, 341, 620_967, 217_082,
            ],
        ),
        (
            0,
            14,
            [
                144_617, 31_405, 11_130, 20, 53, 20, 53, 1331, 2892, 2, 996, 5, 1, 2, 26, 3, 0, 2,
            ],
            [
                144_613, 140_788, 48_686, 48_686, 47_538, 48_686, 47_538, 144_613, 47_537, 43_793,
                134_046, 43_793, 0, 11_884, 43_568, 37, 0, 31_971,
            ],
        ),
        (
            1,
            14,
            [
                137_389, 45_613, 10_537, 19, 48, 19, 48, 1331, 2892, 2, 1047, 3, 1, 2, 28, 2, 0, 2,
            ],
            [
                137_385, 133_560, 41_458, 41_458, 40_310, 41_458, 40_310, 137_385, 40_309, 36_565,
                126_818, 36_565, 0, 294, 36_340, 41_464, 0, 5171,
            ],
        ),
        (
            2,
            14,
            [
                137_377, 47_770, 560, 17, 56, 19, 56, 1331, 5049, 2, 1047, 3, 1, 2, 28, 2, 0, 2,
            ],
            [
                137_373, 133_548, 40_311, 116_405, 40_310, 9143, 40_310, 137_373, 40_309, 36_565,
                126_806, 36_565, 0, 294, 36_340, 41_452, 0, 5171,
            ],
        ),
        (
            3,
            14,
            [
                1368, 1444, 0, 0, 0, 0, 0, 1331, 1331, 0, 0, 0, 1, 0, 0, 0, 0, 1,
            ],
            [37, 37, 0, 0, 0, 0, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        (
            4,
            14,
            [
                217_950, 31_405, 13_986, 26, 65, 26, 65, 1331, 2892, 2, 1122, 4, 1, 2, 27, 2,
                217_913, 2,
            ],
            [
                217_899, 214_015, 114_271, 114_271, 113_123, 114_271, 113_123, 329, 113_122,
                109_378, 207_273, 109_378, 0, 38, 109_153, 341, 217_899, 97_556,
            ],
        ),
        (
            0,
            15,
            [
                46_825, 17_110, 9232, 19, 45, 19, 45, 707, 1013, 1, 181, 1, 3, 0, 5, 1, 0, 4,
            ],
            [
                46_821, 44_837, 9_487, 9_487, 9059, 9_487, 9059, 46_821, 9058, 7618, 41_806, 7618,
                154, 0, 7393, 37, 0, 6369,
            ],
        ),
        (
            1,
            15,
            [
                48_177, 19_638, 8639, 18, 40, 18, 40, 707, 1013, 1, 204, 1, 3, 0, 8, 1, 0, 4,
            ],
            [
                48_173, 46_189, 10_839, 10_839, 10_411, 10_839, 10_411, 48_173, 10_410, 2354,
                43_158, 8970, 757, 0, 8745, 10_845, 0, 1013,
            ],
        ),
        (
            2,
            15,
            [
                48_165, 20_779, 200, 14, 46, 18, 46, 707, 2026, 1, 204, 1, 3, 0, 8, 1, 0, 4,
            ],
            [
                48_161, 46_177, 10_412, 44_336, 10_411, 1662, 10_411, 48_161, 10_410, 2354, 43_146,
                8970, 757, 0, 8745, 10_833, 0, 1013,
            ],
        ),
        (
            3,
            15,
            [744, 820, 0, 0, 0, 0, 0, 707, 707, 0, 0, 0, 1, 0, 0, 0, 0, 1],
            [37, 37, 0, 0, 0, 0, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ),
        (
            4,
            15,
            [
                74_215, 17_110, 12_088, 25, 57, 25, 57, 707, 1013, 1, 219, 1, 3, 0, 7, 1, 74_178, 4,
            ],
            [
                74_164, 72_121, 33_667, 33_667, 33_239, 33_667, 33_239, 329, 33_238, 13_711,
                69_090, 31_798, 15_884, 0, 31_573, 341, 74_164, 30_549,
            ],
        ),
    ] {
        for ((dimension, n), prefix) in KINDS.into_iter().zip(ceilings).zip(prefixes) {
            assert!(
                attempt(mode, kind, dimension, n)?.0,
                "{mode}/{kind} {dimension:?} at {n}"
            );
            if n > 0 {
                let (success, work, fault) = attempt_detail(mode, kind, dimension, n - 1)?;
                assert_eq!(
                    (success, work),
                    (false, prefix),
                    "mode {mode} kind {kind} {dimension:?}"
                );
                if let Some(fault) = fault {
                    let needed = if dimension == BudgetKind::StagedPayloadBytes {
                        match (mode, kind) {
                            (3, 13) => 3442,
                            (3, 14) => 1331,
                            (3, 15) => 707,
                            (2, 13) => 8814,
                            (2, 14) => 32_937,
                            (2, 15) => 17_498,
                            (_, 13) => 136,
                            (_, 14) => 30_780,
                            (_, 15) => 16_485,
                            _ => return Err("fixture".into()),
                        }
                    } else {
                        n
                    };
                    assert_eq!(
                        fault.kind,
                        FaultKind::Exhausted {
                            reason: if matches!(
                                dimension,
                                BudgetKind::ComponentBits | BudgetKind::IntermediateBits
                            ) {
                                Exhaustion::ArithmeticRange
                            } else {
                                Exhaustion::Limit
                            },
                            budget: dimension,
                            limit: needed - 1,
                            needed,
                        },
                        "mode {mode} kind {kind} {dimension:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// Each searched ceiling is replayed at N and N−1 with canonical rollback and prior usage.
/// ´test:integration:compose-measure-resources´
#[test]
#[ignore = "development measurement of complete operation boundaries"]
#[expect(
    clippy::print_stdout,
    reason = "Explicit development measurements emit the complete resource table"
)]
fn compose_measure_resources() -> TestResult {
    for kind in 13..16 {
        for mode in 0..5 {
            let (ceilings, prefixes) = crate::testing::series_boundaries::measure(mode, kind)?;
            println!("COMPOSE-RESOURCE {mode} {kind} {ceilings:?} {prefixes:?}");
            for (index, (dimension, n)) in crate::testing::series_boundaries::KINDS
                .into_iter()
                .zip(ceilings)
                .enumerate()
            {
                if n > 0 {
                    let (_, _, fault) = crate::testing::series_boundaries::attempt_detail(
                        mode,
                        kind,
                        dimension,
                        n - 1,
                    )?;
                    if let Some(fault) = fault {
                        println!("COMPOSE-FAULT {mode} {kind} {index} {:?}", fault.kind);
                    }
                }
            }
        }
    }
    for warm in [false, true] {
        let mut ceilings = Vec::new();
        let mut prefixes = Vec::new();
        for dimension in crate::testing::series_work::KINDS {
            let mut low = if dimension == nrz_cas::limits::BudgetKind::Work {
                37
            } else {
                0
            };
            let mut high = crate::testing::common::default_budget()?
                .limits()
                .get(dimension);
            while low < high {
                let middle = low + (high - low) / 2;
                if crate::testing::series_work::attempt_values(
                    warm,
                    dimension,
                    middle,
                    &["0", "1", "0", "-2"],
                )?
                .0
                {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            ceilings.push(low);
            if low > 0 {
                let (_, _, fault) = crate::testing::series_work::attempt_values_detail(
                    warm,
                    dimension,
                    low - 1,
                    &["0", "1", "0", "-2"],
                )?;
                println!(
                    "COMPOSE_ADMISSION_FAULT {warm} {dimension:?} {:?}",
                    fault.ok_or("admission fault")?.kind
                );
            }
            prefixes.push(if low > 0 {
                crate::testing::series_work::attempt_values(
                    warm,
                    dimension,
                    low - 1,
                    &["0", "1", "0", "-2"],
                )?
                .1
            } else {
                0
            });
        }
        println!("COMPOSE_ADMISSION {warm} {ceilings:?} {prefixes:?}");
    }
    Ok(())
}
