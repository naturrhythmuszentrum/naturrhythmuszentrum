// SPDX-License-Identifier: AGPL-3.0-only
//! Literal complete-operation boundaries include prior Work and retained payload.

use crate::testing::common::TestResult;
use crate::testing::half_pi_limits::{KINDS, verify};
use crate::testing::trig_minus_one_work::{Operation, attempt};
use nrz_cas::limits::BudgetKind;

/// One production row and its complete dimension and prefix pins.
type Row = (usize, Operation, [u64; 18], u64, u64, [u64; 18]);

/// Independently measured production resource rows.
const ROWS: [Row; 5] = [
    (
        0,
        Operation::Produce,
        [
            680_218, 38, 465, 8, 112_770, 51_913, 3_566, 0, 0, 96, 275, 96, 275, 32, 6, 16, 0, 0,
        ],
        680_218,
        655_738,
        [
            680_214, 480_073, 583_311, 446_511, 592_116, 446_981, 680_214, 0, 0, 446_981, 446_981,
            446_981, 446_981, 446_987, 374_430, 186_575, 0, 0,
        ],
    ),
    (
        1,
        Operation::Produce,
        [
            631_593, 37, 451, 8, 108_028, 52_272, 3_494, 0, 0, 96, 276, 96, 276, 32, 6, 21, 0, 0,
        ],
        631_593,
        605_743,
        [
            631_589, 439_527, 538_003, 402_455, 545_478, 402_925, 631_589, 0, 0, 402_925, 402_925,
            402_925, 402_925, 402_931, 330_374, 137_789, 0, 0,
        ],
    ),
    (
        2,
        Operation::Produce,
        [
            902_343, 38, 720, 8, 135_922, 64_856, 4_305, 0, 0, 113, 342, 113, 342, 36, 11, 21, 0, 0,
        ],
        902_343,
        856_753,
        [
            902_339, 651_515, 772_605, 601_451, 782_740, 602_255, 902_339, 0, 0, 602_255, 602_255,
            602_255, 602_255, 602_261, 493_524, 245_408, 0, 0,
        ],
    ),
    (
        3,
        Operation::Produce,
        [
            870_384, 39, 617, 8, 130_962, 62_984, 4_148, 0, 0, 112, 338, 112, 338, 36, 11, 21, 0, 0,
        ],
        870_384,
        827_614,
        [
            870_380, 630_251, 746_489, 583_805, 756_624, 584_473, 870_380, 0, 0, 584_473, 584_473,
            584_473, 584_473, 584_479, 482_134, 245_212, 0, 0,
        ],
    ),
    (
        4,
        Operation::Produce,
        [
            821_196, 38, 545, 8, 129_826, 60_339, 4_098, 0, 0, 110, 320, 110, 320, 36, 8, 21, 0, 0,
        ],
        821_196,
        789_236,
        [
            821_192, 584_246, 698_770, 540_459, 708_905, 540_995, 821_192, 0, 0, 540_995, 540_995,
            540_995, 540_995, 541_001, 453_088, 245_103, 0, 0,
        ],
    ),
];

/// Export prepays the copy; production and replay retain their completed incremental charges.
/// Every refusal compares the complete graph snapshot; zero ceilings still execute.
/// ´test:integration:trig-minus-one-checking-resource-boundaries´
#[test]
fn trig_minus_one_checking_resource_boundaries() -> TestResult {
    for (input, operation, costs, work, name_work, prefixes) in ROWS {
        verify(
            &KINDS,
            |kind| {
                if kind == BudgetKind::NameBytes {
                    name_work
                } else {
                    work
                }
            },
            &costs,
            &prefixes,
            |resource, amount| attempt(input, operation, resource, amount),
        )?;
    }
    Ok(())
}
