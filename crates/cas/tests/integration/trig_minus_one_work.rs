// SPDX-License-Identifier: AGPL-3.0-only
//! Literal complete-operation boundaries include prior Work and retained payload.

use crate::testing::common::TestResult;
use crate::testing::half_pi_limits::{KINDS, verify};
use crate::testing::trig_minus_one_work::{Operation, attempt};
use nrz_cas::limits::BudgetKind;

/// One complete operation's measured ceilings, successful Work and refusal prefixes.
type ResourceRow = (usize, Operation, [u64; 18], u64, u64, [u64; 18]);

/// Independently measured literal, negation, conditional, quotient and sum portable operations.
const ROWS: [ResourceRow; 10] = [
    (
        0,
        Operation::Export,
        [
            3_566, 0, 0, 0, 3_585, 0, 3_566, 3_566, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        3_566,
        3_566,
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        0,
        Operation::Replay,
        [
            814_300, 48, 460, 8, 112_642, 52_840, 3_566, 0, 814_300, 98, 280, 98, 280, 32, 6, 16,
            0, 0,
        ],
        814_300,
        789_580,
        [
            814_256, 613_409, 576_350, 576_351, 726_106, 576_821, 260, 0, 814_256, 576_821,
            576_821, 576_821, 576_821, 576_827, 444_784, 1_520, 0, 0,
        ],
    ),
    (
        1,
        Operation::Export,
        [
            3_494, 0, 0, 0, 3_513, 0, 3_494, 3_494, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        3_494,
        3_494,
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        1,
        Operation::Replay,
        [
            772_771, 48, 449, 8, 107_900, 53_199, 3_494, 0, 772_771, 98, 281, 98, 281, 32, 6, 21,
            0, 0,
        ],
        772_771,
        746_686,
        [
            772_727, 579_924, 539_425, 539_426, 686_564, 539_896, 260, 0, 772_727, 539_896,
            539_896, 539_896, 539_896, 539_902, 503_755, 93_121, 0, 0,
        ],
    ),
    (
        2,
        Operation::Export,
        [
            4_305, 0, 0, 0, 4_324, 0, 4_305, 4_305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        4_305,
        4_305,
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        2,
        Operation::Replay,
        [
            1_097_853, 125, 724, 8, 135_794, 65_463, 4_305, 0, 1_097_853, 114, 345, 114, 345, 36,
            11, 21, 0, 0,
        ],
        1_097_853,
        1_048_738,
        [
            1_097_743, 845_714, 1_097_563, 789_537, 977_857, 790_341, 264, 0, 1_097_743, 790_341,
            790_341, 790_341, 790_341, 790_347, 630_583, 124_944, 0, 0,
        ],
    ),
    (
        3,
        Operation::Export,
        [
            4_148, 0, 0, 0, 4_167, 0, 4_148, 4_148, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        4_148,
        4_148,
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        3,
        Operation::Replay,
        [
            1_042_578, 78, 616, 8, 130_834, 63_980, 4_148, 0, 1_042_578, 114, 343, 114, 343, 36,
            11, 21, 0, 0,
        ],
        1_042_578,
        999_103,
        [
            1_042_534, 801_528, 751_060, 751_061, 928_726, 751_729, 260, 0, 1_042_534, 751_729,
            751_729, 751_729, 751_729, 751_735, 598_831, 118_688, 0, 0,
        ],
    ),
    (
        4,
        Operation::Export,
        [
            4_098, 0, 0, 0, 4_117, 0, 4_098, 4_098, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
        4_098,
        4_098,
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ),
    (
        4,
        Operation::Replay,
        [
            994_173, 68, 539, 8, 129_698, 61_266, 4_098, 0, 994_173, 112, 325, 112, 325, 36, 8, 21,
            0, 0,
        ],
        994_173,
        961_978,
        [
            994_129, 756_442, 708_668, 708_669, 881_790, 709_205, 260, 0, 994_129, 709_205,
            709_205, 709_205, 709_205, 709_211, 566_170, 115_494, 0, 0,
        ],
    ),
];

/// Export prepays the copy; production and replay retain their completed incremental charges.
/// Every refusal compares the complete graph snapshot; zero ceilings still execute.
/// ´test:integration:trig-minus-one-portable-resource-boundaries´
#[test]
fn trig_minus_one_portable_resource_boundaries() -> TestResult {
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
