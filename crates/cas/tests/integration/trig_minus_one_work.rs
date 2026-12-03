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
            787_128, 48, 460, 8, 112_642, 52_840, 3_566, 0, 787_128, 98, 280, 98, 280, 32, 6, 16,
            0, 0,
        ],
        787_128,
        762_408,
        [
            787_084, 586_281, 549_222, 549_223, 698_978, 549_693, 304, 0, 787_084, 549_693,
            549_693, 549_693, 549_693, 549_699, 431_166, 1_564, 0, 0,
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
            757_907, 48, 449, 8, 107_900, 53_199, 3_494, 0, 757_907, 98, 281, 98, 281, 32, 6, 21,
            0, 0,
        ],
        757_907,
        731_822,
        [
            757_863, 565_104, 524_605, 524_606, 671_744, 525_076, 304, 0, 757_863, 525_076,
            525_076, 525_076, 525_076, 525_082, 487_153, 93_165, 0, 0,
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
            1_079_643, 125, 724, 8, 135_794, 65_463, 4_305, 0, 1_079_643, 114, 345, 114, 345, 36,
            11, 21, 0, 0,
        ],
        1_079_643,
        1_030_528,
        [
            1_079_533, 827_581, 1_079_463, 771_404, 959_724, 772_208, 374, 0, 1_079_533, 772_208,
            772_208, 772_208, 772_208, 772_214, 618_766, 125_054, 0, 0,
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
            1_023_345, 78, 616, 8, 130_834, 63_980, 4_148, 0, 1_023_345, 114, 343, 114, 343, 36,
            11, 21, 0, 0,
        ],
        1_023_345,
        979_870,
        [
            1_023_301, 782_339, 731_871, 731_872, 909_537, 732_540, 304, 0, 1_023_301, 732_540,
            732_540, 732_540, 732_540, 732_546, 586_486, 118_732, 0, 0,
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
            966_822, 68, 539, 8, 129_698, 61_266, 4_098, 0, 966_822, 112, 325, 112, 325, 36, 8, 21,
            0, 0,
        ],
        966_822,
        934_627,
        [
            966_778, 729_135, 681_361, 681_362, 854_483, 681_898, 304, 0, 966_778, 681_898,
            681_898, 681_898, 681_898, 681_904, 550_525, 115_538, 0, 0,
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
