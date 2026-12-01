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
            787_084, 586_237, 549_178, 549_179, 698_934, 549_649, 260, 0, 787_084, 549_649,
            549_649, 549_649, 549_649, 549_655, 431_122, 1_520, 0, 0,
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
            757_863, 565_060, 524_561, 524_562, 671_700, 525_032, 260, 0, 757_863, 525_032,
            525_032, 525_032, 525_032, 525_038, 487_109, 93_121, 0, 0,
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
            1_079_533, 827_471, 1_079_353, 771_294, 959_614, 772_098, 264, 0, 1_079_533, 772_098,
            772_098, 772_098, 772_098, 772_104, 618_656, 124_944, 0, 0,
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
            1_023_301, 782_295, 731_827, 731_828, 909_493, 732_496, 260, 0, 1_023_301, 732_496,
            732_496, 732_496, 732_496, 732_502, 586_442, 118_688, 0, 0,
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
            966_778, 729_091, 681_317, 681_318, 854_439, 681_854, 260, 0, 966_778, 681_854,
            681_854, 681_854, 681_854, 681_860, 550_481, 115_494, 0, 0,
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
