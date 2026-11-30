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
            817_072, 48, 460, 8, 112_642, 52_840, 3_566, 0, 817_072, 98, 280, 98, 280, 32, 6, 16,
            0, 0,
        ],
        817_072,
        792_352,
        [
            817_028, 616_181, 579_122, 579_123, 728_878, 579_593, 260, 0, 817_028, 579_593,
            579_593, 579_593, 579_593, 579_599, 445_774, 1_520, 0, 0,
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
            775_741, 48, 449, 8, 107_900, 53_199, 3_494, 0, 775_741, 98, 281, 98, 281, 32, 6, 21,
            0, 0,
        ],
        775_741,
        749_656,
        [
            775_697, 582_894, 542_395, 542_396, 689_534, 542_866, 260, 0, 775_697, 542_866,
            542_866, 542_866, 542_866, 542_872, 504_943, 93_121, 0, 0,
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
            1_112_769, 125, 724, 8, 135_794, 65_463, 4_305, 0, 1_112_769, 114, 345, 114, 345, 36,
            11, 21, 0, 0,
        ],
        1_112_769,
        1_063_654,
        [
            1_112_659, 860_597, 1_112_479, 804_420, 992_740, 805_224, 264, 0, 1_112_659, 805_224,
            805_224, 805_224, 805_224, 805_230, 636_490, 124_944, 0, 0,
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
            1_056_471, 78, 616, 8, 130_834, 63_980, 4_148, 0, 1_056_471, 114, 343, 114, 343, 36,
            11, 21, 0, 0,
        ],
        1_056_471,
        1_012_996,
        [
            1_056_427, 815_421, 764_953, 764_954, 942_619, 765_622, 260, 0, 1_056_427, 765_622,
            765_622, 765_622, 765_622, 765_628, 604_276, 118_688, 0, 0,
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
            999_948, 68, 539, 8, 129_698, 61_266, 4_098, 0, 999_948, 112, 325, 112, 325, 36, 8, 21,
            0, 0,
        ],
        999_948,
        967_753,
        [
            999_904, 762_217, 714_443, 714_444, 887_565, 714_980, 260, 0, 999_904, 714_980,
            714_980, 714_980, 714_980, 714_986, 568_315, 115_494, 0, 0,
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
