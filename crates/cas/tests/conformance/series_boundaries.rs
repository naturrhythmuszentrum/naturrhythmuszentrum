// SPDX-License-Identifier: AGPL-3.0-only
//! Literal complete-operation ceilings and consumed prefixes with independent prior usage.

use crate::testing::common::TestResult;
use crate::testing::series_boundaries::{KINDS, attempt};

/// Measured independent series resource rows.
const ROWS: [(usize, usize, [u64; 18], [u64; 18]); 13] = [
    (
        0,
        0,
        [
            38, 18_098, 7_262, 16, 32, 16, 32, 731, 705, 1, 33, 1, 2, 2, 3, 1, 0, 2,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        1,
        [
            38, 26_789, 9_890, 20, 48, 20, 48, 1_034, 1_076, 1, 262, 1, 3, 2, 9, 1, 0, 4,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        2,
        [
            39, 34_037, 11_584, 24, 53, 24, 53, 1_242, 1_114, 2, 307, 28, 2, 2, 6, 2, 0, 3,
        ],
        [
            37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39,
        ],
    ),
    (
        0,
        3,
        [
            38, 32_162, 11_035, 21, 50, 21, 50, 1_307, 1_745, 1, 713, 1, 5, 2, 15, 1, 0, 5,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        4,
        [
            39, 35_536, 11_713, 24, 58, 23, 58, 1_395, 2_047, 2, 421, 3, 4, 2, 12, 2, 0, 5,
        ],
        [
            37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39,
        ],
    ),
    (
        0,
        5,
        [
            38, 16_519, 6_690, 15, 27, 15, 27, 703, 726, 1, 33, 1, 2, 2, 3, 1, 0, 2,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        6,
        [
            38, 16_519, 6_690, 15, 27, 15, 27, 703, 726, 1, 33, 1, 2, 2, 3, 1, 0, 2,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        7,
        [
            38, 20_649, 7_980, 17, 35, 17, 35, 840, 888, 1, 187, 1, 3, 2, 4, 1, 0, 4,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        8,
        [
            38, 15_860, 6_793, 15, 29, 15, 29, 643, 771, 1, 93, 1, 3, 1, 2, 1, 0, 3,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
    (
        0,
        9,
        [
            39, 31_364, 10_540, 22, 48, 22, 48, 1_139, 1_081, 2, 266, 28, 3, 2, 5, 2, 0, 3,
        ],
        [
            37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39,
        ],
    ),
    (
        0,
        10,
        [
            39, 34_052, 11_278, 23, 52, 23, 52, 1_245, 1_225, 2, 399, 28, 2, 3, 7, 2, 0, 2,
        ],
        [
            37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39,
        ],
    ),
    (
        0,
        11,
        [
            39, 26_744, 9_100, 19, 42, 19, 42, 935, 1_069, 2, 262, 28, 2, 2, 5, 2, 0, 2,
        ],
        [
            37, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 39, 0, 39,
        ],
    ),
    (
        0,
        12,
        [
            38, 17_900, 9_042, 19, 43, 19, 43, 695, 1_515, 1, 94, 1, 2, 1, 2, 2, 0, 3,
        ],
        [
            37, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 38, 0, 38,
        ],
    ),
];

/// Totals include 37 prior Work and 113 retained caller bytes. Work charges prepay atomically.
/// Other refusals consume the literal prefix; component ceiling zero is the existing policy fault.
/// Modes are checking, absent-output production, retained production, export and fresh replay.
/// ´test:integration:series-checking-resource-boundaries´
#[test]
fn series_checking_resource_boundaries() -> TestResult {
    for (mode, kind, ceilings, prefixes) in ROWS {
        for ((dimension, ceiling), prefix) in KINDS.into_iter().zip(ceilings).zip(prefixes) {
            assert_eq!(
                attempt(mode, kind, dimension, ceiling)?,
                (true, ceilings[0]),
                "{mode}/{kind} {dimension:?}"
            );
            if ceiling > 0 {
                assert_eq!(
                    attempt(mode, kind, dimension, ceiling - 1)?,
                    (false, prefix),
                    "{mode}/{kind} {dimension:?}"
                );
            }
        }
    }
    Ok(())
}
