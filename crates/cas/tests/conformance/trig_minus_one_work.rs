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
            718_469, 38, 465, 8, 112_770, 51_913, 3_566, 0, 0, 96, 275, 96, 275, 32, 6, 16, 0, 0,
        ],
        718_469,
        693_989,
        [
            718_465, 518_324, 621_562, 484_762, 630_367, 485_232, 718_465, 0, 0, 485_232, 485_232,
            485_232, 485_232, 485_238, 401_477, 196_285, 0, 0,
        ],
    ),
    (
        1,
        Operation::Produce,
        [
            656_843, 37, 451, 8, 108_028, 52_272, 3_494, 0, 0, 96, 276, 96, 276, 32, 6, 21, 0, 0,
        ],
        656_843,
        630_993,
        [
            656_839, 464_777, 563_253, 427_705, 570_728, 428_175, 656_839, 0, 0, 428_175, 428_175,
            428_175, 428_175, 428_181, 347_192, 142_908, 0, 0,
        ],
    ),
    (
        2,
        Operation::Produce,
        [
            936_751, 38, 720, 8, 135_922, 64_856, 4_305, 0, 0, 113, 342, 113, 342, 36, 11, 21, 0, 0,
        ],
        936_751,
        891_161,
        [
            936_747, 685_923, 807_013, 635_859, 817_148, 636_663, 936_747, 0, 0, 636_663, 636_663,
            636_663, 636_663, 636_669, 523_922, 263_386, 0, 0,
        ],
    ),
    (
        3,
        Operation::Produce,
        [
            905_782, 39, 617, 8, 130_962, 62_984, 4_148, 0, 0, 112, 338, 112, 338, 36, 11, 21, 0, 0,
        ],
        905_782,
        863_012,
        [
            905_778, 665_649, 781_887, 619_203, 792_022, 619_871, 905_778, 0, 0, 619_871, 619_871,
            619_871, 619_871, 619_877, 512_994, 263_190, 0, 0,
        ],
    ),
    (
        4,
        Operation::Produce,
        [
            864_712, 38, 545, 8, 129_826, 60_339, 4_098, 0, 0, 110, 320, 110, 320, 36, 8, 21, 0, 0,
        ],
        864_712,
        832_752,
        [
            864_708, 627_762, 742_286, 583_975, 752_421, 584_511, 864_708, 0, 0, 584_511, 584_511,
            584_511, 584_511, 584_517, 487_248, 263_081, 0, 0,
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
