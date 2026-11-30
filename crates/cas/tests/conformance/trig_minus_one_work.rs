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
            721_241, 38, 465, 8, 112_770, 51_913, 3_566, 0, 0, 96, 275, 96, 275, 32, 6, 16, 0, 0,
        ],
        721_241,
        696_761,
        [
            721_237, 521_096, 624_334, 487_534, 633_139, 488_004, 721_237, 0, 0, 488_004, 488_004,
            488_004, 488_004, 488_010, 402_467, 196_285, 0, 0,
        ],
    ),
    (
        1,
        Operation::Produce,
        [
            659_813, 37, 451, 8, 108_028, 52_272, 3_494, 0, 0, 96, 276, 96, 276, 32, 6, 21, 0, 0,
        ],
        659_813,
        633_963,
        [
            659_809, 467_747, 566_223, 430_675, 573_698, 431_145, 659_809, 0, 0, 431_145, 431_145,
            431_145, 431_145, 431_151, 348_380, 142_908, 0, 0,
        ],
    ),
    (
        2,
        Operation::Produce,
        [
            951_634, 38, 720, 8, 135_922, 64_856, 4_305, 0, 0, 113, 342, 113, 342, 36, 11, 21, 0, 0,
        ],
        951_634,
        906_044,
        [
            951_630, 700_806, 821_896, 650_742, 832_031, 651_546, 951_630, 0, 0, 651_546, 651_546,
            651_546, 651_546, 651_552, 529_829, 263_386, 0, 0,
        ],
    ),
    (
        3,
        Operation::Produce,
        [
            919_675, 39, 617, 8, 130_962, 62_984, 4_148, 0, 0, 112, 338, 112, 338, 36, 11, 21, 0, 0,
        ],
        919_675,
        876_905,
        [
            919_671, 679_542, 795_780, 633_096, 805_915, 633_764, 919_671, 0, 0, 633_764, 633_764,
            633_764, 633_764, 633_770, 518_439, 263_190, 0, 0,
        ],
    ),
    (
        4,
        Operation::Produce,
        [
            870_487, 38, 545, 8, 129_826, 60_339, 4_098, 0, 0, 110, 320, 110, 320, 36, 8, 21, 0, 0,
        ],
        870_487,
        838_527,
        [
            870_483, 633_537, 748_061, 589_750, 758_196, 590_286, 870_483, 0, 0, 590_286, 590_286,
            590_286, 590_286, 590_292, 489_393, 263_081, 0, 0,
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
