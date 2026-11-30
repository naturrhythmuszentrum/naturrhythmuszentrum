// SPDX-License-Identifier: AGPL-3.0-only
//! Literal operation boundaries retain successful charge prefixes and atomic publication.

use crate::testing::common::TestResult;
use crate::testing::half_pi_limits::{KINDS, verify};
use crate::testing::half_pi_work::{Operation, attempt, success};
use nrz_cas::limits::BudgetKind;

/// Costs and failed prefixes exclude 37 prior Work; staging includes 19 caller bytes.
/// Each cold and warm row is a separate complete-operation server measurement.
/// Cold Check/Replay adds 8 retained-kind replacements +2 first-kind entries
/// +12 identity-index insertions +12 vertex admissions = 34 Work; cold Guarded
/// adds 22+2+26+26 = 76. Warm operations and Export add zero to interning.
/// Selected preflight charges and refusal prefixes are pinned per operation.
const COSTS: [(Operation, bool, [u64; 18], [u64; 18]); 4] = [
    // Check, cold: positive prefixes retain prior successful charges; zero prefixes are initial preflights.
    (
        Operation::Check,
        false,
        [
            41_964, 70, 14, 2, 17_971, 7_372, 735, 0, 0, 16, 32, 15, 32, 3, 1, 20, 0, 0,
        ],
        [
            41_960, 41_051, 11_188, 4_277, 36_949, 11_788, 41_960, 0, 0, 35_960, 11_788, 11_788,
            11_788, 0, 2_886, 11_198, 0, 0,
        ],
    ),
    // Check, warm: positive prefixes retain prior successful charges; zero prefixes are initial preflights.
    (
        Operation::Check,
        true,
        [
            41_930, 70, 14, 2, 18_099, 210, 735, 0, 0, 16, 0, 0, 0, 3, 1, 20, 0, 0,
        ],
        [
            41_926, 41_017, 11_166, 4_267, 36_915, 11_520, 41_926, 0, 0, 35_926, 0, 0, 0, 0, 2_886,
            11_176, 0, 0,
        ],
    ),
    // Guarded, cold: positive prefixes retain prior successful charges; zero prefixes are initial preflights.
    (
        Operation::Guarded,
        false,
        [
            106_390, 100, 66, 4, 31_523, 14_542, 1_172, 0, 0, 28, 72, 28, 72, 6, 2, 20, 0, 0,
        ],
        [
            106_386, 105_015, 51_580, 51_581, 96_609, 52_198, 106_386, 0, 0, 52_198, 52_198,
            52_198, 52_198, 0, 40_788, 49_222, 0, 0,
        ],
    ),
    // Guarded, warm: positive prefixes retain prior successful charges; zero prefixes are initial preflights.
    (
        Operation::Guarded,
        true,
        [
            106_314, 100, 66, 4, 31_651, 258, 1_172, 0, 0, 28, 0, 28, 72, 6, 2, 20, 0, 0,
        ],
        [
            106_310, 104_939, 51_516, 51_517, 96_533, 51_840, 106_310, 0, 0, 95_544, 0, 30_030,
            30_030, 0, 40_736, 49_158, 0, 0,
        ],
    ),
];

/// Every positive ceiling has a typed one-below refusal; zero ceilings execute successfully.
/// ´test:integration:half-pi-checking-boundaries´
#[test]
fn half_pi_checking_boundaries() -> TestResult {
    for (operation, warm, costs, prefixes) in COSTS {
        verify(
            &KINDS,
            |kind| success(operation, warm, kind, costs[0]),
            &costs,
            &prefixes,
            |kind, amount| attempt(operation, warm, kind, amount),
        )?;
    }
    Ok(())
}

/// Operation, warmth, complete Work, bit ceilings and failed Work prefixes.
type BitRow = (Operation, bool, u64, [u64; 2], [u64; 2]);

/// Bit refusals retain the literal successful prefix for each independently measured row.
const BITS: [BitRow; 4] = [
    (Operation::Check, false, 41_964, [65, 66], [525, 10_073]),
    (Operation::Check, true, 41_930, [65, 66], [525, 10_051]),
    (Operation::Guarded, false, 106_390, [2, 2], [33_997, 33_869]),
    (Operation::Guarded, true, 106_314, [2, 2], [33_933, 33_805]),
];

/// Concrete integer components and exact arithmetic refuse before oversized allocation.
/// ´test:integration:half-pi-checking-bits´
#[test]
fn half_pi_checking_bits() -> TestResult {
    let kinds = [BudgetKind::ComponentBits, BudgetKind::IntermediateBits];
    for (operation, warm, work, costs, prefixes) in BITS {
        verify(
            &kinds,
            |kind| success(operation, warm, kind, work),
            &costs,
            &prefixes,
            |kind, amount| attempt(operation, warm, kind, amount),
        )?;
    }
    Ok(())
}
