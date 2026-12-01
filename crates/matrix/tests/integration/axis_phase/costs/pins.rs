// SPDX-License-Identifier: AGPL-3.0-only
//! Literal selected-preflight Work and retained-payload boundaries.

use super::fixture::Pin;
use nrz_scalar::{Precision, Scalar};

/// Native f32/f64 followed by original-block f32/f64, each negative/zero/undecided/positive.
/// Preparation deltas: outer cases 198 (62 retained kinds, 6 local kinds,
/// 56 identity, 74 vertices); center zero 132 (40, 6, 34, 52); undecided
/// 60 (18, 3, 15, 24) in the same term order.
/// Publication and later reads do not enter the retained CAS map.
const PINS: [[Pin; 4]; 4] = [
    [
        Pin {
            work: [309_975, 65, 34, 42],
            bytes: [57_976, 33_792, 33_792, 1_168],
        },
        Pin {
            work: [201_257, 65, 34, 34],
            bytes: [56_068, 17_132, 17_132, 1_168],
        },
        Pin {
            work: [55_223, 65, 34, 34],
            bytes: [30_343, 4_060, 4_060, 1_168],
        },
        Pin {
            work: [307_965, 65, 34, 42],
            bytes: [57_976, 33_792, 33_792, 1_168],
        },
    ],
    [
        Pin {
            work: [309_983, 65, 34, 42],
            bytes: [57_984, 33_808, 33_808, 1_176],
        },
        Pin {
            work: [201_265, 65, 34, 34],
            bytes: [56_076, 17_148, 17_148, 1_176],
        },
        Pin {
            work: [55_231, 65, 34, 34],
            bytes: [30_351, 4_076, 4_076, 1_176],
        },
        Pin {
            work: [307_973, 65, 34, 42],
            bytes: [57_984, 33_808, 33_808, 1_176],
        },
    ],
    [
        Pin {
            work: [387_356, 39_172, 39_141, 39_149],
            bytes: [57_008, 32_824, 32_824, 200],
        },
        Pin {
            work: [278_554, 39_130, 39_099, 39_099],
            bytes: [55_100, 16_164, 16_164, 200],
        },
        Pin {
            work: [132_520, 39_130, 39_099, 39_099],
            bytes: [29_375, 3_092, 3_092, 200],
        },
        Pin {
            work: [385_346, 39_172, 39_141, 39_149],
            bytes: [57_008, 32_824, 32_824, 200],
        },
    ],
    [
        Pin {
            work: [387_404, 39_172, 39_141, 39_149],
            bytes: [57_056, 32_880, 32_880, 248],
        },
        Pin {
            work: [278_602, 39_130, 39_099, 39_099],
            bytes: [55_148, 16_220, 16_220, 248],
        },
        Pin {
            work: [132_568, 39_130, 39_099, 39_099],
            bytes: [29_423, 3_148, 3_148, 248],
        },
        Pin {
            work: [385_394, 39_172, 39_141, 39_149],
            bytes: [57_056, 32_880, 32_880, 248],
        },
    ],
];

/// The format and original source route select literal evidence, never a raised policy.
pub(super) const fn pins<P: Scalar>(block: bool) -> [Pin; 4] {
    let format = match P::PRECISION {
        Precision::F32 => 0,
        Precision::F64 => 1,
    };
    PINS[format + if block { 2 } else { 0 }]
}
