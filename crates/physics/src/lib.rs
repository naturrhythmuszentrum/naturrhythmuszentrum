// SPDX-License-Identifier: AGPL-3.0-only
#![doc = include_str!("../README.md")]
#![expect(
    clippy::multiple_crate_versions,
    reason = "matrix and bindings carry duplicate transitive dependency versions"
)]

mod lc;

pub use lc::{
    LcBoundPlan, LcCurrentCovarianceSlot, LcCurrentSlot, LcEnergySlot, LcFrequencySlot,
    LcImpedanceSlot, LcPhaseValueSlot, LcPlan, LcPlanError, LcPlanSlot, LcSlotBinding,
};
