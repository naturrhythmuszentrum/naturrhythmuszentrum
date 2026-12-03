// SPDX-License-Identifier: AGPL-3.0-only
//! Execute the example's own deterministic boundary and receipt controls.

#[path = "../examples/prepared_dyadic_power_measurements.rs"]
#[allow(
    dead_code,
    reason = "the integration target exercises the example's private controls"
)]
mod harness;
