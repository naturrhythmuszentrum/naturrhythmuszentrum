// SPDX-License-Identifier: AGPL-3.0-only
//! Shared setup for crate tests with internal access.
//!
//! Compiled only in the library test binary.
//!
//! Inline unit tests keep their setup local and never import this harness.

mod proof_seam;

#[expect(
    clippy::redundant_pub_crate,
    reason = "residual ownership tests share public fixtures"
)]
#[expect(
    dead_code,
    reason = "the public client suite exercises the remaining fixture methods"
)]
pub(crate) mod series_residual;

#[expect(clippy::redundant_pub_crate, reason = "shared graph resource ceilings")]
pub(crate) mod trig_limits;
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared portable syntax fixtures"
)]
pub(crate) mod trig_replay;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared test helpers stay crate-visible inside the private harness"
)]
pub(crate) mod common;

#[allow(
    dead_code,
    clippy::redundant_pub_crate,
    reason = "the solver fixture uses the shared graph budget"
)]
pub(crate) mod budgets;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared test helpers stay crate-visible inside the private harness"
)]
pub(crate) mod frontier;
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared test helpers stay crate-visible inside the private harness"
)]
pub(crate) mod frozen;
#[expect(clippy::redundant_pub_crate, reason = "shared crate case fixtures")]
pub(crate) mod native;
#[path = "solve_elementary_public.rs"]
#[allow(
    dead_code,
    unused_imports,
    clippy::redundant_pub_crate,
    reason = "the joint checker reuses one checked public solver theorem fixture"
)]
pub(crate) mod solve_elementary_public;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared crate boundary evidence fixtures"
)]
pub(crate) mod boundary_native;
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared internal distribution evidence"
)]
pub(crate) mod distribution_native;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared admission fixtures stay crate-visible"
)]
pub(crate) mod admission;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_numeric;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_graph;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_coefficients;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_elementary;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_orbits;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_blind;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_rational;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_linear;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared solving fixtures remain crate-visible"
)]
pub(crate) mod solve_local;

#[expect(
    clippy::redundant_pub_crate,
    reason = "family crate tests share original public sort fixtures"
)]
#[expect(
    dead_code,
    reason = "the same fixture also serves public admission tests"
)]
pub(crate) mod sorts;

#[path = "sort_routing.rs"]
#[expect(
    clippy::redundant_pub_crate,
    reason = "original routing fixture is shared with unit controls"
)]
pub(crate) mod sort_routing;

#[expect(
    clippy::redundant_pub_crate,
    reason = "replay tests share ledgers and syntax-only proposals"
)]
pub(crate) mod replay_answer;

#[expect(
    clippy::redundant_pub_crate,
    reason = "crate tests attribute replay Work without changing production accounting"
)]
pub(crate) mod work_trace;

#[expect(
    clippy::redundant_pub_crate,
    reason = "agreement tests share the independent exclusion oracle"
)]
pub(crate) mod exclusion_oracle;
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared structural trigonometric fixtures"
)]
pub(crate) mod trig;

#[expect(clippy::redundant_pub_crate, reason = "shared half-Pi fixtures")]
#[expect(dead_code, reason = "public and private fixtures use different fields")]
pub(crate) mod half_pi;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared half-Pi resource fixtures"
)]
pub(crate) mod half_pi_limits;

#[expect(
    clippy::redundant_pub_crate,
    reason = "shared structural totality fixtures"
)]
#[expect(
    dead_code,
    reason = "the public suite exercises the other totality cases"
)]
pub(crate) mod defined_total;
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared independent resource inventory"
)]
#[expect(
    dead_code,
    reason = "the public suite exercises production and replay inventories"
)]
pub(crate) mod defined_total_minimal;
