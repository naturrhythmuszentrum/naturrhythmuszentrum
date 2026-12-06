// SPDX-License-Identifier: AGPL-3.0-only
//! Public semantic admission and refusal contracts.

mod contraction;
mod evidence;
mod pairing;

mod sensitivity;
mod sensitivity_limits;

mod constants;
mod implicit;
mod implicit_limits;

mod real_symbols;

mod schema_constants;

mod admission;

mod readings;

mod reading_limits;

mod companion_readings;
mod representations;

mod reading_sources;

mod reading_operations;

mod coordinate_normalization;
mod lc_root_limits;
mod lc_roots;

mod spectral;

mod count_baseline;
mod decision_baseline;

mod decision_admission;
mod decision_fixture;

mod count_descriptor;
mod lc_count;

mod decision_association;

mod lattice_baseline;

mod lattice_cache;
mod lattice_coordinate;
mod lattice_fixture;
mod lattice_output_work;
mod lattice_outputs;
mod lattice_physical;
mod lattice_points;
mod lattice_question;
mod lattice_refusals;
mod lattice_selection;
mod lattice_work;

mod lattice_attempt;
mod trig_lowering;
