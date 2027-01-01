// SPDX-License-Identifier: AGPL-3.0-only
//! Direct public-contract laws, refusals, boundaries and determinism.

mod graph;
mod lattice_basis;
mod lattice_enclosures;
mod numbers;
mod proofs;
mod representation;
mod search;
mod series_arithmetic;
mod series_boundaries;
mod series_calculus;
mod series_compose;
mod series_joins;
mod series_object;
mod series_object_work;
mod series_oracles;
#[expect(
    clippy::redundant_pub_crate,
    reason = "Independent integration oracles share internal conformance fixtures"
)]
pub(crate) mod series_reciprocal;
mod series_residual;
mod series_scalar;
mod series_source;
mod square_free;

mod case_refinement;
mod case_substitution;
mod cases;
mod domain;

mod boundary;

mod boundary_policy;
mod boundary_spaces;
mod distribution_limits;
mod distribution_refusals;
mod distribution_syntax;
mod distributions;

mod calculus_registry;
mod parser;
mod parser_equalities;
mod split;

mod germs;

mod primitive_unique;
mod pullbacks;

mod admission;

mod solve_numeric;

mod solve_graph;

mod solve_coefficients;

mod solve_elementary;

mod solve_orbits;

mod solve_blind;

mod solve_rational;

mod solve_linear;

mod solve_local;

mod sorts;

mod sort_routing;

mod coefficient_evaluation;

mod solve_real;

mod wire_answer;

mod readings;

mod reading_proofs;
mod reading_sharing;

mod reading_limits;

mod entry_limits;
mod entry_sets;

mod dependency_limits;
mod dependency_refusals;

mod map_inverses;

mod map_inverse_limits;

mod reuse_keys;

mod reuse_limits;

mod jacobians;

mod jacobian_limits;

mod jacobian_cache;

mod jacobian_composition;
mod jacobian_reuse_limits;

mod retained_payload;

mod witness_export;

mod strict_sign;

mod emptiness;

mod formal_register;

mod hypothesis_kinds;

mod proof_citations;

mod schema_standing;

mod decision_baseline;

mod decision_cuts;

mod decision_enclosures;
mod decision_kernel;
mod decision_partitions;

mod decision_introductions;

mod integer_cases;

mod pi_bounds;

mod decision_pi;
mod elementary_chain;
mod half_pi;
mod half_pi_work;
mod opaque;
mod trig;
mod trig_values;
mod trig_values_work;
mod trig_work;

mod trig_defined;
mod trig_defined_work;
mod trig_parity;

mod endpoint_hypotheses;
mod endpoint_hypotheses_work;
mod scalar_transport;
mod series_transform;
mod trig_minus_one;
mod trig_minus_one_work;
mod trig_parity_work;

mod defined_total;

mod defined_total_frames;

mod defined_total_walk;

mod lc_future_union_external;
mod lc_future_union_producers;

mod pi_forward_cut;
