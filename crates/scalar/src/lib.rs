// SPDX-License-Identifier: AGPL-3.0-only
#![doc = include_str!("../README.md")]

mod context;
mod conversion;
mod enclosure;
mod error;
mod finite;
mod format;
mod fused;
mod kernel;
#[expect(
    clippy::redundant_pub_crate,
    reason = "literal tokens and work counters are shared only inside private decoder modules"
)]
mod literal;
mod pi;
mod prepared_dyadic_power;
mod prepared_expm1;
mod prepared_phase;
mod prepared_sincos;
#[expect(
    clippy::redundant_pub_crate,
    reason = "rounded primitives are shared only between private arithmetic modules"
)]
mod primitive;
mod reduction;

pub use context::ArithmeticContext;
pub use conversion::{PrecisionChange, narrow, widen};
pub use enclosure::Enclosure;
pub use error::ArithmeticFailure;
pub use finite::Finite;
pub use format::{Precision, Scalar};
pub use kernel::{
    Dyadic, DyadicInterval, KernelBudget, KernelCertificate, KernelError, KernelEvaluation,
    KernelLaw, KernelUsage,
};
pub use literal::{DecodedLiteral, LiteralLimits, NumericLiteral};
pub use pi::{PiBounds, PiBudget, PiEnclosure, PiError, PiLimits, PiUsage};
pub use prepared_dyadic_power::{
    DyadicPowerFailure, DyadicPowerLimits, DyadicPowerOutput, DyadicPowerProgram,
};
pub use prepared_expm1::{ExpFailure, ExpInput, ExpOutput, ExpProgram};
pub use prepared_expm1::{Expm1Failure, Expm1Input, Expm1Output, Expm1Parameters, Expm1Program};
pub use prepared_expm1::{SigmoidFailure, SigmoidInput, SigmoidOutput, SigmoidProgram};
pub use prepared_phase::{
    PhaseCandidate, PhaseChartProgram, PhaseCoefficients, PhaseFailure, PhaseNativeEvaluation,
    PhaseNativeTrace, PhaseRatioStages, PhaseRecipe, PhaseRow, PhaseSearch, PhaseShift,
};
pub use prepared_sincos::{
    SincosAlternative, SincosCoefficients, SincosCriticalGuard, SincosCriticalStatus,
    SincosFailure, SincosInputStratum, SincosOutput, SincosProgram,
};
pub use reduction::{dot, norm_upper, sum};

#[cfg(any(doc, doctest))]
#[path = "../tests/conformance/type_twins.rs"]
mod type_twins;

pub use prepared_expm1::{TanhFailure, TanhInput, TanhOutput, TanhProgram};
