// SPDX-License-Identifier: AGPL-3.0-only
//! Metered rational endpoint arithmetic and independently checked enclosure evidence.
//!
//! Both entry points mutate the graph when they retain checked evidence:
//! ```
//! use nrz_cas::{Cas, Fault};
//! use nrz_cas::limits::Budget;
//! use nrz_cas::enclosure::{EnclosureRequest, RefinementPolicy, EnclosureCertificate};
//! fn calls(cas: &mut Cas, request: &EnclosureRequest, policy: RefinementPolicy,
//!          certificate: &EnclosureCertificate, budget: &mut Budget) -> Result<(), Fault> {
//!     cas.enclose(request, policy, budget, &mut |_| false)?;
//!     cas.check_enclosure(request, policy, certificate, budget, &mut |_| false)?;
//!     Ok(())
//! }
//! ```
//! A shared reference does not grant an alternate producer route:
//! ```compile_fail,E0596
//! use nrz_cas::{Cas, Fault};
//! use nrz_cas::limits::Budget;
//! use nrz_cas::enclosure::{EnclosureRequest, RefinementPolicy};
//! fn shared(cas: &Cas, request: &EnclosureRequest, policy: RefinementPolicy,
//!           budget: &mut Budget) -> Result<(), Fault> {
//!     cas.enclose(request, policy, budget, &mut |_| false)?;
//!     Ok(())
//! }
//! ```
//! Nor does it grant a non-retaining checker route:
//! ```compile_fail,E0596
//! use nrz_cas::{Cas, Fault};
//! use nrz_cas::limits::Budget;
//! use nrz_cas::enclosure::{EnclosureRequest, RefinementPolicy, EnclosureCertificate};
//! fn shared(cas: &Cas, request: &EnclosureRequest, policy: RefinementPolicy,
//!           certificate: &EnclosureCertificate, budget: &mut Budget) -> Result<(), Fault> {
//!     cas.check_enclosure(request, policy, certificate, budget, &mut |_| false)?;
//!     Ok(())
//! }
//! ```

mod checker;
mod clamp;
mod derivative;
mod exp;
mod interval;
pub mod lc_affine_fibre;
pub(crate) mod lc_future_fibre_map;
pub mod lc_future_ray;
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "finite union faces await their authenticated time-piece receipt"
    )
)]
pub(crate) mod lc_future_union;
#[allow(
    dead_code,
    reason = "no production consumer until the LC relation owner cites the receipt"
)]
pub(crate) mod lc_joint;
pub use crate::graph::CheckedFutureRay;
pub use crate::region_check::SelectorPartition;
pub use lc_future_fibre_map::{
    BridgeFrame, BridgeLinearOrder, BridgeLink, BridgePath, BridgePremise, BridgeProposal,
    BridgeStep, BridgeTurn, ProducedBridge,
};
/// Portable checked union request and receipt surface.
pub use lc_future_union::{
    ExpectedUnionRequest, Receipt as LcFutureUnionReceipt, UnionBridgeClaim,
    UnionBridgeCoordinates, UnionBridgeEvidence, UnionBridgeObservation, UnionConstructionRequest,
    UnionCoverEdge, UnionCoverForm, UnionCoverNode, UnionInitialRestriction, UnionProof,
    UnionQuestion, UnionRootBranchBinding,
};
pub use lc_joint::CheckedJointQuestion;
pub mod lc_root;
pub mod lc_source_substitution;
mod log;
mod model;
mod planning;
mod power;
pub mod prepared_expm1;
mod producer;
mod roots;
mod saturating;
mod scope;
mod service;
#[cfg(test)]
mod tests;
mod wire;

/// Location of enclosure validation and resource accounting.
const AT: crate::Location = crate::Location::new("rational enclosure evaluator");
/// Distinct interruption marker, never a mathematical refusal.
const INTERRUPTED: crate::Location = crate::Location::new("enclosure interrupted");

/// Charge the deterministic boundary before observing interruption.
fn boundary(
    budget: &mut crate::budget::Budget,
    interrupt: &mut impl FnMut(crate::budget::BudgetUsage) -> bool,
) -> Result<(), crate::Fault> {
    budget.work(1, AT)?;
    if interrupt(budget.usage()) {
        return Err(crate::Fault::invalid(
            crate::InvalidCode::Policy,
            INTERRUPTED,
        ));
    }
    Ok(())
}

/// Conservative retained receipt size including all endpoint components and original handles.
pub(crate) fn footprint(value: &CheckedEnclosure) -> u64 {
    derivative::bytes(&value.certificate.derivatives)
        .saturating_add(power::bytes(&value.certificate.powers))
        .saturating_add(exp::bytes(&value.certificate.exponentials))
        .saturating_add(log::bytes(&value.certificate.logarithms))
        .saturating_add(
            value.certificate.records.iter().fold(
                u64::try_from(value.certificate.scope.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(request_bytes(&value.request))
                    .saturating_add(interval_bytes(&value.interval))
                    .saturating_add(512),
                |size, interval| size.saturating_add(interval_bytes(interval)),
            ),
        )
}

/// Reserve a worst-case receipt from the admitted source size and component ceiling.
fn receipt_reservation(
    cas: &crate::Cas,
    request: &EnclosureRequest,
    scope_len: usize,
    budget: &mut crate::budget::Budget,
) -> Result<u64, crate::Fault> {
    let count = cas
        .state
        .expression(cas.checked(&request.target, budget)?, budget)?
        .unfolded;
    let endpoint = budget
        .limits()
        .component_bits
        .div_ceil(8)
        .saturating_mul(16)
        .saturating_add(128);
    // A log record adds twelve series intervals and four rational reduction fields;
    // sixteen interval slots also cover their fixed metadata and the result record.
    let power_slots = cas
        .state
        .expression(cas.checked(&request.target, budget)?, budget)?;
    if power_slots.enclosure_power.present || power_slots.enclosure_derivative != 0 {
        return Ok(power_slots
            .enclosure_power
            .slots
            .saturating_add(1)
            .saturating_mul(endpoint)
            .saturating_add(u64::try_from(scope_len).unwrap_or(u64::MAX))
            .saturating_add(request_bytes(request))
            .saturating_add(512));
    }
    let multiplier = if cas
        .state
        .expression(cas.checked(&request.target, budget)?, budget)?
        .enclosure_exp
        .present
    {
        24
    } else if cas
        .state
        .expression(cas.checked(&request.target, budget)?, budget)?
        .enclosure_logs
    {
        16
    } else {
        1
    };
    Ok(count
        .saturating_mul(multiplier)
        .saturating_add(1)
        .saturating_mul(endpoint)
        .saturating_add(u64::try_from(scope_len).unwrap_or(u64::MAX))
        .saturating_add(request_bytes(request))
        .saturating_add(512))
}

/// Size the supplied transcript before checking or copying any of its records.
fn certificate_bytes(value: &EnclosureCertificate) -> u64 {
    derivative::bytes(&value.derivatives)
        .saturating_add(power::bytes(&value.powers))
        .saturating_add(exp::bytes(&value.exponentials))
        .saturating_add(log::bytes(&value.logarithms))
        .saturating_add(
            value.records.iter().fold(
                u64::try_from(value.scope.len())
                    .unwrap_or(u64::MAX)
                    .saturating_add(128),
                |bytes, record| bytes.saturating_add(interval_bytes(record)),
            ),
        )
}

/// Bound the request payload retained in a checked receipt.
fn request_bytes(value: &EnclosureRequest) -> u64 {
    let start = match &value.goal {
        EnclosureGoal::Width => 0,
        EnclosureGoal::AtMost(n) | EnclosureGoal::LessThan(n) | EnclosureGoal::Equal(n) => {
            number_bytes(n)
        }
    };
    value
        .coordinates
        .iter()
        .fold(start.saturating_add(256), |sum, v| {
            sum.saturating_add(interval_bytes(&v.interval))
                .saturating_add(128)
        })
}

/// Conservatively account for exact rational components.
fn number_bytes(number: &crate::Rational) -> u64 {
    let (n, d) = number.component_bits();
    n.div_ceil(8)
        .saturating_add(d.div_ceil(8))
        .saturating_mul(4)
        .saturating_add(128)
}

/// Account for both endpoint components and interval metadata.
fn interval_bytes(value: &Interval) -> u64 {
    [value.lower(), value.upper()]
        .iter()
        .fold(128_u64, |sum, number| {
            let (n, d) = number.component_bits();
            sum.saturating_add(
                n.div_ceil(8)
                    .saturating_add(d.div_ceil(8))
                    .saturating_mul(4),
            )
        })
}

pub use derivative::{DerivativeEvidence, DerivativeRule, DerivativeStep};
pub use exp::{ExpEndpoint, ExpEvidence, ExpSeries};
pub use interval::Interval;
pub use log::{LogEndpoint, LogEvidence, LogSeries};
pub use model::{
    CheckedEnclosure, CoordinateBound, EnclosureCertificate, EnclosureGoal, EnclosureOutcome,
    EnclosureReport, EnclosureRequest, RefinementPolicy, UndecidedReason,
};
pub use power::{PowerEvidence, PowerRoute};

/// Closed formal register; no unimplemented analytic schema grants authority.
pub const ENCLOSURE_SCHEMAS: [crate::emptiness::LemmaSchema; 20] = [
    crate::emptiness::LemmaSchema {
        name: "enclosure.rational-inclusion",
        label: "thm:cas:enclosure-rational-inclusion",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The original rational expression lies in the checked interval throughout its ordered box under its original context.",
        premises: "Original `DomainGuard`, exact `Equality` and endpoint `Enclosure` relations, with `NonZero` for each divisor; all operands are checked before any simplification.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.root-grid",
        label: "thm:cas:enclosure-root-grid",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The nonnegative square root lies between the checked dyadic endpoints; nested instances enclose fourth roots and rational operand steps retain their own inclusion law.",
        premises: "Original `DomainGuard`, `NonNegative` radicand, `IntegerRange` for the grid, exact `Equality` for scaling and operand `Enclosure`; every rational operand step is independently checked.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.log-atanh",
        label: "thm:cas:enclosure-log-atanh",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The positive target reduced as x=2^k*m is enclosed by finite atanh sums and geometric tails, including the one-third instance for log two. The law includes the analytic identity, convergence, monotonicity and tail inequality; finite tests do not prove those analytic premises.",
        premises: "Original `DomainGuard`, `StrictSign` for the argument, exact `Equality` for reduction, `IntegerRange` for the exponent and term count, and `Enclosure` for reconstructed partial sums and log two.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.exp-taylor",
        label: "thm:cas:enclosure-exp-taylor",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The real exponential lies in the checked Taylor-tail enclosure after exact binary reduction, interval squarings and negative-argument reciprocal. The analytic series, addition law and monotonicity belong to this law; finite samples do not prove them.",
        premises: "Original `DomainGuard`, exact reduction `Equality`, `NonNegative` reduced argument, `IntegerRange` for reduction and degree, `StrictSign` for the tail denominator, and `Enclosure` for every recurrence and reconstruction.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.sigmoid-compose",
        label: "thm:cas:enclosure-sigmoid-compose",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The logistic sigmoid is enclosed by its sign-selected exponential quotient, exact half at zero, monotone endpoints and intersection with its proved range. Symmetry and range are analytic identities, not empirical clamps.",
        premises: "Original `DomainGuard`, composition `Equality`, `NonNegative` or `StrictSign` for the original branch, `StrictSign` for each denominator, and `Enclosure` under `enclosure.exp-taylor@1` for each transformed original argument.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.tanh-compose",
        label: "thm:cas:enclosure-tanh-compose",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The real hyperbolic tangent is enclosed by its checked exponential quotient, odd reflection, exact zero and monotone intersection with its proved range. Cancellation error remains in the bound; oddness retains every original argument and premise.",
        premises: "Original `DomainGuard`, composition `Equality`, `NonNegative` or `StrictSign` for the original branch, `StrictSign` for each denominator, and `Enclosure` under `enclosure.exp-taylor@1` for twice the negative original magnitude.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.positive-power",
        label: "thm:cas:enclosure-positive-power",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "A strictly positive base raised to its fixed reduced rational exponent lies in the checked route enclosure. Integral squaring, repeated roots and logarithm-exponential composition denote the same real power; negative exponents reverse endpoint order through reciprocal.",
        premises: "Original `DomainGuard`, `StrictSign` for the base, exact `Equality` for exponent and route identity, `IntegerRange` for bounded powers and roots, and `Enclosure` under each component schema actually used.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.smooth-derivative",
        label: "thm:cas:enclosure-smooth-derivative",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The closed first-derivative identities and ordered chain rules enclose the derivative of the original supported expression over its complete ordered coordinate box. Strict domains establish smoothness on a neighborhood; a midpoint or callback grants no authority.",
        premises: "Original `DomainGuard`, reconstructed `Differentiable` and `Derivative` identities, exact `Equality` of the original coordinate and ordered source, `NonZero` or `StrictSign` for required domains, and separate full-box `Enclosure` premises for every constituent.",
    },
    crate::emptiness::LemmaSchema {
        name: "enclosure.clamp-generalized",
        label: "thm:cas:enclosure-clamp-generalized",
        version: 1,
        standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
        statement: "The closed clamp composition encloses its branchwise values. Under the checked continuous smooth responsive extension, its generalized first derivative is enclosed by the responsive derivative above the wall, zero below it, and their convex hull at a touching or crossing box. An uncertain wall is included throughout; no classical derivative at a kink follows.",
        premises: "Original `DomainGuard`, exact `Equality` at the common join, `Cover` of the constant and responsive regions, and `Enclosure` for values; generalized derivatives additionally require reconstructed `Differentiable` and `Derivative` premises on the complete responsive extension, with every strict domain retained.",
    },
    prepared_expm1::SCHEMA,
    lc_affine_fibre::SCHEMA,
    lc_affine_fibre::CLOCK_PHASE_SCHEMA,
    lc_affine_fibre::TIMING_CLOCK_PHASE_SCHEMA,
    lc_future_ray::SCHEMA,
    lc_future_fibre_map::SCHEMA,
    lc_future_union::SCHEMA,
    lc_root::SCHEMA,
    lc_source_substitution::SCHEMA,
    crate::trig::taylor::SCHEMA,
    crate::trig::phase::SCHEMA,
];

/// Exhaustive interval-law dispatcher; prepared schedule authority has its own checker.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EnclosureLaw {
    /// Exact rational endpoint relations and outward coarsening.
    RationalInclusion,
    /// Zero-capable square-root grid relations, composed with checked rational operands.
    RootGrid,
    /// Finite atanh tails over positive inputs, with checked operand laws.
    LogAtanh,
    /// Checked Taylor tails, binary squaring and negative-argument reciprocals.
    ExpTaylor,
    /// Sign-selected logistic composition of checked exponential premises.
    SigmoidCompose,
    /// Checked exponential quotient and odd reflection for hyperbolic tangent.
    TanhCompose,
    /// Strictly positive base and exact rational exponent with checked route.
    PositivePower,
    /// Closed first derivative with independently checked full-box premises.
    SmoothDerivative,
    /// Clamp values and generalized derivatives with checked branch coverage and regularity.
    ClampGeneralized,
}

impl EnclosureLaw {
    /// Registered schema name, semantic version, premises and standing.
    #[must_use]
    pub const fn formal_schema(self) -> &'static crate::emptiness::LemmaSchema {
        match self {
            Self::RationalInclusion => &ENCLOSURE_SCHEMAS[0],
            Self::RootGrid => &ENCLOSURE_SCHEMAS[1],
            Self::LogAtanh => &ENCLOSURE_SCHEMAS[2],
            Self::ExpTaylor => &ENCLOSURE_SCHEMAS[3],
            Self::SigmoidCompose => &ENCLOSURE_SCHEMAS[4],
            Self::TanhCompose => &ENCLOSURE_SCHEMAS[5],
            Self::PositivePower => &ENCLOSURE_SCHEMAS[6],
            Self::SmoothDerivative => &ENCLOSURE_SCHEMAS[7],
            Self::ClampGeneralized => &ENCLOSURE_SCHEMAS[8],
        }
    }
}

/// Derive a fixed-size grammar summary at ordinary original-expression admission.
pub(crate) fn supported_shape(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<bool, crate::Fault> {
    use crate::model::Operator;
    let arity = match operator {
        Operator::Rational(_) | Operator::Free(_) => 0,
        Operator::GeneralPower(crate::model::Branch::StrictReal)
            if operands.len() == 2
                && matches!(&state.expression(operands[1], budget)?.operator, Operator::Rational(value) if value.is_half()) =>
        {
            2
        }
        Operator::Neg
        | Operator::NaturalLog
        | Operator::Exponential
        | Operator::Sigmoid
        | Operator::Tanh => 1,
        Operator::Derivative(_)
            if operands.len() == 1
                && state.expression(operands[0], budget)?.enclosure_derivative == 0
                && state.expression(operands[0], budget)?.enclosure_clamp
                    == crate::enclosure::ClampShape::Smooth =>
        {
            1
        }
        Operator::GeneralizedDerivative(_)
            if operands.len() == 1
                && state.expression(operands[0], budget)?.enclosure_derivative == 0
                && state.expression(operands[0], budget)?.enclosure_clamp
                    == crate::enclosure::ClampShape::Value =>
        {
            1
        }
        Operator::ClampFloor if clamp::shape(state, operands, budget)? => 2,
        Operator::PositivePower
            if operands.len() == 2
                && matches!(&state.expression(operands[1], budget)?.operator, Operator::Rational(r) if r.component_bits().0 <= 63 && r.component_bits().1 <= 64) =>
        {
            2
        }
        Operator::Add | Operator::Sub | Operator::Mul | Operator::Div => 2,
        _ => return Ok(false),
    };
    if operands.len() != arity {
        return Ok(false);
    }
    for id in operands {
        if !state.expression(*id, budget)?.supported_enclosure
            || state.expression(*id, budget)?.enclosure_clamp
                == crate::enclosure::ClampShape::Generalized
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Propagate the root-law family without walking the expression closure at preflight.
pub(crate) fn has_roots(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<bool, crate::Fault> {
    if !supported_shape(state, operator, operands, budget)? {
        return Ok(false);
    }
    if matches!(operator, crate::model::Operator::PositivePower)
        && matches!(&state.expression(operands[1], budget)?.operator, crate::model::Operator::Rational(r) if r.is_bounded_dyadic() && !r.is_integer())
    {
        return Ok(true);
    }
    if matches!(operator, crate::model::Operator::GeneralPower(_)) {
        return Ok(true);
    }
    for id in operands {
        if state.expression(*id, budget)?.enclosure_roots {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Fixed-size log metadata avoids an unpaid closure walk during sizing preflight.
pub(crate) fn log_metadata(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<(bool, Option<u32>), crate::Fault> {
    use crate::model::Operator;
    if !supported_shape(state, operator, operands, budget)? {
        return Ok((false, None));
    }
    if matches!(operator, Operator::PositivePower)
        && matches!(&state.expression(operands[1], budget)?.operator, Operator::Rational(r) if !r.is_bounded_dyadic())
    {
        return Ok((true, None));
    }
    if matches!(operator, Operator::NaturalLog) {
        let child = state.expression(operands[0], budget)?;
        let bound = if let Operator::Rational(value) = &child.operator {
            let (n, d) = value.component_bits();
            u32::try_from(n.abs_diff(d))
                .ok()
                .and_then(|k| k.checked_add(1))
        } else {
            None
        };
        return Ok((true, bound));
    }
    let mut found = false;
    let mut bound = Some(0);
    for id in operands {
        let child = state.expression(*id, budget)?;
        if child.enclosure_logs {
            found = true;
            bound = bound.zip(child.enclosure_log_bound).map(|(a, b)| a.max(b));
        }
    }
    Ok((found, bound))
}

/// Resident capability summary separates family presence from a known reduction bound.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct AnalyticShape {
    /// Whether the original expression contains this implemented analytic family.
    pub(crate) present: bool,
    /// A conservative reduction bound, absent for an unevaluated composite operand.
    pub(crate) reduction: Option<u32>,
}

/// Fixed-size exponential metadata avoids an unpaid closure walk during sizing preflight.
pub(crate) fn exp_metadata(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<AnalyticShape, crate::Fault> {
    use crate::model::Operator;
    if !supported_shape(state, operator, operands, budget)? {
        return Ok(AnalyticShape::default());
    }
    if matches!(operator, Operator::PositivePower)
        && matches!(&state.expression(operands[1], budget)?.operator, Operator::Rational(r) if !r.is_bounded_dyadic())
    {
        return Ok(AnalyticShape {
            present: true,
            reduction: None,
        });
    }
    if matches!(
        operator,
        Operator::Exponential | Operator::Sigmoid | Operator::Tanh
    ) {
        let child = state.expression(operands[0], budget)?;
        let bound = if let Operator::Rational(value) = &child.operator {
            let (n, d) = value.component_bits();
            u32::try_from(
                n.saturating_add(if matches!(operator, Operator::Tanh) {
                    3
                } else {
                    2
                })
                .saturating_sub(d),
            )
            .ok()
        } else {
            None
        };
        return Ok(AnalyticShape {
            present: true,
            reduction: bound,
        });
    }
    let mut found = false;
    let mut bound = Some(0);
    for id in operands {
        let child = state.expression(*id, budget)?;
        if child.enclosure_exp.present {
            found = true;
            bound = bound
                .zip(child.enclosure_exp.reduction)
                .map(|(a, b)| a.max(b));
        }
    }
    Ok(AnalyticShape {
        present: found,
        reduction: bound,
    })
}

/// Propagate completed composition families without an unpaid preflight traversal.
pub(crate) fn saturation_metadata(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<u8, crate::Fault> {
    let mut family = match operator {
        crate::model::Operator::Sigmoid => 1,
        crate::model::Operator::Tanh => 2,
        _ => 0,
    };
    for id in operands {
        family = family.max(state.expression(*id, budget)?.enclosure_saturation);
    }
    Ok(family)
}

/// Propagate power presence from original operands without preflight traversal.
pub(crate) fn has_powers(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<bool, crate::Fault> {
    if matches!(operator, crate::model::Operator::PositivePower) {
        return Ok(true);
    }
    for id in operands {
        if state.expression(*id, budget)?.enclosure_power.present {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Reserve actual bounded route slots, rather than every route's maximum at every node.
pub(crate) fn receipt_slots(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<u64, crate::Fault> {
    use crate::model::Operator;
    let mut slots: u64 = match operator {
        Operator::NaturalLog => 16,
        Operator::Exponential | Operator::Sigmoid | Operator::Tanh => 24,
        Operator::PositivePower if operands.len() == 2 => {
            match &state.expression(operands[1], budget)?.operator {
                Operator::Rational(exponent) => exponent
                    .bounded_power_roots()
                    .map_or(43, |roots| u64::from(roots) + 2),
                _ => 43,
            }
        }
        Operator::Derivative(_) | Operator::GeneralizedDerivative(_) if operands.len() == 1 => {
            state
                .expression(operands[0], budget)?
                .unfolded
                .saturating_add(1)
        }
        _ => 1,
    };
    for id in operands {
        slots = slots.saturating_add(state.expression(*id, budget)?.enclosure_power.slots);
    }
    Ok(slots)
}

/// Fixed-width original power metadata supports zero-Work preflight and receipt reservation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PowerShape {
    /// Whether any original node has a positive-power law.
    pub(crate) present: bool,
    /// Conservative number of interval slots in its complete receipt.
    pub(crate) slots: u64,
}

/// Compute the bounded power grammar and its conservative receipt reservation together.
pub(crate) fn power_metadata(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<PowerShape, crate::Fault> {
    Ok(PowerShape {
        present: has_powers(state, operator, operands, budget)?,
        slots: receipt_slots(state, operator, operands, budget)?,
    })
}

/// Keep unsupported higher derivatives outside the preflight grammar.
pub(crate) fn derivative_depth(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<u8, crate::Fault> {
    let mut depth = 0;
    for id in operands {
        depth = depth.max(state.expression(*id, budget)?.enclosure_derivative);
    }
    Ok(depth.saturating_add(u8::from(matches!(
        operator,
        crate::model::Operator::Derivative(_) | crate::model::Operator::GeneralizedDerivative(_)
    ))))
}

/// Closed original grammar states, ordered by propagation strength.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum ClampShape {
    /// No clamp or generalized query occurs.
    Smooth,
    /// A clamp occurs without a generalized query.
    Value,
    /// A terminal generalized query occurs.
    Generalized,
}

/// Distinguish clamp values and generalized derivatives in preflight metadata.
pub(crate) fn clamp_metadata(
    state: &crate::graph::State,
    operator: &crate::model::Operator,
    operands: &[crate::graph::LogicalId],
    budget: &mut crate::budget::Budget,
) -> Result<ClampShape, crate::Fault> {
    let mut kind = match operator {
        crate::model::Operator::ClampFloor => ClampShape::Value,
        crate::model::Operator::GeneralizedDerivative(_) => ClampShape::Generalized,
        _ => ClampShape::Smooth,
    };
    for id in operands {
        kind = kind.max(state.expression(*id, budget)?.enclosure_clamp);
    }
    Ok(kind)
}
