// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional analytic bound for the guarded two-reduction arctangent candidate.
//!
//! This checks a finite rational tail and the range in which the two half-angle
//! identities apply. Original Real-pair or Complex-target correspondence, chart
//! guards, native arithmetic and phase publication remain separate obligations.

use std::cmp::Ordering;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId};
use crate::model::{AtomicSort, Field, Operator, Sort};
use crate::number::Rational;
use crate::proof_model::{DomainContract, Statement, VerifiedWitness};
use crate::solving::{RealSignConclusion, SolveStatement};

pub(crate) mod argument;
mod rectangle;
pub use rectangle::{
    CheckedPhaseRectangleCover, PhaseRectangleFace, PhaseRectangleRow, check_phase_rectangle_cover,
};
mod transfer;
mod width;
pub use argument::{PhaseArgument, PhaseArgumentChart};
pub use transfer::{
    CheckedPhaseTransfer, PhaseBinaryFormat, PhaseTransferClaim, check_phase_transfer,
};
pub use width::{CheckedPhaseWidth, PhaseWidthClaim, PhaseWidthRecipe, check_phase_native_width};

/// Resource and invalid-claim location for the guarded arctangent theorem.
const AT: Location = Location::new("guarded phase arctangent remainder");
/// Resource and invalid-claim location for the original phase source shape.
const SOURCE_AT: Location = Location::new("guarded phase original source");
/// Resource and invalid-claim location for one original chart guard.
const CHART_AT: Location = Location::new("guarded phase chart signs");
/// Resource and invalid-claim location for original component definedness.
const DOMAIN_AT: Location = Location::new("guarded phase original domain");
/// Resource and invalid-claim location for positive original normalization.
const NORMAL_AT: Location = Location::new("guarded phase positive normalization");
/// Resource and invalid-claim location for an original disjoint chart cover.
const COVER_AT: Location = Location::new("guarded phase original chart cover");

/// The six disjoint sign charts of one nonzero original Real pair.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum PhaseChart {
    /// Strictly positive real component; the imaginary component may have either sign.
    PositiveReal,
    /// Strictly negative real and strictly positive imaginary components.
    UpperLeft,
    /// Strictly negative real and strictly negative imaginary components.
    LowerLeft,
    /// Negative real axis, owning the positive-pi principal cut value.
    NegativeRealAxis,
    /// Positive imaginary axis.
    PositiveImaginaryAxis,
    /// Negative imaginary axis.
    NegativeImaginaryAxis,
}

/// Checked finite cover of one original source domain by distinct chart regions.
///
/// Every member has the exact sign proof of its named chart; the original
/// Cover and pairwise Disjoint theorem roots are retained in chart-key order.
/// This record is a retained component of the original `CheckedPhaseArgument`
/// statement family. It supplies chart partition authority to that family;
/// it does not stand for the statement, its principal inverse and range law,
/// consumer correspondence, or native numerical error authority.
#[derive(Clone, Debug)]
pub struct CheckedPhaseCover {
    /// Original source shared by every member.
    source: PhaseSource,
    /// Context of the global cover and disjoint theorems.
    context: Handle,
    /// Exact covered region.
    domain: Handle,
    /// Original sign proof roots in chart-key order.
    charts: Vec<PhaseCoveredChart>,
    /// Admissible region of each chart context.
    regions: Vec<Handle>,
    /// Complete-cover theorem root.
    cover_proof: Handle,
    /// Member-to-domain Subset theorem roots.
    subset_proofs: Vec<Handle>,
    /// Pairwise disjoint theorem roots.
    disjoint_proofs: Vec<Handle>,
}

/// Retained roots of one already checked original chart, without proof-byte copies.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseCoveredChart {
    /// Original chart key.
    chart: PhaseChart,
    /// Exact context whose admissible region is this cover member.
    context: Handle,
    /// Checked first-coordinate sign proof if this chart needs one.
    a_proof: Option<Handle>,
    /// Checked second-coordinate sign proof if this chart needs one.
    b_proof: Option<Handle>,
}

impl PhaseCoveredChart {
    /// Original chart key.
    #[must_use]
    pub const fn chart(&self) -> PhaseChart {
        self.chart
    }

    /// Exact chart context.
    #[must_use]
    pub const fn context(&self) -> &Handle {
        &self.context
    }

    /// Original sign proof roots in first, second order.
    #[must_use]
    pub const fn proof_roots(&self) -> (Option<&Handle>, Option<&Handle>) {
        (self.a_proof.as_ref(), self.b_proof.as_ref())
    }
}

/// Move only the already checked chart identities and proof roots into a cover.
fn covered_chart_root(chart: &CheckedPhaseChart) -> PhaseCoveredChart {
    PhaseCoveredChart {
        chart: chart.chart,
        context: chart.context.clone(),
        a_proof: chart.a_sign.as_ref().map(|witness| witness.proof().clone()),
        b_proof: chart.b_sign.as_ref().map(|witness| witness.proof().clone()),
    }
}

/// Existing checked facts for one original chart partition.
#[derive(Clone, Copy, Debug)]
pub struct PhaseCoverEvidence<'a> {
    /// Distinct chart sign checks in chart-key order.
    pub charts: &'a [CheckedPhaseChart],
    /// Complete Cover theorem for the original domain.
    pub cover: &'a VerifiedWitness,
    /// One member-to-domain Subset theorem per chart, in chart-key order.
    pub subsets: &'a [VerifiedWitness],
    /// Pairwise Disjoint theorems in ascending chart-pair order.
    pub disjoint: &'a [VerifiedWitness],
}

/// Verify every checked chart member lies inside the complete original domain.
fn checked_phase_subsets(
    cas: &Cas,
    context: &Handle,
    domain: &Handle,
    regions: &[Handle],
    subsets: &[VerifiedWitness],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let mut proofs = Vec::new();
    proofs
        .try_reserve_exact(subsets.len())
        .map_err(|_| Fault::allocation(COVER_AT))?;
    for (region, witness) in regions.iter().zip(subsets) {
        cas.checked(witness.proof(), budget)?;
        let expected = matches!(&witness.judgment().statement,
            Statement::Subset { subset, superset } if subset == region && superset == domain);
        if witness.judgment().context != *context || !expected {
            return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
        }
        proofs.push(witness.proof().clone());
    }
    Ok(proofs)
}

/// Fixed copied payload of the retained root and exact proof-handle arrays.
fn phase_cover_bytes(charts: usize, regions: usize, subsets: usize, pairs: usize) -> u64 {
    let bytes = size_of::<CheckedPhaseCover>()
        .saturating_add(charts.saturating_mul(size_of::<PhaseCoveredChart>()))
        .saturating_add(regions.saturating_mul(size_of::<Handle>()))
        .saturating_add(subsets.saturating_mul(size_of::<Handle>()))
        .saturating_add(pairs.saturating_mul(size_of::<Handle>()));
    u64::try_from(bytes).unwrap_or(u64::MAX)
}

impl CheckedPhaseCover {
    /// Original source named by every checked chart.
    #[must_use]
    pub const fn source(&self) -> &PhaseSource {
        &self.source
    }

    /// Complete original covered region.
    #[must_use]
    pub const fn domain(&self) -> &Handle {
        &self.domain
    }

    /// Chart-key-ordered retained members.
    #[must_use]
    pub fn charts(&self) -> &[PhaseCoveredChart] {
        &self.charts
    }

    /// Exact member regions in the same chart-key order.
    #[must_use]
    pub fn regions(&self) -> &[Handle] {
        &self.regions
    }

    /// Original complete-cover theorem root.
    #[must_use]
    pub const fn cover_proof(&self) -> &Handle {
        &self.cover_proof
    }

    /// Checked exact member-to-domain inclusion roots in chart-key order.
    #[must_use]
    pub fn subset_proofs(&self) -> &[Handle] {
        &self.subset_proofs
    }

    /// Pairwise Disjoint theorem roots in ascending chart-pair order.
    #[must_use]
    pub fn disjoint_proofs(&self) -> &[Handle] {
        &self.disjoint_proofs
    }

    /// Join this cover to positive original normalization on the identical source.
    /// # Errors
    /// Refuses a changed original context, domain or pair.
    pub fn check_nonzero(
        &self,
        nonzero: &CheckedPhaseNonzero,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(1, COVER_AT)?;
        if self.source != nonzero.domain.source
            || self.context != nonzero.domain.context
            || self.domain != nonzero.domain.domain
        {
            return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
        }
        Ok(())
    }
}

/// Check a complete ordered chart partition and its exact set theorems.
///
/// A restricted original domain may need fewer than six nonempty chart members:
/// the checked Cover theorem, not an omitted case or a float sign, establishes
/// completeness. Every chart context must name its exact member as admissible.
/// Each supplied theorem is checked in the same store and original context.
/// # Errors
/// Refuses missing, repeated, unordered, foreign or mismatched chart evidence.
pub fn check_phase_chart_cover(
    cas: &Cas,
    source: &CheckedPhaseSource,
    context: &Handle,
    domain: &Handle,
    evidence: PhaseCoverEvidence<'_>,
    budget: &mut Budget,
) -> Result<CheckedPhaseCover, Fault> {
    let PhaseCoverEvidence {
        charts,
        cover,
        subsets,
        disjoint,
    } = evidence;
    budget.work(1, COVER_AT)?;
    let pairs = charts.len().saturating_mul(charts.len().saturating_sub(1)) / 2;
    if charts.is_empty()
        || charts.len() > 6
        || subsets.len() != charts.len()
        || disjoint.len() != pairs
    {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
    }
    let header = cas.context_header(context, budget)?;
    if cas.admissible_region(context, budget)? != *domain {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
    }
    let mut regions = Vec::new();
    regions
        .try_reserve_exact(charts.len())
        .map_err(|_| Fault::allocation(COVER_AT))?;
    let mut chart_roots = Vec::new();
    chart_roots
        .try_reserve_exact(charts.len())
        .map_err(|_| Fault::allocation(COVER_AT))?;
    let mut previous = None;
    for chart in charts {
        if previous.is_some_and(|last| chart.chart <= last)
            || chart.source != *source.source()
            || cas.context_header(&chart.context, budget)? != header
        {
            return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
        }
        chart.check_expected(cas, source, &chart.context, chart.chart, budget)?;
        chart_hypotheses_in_cover(cas, chart, context, budget)?;
        regions.push(cas.admissible_region(&chart.context, budget)?);
        chart_roots.push(covered_chart_root(chart));
        previous = Some(chart.chart);
    }
    cas.checked(cover.proof(), budget)?;
    let Statement::Cover {
        domain: proved,
        members,
    } = &cover.judgment().statement
    else {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
    };
    if cover.judgment().context != *context
        || proved != domain
        || members.len() != regions.len()
        || !members.iter().all(|member| regions.contains(member))
        || !regions.iter().all(|region| members.contains(region))
    {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
    }
    let subset_proofs = checked_phase_subsets(cas, context, domain, &regions, subsets, budget)?;
    let mut proofs = Vec::new();
    proofs
        .try_reserve_exact(pairs)
        .map_err(|_| Fault::allocation(COVER_AT))?;
    let mut witnesses = disjoint.iter();
    for (index, left) in regions.iter().enumerate() {
        for right in regions.iter().skip(index + 1) {
            let witness = witnesses
                .next()
                .ok_or_else(|| Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT))?;
            cas.checked(witness.proof(), budget)?;
            let expected = matches!(&witness.judgment().statement,
                Statement::Disjoint { left: proved_left, right: proved_right }
                if proved_left == left && proved_right == right);
            if witness.judgment().context != *context || !expected {
                return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
            }
            proofs.push(witness.proof().clone());
        }
    }
    let bytes = phase_cover_bytes(
        chart_roots.len(),
        regions.len(),
        subset_proofs.len(),
        proofs.len(),
    );
    budget.work(
        bytes.saturating_add(2 * (2 * charts.len() + pairs + 3) as u64),
        COVER_AT,
    )?;
    budget.check(BudgetKind::OutputBytes, bytes, COVER_AT)?;
    Ok(CheckedPhaseCover {
        source: source.source().clone(),
        context: context.clone(),
        domain: domain.clone(),
        charts: chart_roots,
        regions,
        cover_proof: cover.proof().clone(),
        subset_proofs,
        disjoint_proofs: proofs,
    })
}

/// A checked chart cannot import assumptions outside its receiving cover frame.
fn chart_hypotheses_in_cover(
    cas: &Cas,
    chart: &CheckedPhaseChart,
    context: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    for sign in [&chart.a_sign, &chart.b_sign].into_iter().flatten() {
        for hypothesis in sign.hypotheses() {
            if !crate::context_check::ancestor(
                cas,
                cas.checked(&hypothesis.context, budget)?,
                cas.checked(context, budget)?,
                budget,
            )? {
                return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, COVER_AT));
            }
        }
    }
    Ok(())
}

/// Extra original sign needed by a selected numerical row recipe.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseRowPremise {
    /// The positive real axis returns exact zero only for a proved zero b.
    PositiveRealAxis,
    /// A b-denominator recipe has a strictly positive denominator.
    PositiveBDenominator,
    /// A b-denominator recipe has a strictly negative denominator.
    NegativeBDenominator,
}

/// Same-store checked original chart signs, retained with their proof roots.
///
/// This is one chart premise. It does not assert a complete disjoint cover or
/// an inverse phase law.
#[derive(Clone, Debug)]
pub struct CheckedPhaseChart {
    /// Original source identity named by the checked sign theorems.
    source: PhaseSource,
    /// Mathematical context whose admissible region was checked.
    context: Handle,
    /// One of the six closed chart sign patterns.
    chart: PhaseChart,
    /// Checked exact first-component sign when this chart requires one.
    a_sign: Option<VerifiedWitness>,
    /// Checked exact second-component sign when this chart requires one.
    b_sign: Option<VerifiedWitness>,
}

impl CheckedPhaseChart {
    /// Original source bound to this chart premise.
    #[must_use]
    pub const fn source(&self) -> &PhaseSource {
        &self.source
    }

    /// Checked chart sign pattern.
    #[must_use]
    pub const fn chart(&self) -> PhaseChart {
        self.chart
    }

    /// Check the additional original sign selected by an axis or b-denominator recipe.
    /// # Errors
    /// Refuses a foreign source, context, chart or sign theorem.
    pub fn check_row_premise(
        &self,
        cas: &Cas,
        source: &CheckedPhaseSource,
        context: &Handle,
        premise: PhaseRowPremise,
        b_sign: &VerifiedWitness,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(1, CHART_AT)?;
        if self.source != *source.source()
            || self.context != *context
            || self.chart != PhaseChart::PositiveReal
        {
            return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT));
        }
        let b = match source.source() {
            PhaseSource::RealPair { b, .. } | PhaseSource::ComplexTarget { b, .. } => b,
        };
        let expected = match premise {
            PhaseRowPremise::PositiveRealAxis => RealSignConclusion::Zero,
            PhaseRowPremise::PositiveBDenominator => RealSignConclusion::Positive,
            PhaseRowPremise::NegativeBDenominator => RealSignConclusion::Negative,
        };
        let region = cas.admissible_region(context, budget)?;
        chart_sign(cas, b_sign, context, &region, b, expected, budget)
    }

    /// Recheck the retained proofs against one expected original chart.
    /// # Errors
    /// Refuses a changed source, context, chart, proof store or sign pattern.
    pub fn check_expected(
        &self,
        cas: &Cas,
        expected: &CheckedPhaseSource,
        context: &Handle,
        chart: PhaseChart,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(1, CHART_AT)?;
        if self.source != *expected.source() || self.context != *context || self.chart != chart {
            return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT));
        }
        check_phase_chart_signs(
            cas,
            expected,
            context,
            chart,
            self.a_sign.as_ref(),
            self.b_sign.as_ref(),
            budget,
        )?;
        Ok(())
    }
}

/// Checked original definedness witnesses in source-component order.
#[derive(Clone, Copy, Debug)]
pub enum PhaseSourceGuards<'a> {
    /// Both Real components have their own exact Defined premise.
    RealPair {
        /// Definedness of the first component.
        a: &'a VerifiedWitness,
        /// Definedness of the second component.
        b: &'a VerifiedWitness,
    },
    /// The original Complex target and both exact projections retain definedness.
    ComplexTarget {
        /// Definedness of the original Complex target.
        target: &'a VerifiedWitness,
        /// Definedness of its `RealPart` projection.
        a: &'a VerifiedWitness,
        /// Definedness of its `ImagPart` projection.
        b: &'a VerifiedWitness,
    },
}

/// Same-store definedness of every original phase source component.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPhaseDomain {
    /// Original Real pair or Complex target with exact projections.
    source: PhaseSource,
    /// Common checked mathematical context.
    context: Handle,
    /// Exact domain of each Defined theorem.
    domain: Handle,
    /// Proof roots in target, first, second order; a Real pair has no target.
    proofs: [Option<Handle>; 3],
}

impl CheckedPhaseDomain {
    /// Original mathematical source identity.
    #[must_use]
    pub const fn source(&self) -> &PhaseSource {
        &self.source
    }

    /// Common mathematical context of the retained Defined theorems.
    #[must_use]
    pub const fn context(&self) -> &Handle {
        &self.context
    }

    /// Exact original domain of the retained Defined theorems.
    #[must_use]
    pub const fn domain(&self) -> &Handle {
        &self.domain
    }

    /// Retained exact proof-root identities in target, first, second order.
    #[must_use]
    pub const fn proof_roots(&self) -> &[Option<Handle>; 3] {
        &self.proofs
    }

    /// Recheck the retained source and all original Defined proof roots.
    /// # Errors
    /// Refuses another source, context, domain, proof or CAS store.
    pub fn check_expected(
        &self,
        cas: &Cas,
        source: &CheckedPhaseSource,
        context: &Handle,
        domain: &Handle,
        guards: PhaseSourceGuards<'_>,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let copied_proofs = match &guards {
            PhaseSourceGuards::RealPair { .. } => 2,
            PhaseSourceGuards::ComplexTarget { .. } => 3,
        };
        budget.work(1 + 2 * copied_proofs, DOMAIN_AT)?;
        let expected = domain_proofs(&guards);
        if self.source != *source.source()
            || self.context != *context
            || self.domain != *domain
            || self.proofs != expected
        {
            return Err(Fault::invalid(InvalidCode::PhaseDomainMismatch, DOMAIN_AT));
        }
        check_phase_source_domain(cas, source, context, domain, guards, budget)?;
        Ok(())
    }
}

/// Match a Real pair or Complex target's ordered Defined proof inventory.
fn domain_proofs(guards: &PhaseSourceGuards<'_>) -> [Option<Handle>; 3] {
    match guards {
        PhaseSourceGuards::RealPair { a, b } => {
            [None, Some(a.proof().clone()), Some(b.proof().clone())]
        }
        PhaseSourceGuards::ComplexTarget { target, a, b } => [
            Some(target.proof().clone()),
            Some(a.proof().clone()),
            Some(b.proof().clone()),
        ],
    }
}

/// An original Real pair or the exact projections of one Complex target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PhaseSource {
    /// Two original Real expressions in one checked mathematical coordinate.
    RealPair {
        /// First original component.
        a: Handle,
        /// Second original component.
        b: Handle,
    },
    /// One original Complex expression with both exact Real projections.
    ComplexTarget {
        /// Original Complex target, never retagged as Real.
        target: Handle,
        /// Exact `RealPart(target)` expression.
        a: Handle,
        /// Exact `ImagPart(target)` expression.
        b: Handle,
    },
}

/// Checked source shape, before nonzero, chart and inverse premises are checked.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPhaseSource {
    /// The original source variant and exact same-store identities.
    source: PhaseSource,
}

impl CheckedPhaseSource {
    /// Borrow the retained original source identities.
    #[must_use]
    pub const fn source(&self) -> &PhaseSource {
        &self.source
    }

    /// Compare a consumer expectation and independently recheck its source shape.
    ///
    /// This same-store comparison is a structural prerequisite, not portable
    /// expected-claim replay or authority for a phase chart.
    /// # Errors
    /// Refuses a changed component, source variant or malformed projection.
    pub fn check_expected(
        &self,
        cas: &Cas,
        expected: &PhaseSource,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(1, SOURCE_AT)?;
        if expected != &self.source {
            return Err(Fault::invalid(InvalidCode::PhaseSourceMismatch, SOURCE_AT));
        }
        check_phase_source(cas, expected.clone(), budget)?;
        Ok(())
    }
}

/// Check the exact source sort, coordinate frame and Complex projection edges.
///
/// This admits only a source shape. A future original phase statement must still
/// check nonzero domain, positive normalization, disjoint complete charts,
/// principal cut ownership and inverse/range premises before publication.
/// # Errors
/// Refuses foreign handles, crossed projections or incompatible Real components.
pub fn check_phase_source(
    cas: &Cas,
    source: PhaseSource,
    budget: &mut Budget,
) -> Result<CheckedPhaseSource, Fault> {
    budget.work(1, SOURCE_AT)?;
    let (a, b, target) = match &source {
        PhaseSource::RealPair { a, b } => (a, b, None),
        PhaseSource::ComplexTarget { target, a, b } => (a, b, Some(target)),
    };
    let a_id = cas.checked(a, budget)?;
    let b_id = cas.checked(b, budget)?;
    let a_value = cas.state.expression(a_id, budget)?;
    let b_value = cas.state.expression(b_id, budget)?;
    let real = Sort::Value(AtomicSort::Scalar(Field::Real));
    let same_coordinate = a_value.sort == real
        && b_value.sort == real
        && a_value.header == b_value.header
        && a_value.scope == b_value.scope
        && a_value.ambient == b_value.ambient
        && a_value.layer == b_value.layer
        && a_value.space.is_none()
        && b_value.space.is_none();
    if !same_coordinate {
        return Err(Fault::invalid(InvalidCode::PhaseSourceMismatch, SOURCE_AT));
    }
    if let Some(target) = target {
        let target_id = cas.checked(target, budget)?;
        let value = cas.state.expression(target_id, budget)?;
        let correct_target = value.sort == Sort::Value(AtomicSort::Scalar(Field::Complex))
            && value.header == a_value.header
            && value.scope == a_value.scope
            && value.layer == a_value.layer
            && value.space.is_none();
        let exact_projections = a_value.operator == Operator::RealPart
            && b_value.operator == Operator::ImagPart
            && a_value.operands.as_slice() == [target_id]
            && b_value.operands.as_slice() == [target_id];
        if !correct_target || !exact_projections {
            return Err(Fault::invalid(InvalidCode::PhaseSourceMismatch, SOURCE_AT));
        }
    }
    Ok(CheckedPhaseSource { source })
}

/// Match one sealed Defined theorem to its exact original expression and domain.
fn source_defined(
    cas: &Cas,
    subject: &Handle,
    context: &Handle,
    domain: &Handle,
    witness: &VerifiedWitness,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, DOMAIN_AT)?;
    cas.checked(witness.proof(), budget)?;
    if witness.judgment().context != *context {
        return Err(Fault::invalid(InvalidCode::PhaseDomainMismatch, DOMAIN_AT));
    }
    super::definedness(cas, subject, domain, &witness.judgment().statement, budget)
}

/// Check the exact original source's complete component definedness inventory.
///
/// The returned object retains the exact Defined proof roots. The positive
/// normalization, inverse/range and complete chart-cover proofs remain separate.
/// For a Complex target the original target is kept Complex and both projection
/// guards must refer to that same checked target's exact projection expressions.
///
/// # Errors
/// Refuses a foreign theorem, changed context or domain, missing component or
/// an exact Defined premise about a different original expression.
pub fn check_phase_source_domain(
    cas: &Cas,
    source: &CheckedPhaseSource,
    context: &Handle,
    domain: &Handle,
    guards: PhaseSourceGuards<'_>,
    budget: &mut Budget,
) -> Result<CheckedPhaseDomain, Fault> {
    budget.work(1, DOMAIN_AT)?;
    check_phase_source(cas, source.source().clone(), budget)?;
    let (a, b) = match source.source() {
        PhaseSource::RealPair { a, b } | PhaseSource::ComplexTarget { a, b, .. } => (a, b),
    };
    if cas.context_header(context, budget)? != cas.expression_header(a, budget)? {
        return Err(Fault::invalid(InvalidCode::PhaseDomainMismatch, DOMAIN_AT));
    }
    if *domain != cas.admissible_region(context, budget)? {
        return Err(Fault::invalid(InvalidCode::PhaseDomainMismatch, DOMAIN_AT));
    }
    match (source.source(), &guards) {
        (PhaseSource::RealPair { .. }, PhaseSourceGuards::RealPair { a: ga, b: gb }) => {
            source_defined(cas, a, context, domain, ga, budget)?;
            source_defined(cas, b, context, domain, gb, budget)?;
        }
        (
            PhaseSource::ComplexTarget { target, .. },
            PhaseSourceGuards::ComplexTarget {
                target: gt,
                a: ga,
                b: gb,
            },
        ) => {
            source_defined(cas, target, context, domain, gt, budget)?;
            source_defined(cas, a, context, domain, ga, budget)?;
            source_defined(cas, b, context, domain, gb, budget)?;
        }
        _ => return Err(Fault::invalid(InvalidCode::PhaseDomainMismatch, DOMAIN_AT)),
    }
    let edges = match source.source() {
        PhaseSource::RealPair { .. } => 6,
        PhaseSource::ComplexTarget { .. } => 8,
    };
    budget.work(
        size_of::<CheckedPhaseDomain>() as u64 + 2 * edges,
        DOMAIN_AT,
    )?;
    budget.check(
        BudgetKind::OutputBytes,
        size_of::<CheckedPhaseDomain>() as u64,
        DOMAIN_AT,
    )?;
    let proofs = domain_proofs(&guards);
    Ok(CheckedPhaseDomain {
        source: source.source().clone(),
        context: context.clone(),
        domain: domain.clone(),
        proofs,
    })
}

/// Checked equality of one positive root with the original pair's sum of squares.
///
/// This retains only the normalization premise. It does not choose a chart,
/// establish a complete cover, or produce a phase value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPhaseNormalization {
    /// Original source, without retagging a Complex target.
    source: PhaseSource,
    /// Positive Real root in the source coordinate.
    rho: Handle,
    /// Original domain of the two checked premises.
    domain: Handle,
    /// Common checked context of the two original premises.
    context: Handle,
    /// Checked positive-sign theorem root in this CAS store.
    positive_proof: Handle,
    /// Checked square-equation theorem root in this CAS store.
    equality_proof: Handle,
}

/// Positive normalization and complete Defined premises on one original source.
///
/// Since `rho>0` and `rho²=a²+b²`, the two defined original components cannot
/// both be zero on this domain. This does not select a chart or phase inverse.
#[derive(Clone, Debug)]
pub struct CheckedPhaseNonzero {
    /// Complete original component definedness.
    domain: CheckedPhaseDomain,
    /// Checked positive normalization of exactly those components.
    normalization: CheckedPhaseNormalization,
}

impl CheckedPhaseNonzero {
    /// Retained original source and component proof inventory.
    #[must_use]
    pub const fn domain(&self) -> &CheckedPhaseDomain {
        &self.domain
    }

    /// Retained positive root and exact square equation.
    #[must_use]
    pub const fn normalization(&self) -> &CheckedPhaseNormalization {
        &self.normalization
    }
}

/// Join component definedness and positive normalization on one original domain.
///
/// This admits only the nonzero premise. A chart cover, principal inverse and
/// numerical enclosure remain separate checked obligations.
/// # Errors
/// Refuses a changed original source, context or domain, or exhausted Work.
pub fn check_phase_nonzero(
    domain: &CheckedPhaseDomain,
    normalization: &CheckedPhaseNormalization,
    budget: &mut Budget,
) -> Result<CheckedPhaseNonzero, Fault> {
    budget.work(1, NORMAL_AT)?;
    if domain.source != normalization.source
        || domain.context != normalization.context
        || domain.domain != normalization.domain
    {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    }
    let bytes = u64::try_from(size_of::<CheckedPhaseNonzero>()).unwrap_or(u64::MAX);
    let edges = match &domain.source {
        PhaseSource::RealPair { .. } => 13,
        PhaseSource::ComplexTarget { .. } => 16,
    };
    budget.work(bytes.saturating_add(2 * edges), NORMAL_AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, NORMAL_AT)?;
    Ok(CheckedPhaseNonzero {
        domain: domain.clone(),
        normalization: normalization.clone(),
    })
}

/// Original positive-root and equality premises for one phase source.
#[derive(Clone, Copy, Debug)]
pub struct PhaseNormalizationEvidence<'a> {
    /// Common checked mathematical context.
    pub context: &'a Handle,
    /// Exact original domain of both premises.
    pub domain: &'a Handle,
    /// Proposed positive Real root expression.
    pub rho: &'a Handle,
    /// Checked positive-sign theorem for that root.
    pub positive: &'a VerifiedWitness,
    /// Checked exact square equation for that root and original pair.
    pub equality: &'a VerifiedWitness,
}

impl CheckedPhaseNormalization {
    /// Borrow the exact original source.
    #[must_use]
    pub const fn source(&self) -> &PhaseSource {
        &self.source
    }

    /// Borrow the checked positive root expression.
    #[must_use]
    pub const fn rho(&self) -> &Handle {
        &self.rho
    }

    /// Borrow the common original proof domain.
    #[must_use]
    pub const fn domain(&self) -> &Handle {
        &self.domain
    }

    /// Borrow the common checked context.
    #[must_use]
    pub const fn context(&self) -> &Handle {
        &self.context
    }

    /// Borrow the exact positive-sign proof identity.
    #[must_use]
    pub const fn positive_proof(&self) -> &Handle {
        &self.positive_proof
    }

    /// Borrow the exact square-equation proof identity.
    #[must_use]
    pub const fn equality_proof(&self) -> &Handle {
        &self.equality_proof
    }
}

/// Recognize the exact square constructor of one original operand.
fn phase_square(
    cas: &Cas,
    candidate: LogicalId,
    operand: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    budget.work(1, NORMAL_AT)?;
    let value = cas.state.expression(candidate, budget)?;
    Ok(value.operator == Operator::IntegerPower(2) && value.operands.as_slice() == [operand])
}

/// Recognize the complete canonical positive-normalization equation.
fn phase_normalizes(
    cas: &Cas,
    square_id: LogicalId,
    sum_id: LogicalId,
    rho_id: LogicalId,
    a_id: LogicalId,
    b_id: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    budget.work(1, NORMAL_AT)?;
    if !phase_square(cas, square_id, rho_id, budget)? {
        return Ok(false);
    }
    let sum = cas.state.expression(sum_id, budget)?;
    if sum.operator != Operator::Add || sum.operands.len() != 2 {
        return Ok(false);
    }
    Ok(phase_square(cas, sum.operands[0], a_id, budget)?
        && phase_square(cas, sum.operands[1], b_id, budget)?)
}

/// Check a canonical `rho² = a²+b²` theorem against the exact source handles.
///
/// The caller supplies already checked positive-sign and equality witnesses.
/// The three square expressions may be shared or independently constructed,
/// but each must be an exact square of its named original operand. A different
/// algebraic presentation needs an independently checked equality to this form.
/// The positive sign and equality jointly witness nonzero of the source pair.
///
/// # Errors
/// Refuses a foreign theorem, changed context or domain, nonpositive root,
/// changed source operand, or incomplete exact equality contract.
pub fn check_phase_normalization(
    cas: &Cas,
    source: &CheckedPhaseSource,
    evidence: PhaseNormalizationEvidence<'_>,
    budget: &mut Budget,
) -> Result<CheckedPhaseNormalization, Fault> {
    let PhaseNormalizationEvidence {
        context,
        domain,
        rho,
        positive,
        equality,
    } = evidence;
    budget.work(1, NORMAL_AT)?;
    check_phase_source(cas, source.source().clone(), budget)?;
    let (a, b) = match source.source() {
        PhaseSource::RealPair { a, b } | PhaseSource::ComplexTarget { a, b, .. } => (a, b),
    };
    let rho_id = cas.checked(rho, budget)?;
    let a_id = cas.checked(a, budget)?;
    let b_id = cas.checked(b, budget)?;
    let rho_value = cas.state.expression(rho_id, budget)?;
    let a_value = cas.state.expression(a_id, budget)?;
    let coherent_root = rho_value.sort == Sort::Value(AtomicSort::Scalar(Field::Real))
        && rho_value.header == a_value.header
        && rho_value.scope == a_value.scope
        && rho_value.ambient == a_value.ambient
        && rho_value.layer == a_value.layer
        && rho_value.space.is_none()
        && cas.context_header(context, budget)? == cas.expression_header(a, budget)?;
    if !coherent_root {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    }
    if *domain != cas.admissible_region(context, budget)? {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    }
    chart_sign(
        cas,
        positive,
        context,
        domain,
        rho,
        RealSignConclusion::Positive,
        budget,
    )?;
    cas.checked(equality.proof(), budget)?;
    if equality.judgment().context != *context {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    }
    let Statement::Equality {
        left,
        right,
        domain: proved_domain,
        domain_contract,
    } = &equality.judgment().statement
    else {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    };
    if proved_domain != domain || *domain_contract != DomainContract::DefinedAndEqual {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    }
    let left_id = cas.checked(left, budget)?;
    let right_id = cas.checked(right, budget)?;
    let direct = phase_normalizes(cas, left_id, right_id, rho_id, a_id, b_id, budget)?;
    let reverse = phase_normalizes(cas, right_id, left_id, rho_id, a_id, b_id, budget)?;
    if !direct && !reverse {
        return Err(Fault::invalid(
            InvalidCode::PhaseNormalizationMismatch,
            NORMAL_AT,
        ));
    }
    Ok(CheckedPhaseNormalization {
        source: source.source().clone(),
        rho: rho.clone(),
        domain: domain.clone(),
        context: context.clone(),
        positive_proof: positive.proof().clone(),
        equality_proof: equality.proof().clone(),
    })
}

/// Verify that one checked sign theorem has the exact original chart subject.
fn chart_sign(
    cas: &Cas,
    witness: &VerifiedWitness,
    context: &Handle,
    region: &Handle,
    subject: &Handle,
    expected: RealSignConclusion,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, CHART_AT)?;
    cas.checked(witness.proof(), budget)?;
    let Statement::Solve(value) = &witness.judgment().statement else {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT));
    };
    let SolveStatement::RealSign(value) = value.as_ref() else {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT));
    };
    let exact_source = witness.judgment().context == *context
        && value.region == *region
        && value.subject == *subject
        && value.conclusion == expected;
    if !exact_source {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT));
    }
    Ok(())
}

/// Bind one chart's strict or exact-axis sign proofs to the original source.
///
/// This checks checked theorem identity in one store and the six chart sign
/// patterns. A full phase statement still needs nonzero-domain, normalization,
/// inverse/range, complete cover, disjointness and portable expected-claim replay.
/// The returned success is a premise check, not a phase value or general atan2.
///
/// # Errors
/// Refuses a foreign sign proof, changed source, region or chart sign.
pub fn check_phase_chart_signs(
    cas: &Cas,
    source: &CheckedPhaseSource,
    context: &Handle,
    chart: PhaseChart,
    a_sign: Option<&VerifiedWitness>,
    b_sign: Option<&VerifiedWitness>,
    budget: &mut Budget,
) -> Result<CheckedPhaseChart, Fault> {
    budget.work(1, CHART_AT)?;
    check_phase_source(cas, source.source().clone(), budget)?;
    let (a, b) = match source.source() {
        PhaseSource::RealPair { a, b } | PhaseSource::ComplexTarget { a, b, .. } => (a, b),
    };
    let header = cas.expression_header(a, budget)?;
    if cas.context_header(context, budget)? != header {
        return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT));
    }
    let region = cas.admissible_region(context, budget)?;
    let (required_a, required_b) = match chart {
        PhaseChart::PositiveReal => (Some(RealSignConclusion::Positive), None),
        PhaseChart::UpperLeft => (
            Some(RealSignConclusion::Negative),
            Some(RealSignConclusion::Positive),
        ),
        PhaseChart::LowerLeft => (
            Some(RealSignConclusion::Negative),
            Some(RealSignConclusion::Negative),
        ),
        PhaseChart::NegativeRealAxis => (
            Some(RealSignConclusion::Negative),
            Some(RealSignConclusion::Zero),
        ),
        PhaseChart::PositiveImaginaryAxis => (
            Some(RealSignConclusion::Zero),
            Some(RealSignConclusion::Positive),
        ),
        PhaseChart::NegativeImaginaryAxis => (
            Some(RealSignConclusion::Zero),
            Some(RealSignConclusion::Negative),
        ),
    };
    for (required, supplied, subject) in [(required_a, a_sign, a), (required_b, b_sign, b)] {
        match (required, supplied) {
            (Some(expected), Some(witness)) => {
                chart_sign(cas, witness, context, &region, subject, expected, budget)?;
            }
            (None, None) => {}
            _ => return Err(Fault::invalid(InvalidCode::PhaseChartMismatch, CHART_AT)),
        }
    }
    let copied = [a_sign, b_sign]
        .into_iter()
        .flatten()
        .try_fold(0_u64, |total, witness| {
            let bytes = u64::try_from(witness.exported_byte_len())
                .ok()
                .and_then(|length| length.checked_add(size_of::<VerifiedWitness>() as u64))
                .and_then(|length| length.checked_add(2))
                .ok_or_else(|| Fault::capacity(BudgetKind::Work, CHART_AT))?;
            total
                .checked_add(bytes)
                .ok_or_else(|| Fault::capacity(BudgetKind::Work, CHART_AT))
        })?;
    let source_edges = match source.source() {
        PhaseSource::RealPair { .. } => 3,
        PhaseSource::ComplexTarget { .. } => 4,
    };
    budget.work(copied.saturating_add(2 * source_edges), CHART_AT)?;
    budget.check(BudgetKind::OutputBytes, copied, CHART_AT)?;
    Ok(CheckedPhaseChart {
        source: source.source().clone(),
        context: context.clone(),
        chart,
        a_sign: a_sign.cloned(),
        b_sign: b_sign.cloned(),
    })
}

/// Conditional analytic theorem for the two half-angle arctangent schedule.
pub(crate) const SCHEMA: crate::emptiness::LemmaSchema = crate::emptiness::LemmaSchema {
    name: "enclosure.phase-atan",
    label: "thm:cas:enclosure-phase-atan",
    version: 1,
    standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
    statement: "For a guarded Real ratio t with abs(t)<=T<=2, two positive-root half-angle reductions preserve principal arctangent and the signed polynomial of degree m has the checked absolute tail.",
    premises: "A nonnegative rational T at most two, a rational rho below one covering the twice-reduced magnitude, finite m, and a tail at least rho^(2m+3)/(2m+3). Original chart guards and native arithmetic remain separate.",
};

/// Untrusted finite analytic claim for a bounded guarded ratio.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseAtanClaim {
    /// Rational upper bound on the magnitude of the original chart ratio.
    pub ratio_bound: Rational,
    /// Rational upper bound on the twice-reduced magnitude.
    pub radius: Rational,
    /// Inclusive degree of the signed polynomial in the reduced square.
    pub degree: u32,
    /// Proposed absolute remainder bound for arctangent of the reduced value.
    pub tail: Rational,
}

/// Checked conditional analytic theorem with private construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedPhaseAtan {
    /// Exact assertion independently checked on the caller's cumulative ledger.
    claim: PhaseAtanClaim,
}

impl CheckedPhaseAtan {
    /// Borrow the checked analytic claim; original chart authority remains external.
    #[must_use]
    pub const fn claim(&self) -> &PhaseAtanClaim {
        &self.claim
    }

    /// Closed theorem schema and semantic version.
    #[must_use]
    pub const fn formal_schema(&self) -> &'static crate::emptiness::LemmaSchema {
        &SCHEMA
    }

    /// Bind a scalar row's small rational radius and degree to this exact theorem.
    ///
    /// The scalar constructor independently imports this fraction outward,
    /// requires its represented guard to be at most the lower import, and
    /// derives the tail from the upper import. This comparison binds the same
    /// exact fraction and polynomial degree across the two owners.
    /// # Errors
    /// Refuses a changed fraction, zero denominator, degree or exact resources.
    pub fn check_native_row(
        &self,
        numerator: u8,
        denominator: u8,
        degree: u32,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        budget.work(1, AT)?;
        if denominator == 0 || degree != self.claim.degree {
            return Err(Fault::invalid(InvalidCode::PhaseAtanDomain, AT));
        }
        let radius = Rational::from_ratio(i64::from(numerator), u64::from(denominator), budget)?;
        if radius.compare(&self.claim.radius, budget)? != Ordering::Equal {
            return Err(Fault::invalid(InvalidCode::PhaseAtanDomain, AT));
        }
        Ok(())
    }
}

/// Check the exact rational bound for the fixed two-reduction candidate.
///
/// For nonnegative x, sqrt(1+x*x)>=x gives h(x)<=x/(1+x).
/// The second positive root is at least one, so two reductions give
/// abs(u)<=T/(2*(1+T))<=1/3 for T<=2. The principal inverse identity is
/// atan(t)=4*atan(u); this theorem does not select a chart for an original pair.
///
/// # Errors
/// Refuses an invalid ratio/radius, a short tail, or exhausted exact resources.
pub fn check_phase_atan(
    claim: PhaseAtanClaim,
    budget: &mut Budget,
) -> Result<CheckedPhaseAtan, Fault> {
    budget.work(1, AT)?;
    budget.check(BudgetKind::PolynomialDegree, u64::from(claim.degree), AT)?;
    for value in [&claim.ratio_bound, &claim.radius, &claim.tail] {
        value.check(budget, AT)?;
    }
    let zero = Rational::zero();
    let one = Rational::one();
    let two = Rational::from_ratio(2, 1, budget)?;
    let valid_ratio = claim.ratio_bound.compare(&zero, budget)? != Ordering::Less
        && claim.ratio_bound.compare(&two, budget)? != Ordering::Greater;
    let valid_radius = claim.radius.compare(&zero, budget)? != Ordering::Less
        && claim.radius.compare(&one, budget)? == Ordering::Less;
    if !valid_ratio || !valid_radius {
        return Err(Fault::invalid(InvalidCode::PhaseAtanDomain, AT));
    }
    let reduced_bound = claim.ratio_bound.div(
        &two.mul(&one.add(&claim.ratio_bound, budget)?, budget)?,
        budget,
    )?;
    if claim.radius.compare(&reduced_bound, budget)? == Ordering::Less {
        return Err(Fault::invalid(InvalidCode::PhaseAtanDomain, AT));
    }
    let power = u64::from(claim.degree)
        .checked_mul(2)
        .and_then(|value| value.checked_add(3))
        .ok_or_else(|| Fault::capacity(BudgetKind::PolynomialDegree, AT))?;
    let exponent =
        i64::try_from(power).map_err(|_| Fault::capacity(BudgetKind::PolynomialDegree, AT))?;
    let denominator = Rational::from_ratio(exponent, 1, budget)?;
    let required = claim
        .radius
        .pow(exponent, budget)?
        .div(&denominator, budget)?;
    if claim.tail.compare(&required, budget)? == Ordering::Less {
        return Err(Fault::invalid(InvalidCode::PhaseAtanTail, AT));
    }
    Ok(CheckedPhaseAtan { claim })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::error::{FaultKind, InvalidCode};
    use crate::testing::trig::Fixture;

    /// Real pairs remain distinct from exact projections of one Complex target.
    /// # Panics
    /// Panics if a crossed projection or changed original source is accepted.
    /// ´test:unit:phase-source-shape´
    #[test]
    fn phase_source_shape() -> Result<(), Box<dyn std::error::Error>> {
        let mut fixture = Fixture::new()?;
        let other_real = fixture.term(Operator::Free("y".into()), &[])?;
        let pair = PhaseSource::RealPair {
            a: fixture.x.clone(),
            b: other_real.clone(),
        };
        let mut budget = Budget::new(Limits::default())?;
        let checked_pair = check_phase_source(&fixture.cas, pair.clone(), &mut budget)
            .expect("original Real pair accepted");
        checked_pair
            .check_expected(&fixture.cas, &pair, &mut budget)
            .expect("original Real pair restored");
        let mut measured = Budget::new(Limits::default())?;
        check_phase_source(&fixture.cas, pair.clone(), &mut measured)?;
        let work = measured.usage().work;
        let mut one_below = Budget::new(Limits {
            work: work - 1,
            ..Limits::default()
        })?;
        let fault = check_phase_source(&fixture.cas, pair.clone(), &mut one_below)
            .expect_err("one below source Work");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        let target = fixture.z.clone();
        let real_projection = fixture.term(Operator::RealPart, std::slice::from_ref(&target))?;
        let imag_projection = fixture.term(Operator::ImagPart, std::slice::from_ref(&target))?;
        let complex = PhaseSource::ComplexTarget {
            target: target.clone(),
            a: real_projection.clone(),
            b: imag_projection,
        };
        let checked_complex = check_phase_source(&fixture.cas, complex.clone(), &mut budget)
            .expect("original Complex projections accepted");
        checked_complex
            .check_expected(&fixture.cas, &complex, &mut budget)
            .expect("original Complex projections restored");
        let crossed = PhaseSource::ComplexTarget {
            target,
            a: real_projection,
            b: other_real,
        };
        let fault = check_phase_source(&fixture.cas, crossed, &mut budget)
            .expect_err("crossed Complex projection");
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::PhaseSourceMismatch)
        );
        let fault = checked_complex
            .check_expected(&fixture.cas, &pair, &mut budget)
            .expect_err("changed original variant");
        assert_eq!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::PhaseSourceMismatch)
        );
        let other = Fixture::new()?;
        assert!(
            check_phase_source(
                &fixture.cas,
                PhaseSource::RealPair {
                    a: other.x,
                    b: fixture.x
                },
                &mut budget,
            )
            .is_err()
        );
        Ok(())
    }

    /// Exact radius and tail admission detects a changed reduction or remainder.
    /// # Panics
    /// Panics if a forged analytic bound or one-below Work attempt succeeds.
    /// ´test:unit:phase-atan-analytic-boundaries´
    #[test]
    fn phase_atan_analytic_boundaries() -> Result<(), Box<dyn std::error::Error>> {
        let claim = PhaseAtanClaim {
            ratio_bound: Rational::from_ratio(2, 1, &mut Budget::new(Limits::default())?)?,
            radius: Rational::from_ratio(1, 3, &mut Budget::new(Limits::default())?)?,
            degree: 1,
            tail: Rational::from_ratio(1, 1215, &mut Budget::new(Limits::default())?)?,
        };
        let mut budget = Budget::new(Limits::default())?;
        let checked = check_phase_atan(claim.clone(), &mut budget)?;
        assert_eq!(checked.claim(), &claim);
        assert_eq!(checked.formal_schema().version, 1);
        let work = budget.usage().work;
        let mut short = Budget::new(Limits {
            work: work - 1,
            ..Limits::default()
        })?;
        let fault = check_phase_atan(claim.clone(), &mut short).expect_err("one below Work");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        checked.check_native_row(1, 3, 1, &mut budget)?;
        assert!(checked.check_native_row(2, 3, 1, &mut budget).is_err());
        assert!(checked.check_native_row(1, 3, 2, &mut budget).is_err());
        let mut wrong_radius = claim.clone();
        wrong_radius.radius = Rational::from_ratio(1, 4, &mut budget)?;
        let fault = check_phase_atan(wrong_radius, &mut Budget::new(Limits::default())?)
            .expect_err("short reduced radius");
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PhaseAtanDomain));
        let mut wrong_tail = claim;
        wrong_tail.tail = Rational::from_ratio(1, 1216, &mut budget)?;
        let fault = check_phase_atan(wrong_tail, &mut Budget::new(Limits::default())?)
            .expect_err("short Taylor tail");
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::PhaseAtanTail));
        Ok(())
    }
}
