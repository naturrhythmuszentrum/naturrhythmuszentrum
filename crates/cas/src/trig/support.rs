// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional finite-support Pi index covers; source feasibility is a separate proof.

use std::cmp::Ordering;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle};
use crate::number::Rational;
use crate::pi_bounds::PiBoundCertificate;
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, ScopedConditions, Statement, VerifiedWitness,
};
use crate::rule::Primitive;

/// Location of conditional support validation and resource charges.
const AT: Location = Location::new("trigonometric support cover");

/// One supplied bounded Real support component, retaining endpoint ownership.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SupportInterval {
    /// Exact included or excluded lower support coordinate.
    pub lower: Rational,
    /// Exact included or excluded upper support coordinate.
    pub upper: Rational,
    /// Whether the lower face belongs to this component.
    pub lower_closed: bool,
    /// Whether the upper face belongs to this component.
    pub upper_closed: bool,
}

/// A contiguous outer cover of all possibly reached critical indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CriticalIndexRange {
    /// First candidate index; one above `last` denotes the empty cover.
    pub first: Rational,
    /// Last candidate index.
    pub last: Rational,
}

/// A checked conditional fact about supplied support, never proof of source feasibility.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct WaveformSupport {
    /// Original Real argument whose definedness is retained separately.
    pub argument: Handle,
    /// Exact original domain of the definedness premise.
    pub domain: Handle,
    /// Supplied native support components; a distinct support is a distinct judgment.
    pub intervals: Vec<SupportInterval>,
    /// Every sine critical point in each component has its index in this range;
    /// the range may be wider than needed.
    pub sine: Vec<CriticalIndexRange>,
    /// Every cosine critical point in each component has its index in this range;
    /// the range may be wider than needed.
    pub cosine: Vec<CriticalIndexRange>,
    /// Independently checked outward Pi theorem used for the index inequalities.
    pub pi: PiBoundCertificate,
}

/// Report malformed conditional support without making a mathematical negative claim.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::DecisionBox, AT)
}

/// Prove that no critical index immediately outside the claimed contiguous range
/// can meet the supplied interval, including exact open-face ownership.
pub(crate) fn range(
    interval: &SupportInterval,
    cover: &CriticalIndexRange,
    half_turn: bool,
    pi: &PiBoundCertificate,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    cover.first.check(budget, AT)?;
    cover.last.check(budget, AT)?;
    if !cover.first.is_integer() || !cover.last.is_integer() {
        return Err(invalid());
    }
    let one = Rational::one();
    let empty = cover.first.compare(&cover.last, budget)? == Ordering::Greater;
    if empty && cover.first != cover.last.add(&one, budget)? {
        return Err(invalid());
    }
    let previous = cover.first.sub(&one, budget)?;
    let next = cover.last.add(&one, budget)?;
    let (_, previous_upper) =
        crate::decision_pi::critical_position(&previous, half_turn, pi, budget)?;
    let (next_lower, _) = crate::decision_pi::critical_position(&next, half_turn, pi, budget)?;
    let lower_relation = previous_upper.compare(&interval.lower, budget)?;
    let upper_relation = next_lower.compare(&interval.upper, budget)?;
    let before = lower_relation == Ordering::Less
        || (!interval.lower_closed && lower_relation == Ordering::Equal);
    let after = upper_relation == Ordering::Greater
        || (!interval.upper_closed && upper_relation == Ordering::Equal);
    if before && after {
        Ok(())
    } else {
        Err(invalid())
    }
}

/// Check the conditional support metadata and complete Pi-index alternatives.
pub(crate) fn validate(
    cas: &Cas,
    support: &WaveformSupport,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(3, AT)?;
    let count = u64::try_from(support.intervals.len()).map_err(|_| invalid())?;
    budget.check(BudgetKind::RegionCells, count, AT)?;
    if support.intervals.is_empty()
        || support.sine.len() != support.intervals.len()
        || support.cosine.len() != support.intervals.len()
    {
        return Err(invalid());
    }
    let _ = cas.checked(&support.argument, budget)?;
    let _ = cas.checked(&support.domain, budget)?;
    let expression = cas
        .state
        .expression(support.argument.logical_id(), budget)?;
    if expression.sort
        != crate::model::Sort::Value(crate::model::AtomicSort::Scalar(crate::model::Field::Real))
        || expression.space.is_some()
    {
        return Err(Fault::invalid(InvalidCode::Sort, AT));
    }
    support.pi.validate(budget)?;
    if support.pi.lower.is_negative() || support.pi.lower.is_zero() {
        return Err(invalid());
    }
    for ((interval, sine), cosine) in support
        .intervals
        .iter()
        .zip(&support.sine)
        .zip(&support.cosine)
    {
        interval.lower.check(budget, AT)?;
        interval.upper.check(budget, AT)?;
        let order = interval.lower.compare(&interval.upper, budget)?;
        if order == Ordering::Greater
            || (order == Ordering::Equal && !(interval.lower_closed && interval.upper_closed))
        {
            return Err(invalid());
        }
        range(interval, sine, true, &support.pi, budget)?;
        range(interval, cosine, false, &support.pi, budget)?;
    }
    Ok(())
}

/// Register only the conditional index-cover theorem, retaining the original guard.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::WaveformSupport(support) = &draft.conclusion else {
        return Err(invalid());
    };
    let [guard] = premises else {
        return Err(invalid());
    };
    if draft.certificate != Certificate::None
        || !draft.substitutions.is_empty()
        || guard.judgment.context != draft.context
    {
        return Err(invalid());
    }
    validate(cas, support, budget)?;
    super::definedness(
        cas,
        &support.argument,
        &support.domain,
        &guard.judgment.statement,
        budget,
    )?;
    let mut conditions = ScopedConditions::default();
    crate::statement::merge(cas, &mut conditions, &guard.conditions, budget)?;
    Ok(conditions)
}

/// Portable subtype 33 retains support intervals, critical covers and Pi authority.
pub(crate) fn encode(
    support: &WaveformSupport,
    out: &mut crate::encoding::Encoder<'_>,
    write: &mut impl FnMut(&Handle, &mut crate::encoding::Encoder<'_>) -> Result<(), Fault>,
) -> Result<(), Fault> {
    out.byte(33)?;
    write(&support.argument, out)?;
    write(&support.domain, out)?;
    out.count(support.intervals.len())?;
    for ((interval, sine), cosine) in support
        .intervals
        .iter()
        .zip(&support.sine)
        .zip(&support.cosine)
    {
        out.number(&interval.lower)?;
        out.number(&interval.upper)?;
        out.byte(u8::from(interval.lower_closed))?;
        out.byte(u8::from(interval.upper_closed))?;
        for index in [&sine.first, &sine.last, &cosine.first, &cosine.last] {
            out.number(index)?;
        }
    }
    out.unsigned(u64::from(support.pi.version))?;
    for terms in support.pi.terms {
        out.unsigned(u64::from(terms))?;
    }
    for number in [
        &support.pi.sums[0],
        &support.pi.sums[1],
        &support.pi.lower,
        &support.pi.upper,
    ] {
        out.number(number)?;
    }
    Ok(())
}

/// Decode a bounded canonical conditional support statement without trusting its cover.
pub(crate) fn decode(
    reader: &mut crate::wire_read::Reader<'_, '_>,
    records: &[crate::wire_decode::Decoded],
) -> Result<WaveformSupport, Fault> {
    let argument = crate::wire_decode::object(reader, records)?;
    let domain = crate::wire_decode::object(reader, records)?;
    let count = reader.count(BudgetKind::RegionCells, 12, 256)?;
    let mut intervals = Vec::new();
    let mut sine = Vec::new();
    let mut cosine = Vec::new();
    intervals
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    sine.try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    cosine
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        intervals.push(SupportInterval {
            lower: reader.rational()?,
            upper: reader.rational()?,
            lower_closed: reader.boolean()?,
            upper_closed: reader.boolean()?,
        });
        sine.push(CriticalIndexRange {
            first: reader.rational()?,
            last: reader.rational()?,
        });
        cosine.push(CriticalIndexRange {
            first: reader.rational()?,
            last: reader.rational()?,
        });
    }
    let pi = PiBoundCertificate {
        version: reader.small()?,
        terms: [reader.small()?, reader.small()?],
        sums: [reader.rational()?, reader.rational()?],
        lower: reader.rational()?,
        upper: reader.rational()?,
    };
    Ok(WaveformSupport {
        argument,
        domain,
        intervals,
        sine,
        cosine,
        pi,
    })
}

impl Cas {
    /// Certify complete critical-index covers conditional on supplied finite support.
    ///
    /// A consumer must separately establish that the original argument lies in the
    /// supplied support before using these covers for its original argument.
    /// # Errors
    /// Refuses malformed support, a mismatched original guard or exhausted resources.
    pub fn trig_support(
        &mut self,
        support: WaveformSupport,
        guard: &Handle,
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.proof_limits(budget, |cas, budget| {
            cas.transaction(budget, |cas, budget| {
                let proof =
                    crate::proof_view::application(cas, cas.checked(guard, budget)?, budget)?;
                let draft = ApplicationDraft {
                    rule: Primitive::TrigSupport,
                    context: proof.judgment.context.clone(),
                    conclusion: Statement::WaveformSupport(Box::new(support)),
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::None,
                };
                let mut checked =
                    crate::scoped_check::check_application(cas, &draft, &[proof], budget)?;
                checked.premises.push(guard.logical_id());
                let result = cas.publish_scoped(checked, budget)?;
                cas.seal_scoped(&result, budget)
            })
        })
    }
}
