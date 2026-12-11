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

/// The first sine/cosine native schedule checks integer quarter-turns -12 through 12.
pub(crate) const FIRST_SCHEDULE_QUADRANT: i8 = 12;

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

/// Which original component attains an extremum at a critical row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CriticalComponent {
    /// Sine has value `sign` at an odd quarter-turn quadrant.
    Sine,
    /// Cosine has value `sign` at an even quarter-turn quadrant.
    Cosine,
}

/// One conditional critical argument, with exact identity and outward Pi bounds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CriticalRow {
    /// Integer quadrant in the identity `argument = quadrant * pi / 2`.
    pub(crate) quadrant: i8,
    /// Original component attaining the extremum.
    pub(crate) component: CriticalComponent,
    /// Exact extremum value, either -1 or +1.
    pub(crate) sign: i8,
    /// Rational lower bound on the critical argument.
    pub(crate) lower: Rational,
    /// Rational upper bound on the critical argument.
    pub(crate) upper: Rational,
}

impl CriticalRow {
    /// Integer quarter-turn index in the exact critical argument identity.
    #[must_use]
    pub const fn quadrant(&self) -> i8 {
        self.quadrant
    }

    /// Component attaining this row's extremum.
    #[must_use]
    pub const fn component(&self) -> CriticalComponent {
        self.component
    }

    /// Exact extremum value, either -1 or +1.
    #[must_use]
    pub const fn sign(&self) -> i8 {
        self.sign
    }

    /// Exact rational lower bound on this row's critical argument.
    #[must_use]
    pub const fn lower(&self) -> &Rational {
        &self.lower
    }

    /// Exact rational upper bound on this row's critical argument.
    #[must_use]
    pub const fn upper(&self) -> &Rational {
        &self.upper
    }
}

/// Every critical argument in the support, possibly with extra rows outside it.
///
/// Native classification excludes the extra rows using the retained support.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CriticalRows {
    /// Sine and cosine rows, ordered by quadrant and then component.
    pub(crate) rows: Vec<CriticalRow>,
}

impl CriticalRows {
    /// Borrow the ordered rows without granting construction authority.
    #[must_use]
    pub fn rows(&self) -> &[CriticalRow] {
        &self.rows
    }

    /// Direct retained row backing and conservative rational payload allowance.
    ///
    /// The containing header is counted by its owner; this reports owned heap
    /// storage for a later retained authority.
    #[must_use]
    pub fn retained_heap_bytes(&self) -> u64 {
        let backing = u64::try_from(self.rows.capacity())
            .unwrap_or(u64::MAX)
            .saturating_mul(std::mem::size_of::<CriticalRow>() as u64);
        self.rows.iter().fold(backing, |sum, row| {
            let allowance = |value: &Rational| {
                let (n, d) = value.component_bits();
                n.div_ceil(8)
                    .saturating_add(d.div_ceil(8))
                    .saturating_mul(4)
                    .saturating_add(128)
            };
            sum.saturating_add(allowance(&row.lower))
                .saturating_add(allowance(&row.upper))
        })
    }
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

/// Materialize the complete finite critical inventory of a conditional support.
///
/// The returned rows inherit only the supplied support theorem. A later owner
/// must retain and authenticate the original support and import each rational
/// bound outward before using a row in native execution. The first native
/// schedule admits quadrants -12 through 12. Supplied covers may add rows
/// outside the support; native classification excludes them.
///
/// # Errors
/// Refuses an invalid support theorem, a cover outside the finite quadrant
/// schedule, a caller row ceiling or exhausted cumulative resources.
pub fn check_critical_rows(
    cas: &Cas,
    support: &WaveformSupport,
    max_rows: usize,
    budget: &mut Budget,
) -> Result<CriticalRows, Fault> {
    budget.work(1, AT)?;
    validate(cas, support, budget)?;
    let mut selected = [false; 2 * FIRST_SCHEDULE_QUADRANT as usize + 1];
    for (sine, cosine) in support.sine.iter().zip(&support.cosine) {
        for (cover, component) in [
            (sine, CriticalComponent::Sine),
            (cosine, CriticalComponent::Cosine),
        ] {
            budget.work(1, AT)?;
            let first = cover.first.small_ratio(budget)?.ok_or_else(invalid)?;
            let last = cover.last.small_ratio(budget)?.ok_or_else(invalid)?;
            if first.1 != 1 || last.1 != 1 {
                return Err(invalid());
            }
            let empty = first.0 > last.0;
            if empty && first.0 != last.0.checked_add(1).ok_or_else(invalid)? {
                return Err(invalid());
            }
            if empty {
                continue;
            }
            let quadrant = |index: i64| {
                index
                    .checked_mul(2)
                    .and_then(|even| {
                        even.checked_add(i64::from(component == CriticalComponent::Sine))
                    })
                    .filter(|value| {
                        (-i64::from(FIRST_SCHEDULE_QUADRANT)..=i64::from(FIRST_SCHEDULE_QUADRANT))
                            .contains(value)
                    })
                    .ok_or_else(invalid)
            };
            let first_quadrant = quadrant(first.0)?;
            let last_quadrant = quadrant(last.0)?;
            for value in (first_quadrant..=last_quadrant).step_by(2) {
                let slot = usize::try_from(value + i64::from(FIRST_SCHEDULE_QUADRANT))
                    .map_err(|_| invalid())?;
                selected[slot] = true;
            }
        }
    }
    let count = selected.iter().filter(|&&included| included).count();
    let count_u64 = u64::try_from(count).map_err(|_| invalid())?;
    if count > max_rows {
        return Err(Fault::capacity(BudgetKind::RegionCells, AT));
    }
    budget.check(BudgetKind::RegionCells, count_u64, AT)?;
    let per_row = u64::try_from(std::mem::size_of::<CriticalRow>())
        .map_err(|_| invalid())?
        .saturating_add(budget.limits().component_bits.div_ceil(8).saturating_mul(4));
    let header = u64::try_from(std::mem::size_of::<CriticalRows>()).map_err(|_| invalid())?;
    budget.check(
        BudgetKind::OutputBytes,
        header.saturating_add(count_u64.saturating_mul(per_row)),
        AT,
    )?;
    let mut rows = Vec::new();
    rows.try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for (slot, &included) in selected.iter().enumerate() {
        if !included {
            continue;
        }
        budget.work(1, AT)?;
        let quadrant = i8::try_from(slot).map_err(|_| invalid())? - FIRST_SCHEDULE_QUADRANT;
        let component = if quadrant % 2 == 0 {
            CriticalComponent::Cosine
        } else {
            CriticalComponent::Sine
        };
        let index = i64::from(quadrant).div_euclid(2);
        let exact_index = Rational::from_ratio(index, 1, budget)?;
        let (lower, upper) = crate::decision_pi::critical_position(
            &exact_index,
            component == CriticalComponent::Sine,
            &support.pi,
            budget,
        )?;
        rows.push(CriticalRow {
            quadrant,
            component,
            sign: if index % 2 == 0 { 1 } else { -1 },
            lower,
            upper,
        });
    }
    Ok(CriticalRows { rows })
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
