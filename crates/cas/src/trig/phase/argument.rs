// SPDX-License-Identifier: AGPL-3.0-only
//! Closed original phase statement, inverse law and principal range.
//!
//! The theorem denotes the unique principal angle of a nonzero original pair.
//! Its six chart formulas are justified by the principal arctangent range and
//! sin/cos inverse identities. Native numbers do not select a chart or prove
//! any premise of this original statement.

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle};
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, DomainContract, ScopedConditions, Statement,
    VerifiedWitness,
};
use crate::rule::Primitive;
use crate::solving::{RealSignConclusion, SolveStatement};

use super::{PhaseChart, PhaseSource, check_phase_source, phase_normalizes};

/// Resource and invalid-claim location for the original inverse theorem.
const AT: Location = Location::new("original guarded phase argument");

/// One original chart and its exact admissible member region.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseArgumentChart {
    /// One of the six principal sign charts.
    pub chart: PhaseChart,
    /// Context of the exact chart sign theorem or theorems.
    pub context: Handle,
    /// Exact admissible region of that context.
    pub region: Handle,
}

/// Unique principal phase of a checked nonzero original Real pair or Complex target.
///
/// The semantic result is a modulo-turn angle family with an owned representative
/// theta in (-Pi,Pi], satisfying cos(theta)=a/rho and sin(theta)=b/rho. On each
/// chart, theta is atan(b/a), atan(b/a)+Pi, atan(b/a)-Pi, Pi, +Pi/2 or -Pi/2
/// in chart order. The negative real axis owns +Pi; -Pi is only a lower-cut
/// limit. This statement retains the original target, normalization, exact
/// region partition and premise identities. It supplies no numerical interval.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseArgument {
    /// Original source, preserving the Complex target when present.
    pub source: PhaseSource,
    /// Common context of the original source domain and set theorems.
    pub context: Handle,
    /// Exact original admissible region.
    pub domain: Handle,
    /// Positive Real root with rho squared equal to a squared plus b squared.
    pub rho: Handle,
    /// Nonempty, distinct charts in chart-key order.
    pub charts: Vec<PhaseArgumentChart>,
}

/// Refuse a changed original premise or chart partition.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::PhaseChartMismatch, AT)
}

/// Required component sign on one original chart.
const fn signs(chart: PhaseChart) -> (Option<RealSignConclusion>, Option<RealSignConclusion>) {
    match chart {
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
    }
}

/// Check one original Defined theorem without changing its source or domain.
fn defined(
    cas: &Cas,
    premise: &CheckedApplication,
    context: &Handle,
    subject: &Handle,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    if premise.judgment.context != *context {
        return Err(invalid());
    }
    crate::trig::definedness(cas, subject, domain, &premise.judgment.statement, budget)
}

/// Check a registered exact Real sign theorem against its named original part.
fn sign(
    premise: &CheckedApplication,
    context: &Handle,
    region: &Handle,
    subject: &Handle,
    conclusion: RealSignConclusion,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let Statement::Solve(value) = &premise.judgment.statement else {
        return Err(invalid());
    };
    let SolveStatement::RealSign(value) = value.as_ref() else {
        return Err(invalid());
    };
    if premise.judgment.context != *context
        || value.region != *region
        || value.subject != *subject
        || value.conclusion != conclusion
    {
        return Err(invalid());
    }
    Ok(())
}

/// Match the exact rho-square equation on the original pair and domain.
fn normalization(
    cas: &Cas,
    premise: &CheckedApplication,
    argument: &PhaseArgument,
    a: &Handle,
    b: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let Statement::Equality {
        left,
        right,
        domain,
        domain_contract,
    } = &premise.judgment.statement
    else {
        return Err(invalid());
    };
    if premise.judgment.context != argument.context
        || *domain != argument.domain
        || *domain_contract != DomainContract::DefinedAndEqual
    {
        return Err(invalid());
    }
    let left = cas.checked(left, budget)?;
    let right = cas.checked(right, budget)?;
    let rho = cas.checked(&argument.rho, budget)?;
    let a = cas.checked(a, budget)?;
    let b = cas.checked(b, budget)?;
    if !phase_normalizes(cas, left, right, rho, a, b, budget)?
        && !phase_normalizes(cas, right, left, rho, a, b, budget)?
    {
        return Err(invalid());
    }
    Ok(())
}

/// Validate statement object roles independently of theorem availability.
pub(crate) fn roles(cas: &Cas, argument: &PhaseArgument, budget: &mut Budget) -> Result<(), Fault> {
    budget.work(1, AT)?;
    check_phase_source(cas, argument.source.clone(), budget)?;
    let a = match &argument.source {
        PhaseSource::RealPair { a, .. } | PhaseSource::ComplexTarget { a, .. } => a,
    };
    let rho = cas
        .state
        .expression(cas.checked(&argument.rho, budget)?, budget)?;
    let source = cas.state.expression(cas.checked(a, budget)?, budget)?;
    if rho.sort != source.sort
        || rho.header != source.header
        || rho.scope != source.scope
        || rho.ambient != source.ambient
        || rho.space.is_some()
        || cas.context_header(&argument.context, budget)? != cas.expression_header(a, budget)?
        || cas.admissible_region(&argument.context, budget)? != argument.domain
        || argument.charts.is_empty()
        || argument.charts.len() > 6
    {
        return Err(invalid());
    }
    let mut previous = None;
    for chart in &argument.charts {
        if previous.is_some_and(|last| chart.chart <= last)
            || cas.context_header(&chart.context, budget)? != cas.expression_header(a, budget)?
            || cas.admissible_region(&chart.context, budget)? != chart.region
        {
            return Err(invalid());
        }
        previous = Some(chart.chart);
    }
    Ok(())
}

/// Consume the next checked premise without indexing past the ordered graph.
fn next<'a>(
    premises: &'a [CheckedApplication],
    index: &mut usize,
) -> Result<&'a CheckedApplication, Fault> {
    let premise = premises.get(*index).ok_or_else(invalid)?;
    *index += 1;
    Ok(premise)
}

/// Check the closed original statement and all ordered proof roots.
///
/// The proof uses atan's principal inverse equations: for t in Real,
/// cos(atan(t))=1/sqrt(1+t*t)>0 and sin(atan(t))=t/sqrt(1+t*t).
/// The checked rho equation selects the positive normalization. Adding or
/// subtracting Pi changes both signs; the three exact axes use their owned
/// quarter/half turns. Each chart value lies in (-Pi,Pi], and the checked
/// disjoint cover makes the value unique on the original domain. A derivative,
/// finite sample or chosen float sign is not substituted for this inverse law.
#[expect(
    clippy::too_many_lines,
    reason = "the ordered original premise inventory is checked in one visible pass"
)]
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::PhaseArgument(argument) = &draft.conclusion else {
        return Err(invalid());
    };
    budget.work(1, AT)?;
    if draft.certificate != Certificate::None
        || !draft.substitutions.is_empty()
        || draft.context != argument.context
        || cas.admissible_region(&argument.context, budget)? != argument.domain
        || argument.charts.is_empty()
        || argument.charts.len() > 6
    {
        return Err(invalid());
    }
    check_phase_source(cas, argument.source.clone(), budget)?;
    let (a, b, target) = match &argument.source {
        PhaseSource::RealPair { a, b } => (a, b, None),
        PhaseSource::ComplexTarget { target, a, b } => (a, b, Some(target)),
    };
    let root = cas
        .state
        .expression(cas.checked(&argument.rho, budget)?, budget)?;
    let source = cas.state.expression(cas.checked(a, budget)?, budget)?;
    if root.sort != source.sort
        || root.header != source.header
        || root.scope != source.scope
        || root.ambient != source.ambient
        || root.space.is_some()
    {
        return Err(invalid());
    }
    let mut index = 0;
    if let Some(target) = target {
        defined(
            cas,
            next(premises, &mut index)?,
            &argument.context,
            target,
            &argument.domain,
            budget,
        )?;
    }
    for component in [a, b] {
        defined(
            cas,
            next(premises, &mut index)?,
            &argument.context,
            component,
            &argument.domain,
            budget,
        )?;
    }
    sign(
        next(premises, &mut index)?,
        &argument.context,
        &argument.domain,
        &argument.rho,
        RealSignConclusion::Positive,
        budget,
    )?;
    normalization(cas, next(premises, &mut index)?, argument, a, b, budget)?;
    let mut previous = None;
    for member in &argument.charts {
        budget.work(1, AT)?;
        if previous.is_some_and(|last| member.chart <= last)
            || cas.context_header(&member.context, budget)?
                != cas.context_header(&argument.context, budget)?
            || cas.admissible_region(&member.context, budget)? != member.region
        {
            return Err(invalid());
        }
        let (a_sign, b_sign) = signs(member.chart);
        for (required, subject) in [(a_sign, a), (b_sign, b)] {
            if let Some(required) = required {
                sign(
                    next(premises, &mut index)?,
                    &member.context,
                    &member.region,
                    subject,
                    required,
                    budget,
                )?;
            }
        }
        previous = Some(member.chart);
    }
    let cover = next(premises, &mut index)?;
    let Statement::Cover { domain, members } = &cover.judgment.statement else {
        return Err(invalid());
    };
    if cover.judgment.context != argument.context
        || *domain != argument.domain
        || members.len() != argument.charts.len()
        || !members
            .iter()
            .all(|region| argument.charts.iter().any(|chart| chart.region == *region))
        || !argument
            .charts
            .iter()
            .all(|chart| members.contains(&chart.region))
    {
        return Err(invalid());
    }
    for member in &argument.charts {
        let premise = next(premises, &mut index)?;
        if premise.judgment.context != argument.context
            || !matches!(&premise.judgment.statement,
                Statement::Subset { subset, superset }
                if *subset == member.region && *superset == argument.domain)
        {
            return Err(invalid());
        }
    }
    for (left_index, left) in argument.charts.iter().enumerate() {
        for right in argument.charts.iter().skip(left_index + 1) {
            let premise = next(premises, &mut index)?;
            if premise.judgment.context != argument.context
                || !matches!(&premise.judgment.statement,
                    Statement::Disjoint { left: proved_left, right: proved_right }
                    if *proved_left == left.region && *proved_right == right.region)
            {
                return Err(invalid());
            }
        }
    }
    if index != premises.len() {
        return Err(invalid());
    }
    let mut conditions = ScopedConditions::default();
    for premise in premises {
        crate::statement::merge(cas, &mut conditions, &premise.conditions, budget)?;
    }
    Ok(conditions)
}

/// Portable statement subtype 37 carries the exact original source and cover.
pub(crate) fn encode(
    argument: &PhaseArgument,
    out: &mut crate::encoding::Encoder<'_>,
    write: &mut impl FnMut(&Handle, &mut crate::encoding::Encoder<'_>) -> Result<(), Fault>,
) -> Result<(), Fault> {
    out.byte(37)?;
    match &argument.source {
        PhaseSource::RealPair { a, b } => {
            out.byte(0)?;
            write(a, out)?;
            write(b, out)?;
        }
        PhaseSource::ComplexTarget { target, a, b } => {
            out.byte(1)?;
            write(target, out)?;
            write(a, out)?;
            write(b, out)?;
        }
    }
    write(&argument.context, out)?;
    write(&argument.domain, out)?;
    write(&argument.rho, out)?;
    out.count(argument.charts.len())?;
    for chart in &argument.charts {
        let tag = match chart.chart {
            PhaseChart::PositiveReal => 0,
            PhaseChart::UpperLeft => 1,
            PhaseChart::LowerLeft => 2,
            PhaseChart::NegativeRealAxis => 3,
            PhaseChart::PositiveImaginaryAxis => 4,
            PhaseChart::NegativeImaginaryAxis => 5,
        };
        out.byte(tag)?;
        write(&chart.context, out)?;
        write(&chart.region, out)?;
    }
    Ok(())
}

/// Decode the bounded claim without trusting its chart or source assertions.
pub(crate) fn decode(
    reader: &mut crate::wire_read::Reader<'_, '_>,
    records: &[crate::wire_decode::Decoded],
) -> Result<PhaseArgument, Fault> {
    let source = match reader.byte()? {
        0 => PhaseSource::RealPair {
            a: crate::wire_decode::object(reader, records)?,
            b: crate::wire_decode::object(reader, records)?,
        },
        1 => PhaseSource::ComplexTarget {
            target: crate::wire_decode::object(reader, records)?,
            a: crate::wire_decode::object(reader, records)?,
            b: crate::wire_decode::object(reader, records)?,
        },
        _ => return Err(invalid()),
    };
    let context = crate::wire_decode::object(reader, records)?;
    let domain = crate::wire_decode::object(reader, records)?;
    let rho = crate::wire_decode::object(reader, records)?;
    let count = reader.count(BudgetKind::RegionCells, 3, 64)?;
    if count == 0 || count > 6 {
        return Err(invalid());
    }
    let mut charts = Vec::new();
    charts
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let chart = match reader.byte()? {
            0 => PhaseChart::PositiveReal,
            1 => PhaseChart::UpperLeft,
            2 => PhaseChart::LowerLeft,
            3 => PhaseChart::NegativeRealAxis,
            4 => PhaseChart::PositiveImaginaryAxis,
            5 => PhaseChart::NegativeImaginaryAxis,
            _ => return Err(invalid()),
        };
        charts.push(PhaseArgumentChart {
            chart,
            context: crate::wire_decode::object(reader, records)?,
            region: crate::wire_decode::object(reader, records)?,
        });
    }
    Ok(PhaseArgument {
        source,
        context,
        domain,
        rho,
        charts,
    })
}

/// Enumerate original identities in portable traversal order.
pub(crate) fn objects(argument: &PhaseArgument) -> Vec<&Handle> {
    let mut result = Vec::new();
    match &argument.source {
        PhaseSource::RealPair { a, b } => result.extend([a, b]),
        PhaseSource::ComplexTarget { target, a, b } => result.extend([target, a, b]),
    }
    result.extend([&argument.context, &argument.domain, &argument.rho]);
    for chart in &argument.charts {
        result.extend([&chart.context, &chart.region]);
    }
    result
}

impl Cas {
    /// Check and publish one original principal phase theorem from ordered roots.
    ///
    /// Premises are source Defined theorems (target first for Complex), rho
    /// positive and square equality, each chart's required signs in a then b
    /// order, Cover, chart-key Subsets, and ordered chart-pair Disjoints.
    /// # Errors
    /// Refuses any changed original identity, missing proof or resource limit.
    pub fn trig_phase_argument(
        &mut self,
        argument: PhaseArgument,
        premises: &[VerifiedWitness],
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.proof_limits(budget, |cas, budget| {
            cas.transaction(budget, |cas, budget| {
                let mut checked_premises = Vec::new();
                checked_premises
                    .try_reserve_exact(premises.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for witness in premises {
                    let id = cas.checked(witness.proof(), budget)?;
                    checked_premises.push(crate::proof_view::application(cas, id, budget)?);
                }
                let draft = ApplicationDraft {
                    rule: Primitive::TrigPhaseArgument,
                    context: argument.context.clone(),
                    conclusion: Statement::PhaseArgument(Box::new(argument)),
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::None,
                };
                let mut checked =
                    crate::scoped_check::check_application(cas, &draft, &checked_premises, budget)?;
                for witness in premises {
                    checked.premises.push(witness.proof().logical_id());
                }
                let result = cas.publish_scoped(checked, budget)?;
                cas.seal_scoped(&result, budget)
            })
        })
    }
}
