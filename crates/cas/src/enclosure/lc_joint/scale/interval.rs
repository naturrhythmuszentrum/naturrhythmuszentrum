// SPDX-License-Identifier: AGPL-3.0-only
//! Closed conditional-energy intersection over one checked scale projection.

use super::{
    AT, Bound, ConditionalInterval, EnergyBound, Evidence, IntervalOrder, PositiveConverse,
    endpoint, invalid, node, original, rational,
};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_joint::{Direction, service::Receipt};
use crate::model::{Operator, PredicateKind};
use crate::{Cas, Fault, Rational};
use std::cmp::Ordering;

/// Original lower and upper energy predicate occurrences.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct EnergyBand {
    pub(crate) lower: Option<u32>,
    pub(crate) upper: Option<u32>,
}

/// Additional energy restrictions on one already checked scale projection.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct IntervalRequest {
    pub(crate) bands: Vec<EnergyBand>,
}

fn inventory_len(question: &original::Question) -> u64 {
    question
        .variables
        .len()
        .saturating_add(question.constraints.len())
        .saturating_add(question.predicates.len())
        .saturating_add(question.denominators.len())
        .saturating_add(question.queries.len())
        .saturating_add(1)
        .saturating_add(usize::from(question.solve_problem.is_some()))
        .saturating_add(usize::from(question.solve_domain.is_some())) as u64
}

fn endpoint_number(
    cas: &Cas,
    bound: &EnergyBound,
    budget: &mut Budget,
) -> Result<Option<Rational>, Fault> {
    match bound {
        EnergyBound::Zero => Ok(Some(Rational::from_ratio(0, 1, budget)?)),
        EnergyBound::Energy(handle) => rational(cas, handle, budget),
        EnergyBound::Voltage { endpoint, .. } | EnergyBound::Current { endpoint, .. } => {
            rational(cas, endpoint, budget)
        }
        EnergyBound::Unresolved(_) => Ok(None),
    }
}

/// Compare only closed scalar orders licensed by the checked positive factors.
fn compare(
    cas: &Cas,
    lower: &EnergyBound,
    upper: &EnergyBound,
    budget: &mut Budget,
) -> Result<Option<Ordering>, Fault> {
    budget.work(1, AT)?;
    if lower == upper && !matches!(lower, EnergyBound::Unresolved(_)) {
        return Ok(Some(Ordering::Equal));
    }
    let comparable = matches!(
        (lower, upper),
        (
            EnergyBound::Zero | EnergyBound::Energy(_),
            EnergyBound::Zero | EnergyBound::Energy(_)
        )
    ) || matches!((lower, upper),
            (EnergyBound::Voltage { c: left, .. }, EnergyBound::Voltage { c: right, .. }) if left == right)
        || matches!((lower, upper),
            (EnergyBound::Current { a: left_a, c: left_c, .. }, EnergyBound::Current { a: right_a, c: right_c, .. })
                if left_a == right_a && left_c == right_c)
        || matches!(
            (lower, upper),
            (
                EnergyBound::Zero,
                EnergyBound::Voltage { .. } | EnergyBound::Current { .. }
            ) | (
                EnergyBound::Voltage { .. } | EnergyBound::Current { .. },
                EnergyBound::Zero
            )
        );
    if !comparable {
        return Ok(None);
    }
    let (Some(left), Some(right)) = (
        endpoint_number(cas, lower, budget)?,
        endpoint_number(cas, upper, budget)?,
    ) else {
        return Ok(None);
    };
    // Both amplitude endpoints are on the nonnegative half-line; positive c
    // and a²c preserve their order. A negative candidate cannot use this law.
    let amplitude = matches!(
        lower,
        EnergyBound::Voltage { .. } | EnergyBound::Current { .. }
    ) || matches!(
        upper,
        EnergyBound::Voltage { .. } | EnergyBound::Current { .. }
    );
    // Checked Voltage and Current bounds come only from positive rational
    // amplitude endpoints, so no checked input reaches this defensive guard.
    if amplitude && (left.is_negative() || right.is_negative()) {
        return Ok(None);
    }
    Ok(Some(left.compare(&right, budget)?))
}

/// Reuse an authenticated scale projection and check every energy face.
///
/// The checked root supplies r>0, r²=L·C and a=1/r. Thus L·C=1/a².
/// Together with c=C and the two checked positive amplitude laws, uniqueness
/// of positive square roots recovers V and I. Dividing their positive squares
/// yields (V/I)²=1/(a²c²); positivity selects V/I=1/(ac). This closed scalar
/// argument establishes converse identities, not a physical existence claim.
#[expect(
    clippy::too_many_lines,
    reason = "bounded original-face census and pairwise interval order share one checked scope"
)]
pub(crate) fn check_interval(
    cas: &Cas,
    question: &original::Question,
    source: &Receipt,
    request: &IntervalRequest,
    budget: &mut Budget,
) -> Result<Evidence, Fault> {
    budget.work(1, AT)?;
    let (expected, direction, relation) = source.claim(cas, budget)?;
    budget.work(
        inventory_len(question)
            .max(inventory_len(expected))
            .saturating_add(5),
        AT,
    )?;
    // ScaleBand and this route are the only checked scale-evidence sources;
    // both issue Projection. No checked source reaches the direction refusal.
    if expected != question || direction != Direction::Projection {
        return Err(invalid());
    }
    let evidence = relation.scale.as_ref().ok_or_else(invalid)?;
    if evidence.interval.is_some() {
        return Err(invalid());
    }
    let count = request
        .bands
        .len()
        .saturating_mul(2)
        .saturating_add(evidence.bands.len().saturating_mul(2))
        .saturating_add(1);
    budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (count as u64).saturating_mul(size_of::<Bound>() as u64),
        AT,
    )?;
    budget.work((count as u64).saturating_mul(8).saturating_add(4), AT)?;
    let mut lowers = Vec::new();
    let mut uppers = Vec::new();
    lowers
        .try_reserve_exact(
            evidence
                .bands
                .len()
                .saturating_add(request.bands.len())
                .saturating_add(1),
        )
        .map_err(|_| Fault::allocation(AT))?;
    uppers
        .try_reserve_exact(evidence.bands.len().saturating_add(request.bands.len()))
        .map_err(|_| Fault::allocation(AT))?;
    lowers.push(Bound {
        expression: EnergyBound::Zero,
        owned: false,
    });
    let mut excluded = false;
    let mut unresolved = false;
    for band in &evidence.bands {
        budget.work(1, AT)?;
        lowers.push(band.lower.clone());
        if let Some(upper) = &band.upper {
            uppers.push(upper.clone());
        }
        excluded |= band.excluded;
        unresolved |= band.unknown_order;
        unresolved |= matches!(&band.lower.expression, EnergyBound::Unresolved(_))
            || band
                .upper
                .as_ref()
                .is_some_and(|upper| matches!(&upper.expression, EnergyBound::Unresolved(_)));
    }
    for band in &request.bands {
        budget.work(1, AT)?;
        if let Some(index) = band.lower {
            let (value, owned) = endpoint(cas, question, index, &evidence.e, true, budget)?;
            original::independent_endpoint(
                cas,
                question,
                &value,
                [&evidence.e, &evidence.voltage, &evidence.current],
                budget,
            )?;
            lowers.push(Bound {
                expression: EnergyBound::Energy(value),
                owned,
            });
        }
        if let Some(index) = band.upper {
            let (value, owned) = endpoint(cas, question, index, &evidence.e, false, budget)?;
            original::independent_endpoint(
                cas,
                question,
                &value,
                [&evidence.e, &evidence.voltage, &evidence.current],
                budget,
            )?;
            uppers.push(Bound {
                expression: EnergyBound::Energy(value),
                owned,
            });
        }
    }
    // Every original difference inequality directly bounding E must occur in
    // the requested energy inventory. Other E predicates remain residual to
    // this projection and cannot be promoted to physical feasibility.
    for (index, predicate) in question.constraints.iter().enumerate() {
        budget.work(
            (request.bands.len() as u64)
                .saturating_mul(2)
                .saturating_add(1),
            AT,
        )?;
        let face = node(cas, predicate, budget)?;
        if !matches!(
            face.operator,
            Operator::Predicate(PredicateKind::Positive | PredicateKind::NonNegative)
        ) {
            continue;
        }
        let [difference] = face.operands.as_slice() else {
            continue;
        };
        let difference = node(cas, &cas.handle(*difference), budget)?;
        if difference.operator != Operator::Sub {
            continue;
        }
        let [left, right] = difference.operands.as_slice() else {
            continue;
        };
        let is_energy_band = *left == evidence.e.logical_id() || *right == evidence.e.logical_id();
        let listed = request.bands.iter().any(|band| {
            band.lower == u32::try_from(index).ok() || band.upper == u32::try_from(index).ok()
        });
        if is_energy_band && !listed {
            return Err(invalid());
        }
    }
    for lower in &lowers {
        for upper in &uppers {
            match compare(cas, &lower.expression, &upper.expression, budget)? {
                Some(Ordering::Greater) => excluded = true,
                Some(Ordering::Equal) if !lower.owned || !upper.owned => excluded = true,
                Some(_) => {}
                None => unresolved = true,
            }
        }
    }
    let order = if excluded {
        IntervalOrder::Empty
    } else if unresolved {
        IntervalOrder::Unresolved
    } else {
        IntervalOrder::Nonempty
    };
    let mut result = evidence.copy(budget)?;
    budget.work(7, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        size_of::<ConditionalInterval>() as u64,
        AT,
    )?;
    result.interval = Some(Box::new(ConditionalInterval {
        lowers,
        uppers,
        order,
        converse: PositiveConverse {
            inverse: [evidence.a.clone(), evidence.c.clone(), evidence.e.clone()],
            voltage: evidence.voltage.clone(),
            current: evidence.current.clone(),
        },
    }));
    Ok(result)
}

/// Bind the prior checked projection and each additional original energy face.
pub(crate) fn interval_premise(
    cas: &Cas,
    source: &Receipt,
    request: &IntervalRequest,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let prior = source.certificate(cas, budget)?;
    let additional = request.bands.len().saturating_mul(8).saturating_add(4);
    let total = prior.len().saturating_add(additional);
    budget.check(BudgetKind::WitnessBytes, total as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        total.saturating_add(prior.capacity()) as u64,
        AT,
    )?;
    budget.work(total as u64, AT)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(total)
        .map_err(|_| Fault::allocation(AT))?;
    result.extend_from_slice(&prior);
    result.extend_from_slice(&1_u32.to_le_bytes());
    for band in &request.bands {
        result.extend_from_slice(&band.lower.unwrap_or(u32::MAX).to_le_bytes());
        result.extend_from_slice(&band.upper.unwrap_or(u32::MAX).to_le_bytes());
    }
    Ok(result)
}
