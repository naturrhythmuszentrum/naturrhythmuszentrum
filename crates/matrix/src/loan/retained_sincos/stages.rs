// SPDX-License-Identifier: AGPL-3.0-only
//! Checked first-schedule allowances for the masked sine/cosine member.

use crate::loan::LoanError;
use nrz_bindings::{Budget, readings::algebra::Location};

/// Each accepted native point has at most two alternatives.
const ALTERNATIVES: u64 = 2;
/// The first bounded reduction schedule enumerates 25 quadrant guards.
const QUADRANTS: u64 = super::CRITICAL_ROWS as u64;
/// Provenance of the reached evaluation Work on the caller ledger.
const AT: Location = Location::new("masked sine cosine evaluation");

/// One finite request's native stages and reserved sidecar capacities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct StagePlan {
    /// Full native stage allowance per endpoint or nominal input.
    pub(super) j_point: u64,
    /// Full native stage allowance per selected component.
    pub(super) j_component: u64,
    /// Independent one-cell invocation allowance.
    pub(super) invocation: u64,
    /// Complete request-scoped evaluation prepayment.
    pub(super) evaluation: u64,
    /// Reserved point headers including inactive support slots.
    pub(super) points: usize,
    /// Reserved quadrant alternative records.
    pub(super) alternatives: usize,
    /// Reserved critical classifications.
    pub(super) critical: usize,
}

/// Build all four tariffs and every member capacity before any allocation.
///
/// `ready` is the count of selected ready cells, while `source_loads` is the
/// declared maximum per component. The format width selects the closed native format.
/// # Errors
/// Refuses a zero component or support ceiling, inconsistent counts or overflow.
#[expect(
    clippy::too_many_arguments,
    reason = "each argument is an independent request count"
)]
pub(super) fn plan(
    capacity: usize,
    components: usize,
    support_slots: usize,
    functions: usize,
    degree: usize,
    critical_rows: usize,
    ready: usize,
    source_loads: usize,
    leaf_count: usize,
    scalar_bytes: usize,
) -> Result<StagePlan, LoanError> {
    if components == 0
        || support_slots == 0
        || !(1..=2).contains(&functions)
        || degree > 12
        || critical_rows > super::CRITICAL_ROWS
        || ready > capacity
        || ![4, 8].contains(&scalar_bytes)
    {
        return Err(LoanError::UnsupportedContract);
    }
    let tile_capacity = count(capacity)?;
    let extent = count(components)?;
    let slots = count(support_slots)?;
    let requested = count(functions)?;
    let order = count(degree)?;
    let row_count = count(critical_rows)?;
    let ready_count = count(ready)?;
    let load_count = count(source_loads)?;
    let leaves = count(leaf_count)?;
    let channels = mul(5, requested)?;
    let entries = mul(tile_capacity, extent)?;
    let calls = add(mul(2, slots)?, 1)?;
    if load_count > mul(mul(2, calls)?, leaves)? {
        return Err(LoanError::UnsupportedContract);
    }
    let point_count = mul(entries, calls)?;
    let alt_count = mul(point_count, ALTERNATIVES)?;
    let side_visits = add(mul(calls, add(1, ALTERNATIVES)?)?, mul(slots, row_count)?)?;
    let point_stages = add(
        add(64, mul(64, QUADRANTS)?)?,
        mul(ALTERNATIVES, add(64, mul(2, order)?)?)?,
    )?;
    let component_stages = add(
        add(mul(calls, point_stages)?, mul(16, mul(slots, row_count)?)?)?,
        mul(64, add(add(slots, requested)?, 1)?)?,
    )?;
    let invocation = mul(component_stages, extent)?;
    let cell_words = tile_capacity.div_ceil(64);
    let evaluation = add(
        mul(add(channels, 1)?, cell_words)?,
        mul(
            ready_count,
            add(
                add(
                    invocation,
                    mul(extent, add(add(load_count, channels)?, side_visits)?)?,
                )?,
                2,
            )?,
        )?,
    )?;
    Ok(StagePlan {
        j_point: point_stages,
        j_component: component_stages,
        invocation,
        evaluation,
        points: usize::try_from(point_count).map_err(|_| LoanError::CountOverflow)?,
        alternatives: usize::try_from(alt_count).map_err(|_| LoanError::CountOverflow)?,
        critical: usize::try_from(mul(entries, mul(slots, row_count)?)?)
            .map_err(|_| LoanError::CountOverflow)?,
    })
}

/// Prepay the request's whole selected traversal once on its cumulative ledger.
/// # Errors
/// Refuses an exhausted caller Work limit before any numerical read or mutation.
pub(in crate::loan) fn prepay_evaluation(
    plan: StagePlan,
    budget: &mut Budget,
) -> Result<(), LoanError> {
    budget.work(plan.evaluation, AT).map_err(Into::into)
}

/// Convert an admitted native count to the Work ledger's width.
fn count(value: usize) -> Result<u64, LoanError> {
    u64::try_from(value).map_err(|_| LoanError::CountOverflow)
}

/// Refuse an unrepresentable count sum before any allocation.
fn add(left: u64, right: u64) -> Result<u64, LoanError> {
    left.checked_add(right).ok_or(LoanError::CountOverflow)
}

/// Refuse an unrepresentable count product before any allocation.
fn mul(left: u64, right: u64) -> Result<u64, LoanError> {
    left.checked_mul(right).ok_or(LoanError::CountOverflow)
}
