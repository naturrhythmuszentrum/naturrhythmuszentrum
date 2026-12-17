// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed sidecar capacities for the first masked sine/cosine schedule.

use crate::loan::LoanError;

/// One finite request's reserved native record capacities.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct StagePlan {
    /// Reserved endpoint and nominal point headers.
    pub(super) points: usize,
    /// Two possible quadrant alternatives per point.
    pub(super) alternatives: usize,
    /// One classification per cell, component, support slot and checked row.
    pub(super) critical: usize,
}

/// Validate the closed first schedule and derive complete record capacities.
/// # Errors
/// Refuses unsupported counts or any capacity product that cannot fit.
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
    let calls = support_slots
        .checked_mul(2)
        .and_then(|n| n.checked_add(1))
        .ok_or(LoanError::CountOverflow)?;
    if source_loads > calls.checked_mul(2).ok_or(LoanError::CountOverflow)? {
        return Err(LoanError::UnsupportedContract);
    }
    let entries = capacity
        .checked_mul(components)
        .ok_or(LoanError::CountOverflow)?;
    let points = entries.checked_mul(calls).ok_or(LoanError::CountOverflow)?;
    let alternatives = points.checked_mul(2).ok_or(LoanError::CountOverflow)?;
    let critical = entries
        .checked_mul(support_slots)
        .and_then(|n| n.checked_mul(critical_rows))
        .ok_or(LoanError::CountOverflow)?;
    Ok(StagePlan {
        points,
        alternatives,
        critical,
    })
}
