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
    pub(in crate::loan) points: usize,
    /// Reserved quadrant alternative records.
    pub(super) alternatives: usize,
    /// Reserved critical classifications.
    pub(super) critical: usize,
}

/// One logical entry's frozen map costs and active point-call count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct EntryRowStage {
    /// Ordered published leaves in the selected row.
    pub(in crate::loan) leaves: usize,
    /// One interval call or three named-point calls.
    pub(in crate::loan) map_calls: usize,
    /// Frozen Work for one point-map evaluation.
    pub(in crate::loan) point_work: u64,
}

/// Counted tile sidecars and the two disjoint prepaid evaluation schedules.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct EntryTileStagePlan {
    /// Existing bounded native stages and point/alternative/critical capacities.
    pub(in crate::loan) native: StagePlan,
    /// Maximum ready cells declared by the request.
    pub(in crate::loan) ready: usize,
    /// One sentinel plus every logical cell/component row record.
    pub(in crate::loan) row_records: usize,
    /// Value/error dependency records across all logical rows.
    pub(in crate::loan) dependency_records: usize,
    /// Reused map Work prepaid once per ready cell.
    pub(in crate::loan) map_evaluation: u64,
    /// Member initialization excluding general native channel initialization.
    pub(in crate::loan) initialization: usize,
}

/// Plan the finite entry table without changing the singleton route's tariff.
///
/// `rows` is in logical component-major order, including cells without demand.
/// The maximum map-call and point-Work costs are intentionally combined before
/// multiplying by the ready-cell count; unused paths remain prepaid.
/// # Errors
/// Refuses inconsistent row counts, unsupported calls or count overflow.
#[expect(
    clippy::too_many_arguments,
    reason = "each argument is an independent tile limit"
)]
pub(in crate::loan) fn plan_entries(
    capacity: usize,
    components: usize,
    functions: usize,
    degree: usize,
    critical_rows: usize,
    ready: usize,
    rows: &[EntryRowStage],
    scalar_bytes: usize,
) -> Result<EntryTileStagePlan, LoanError> {
    let logical = capacity
        .checked_mul(components)
        .ok_or(LoanError::CountOverflow)?;
    if rows.len() != logical || rows.iter().any(|row| !matches!(row.map_calls, 1 | 3)) {
        return Err(LoanError::UnsupportedContract);
    }
    let dependency_records = rows.iter().try_fold(0_usize, |sum, row| {
        sum.checked_add(row.leaves).ok_or(LoanError::CountOverflow)
    })?;
    let max_leaves = rows.iter().map(|row| row.leaves).max().unwrap_or(0);
    let max_calls = rows.iter().map(|row| row.map_calls).max().unwrap_or(0);
    let max_point_work = rows.iter().map(|row| row.point_work).max().unwrap_or(0);
    let source_loads = rows.iter().try_fold(0_usize, |maximum, row| {
        row.leaves
            .checked_mul(row.map_calls)
            .and_then(|n| n.checked_mul(2))
            .map(|loads| maximum.max(loads))
            .ok_or(LoanError::CountOverflow)
    })?;
    let mut native = plan(
        capacity,
        components,
        1,
        functions,
        degree,
        critical_rows,
        ready,
        source_loads,
        max_leaves,
        scalar_bytes,
    )?;
    let map_per_cell = count(components)?
        .checked_mul(count(max_calls)?)
        .and_then(|n| n.checked_mul(max_point_work))
        .ok_or(LoanError::CountOverflow)?;
    let map_evaluation = count(ready)?
        .checked_mul(map_per_cell)
        .ok_or(LoanError::CountOverflow)?;
    native.evaluation = native
        .evaluation
        .checked_add(map_evaluation)
        .ok_or(LoanError::CountOverflow)?;
    let row_records = logical.checked_add(1).ok_or(LoanError::CountOverflow)?;
    let initialization = capacity
        .div_ceil(64)
        .checked_mul(2)
        .and_then(|n| n.checked_add(capacity))
        .and_then(|n| n.checked_add(native.points))
        .and_then(|n| n.checked_add(native.alternatives))
        .and_then(|n| n.checked_add(native.critical))
        .and_then(|n| n.checked_add(row_records))
        .and_then(|n| n.checked_add(dependency_records))
        .ok_or(LoanError::CountOverflow)?;
    Ok(EntryTileStagePlan {
        native,
        ready,
        row_records,
        dependency_records,
        map_evaluation,
        initialization,
    })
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

#[cfg(test)]
mod entry_tests {
    //! # Test index
    //!
    //! | Test | Area | Claim |
    //! |------|------|-------|
    //! | [`tile_counts_and_maximum_prepaid_paths`] | tile | The stage plan prepays maximum row paths. |
    use super::{EntryRowStage, plan, plan_entries};

    /// ´test:unit:sincos-tile-counts-and-maximum-prepaid-paths´
    #[test]
    fn tile_counts_and_maximum_prepaid_paths() -> Result<(), crate::loan::LoanError> {
        let rows = [
            EntryRowStage {
                leaves: 1,
                map_calls: 3,
                point_work: 7,
            },
            EntryRowStage {
                leaves: 3,
                map_calls: 1,
                point_work: 11,
            },
            EntryRowStage {
                leaves: 2,
                map_calls: 3,
                point_work: 13,
            },
            EntryRowStage {
                leaves: 1,
                map_calls: 1,
                point_work: 5,
            },
        ];
        for width in [4, 8] {
            let tile = plan_entries(2, 2, 2, 5, 2, 2, &rows, width)?;
            let native = plan(2, 2, 1, 2, 5, 2, 2, 12, 3, width)?;
            assert_eq!(tile.native.evaluation, native.evaluation + 156);
            assert_eq!(tile.native.points, native.points);
            assert_eq!(tile.native.alternatives, native.alternatives);
            assert_eq!(tile.native.critical, native.critical);
            assert_eq!(tile.row_records, 5);
            assert_eq!(tile.dependency_records, 7);
            assert_eq!(tile.native.points, 12);
            assert_eq!(tile.native.alternatives, 24);
            assert_eq!(tile.native.critical, 8);
            assert_eq!(tile.map_evaluation, 156);
            assert_eq!(tile.initialization, 60);
            let empty = plan_entries(0, 2, 2, 5, 2, 0, &[], width)?;
            assert_eq!(empty.row_records, 1);
            assert_eq!(empty.dependency_records, 0);
            assert_eq!(empty.native.points, 0);
            assert_eq!(empty.map_evaluation, 0);
            assert_eq!(empty.initialization, 1);
        }
        Ok(())
    }
}
