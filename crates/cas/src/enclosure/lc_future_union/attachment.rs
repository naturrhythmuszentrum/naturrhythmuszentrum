// SPDX-License-Identifier: AGPL-3.0-only
//! Authenticate a future leaf's bridge before union coverage uses its image.

use super::AT;
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_fibre_map::relation::Conclusion;
use crate::enclosure::lc_joint::Question;
use crate::graph::CheckedFutureRay;
use crate::{Cas, Fault, Handle, InvalidCode};

/// A checked bridge attachment for one independently expected original cell.
///
/// This private check grants one map direction only. Complete cover induction,
/// angular faces and original lifting remain separate union obligations.
///
/// # Errors
/// Refuses a changed root, child, branch pair or requested direction.
#[expect(
    clippy::too_many_arguments,
    reason = "the independent question, guarded cell, bridge and child remain distinct premises"
)]
pub(crate) fn check_leaf_bridge(
    cas: &Cas,
    expected_question: &Question,
    expected_cell: &Handle,
    bridge: &Handle,
    child: &CheckedFutureRay,
    branch: [u32; 2],
    required: Conclusion,
    budget: &mut Budget,
) -> Result<(), Fault> {
    check_replayed_leaf_bridge(
        cas,
        expected_question,
        expected_cell,
        bridge,
        child,
        branch,
        required,
        budget,
    )?;
    cas.checked_future_ray(child, budget)?;
    Ok(())
}

/// Check a branch attachment whose child was authenticated by the inventory.
#[expect(
    clippy::too_many_arguments,
    reason = "the independent question, guarded cell, bridge and child remain distinct premises"
)]
pub(super) fn check_replayed_leaf_bridge(
    cas: &Cas,
    expected_question: &Question,
    expected_cell: &Handle,
    bridge: &Handle,
    child: &CheckedFutureRay,
    branch: [u32; 2],
    required: Conclusion,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let count = expected_question
        .handles()
        .count()
        .checked_add(8)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(count as u64, AT)?;
    let (question, relation, cited_child) = cas.lc_future_fibre_map_attachment(bridge, budget)?;
    if question != expected_question
        || relation.cell() != expected_cell
        || relation.branch() != branch
        || cited_child != child.handle()
        || !direction_suffices(relation.direction(), required)
    {
        return Err(Fault::invalid(InvalidCode::UnsupportedCertificate, AT));
    }
    Ok(())
}

/// Invertibility contains both separately checked directions.
fn direction_suffices(actual: Conclusion, required: Conclusion) -> bool {
    actual == required || actual == Conclusion::Invertible
}
