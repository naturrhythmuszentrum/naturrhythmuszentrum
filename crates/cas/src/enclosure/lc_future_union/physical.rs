// SPDX-License-Identifier: AGPL-3.0-only
//! Checked physical Full composition over one authenticated union inventory.

use super::{AT, faces::PieceWindow, faces::invalid, growth, inventory, service, window, wire};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_fibre_map::relation::Conclusion;
use crate::enclosure::lc_future_ray::FutureRaySource;
use crate::wire_build::UnionBridgeClaim;
use crate::{Cas, Fault, Handle, InvalidCode};
use std::cmp::Ordering;

/// Physical Full on the independently requested original ray.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CheckedPhysicalUnionRay {
    /// Every angular face has an original witness through the complete ray.
    Full,
}

/// Authenticate one request handle before any comparison or identity use.
fn check_handle(cas: &Cas, handle: &Handle, budget: &mut Budget) -> Result<(), Fault> {
    budget.work(1, AT)?;
    cas.checked(handle, budget)?;
    Ok(())
}

/// Authenticate every store-owned handle in the independently supplied claim.
fn check_expected_handles(
    cas: &Cas,
    expected: &service::ExpectedUnionRequest,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    for handle in expected.question.handles() {
        check_handle(cas, handle, budget)?;
    }
    for handle in [&expected.domain, &expected.selector] {
        check_handle(cas, handle, budget)?;
    }
    if let Some(rest) = &expected.rest {
        check_handle(cas, rest, budget)?;
    }
    for claim in &expected.bridges {
        check_bridge_handles(cas, claim, budget)?;
    }
    Ok(())
}

/// Authenticate every coordinate cited by one typed bridge claim.
fn check_bridge_handles(
    cas: &Cas,
    claim: &UnionBridgeClaim,
    budget: &mut Budget,
) -> Result<(), Fault> {
    for handle in [
        &claim.cell,
        &claim.future_time,
        &claim.coordinates.rate,
        &claim.coordinates.initial,
    ] {
        check_handle(cas, handle, budget)?;
    }
    for handle in [&claim.coordinates.clock, &claim.coordinates.offset]
        .into_iter()
        .flatten()
    {
        check_handle(cas, handle, budget)?;
    }
    for observation in &claim.coordinates.observations {
        for handle in [&observation.time, &observation.error]
            .into_iter()
            .flatten()
        {
            check_handle(cas, handle, budget)?;
        }
        check_handle(cas, &observation.turn, budget)?;
    }
    Ok(())
}

/// Join checked finite physical faces to one lifted sufficient growing tail.
///
/// The returned conclusion is scoped to the supplied complete expected claim.
/// It is not a new inventory schema or a durable graph receipt.
///
/// # Errors
/// Refuses foreign or changed evidence, an uncovered face, missing Lift, wrong
/// tail child or branch, discontinuous join, or an exhausted resource limit.
#[expect(
    clippy::too_many_arguments,
    reason = "receipt, expected claim, finite proposal and tail choice are independent premises"
)]
pub(crate) fn check_physical_union_ray(
    cas: &mut Cas,
    receipt: &service::Receipt,
    expected: &service::ExpectedUnionRequest,
    finite: &PieceWindow<'_>,
    join: &crate::enclosure::lc_affine_fibre::PiAffine,
    lifts: &[Handle],
    tail_leaf: usize,
    budget: &mut Budget,
) -> Result<CheckedPhysicalUnionRay, Fault> {
    budget.work(1, AT)?;
    check_expected_handles(cas, expected, budget)?;
    // The graph owner authenticates the context citation and every dependency
    // edge; the canonical decoder then compares the complete independent claim.
    receipt.claim(cas, budget)?;
    let bytes = cas.lc_future_union_wire(receipt.judgment(), budget)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes.len() as u64, AT)?;
    budget.work(bytes.len() as u64 + 1, AT)?;
    let mut owned = Vec::new();
    owned
        .try_reserve_exact(bytes.len())
        .map_err(|_| Fault::allocation(AT))?;
    owned.extend_from_slice(bytes);
    let replayed = budget.with_retained_payload(owned.len() as u64, AT, |budget| {
        wire::replay_inventory(cas, &expected.borrowed(), &owned, budget)
    })?;
    drop(owned);
    let first = expected.children.first().ok_or_else(invalid)?;
    let source = &first.branches.first().ok_or_else(invalid)?.source;
    let certificate = match source {
        FutureRaySource::Timing(request, _) => &request.pi,
        FutureRaySource::ClockPhase(request, _) => &request.pi,
        FutureRaySource::TimingClockPhase(request, _) => &request.pi,
    };
    let pi = certificate.check(budget)?;
    if finite.start.compare(&expected.start, &pi, budget)? != Ordering::Equal
        || finite.end.compare(&expected.start, &pi, budget)? == Ordering::Less
    {
        return Err(invalid());
    }
    let view = replayed
        .checked
        .view_parts(&replayed.children, &replayed.nodes, &expected.branches);
    budget.work(view.leaf_count() as u64 + 1, AT)?;
    if lifts.len() != view.leaf_count() {
        return Err(invalid());
    }
    for (index, lift) in lifts.iter().enumerate() {
        let (node, child, branch) = view.leaf_binding(index)?;
        super::attachment::check_replayed_leaf_bridge(
            cas,
            &expected.question,
            &node.domain,
            lift,
            child,
            branch,
            Conclusion::Lifting,
            budget,
        )?;
    }
    let faces = inventory::checked_inventory_faces(&view, finite, &pi, budget)?;
    window::check_all_faces_full(&faces, budget)?;
    let (_, tail_child, tail_branch) = view.leaf_binding(tail_leaf)?;
    if tail_branch[1] != 0 || !view.contains_child(tail_child, Some(0), budget)? {
        return Err(Fault::invalid(InvalidCode::UnsupportedCertificate, AT));
    }
    budget.work(replayed.children.len() as u64, AT)?;
    let position = replayed
        .children
        .iter()
        .position(|child| child.handle() == tail_child.handle())
        .ok_or_else(invalid)?;
    let tail = growth::check_outer_growth_tail_from_lines(
        expected.children.get(position).ok_or_else(invalid)?,
        tail_child,
        join,
        view.child_lines(position)?,
        &pi,
        budget,
    )?;
    window::check_join_times(
        finite.start,
        finite.end,
        &tail,
        &expected.start,
        &pi,
        budget,
    )?;
    Ok(CheckedPhysicalUnionRay::Full)
}
