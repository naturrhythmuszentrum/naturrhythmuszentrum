// SPDX-License-Identifier: AGPL-3.0-only
//! Checked finite circular-union inventory with portable expected-claim replay.
//!
//! Faces, original cover and source inventory retain separate checked owners.

#![expect(
    clippy::redundant_pub_crate,
    reason = "test and sibling owners use these crate paths"
)]

use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_ray::FutureRayRequest;
use crate::graph::CheckedFutureRay;
use crate::pi_bounds::CheckedPiBounds;
use crate::{Cas, Fault, InvalidCode, Location};
use std::cmp::Ordering;

pub(crate) mod attachment;
mod cover;
pub(crate) mod dependencies;
mod faces;
#[cfg(test)]
pub(crate) mod fixture;
pub(crate) mod growth;
mod inventory;
mod physical;
mod service;
pub(crate) mod window;
pub(crate) mod wire;

pub use crate::enclosure::lc_joint::Question as UnionQuestion;
pub use crate::proof_model::VerifiedWitness as UnionProof;
pub use crate::wire_build::{
    UnionBridgeClaim, UnionBridgeCoordinates, UnionBridgeObservation, UnionInitialRestriction,
};
pub use cover::{Edge as UnionCoverEdge, Form as UnionCoverForm, Node as UnionCoverNode};
pub use dependencies::RootBranchBinding as UnionRootBranchBinding;
pub use service::{ExpectedUnionRequest, Receipt, UnionBridgeEvidence, UnionConstructionRequest};

/// Closed checked-inventory schema for a complete original future union.
pub(crate) const SCHEMA: crate::proof::LemmaSchema = crate::proof::LemmaSchema {
    name: "lc-future-union",
    label: "thm:cas:lc-future-union",
    version: 1,
    standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
    statement: "The complete original root is covered by its ordered checked future children through authenticated forward maps. Physical lifting and finite or whole-ray conclusions require their separate checked premises.",
    premises: "Original question and source scope, complete ordered cover, independently checked child future rays, typed original-to-child maps and selector facts; stronger conclusions require exact lifting, finite-face, gap or tail evidence.",
};

#[cfg(test)]
pub(crate) use inventory::check_single_leaf_full_ray;

#[cfg(test)]
pub(crate) use faces::Faces;
pub(crate) use faces::WrapRange;
use faces::{
    EndpointLine, PieceFaces, PieceWindow, checked_lines_piece, copy_coefficient, copy_endpoint,
    invalid,
};
/// Resource and refusal site for finite circular-union checking.
const AT: Location = Location::new("LC finite circular union faces");

/// Bound the original children, wrap proposal and exact time piece together.
pub(crate) struct RayPieceInput<'a> {
    /// Independently expected complete child inventory.
    pub(crate) expected: &'a [FutureRayRequest],
    /// Checked revision-one children in the same order.
    pub(crate) children: &'a [CheckedFutureRay],
    /// Proposed outward wrap ranges for those children.
    pub(crate) wraps: &'a [WrapRange],
    /// Exact time-piece start in the original coordinate.
    pub(crate) start: &'a PiAffine,
    /// Exact time-piece end in the original coordinate.
    pub(crate) end: &'a PiAffine,
    /// Exhaustive proposed boundaries and crossing singletons.
    pub(crate) cuts: &'a [PiAffine],
    /// Caller-supplied finite ceiling for all wrap copies.
    pub(crate) max_copies: u32,
}

/// Identity source edge from one independently supplied original branch into
/// one branch of a revision-one future child. Nonidentity substitutions need a
/// separate checked original-coordinate map.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct IdentitySourceMap {
    /// Position in the independently supplied complete original branch list.
    pub(crate) original: u32,
    /// Position in the checked child's branch list.
    pub(crate) child: u32,
}

/// Independently supplied original and one checked child for an identity edge.
#[derive(Clone, Copy)]
pub(crate) struct IdentitySourceInput<'a> {
    /// Complete original branch inventory, supplied outside the producer.
    pub(crate) root: &'a FutureRayRequest,
    /// Independently expected child request.
    pub(crate) expected_child: &'a FutureRayRequest,
    /// Checked revision-one child theorem.
    pub(crate) receipt: &'a CheckedFutureRay,
    /// Exact positions of the original and child source.
    pub(crate) map: IdentitySourceMap,
    /// First requested original time.
    pub(crate) start: &'a PiAffine,
}

/// Authenticate revision-one future-ray children against an external root.
///
/// Each resulting pair has complete original lifting in its child's narrow
/// or plain future-ray scope. The caller still proves that its expected child
/// list is the complete original branch and alias inventory of the union.
///
/// # Errors
/// Refuses a foreign receipt, changed original, mixed coordinate or early time.
pub(crate) fn authenticated_ray_lines(
    cas: &Cas,
    expected: &[FutureRayRequest],
    children: &[CheckedFutureRay],
    start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<Vec<[EndpointLine; 2]>, Fault> {
    budget.work(1, AT)?;
    if expected.is_empty() || expected.len() != children.len() {
        return Err(invalid());
    }
    budget.check(BudgetKind::StagedVertices, expected.len() as u64, AT)?;
    budget.work(
        (expected.len() as u64)
            .checked_mul(4)
            .and_then(|value| value.checked_add(2))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let first = &expected[0];
    let mut lines = Vec::new();
    lines
        .try_reserve_exact(expected.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (question, checked) in expected.iter().zip(children) {
        budget.work(
            (first.epoch.len() as u64)
                .checked_add(question.epoch.len() as u64)
                .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
            AT,
        )?;
        if question.form != first.form || question.epoch != first.epoch {
            return Err(invalid());
        }
        let (_, child_original, proposal, _) = cas.checked_future_ray(checked, budget)?;
        if !question.same_charged(child_original, budget)? {
            return Err(invalid());
        }
        let reference = PiAffine::rational(copy_coefficient(&question.reference, budget)?);
        if reference.compare(start, pi, budget)? == Ordering::Greater {
            return Err(invalid());
        }
        let mut pair = Vec::new();
        budget.work(2, AT)?;
        pair.try_reserve_exact(2)
            .map_err(|_| Fault::allocation(AT))?;
        for selected in [proposal.low, proposal.high] {
            let vertex = proposal
                .vertices
                .get(selected as usize)
                .ok_or_else(invalid)?;
            if !vertex.point[0].pi.is_zero() {
                return Err(Fault::invalid(InvalidCode::PendingPremise, AT));
            }
            pair.push(EndpointLine {
                intercept: copy_endpoint(&vertex.point[1], budget)?,
                slope: copy_coefficient(&vertex.point[0].base, budget)?,
            });
        }
        lines.push(pair.try_into().map_err(|_| invalid())?);
    }
    Ok(lines)
}

/// Authenticate one exact original-source identity and its child's time scope.
///
/// The caller still proves that the mapped source's guarded original domain
/// covers the relevant mathematical root cell; this private check does not
/// promote a pending finite cover or a physical union claim.
///
/// # Errors
/// Refuses a changed source, branch identity, coordinate or early time.
#[cfg(test)]
pub(crate) fn identity_source_lines(
    cas: &Cas,
    input: &IdentitySourceInput<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<[EndpointLine; 2], Fault> {
    let IdentitySourceInput {
        root,
        expected_child,
        receipt,
        map,
        start,
    } = input;
    check_source_identity(root, expected_child, *map, start, pi, budget)?;
    let mut lines = authenticated_ray_lines(
        cas,
        std::slice::from_ref(expected_child),
        std::slice::from_ref(receipt),
        start,
        pi,
        budget,
    )?;
    lines.pop().ok_or_else(invalid)
}

/// Compare one root branch with one child branch after their requested scopes.
pub(super) fn check_source_identity(
    root: &FutureRayRequest,
    expected_child: &FutureRayRequest,
    map: IdentitySourceMap,
    start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    check_source_metadata(root, expected_child, map, start, pi, budget)?;
    let original = root
        .branches
        .get(map.original as usize)
        .ok_or_else(invalid)?;
    let child = expected_child
        .branches
        .get(map.child as usize)
        .ok_or_else(invalid)?;
    if !original.source.same_charged(&child.source, budget)? {
        return Err(invalid());
    }
    Ok(())
}

/// Authenticate shared request and branch metadata before either source policy.
pub(super) fn check_source_metadata(
    root: &FutureRayRequest,
    expected_child: &FutureRayRequest,
    map: IdentitySourceMap,
    start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let original = root
        .branches
        .get(map.original as usize)
        .ok_or_else(invalid)?;
    let child = expected_child
        .branches
        .get(map.child as usize)
        .ok_or_else(invalid)?;
    let metadata_bytes = root
        .epoch
        .len()
        .checked_add(expected_child.epoch.len())
        .and_then(|value| value.checked_add(6))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    let mut metadata_bytes =
        u64::try_from(metadata_bytes).map_err(|_| Fault::capacity(BudgetKind::Work, AT))?;
    for rational in [
        &root.reference,
        &root.safe_reference.base,
        &root.safe_reference.pi,
        &expected_child.reference,
        &expected_child.safe_reference.base,
        &expected_child.safe_reference.pi,
    ] {
        let (numerator, denominator) = rational.component_bits();
        metadata_bytes = metadata_bytes
            .checked_add(numerator.div_ceil(8).max(1))
            .and_then(|value| value.checked_add(denominator.div_ceil(8).max(1)))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    }
    budget.work(metadata_bytes, AT)?;
    // Both rays may begin at different times. Their common source and safe
    // reference fix the original fibre, while each ray must contain the
    // independently requested first time.
    let same_scope = root.form == expected_child.form
        && root.safe_reference == expected_child.safe_reference
        && root.epoch == expected_child.epoch;
    if !same_scope || original.id != child.id || original.shift != child.shift {
        return Err(invalid());
    }
    // The checked child's earlier reference also certifies the unchanged
    // source's safe window for this later original reference. A later
    // reference must be explicitly narrowed in the independent root.
    if root.reference.compare(&expected_child.reference, budget)? == Ordering::Less {
        return Err(invalid());
    }
    let original_reference = PiAffine::rational(copy_coefficient(&root.reference, budget)?);
    if original_reference.compare(&root.safe_reference, pi, budget)? == Ordering::Greater
        && !root.narrowed
    {
        return Err(invalid());
    }
    for reference in [&root.reference, &expected_child.reference] {
        let lower = PiAffine::rational(copy_coefficient(reference, budget)?);
        if lower.compare(start, pi, budget)? == Ordering::Greater {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Replay a bounded union of independently checked revision-one ray children.
///
/// The expected child inventory is supplied independently of the receipts.
/// The enclosing original-root proof must separately establish that this
/// inventory covers every original branch and alias; this private result
/// carries no authority to claim that closure by itself.
///
/// # Errors
/// Refuses changed children, missing wrap bands or incomplete time cuts.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) fn check_ray_piece(
    cas: &Cas,
    input: &RayPieceInput<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PieceFaces, Fault> {
    budget.work(1, AT)?;
    let RayPieceInput {
        expected,
        children,
        wraps,
        start,
        end,
        cuts,
        max_copies,
    } = input;
    if wraps.len() != expected.len() || *max_copies == 0 {
        return Err(invalid());
    }
    let lines = authenticated_ray_lines(cas, expected, children, start, pi, budget)?;
    let window = PieceWindow {
        wraps,
        start,
        end,
        cuts,
        max_copies: *max_copies,
    };
    checked_lines_piece(&lines, &window, pi, budget)
}
