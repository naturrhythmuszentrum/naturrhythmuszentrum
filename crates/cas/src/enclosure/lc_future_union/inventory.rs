// SPDX-License-Identifier: AGPL-3.0-only
//! Pending original-source inventory over independently checked future rays.

use super::faces::{
    EndpointLine, PieceFaces, PieceWindow, checked_lines_piece, copy_coefficient, invalid,
};
use super::{
    AT, IdentitySourceMap, attachment, authenticated_ray_lines, check_source_identity, cover,
    growth, window,
};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{AmbientDomain, RegionExpr};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_fibre_map::relation::Conclusion;
use crate::enclosure::lc_future_ray::{FutureRayBranch, FutureRayRequest};
use crate::enclosure::lc_joint::{
    Question, authenticate_original_expression, authenticate_original_question,
};
use crate::graph::{CheckedFutureRay, Vertex};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::pi_bounds::CheckedPiBounds;
use crate::proof_model::{Statement, VerifiedWitness};
use crate::{Cas, Fault, Handle, Rational};
use cover::{Form, Node, Original, theorem};
use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::mem::size_of;

/// One original selector value and exact source identity at any leaf.
#[derive(Clone, Debug, Eq, PartialEq)]
struct SourceCellMap {
    /// Original source position independently attached to the selector value.
    original: u32,
    /// Original Integer selector value on the leaf domain.
    selector_value: Rational,
    /// Checked regional selector fact in the separately supplied premise list.
    selector_fact: u32,
    /// Branch position for a future leaf; rest and exclusion have no child.
    child_branch: Option<u32>,
}

/// One original source declaration, pairing its selector label with its full
/// fibre instead of accepting an unrelated positional label array.
#[derive(Clone, Debug, Eq, PartialEq)]
struct ExpectedSourceCell {
    /// Integer selector value in the independently supplied original root.
    label: Rational,
    /// Complete original branch and source fibre at this position.
    branch: FutureRayBranch,
}

/// Independently expected mathematical root of the identity-only finite form.
/// The ordered labels and source fibres belong to this root, not to the
/// producer's cover transcript or proposed child inventory.
#[derive(Clone, Copy)]
struct ExpectedIdentityRoot<'a> {
    /// Independently expected mathematical root and original domain.
    original: cover::Original<'a>,
    /// Complete original source and future coordinate scope.
    sources: &'a FutureRayRequest,
    /// Ordered source declarations, each pairing a label with its fibre.
    cells: &'a [ExpectedSourceCell],
    /// Integer selector bound by every mapped future cell, absent only for
    /// the complete singleton source cell.
    selector: Option<&'a Handle>,
    /// Independently expected beginning of the original time question.
    start: &'a PiAffine,
    /// Independently expected time scope; a ray's finite join is proposed.
    scope: OriginalTimeScope<'a>,
}

#[derive(Clone, Copy)]
/// Independently expected finite time domain or whole future ray.
enum OriginalTimeScope<'a> {
    /// Closed finite time question.
    Finite {
        /// Independently expected last time.
        end: &'a PiAffine,
    },
    /// Entire future ray beginning at the root's start.
    Ray,
}

/// Producer's finite proof and codomain against an independently expected root.
#[derive(Clone, Copy)]
struct IdentityInventoryInput<'a> {
    /// Root received outside the producer's cover and child requests.
    root: &'a ExpectedIdentityRoot<'a>,
    /// Complete independently expected future child requests.
    expected_children: &'a [FutureRayRequest],
    /// Checked future rays corresponding to the expected child requests.
    receipts: &'a [CheckedFutureRay],
    /// Finite cover transcript rooted at the original domain.
    nodes: &'a [cover::Node],
    /// Checked cover and edge authorities.
    cover_authorities: &'a [&'a VerifiedWitness],
    /// Checked leaf selector facts.
    selector_authorities: &'a [&'a VerifiedWitness],
    /// One source map per reached future leaf, in cover traversal order.
    maps: &'a [SourceCellMap],
    /// One source map per reached rest leaf, in cover traversal order.
    rest_maps: &'a [SourceCellMap],
    /// One source map per reached empty leaf, in cover traversal order.
    excluded_maps: &'a [SourceCellMap],
}

/// Independent root and exact bridge association for each reached future leaf.
#[derive(Clone, Copy)]
pub(super) struct LeafBridgeInventoryInput<'a> {
    /// Full mathematical root, independent of the cover producer.
    pub original: cover::Original<'a>,
    /// Complete independently supplied original source inventory.
    pub sources: &'a FutureRayRequest,
    /// Beginning of the independently requested original time scope.
    pub start: &'a PiAffine,
    /// Finite cover transcript and its checked authorities.
    pub nodes: &'a [Node],
    /// Proofs cited by the cover transcript.
    pub cover_authorities: &'a [&'a VerifiedWitness],
    /// Original Integer selector shared by the leaf partition.
    pub selector: &'a Handle,
    /// Selector values in future-leaf traversal order.
    pub selector_values: &'a [Rational],
    /// Checked leaf selector facts in the same order.
    pub selector_facts: &'a [&'a VerifiedWitness],
    /// Complete independently expected child requests.
    pub expected_children: &'a [FutureRayRequest],
    /// Checked children corresponding to those requests.
    pub receipts: &'a [CheckedFutureRay],
    /// One checked Forward bridge in future-leaf traversal order.
    pub bridges: &'a [Handle],
    /// Original and child branch positions in the same order.
    pub branches: &'a [[u32; 2]],
}

/// Check every future leaf against its independent child and whole-cell bridge.
///
/// # Errors
/// Refuses a missing leaf, mismatched child or selector, or non-Forward bridge.
pub(super) fn check_leaf_bridge_inventory(
    cas: &Cas,
    input: &LeafBridgeInventoryInput<'_>,
    budget: &mut Budget,
) -> Result<cover::Pending, Fault> {
    budget.work(1, AT)?;
    let pending = cover::check_original(
        cas,
        &input.original,
        input.nodes,
        input.cover_authorities,
        budget,
    )?;
    let count = pending.future.len();
    if input.expected_children.len() != input.receipts.len()
        || input.expected_children.len() != input.original.child_count
        || input.bridges.len() != count
        || input.branches.len() != count
        || input.selector_values.len() != count
        || input.selector_facts.len() != count
    {
        return Err(invalid());
    }
    let mut covered = Vec::new();
    covered
        .try_reserve_exact(input.sources.branches.len())
        .map_err(|_| Fault::allocation(AT))?;
    covered.resize(input.sources.branches.len(), false);
    for pair in input.branches {
        let index = usize::try_from(pair[0]).map_err(|_| invalid())?;
        *covered.get_mut(index).ok_or_else(invalid)? = true;
    }
    if covered.iter().any(|seen| !seen) {
        return Err(invalid());
    }
    for (index, node_index) in pending.future.iter().enumerate() {
        budget.work(3, AT)?;
        let node = input.nodes.get(*node_index as usize).ok_or_else(invalid)?;
        let Form::Future { child } = &node.form else {
            return Err(invalid());
        };
        let expected_child = input
            .expected_children
            .get(*child as usize)
            .ok_or_else(invalid)?;
        let receipt = input.receipts.get(*child as usize).ok_or_else(invalid)?;
        let (context, request, _, _) = cas.checked_future_ray(receipt, budget)?;
        if context != &input.original.question.context || request != expected_child {
            return Err(invalid());
        }
        check_source_selector(
            cas,
            &input.original,
            node,
            input.selector,
            &input.selector_values[index],
            input.selector_facts[index],
            budget,
        )?;
        attachment::check_leaf_bridge(
            cas,
            input.original.question,
            &node.domain,
            &input.bridges[index],
            receipt,
            input.branches[index],
            Conclusion::Forward,
            budget,
        )?;
    }
    check_complete_branches(
        input.expected_children,
        input.nodes,
        &pending,
        |index| input.branches.get(index).map(|pair| pair[1]),
        budget,
    )?;
    Ok(pending)
}

/// Checked finite identity inventory, with every original disposition kept.
/// This remains a private result until the distinct receipt authenticates its
/// requested time and angular proof.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
#[derive(Debug)]
struct CheckedIdentityInventory {
    /// Authenticated child ray lines in expected child order.
    lines: Vec<[EndpointLine; 2]>,
    /// Original cells that reach future children, rest or proved emptiness.
    dispositions: cover::Pending,
    /// One checked original source map per reached future leaf.
    maps: Vec<SourceCellMap>,
    /// Checked original source maps for rest leaves.
    rest_maps: Vec<SourceCellMap>,
    /// Checked original source maps for proved-empty leaves.
    excluded_maps: Vec<SourceCellMap>,
    /// Ordered original restrictions absent from the outer child fibre.
    residual_constraints: Vec<Handle>,
    /// Ordered original Boolean guard inventory, including extra faces.
    residual_predicates: Vec<Handle>,
    /// Ordered original nonzero obligations.
    residual_denominators: Vec<Handle>,
    /// Ordered selector queries reconstructed by each leaf's checked fact.
    recovered_queries: Vec<Handle>,
}

impl CheckedIdentityInventory {
    /// Borrow the common checked facts after identity source admission.
    fn view<'a>(&'a self, input: &'a IdentityInventoryInput<'_>) -> CheckedInventoryView<'a> {
        CheckedInventoryView {
            lines: &self.lines,
            dispositions: &self.dispositions,
            receipts: input.receipts,
            nodes: input.nodes,
            branches: BranchRefs::Identity(&self.maps),
        }
    }
}

/// Common authenticated inventory facts consumed by finite faces and tails.
pub(super) struct CheckedInventoryView<'a> {
    /// Checked child lines in independent request order.
    lines: &'a [[EndpointLine; 2]],
    /// Complete original cover dispositions.
    dispositions: &'a cover::Pending,
    /// Authenticated child receipts.
    receipts: &'a [CheckedFutureRay],
    /// Cover nodes retaining the child position of each future leaf.
    nodes: &'a [Node],
    /// Checked original-to-child branch references in traversal order.
    branches: BranchRefs<'a>,
}

/// Two admission forms with the same checked branch meaning.
#[derive(Clone, Copy)]
enum BranchRefs<'a> {
    /// Identity source maps checked by the product admission.
    Identity(&'a [SourceCellMap]),
    /// Leaf bridge maps checked against the shared original question.
    Leaf(&'a [[u32; 2]]),
}

impl CheckedInventoryView<'_> {
    /// Resolve one covered leaf from the checked traversal order.
    pub(super) fn leaf_binding(
        &self,
        index: usize,
    ) -> Result<(&Node, &CheckedFutureRay, [u32; 2]), Fault> {
        let node_index = self.dispositions.future.get(index).ok_or_else(invalid)?;
        let node = self.nodes.get(*node_index as usize).ok_or_else(invalid)?;
        let Form::Future { child } = &node.form else {
            return Err(invalid());
        };
        let receipt = self.receipts.get(*child as usize).ok_or_else(invalid)?;
        let branch = match self.branches {
            BranchRefs::Identity(maps) => {
                let map = maps.get(index).ok_or_else(invalid)?;
                [map.original, map.child_branch.ok_or_else(invalid)?]
            }
            BranchRefs::Leaf(maps) => *maps.get(index).ok_or_else(invalid)?,
        };
        Ok((node, receipt, branch))
    }

    /// Borrow the already authenticated endpoint pair for one child.
    pub(super) fn child_lines(&self, child: usize) -> Result<&[EndpointLine; 2], Fault> {
        self.lines.get(child).ok_or_else(invalid)
    }

    /// Number of contributing future leaves.
    pub(super) const fn leaf_count(&self) -> usize {
        self.dispositions.future.len()
    }

    /// Require one authenticated child and, when requested, its covered branch.
    pub(super) fn contains_child(
        &self,
        child: &CheckedFutureRay,
        branch: Option<u32>,
        budget: &mut Budget,
    ) -> Result<bool, Fault> {
        budget.work(self.receipts.len() as u64, AT)?;
        for (index, node_index) in self.dispositions.future.iter().enumerate() {
            let node = self.nodes.get(*node_index as usize).ok_or_else(invalid)?;
            let Form::Future { child: position } = &node.form else {
                return Err(invalid());
            };
            let receipt = self.receipts.get(*position as usize).ok_or_else(invalid)?;
            let covered = match self.branches {
                BranchRefs::Identity(maps) => maps.get(index).and_then(|map| map.child_branch),
                BranchRefs::Leaf(maps) => maps.get(index).map(|pair| pair[1]),
            };
            if receipt.handle() == child.handle()
                && branch.is_none_or(|value| covered == Some(value))
            {
                return Ok(true);
            }
        }
        Ok(false)
    }
}

/// Checked leaf admission and its independently authenticated child lines.
pub(super) struct CheckedLeafBridgeInventory {
    /// Complete original cover disposition.
    dispositions: cover::Pending,
    /// Child lines authenticated from the independently expected requests.
    lines: Vec<[EndpointLine; 2]>,
}

/// Build the same private inventory view from a checked leaf bridge route.
pub(super) fn check_leaf_bridge_lines(
    cas: &Cas,
    input: &LeafBridgeInventoryInput<'_>,
    start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedLeafBridgeInventory, Fault> {
    if PiAffine::rational(input.sources.reference.clone()).compare(start, pi, budget)?
        == Ordering::Greater
        || input.start != start
    {
        return Err(invalid());
    }
    let dispositions = check_leaf_bridge_inventory(cas, input, budget)?;
    let lines = authenticated_ray_lines(
        cas,
        input.expected_children,
        input.receipts,
        start,
        pi,
        budget,
    )?;
    Ok(CheckedLeafBridgeInventory {
        dispositions,
        lines,
    })
}

impl CheckedLeafBridgeInventory {
    /// Borrow the common checked facts without re-authenticating child rays.
    pub(super) fn view<'a>(
        &'a self,
        input: &'a LeafBridgeInventoryInput<'_>,
    ) -> CheckedInventoryView<'a> {
        self.view_parts(input.receipts, input.nodes, input.branches)
    }

    /// Borrow replayed, already authenticated child and cover facts.
    pub(super) fn view_parts<'a>(
        &'a self,
        receipts: &'a [CheckedFutureRay],
        nodes: &'a [Node],
        branches: &'a [[u32; 2]],
    ) -> CheckedInventoryView<'a> {
        CheckedInventoryView {
            lines: &self.lines,
            dispositions: &self.dispositions,
            receipts,
            nodes,
            branches: BranchRefs::Leaf(branches),
        }
    }
}

/// Replay finite faces from either checked admission's authenticated lines.
pub(super) fn checked_inventory_faces(
    inventory: &CheckedInventoryView<'_>,
    window: &PieceWindow<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PieceFaces, Fault> {
    checked_lines_piece(inventory.lines, window, pi, budget)
}

/// A checked identity inventory and its original-time angular strata.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
#[derive(Debug)]
struct CheckedInventoryPiece {
    /// Complete original dispositions and checked child source maps.
    inventory: CheckedIdentityInventory,
    /// Finite window faces and singleton-time gap witnesses.
    piece: PieceFaces,
    /// Candidate time-gap references awaiting complete original-fibre
    /// embedding and receipt replay. Rest-bearing inventories get none.
    pending_gaps: Vec<PendingGapRef>,
}

/// A finite original window checked from one inventory and one face replay.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the union receipt will retain the finite route")
)]
struct CheckedOriginalWindow {
    /// Complete original source inventory and time/angular faces.
    piece: CheckedInventoryPiece,
    /// One authenticated Forward bridge for every future leaf.
    forwards: Vec<Handle>,
    /// Total Lifts for a physical Full claim, empty for an outer claim or gap.
    lifts: Vec<Handle>,
    /// Exact requested conclusion established by the checked face inventory.
    conclusion: WindowConclusion,
}

/// Separate finite conclusions with their exact assurance.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the union receipt will request a finite conclusion"
    )
)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum WindowConclusion {
    /// Every finite time and angular face has an outer image.
    OuterFull,
    /// Every finite face has an image whose whole child has an original Lift.
    PhysicalFull,
    /// A complete outer cover excludes one exact finite face.
    OuterGap(ScopedGapIndex),
}

/// A pending source inventory with outer Full on a finite window and its tail.
/// Forward bridge attachment still binds the source records to original cells;
/// physical Full additionally needs a whole-image original Lift.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
struct PendingOuterInventoryRay {
    /// Checked pending source inventory and every finite angular face.
    piece: CheckedInventoryPiece,
    /// One retained child whose connected image covers the later ray.
    tail: growth::PendingOuterTail,
}

/// Checked Forward attachments for every covered leaf, with outer Full on
/// each finite face and one sufficient child tail. It asserts no original
/// witness for an arbitrary phase.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the pending union receipt will cite these bridge edges"
    )
)]
struct CheckedOuterOriginalRay {
    /// Full original source and face replay before leaf attachment.
    pending: PendingOuterInventoryRay,
    /// Checked bridge citations in cover traversal order.
    forwards: Vec<Handle>,
}

/// A checked original phase witness throughout the requested ray.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the pending union receipt will cite this Lift and leaf"
    )
)]
struct CheckedPhysicalOriginalRay {
    /// Complete original cover and outer Full on the requested ray.
    outer: CheckedOuterOriginalRay,
    /// One whole-child Lift used for the sufficient physical tail.
    lift: Handle,
    /// Position of its leaf in the checked future cover traversal.
    leaf: u32,
    /// Full finite prefix proved by the same lifted child.
    lifted_window: window::PendingOuterWindow,
}

/// A checked physical Full ray when every covered child branch has a Lift.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
struct CheckedAllLiftedOriginalRay {
    /// One checked source inventory and finite physical face replay.
    window: CheckedOriginalWindow,
    /// Checked sufficient outer tail joined to the finite window.
    tail: growth::PendingOuterTail,
    /// Leaf whose child supplies the sufficient tail.
    tail_leaf: u32,
}

/// A checked outer gap on the complete original Forward cover. It excludes
/// that phase from the original question at the retained time face.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
struct CheckedOriginalGap {
    /// Complete original source cover and exact bounded time faces.
    piece: CheckedInventoryPiece,
    /// Forward bridge citations for every reached future leaf.
    forwards: Vec<Handle>,
    /// Checked singleton or open-time gap position in that face transcript.
    gap: ScopedGapIndex,
}

/// Exact outer-union eventual boundary of one complete original question.
/// A separate Lift is needed before this becomes a physical boundary.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited by the pending union receipt owner")
)]
struct CheckedOuterOriginalBoundary {
    /// Complete original source and face replay with Forward attachments.
    piece: CheckedInventoryPiece,
    /// Checked bridge citations in cover traversal order.
    forwards: Vec<Handle>,
    /// Sufficient child tail beginning at the finite window's right face.
    tail: growth::PendingOuterTail,
    /// Infimum of times after which the complete outer union is Full.
    boundary: PiAffine,
    /// Whether Full holds at the boundary itself.
    full_at_boundary: bool,
}

/// Exact physical boundary when every covered outer image has an original Lift.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited by the pending union receipt owner")
)]
struct CheckedPhysicalOriginalBoundary {
    /// Complete outer boundary; its gaps exclude the entire original family.
    outer: CheckedOuterOriginalBoundary,
    /// One authenticated total Lift per reached future leaf.
    lifts: Vec<Handle>,
    /// Leaf supplying the physical sufficient tail.
    tail_leaf: u32,
}

/// One pending gap tied to the checked cover root, without original strength.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PendingGapRef {
    /// Position in the relevant time-stratum gap inventory.
    gap: ScopedGapIndex,
}

/// Distinguish an exact-time face from a parameterized open-time face.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum ScopedGapIndex {
    /// Index into `PieceFaces::singleton_gaps`.
    Singleton(u32),
    /// Index into `PieceFaces::open_gaps`.
    Open(u32),
}

/// Authenticate the private source inventory against its independently expected root.
fn check_identity_inventory(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedIdentityInventory, Fault> {
    budget.work(1, AT)?;
    let pending = cover::check_original(
        cas,
        &input.root.original,
        input.nodes,
        input.cover_authorities,
        budget,
    )?;
    if let Some(selector) = input.root.selector {
        check_selector_product(cas, &input.root.original, input.nodes, selector, budget)?;
    } else if input.root.cells.len() != 1 || !input.selector_authorities.is_empty() {
        return Err(invalid());
    }
    let map_count_matches = input.maps.len() == pending.future.len()
        && input.rest_maps.len() == pending.rest.len()
        && input.excluded_maps.len() == pending.excluded.len();
    let child_count_matches = input.expected_children.len() == input.receipts.len()
        && input.expected_children.len() == input.root.original.child_count;
    let root_count_matches = !input.root.sources.branches.is_empty()
        && input.root.cells.len() == input.root.sources.branches.len();
    if !map_count_matches || !child_count_matches || !root_count_matches {
        return Err(invalid());
    }
    check_source_declarations(input, budget)?;
    let lines = authenticated_ray_lines(
        cas,
        input.expected_children,
        input.receipts,
        input.root.start,
        pi,
        budget,
    )?;
    check_source_maps(cas, input, &pending, pi, budget)?;
    check_complete_original_sources(input, budget)?;
    check_complete_branches(
        input.expected_children,
        input.nodes,
        &pending,
        |index| input.maps.get(index).and_then(|map| map.child_branch),
        budget,
    )?;
    let maps = copy_source_maps(input.maps, budget)?;
    let rest_maps = copy_source_maps(input.rest_maps, budget)?;
    let excluded_maps = copy_source_maps(input.excluded_maps, budget)?;
    let [
        residual_constraints,
        residual_predicates,
        residual_denominators,
        recovered_queries,
    ] = copy_original_residuals(input.root.original.question, budget)?;
    Ok(CheckedIdentityInventory {
        lines,
        dispositions: pending,
        maps,
        rest_maps,
        excluded_maps,
        residual_constraints,
        residual_predicates,
        residual_denominators,
        recovered_queries,
    })
}

/// Retain every original restriction and selector query in its ordered scope.
fn copy_original_residuals(
    question: &crate::enclosure::lc_joint::Question,
    budget: &mut Budget,
) -> Result<[Vec<Handle>; 4], Fault> {
    let sources = [
        question.constraints.as_slice(),
        question.predicates.as_slice(),
        question.denominators.as_slice(),
        question.queries.as_slice(),
    ];
    let count = sources.iter().try_fold(0_usize, |total, source| {
        total
            .checked_add(source.len())
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))
    })?;
    let bytes = (count as u64)
        .checked_mul(size_of::<Handle>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.work(
        bytes
            .checked_add(8)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut retained: [Vec<Handle>; 4] = std::array::from_fn(|_| Vec::new());
    for (source, target) in sources.into_iter().zip(&mut retained) {
        target
            .try_reserve_exact(source.len())
            .map_err(|_| Fault::allocation(AT))?;
        target.extend_from_slice(source);
    }
    Ok(retained)
}

/// Bind every reached future, rest or excluded leaf to its exact checked
/// original source cell. Only a future leaf names a child branch.
fn check_source_maps(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    pending: &cover::Pending,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    for (positions, maps) in [
        (pending.future.as_slice(), input.maps),
        (pending.rest.as_slice(), input.rest_maps),
        (pending.excluded.as_slice(), input.excluded_maps),
    ] {
        for (position, map) in positions.iter().zip(maps) {
            let node = input.nodes.get(*position as usize).ok_or_else(invalid)?;
            if input
                .root
                .cells
                .get(map.original as usize)
                .map(|cell| &cell.label)
                != Some(&map.selector_value)
            {
                return Err(invalid());
            }
            if let Some(selector) = input.root.selector {
                let fact = input
                    .selector_authorities
                    .get(map.selector_fact as usize)
                    .ok_or_else(invalid)?;
                check_source_selector(
                    cas,
                    &input.root.original,
                    node,
                    selector,
                    &map.selector_value,
                    fact,
                    budget,
                )?;
            } else if map.selector_fact != 0 {
                return Err(invalid());
            }
            match (&node.form, map.child_branch) {
                (cover::Form::Future { child }, Some(branch)) => {
                    let expected_child = input
                        .expected_children
                        .get(*child as usize)
                        .ok_or_else(invalid)?;
                    check_source_identity(
                        input.root.sources,
                        expected_child,
                        IdentitySourceMap {
                            original: map.original,
                            child: branch,
                        },
                        input.root.start,
                        pi,
                        budget,
                    )?;
                }
                (cover::Form::Rest { .. } | cover::Form::Excluded { .. }, None) => {}
                _ => return Err(invalid()),
            }
        }
    }
    Ok(())
}

/// Copy checked source dispositions under a request-sized ceiling.
fn copy_source_maps(
    maps: &[SourceCellMap],
    budget: &mut Budget,
) -> Result<Vec<SourceCellMap>, Fault> {
    let per_map = budget
        .limits()
        .component_bits
        .div_ceil(8)
        .checked_mul(2)
        .and_then(|limbs| limbs.checked_add(size_of::<SourceCellMap>() as u64))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    let ceiling = (maps.len() as u64)
        .checked_mul(per_map)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, ceiling, AT)?;
    budget.work(
        (maps.len() as u64)
            .checked_mul(12)
            .and_then(|value| value.checked_add(2))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut copied = Vec::new();
    copied
        .try_reserve_exact(maps.len())
        .map_err(|_| Fault::allocation(AT))?;
    for map in maps {
        copied.push(SourceCellMap {
            original: map.original,
            selector_value: copy_coefficient(&map.selector_value, budget)?,
            selector_fact: map.selector_fact,
            child_branch: map.child_branch,
        });
    }
    Ok(copied)
}

/// Authenticate every paired source declaration against the full root fibre.
fn check_source_declarations(
    input: &IdentityInventoryInput<'_>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let root_count = input.root.sources.branches.len();
    let map_count = input
        .maps
        .len()
        .checked_add(input.rest_maps.len())
        .and_then(|value| value.checked_add(input.excluded_maps.len()))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    let comparisons = root_count
        .checked_mul(map_count)
        .and_then(|value| value.checked_add(map_count))
        .and_then(|value| value.checked_add(root_count.checked_mul(root_count)?))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(comparisons as u64, AT)?;
    for (index, cell) in input.root.cells.iter().enumerate() {
        let label = &cell.label;
        let (numerator, denominator) = label.component_bits();
        let bytes = numerator
            .div_ceil(8)
            .max(1)
            .checked_add(denominator.div_ceil(8).max(1))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        budget.check(BudgetKind::ComponentBits, numerator.max(denominator), AT)?;
        budget.work(bytes, AT)?;
        if !label.is_integer()
            || input.root.cells[..index]
                .iter()
                .any(|previous| previous.label == *label)
        {
            return Err(invalid());
        }
        let root_branch = input.root.sources.branches.get(index).ok_or_else(invalid)?;
        budget.work(2, AT)?;
        if cell.branch.id != root_branch.id
            || cell.branch.shift != root_branch.shift
            || !cell
                .branch
                .source
                .same_charged(&root_branch.source, budget)?
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Refuse an original source omitted from all checked cells. The cover checker
/// separately refuses an expected child that no cell reaches.
fn check_complete_original_sources(
    input: &IdentityInventoryInput<'_>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let map_count = input
        .maps
        .len()
        .checked_add(input.rest_maps.len())
        .and_then(|value| value.checked_add(input.excluded_maps.len()))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(
        (input.root.sources.branches.len() as u64)
            .checked_mul(map_count as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    for original in 0..input.root.sources.branches.len() {
        let future = input
            .maps
            .iter()
            .any(|map| map.original as usize == original);
        let rest = input
            .rest_maps
            .iter()
            .any(|map| map.original as usize == original);
        let excluded = input
            .excluded_maps
            .iter()
            .any(|map| map.original as usize == original);
        if !(future || rest || excluded) {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Every branch of a cited child must come from an original source cell.
/// A checked ray for a larger child is valid on its own but is not the
/// requested original inventory.
fn check_complete_branches(
    expected_children: &[FutureRayRequest],
    nodes: &[Node],
    pending: &cover::Pending,
    branch_at: impl Fn(usize) -> Option<u32>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let branches = expected_children.iter().try_fold(0_u64, |total, child| {
        total
            .checked_add(child.branches.len() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedEdges, AT))
    })?;
    budget.check(BudgetKind::StagedEdges, branches, AT)?;
    let comparisons = branches
        .checked_mul(pending.future.len() as u64)
        .and_then(|value| value.checked_add(branches))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(comparisons, AT)?;
    for (child_index, child) in expected_children.iter().enumerate() {
        for branch_index in 0..child.branches.len() {
            let branch_index = u32::try_from(branch_index).map_err(|_| invalid())?;
            let attached = pending.future.iter().enumerate().any(|(index, node)| {
                nodes.get(*node as usize).is_some_and(|entry| {
                    matches!(
                        &entry.form,
                        cover::Form::Future { child } if *child as usize == child_index
                    ) && branch_at(index) == Some(branch_index)
                })
            });
            if !attached {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

/// Check the identity source inventory, then replay its child lines over the
/// root's exact time window. Gaps stay pending, and none is listed while a
/// rest cell remains.
///
/// # Errors
/// Refuses a window that differs from the root's, or any inventory or face refusal.
fn check_inventory_piece(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    window: &PieceWindow<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedInventoryPiece, Fault> {
    budget.work(1, AT)?;
    if window.start != input.root.start
        || matches!(input.root.scope, OriginalTimeScope::Finite { end } if window.end != end)
    {
        return Err(invalid());
    }
    let inventory = check_identity_inventory(cas, input, pi, budget)?;
    let view = inventory.view(input);
    let piece = checked_inventory_faces(&view, window, pi, budget)?;
    let gap_count = piece
        .singleton_gaps
        .len()
        .checked_add(piece.open_gaps.len())
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, gap_count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        gap_count
            .checked_mul(size_of::<PendingGapRef>())
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))? as u64,
        AT,
    )?;
    budget.work(
        (gap_count as u64)
            .checked_mul(3)
            .and_then(|value| value.checked_add(2))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut pending_gaps = Vec::new();
    if inventory.dispositions.rest.is_empty() {
        pending_gaps
            .try_reserve_exact(gap_count)
            .map_err(|_| Fault::allocation(AT))?;
        for index in 0..piece.singleton_gaps.len() {
            pending_gaps.push(PendingGapRef {
                gap: ScopedGapIndex::Singleton(u32::try_from(index).map_err(|_| invalid())?),
            });
        }
        for index in 0..piece.open_gaps.len() {
            pending_gaps.push(PendingGapRef {
                gap: ScopedGapIndex::Open(u32::try_from(index).map_err(|_| invalid())?),
            });
        }
    }
    Ok(CheckedInventoryPiece {
        inventory,
        piece,
        pending_gaps,
    })
}

/// Derive one finite original conclusion after checking its source and faces once.
///
/// # Errors
/// Refuses a missing Forward or Lift, unresolved Full face or unscoped gap.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the union receipt will call this one-pass route")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the independent window, bridge roles and requested conclusion are separate premises"
)]
fn check_original_window(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    forwards: &[Handle],
    lifts: &[Handle],
    conclusion: WindowConclusion,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedOriginalWindow, Fault> {
    let piece = check_inventory_piece(cas, input, finite, pi, budget)?;
    let checked_forwards =
        check_forward_attachments(cas, input, &piece.inventory, forwards, budget)?;
    if !matches!(conclusion, WindowConclusion::PhysicalFull) && !lifts.is_empty() {
        return Err(invalid());
    }
    let checked_lifts = match conclusion {
        WindowConclusion::OuterFull => {
            window::check_all_faces_full(&piece.piece, budget)?;
            Vec::new()
        }
        WindowConclusion::PhysicalFull => {
            window::check_all_faces_full(&piece.piece, budget)?;
            check_lift_attachments(cas, input, &piece.inventory, lifts, budget)?
        }
        WindowConclusion::OuterGap(gap) => {
            check_scoped_gap(&piece, gap, budget)?;
            Vec::new()
        }
    };
    Ok(CheckedOriginalWindow {
        piece,
        forwards: checked_forwards,
        lifts: checked_lifts,
        conclusion,
    })
}

/// Check the pending identity source inventory and every finite outer face,
/// then join one of its checked children to a sufficient outer tail.
///
/// This grants neither an outer original conclusion nor physical assurance:
/// each reached leaf still needs a checked Forward bridge to bind the source
/// inventory to its guarded original domain.
///
/// # Errors
/// Refuses a gap, unresolved face, mismatched child or discontinuous join.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
fn check_pending_outer_inventory_ray(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    tail: growth::PendingOuterTail,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PendingOuterInventoryRay, Fault> {
    budget.work(1, AT)?;
    if !matches!(input.root.scope, OriginalTimeScope::Ray) || finite.end != tail.begin() {
        return Err(invalid());
    }
    let piece = check_inventory_piece(cas, input, finite, pi, budget)?;
    window::check_all_faces_full(&piece.piece, budget)?;
    let view = piece.inventory.view(input);
    if !view.contains_child(tail.child(), None, budget)? {
        return Err(invalid());
    }
    growth::check_tail_after_root(&tail, input.root.start, pi, budget)?;
    Ok(PendingOuterInventoryRay { piece, tail })
}

/// Bind every reached future leaf's entire source fibre to its original cell
/// through a checked Forward bridge. Only then may the complete outer image
/// be applied to the original question.
///
/// # Errors
/// Refuses a missing, foreign, wrong-direction, wrong-cell or wrong-branch bridge.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
fn check_forward_original_ray(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    tail: growth::PendingOuterTail,
    forwards: &[Handle],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedOuterOriginalRay, Fault> {
    let pending = check_pending_outer_inventory_ray(cas, input, finite, tail, pi, budget)?;
    let retained =
        check_forward_attachments(cas, input, &pending.piece.inventory, forwards, budget)?;
    Ok(CheckedOuterOriginalRay {
        pending,
        forwards: retained,
    })
}

/// Authenticate and retain a Forward bridge for each checked future leaf.
fn check_forward_attachments(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    inventory: &CheckedIdentityInventory,
    forwards: &[Handle],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let leaves = &inventory.dispositions.future;
    budget.work(leaves.len() as u64 + 1, AT)?;
    if forwards.len() != leaves.len() {
        return Err(invalid());
    }
    for ((position, map), bridge) in leaves.iter().zip(&inventory.maps).zip(forwards) {
        let (cell, child, branch) = checked_leaf_binding(input, *position, map)?;
        attachment::check_leaf_bridge(
            cas,
            input.root.original.question,
            cell,
            bridge,
            child,
            branch,
            Conclusion::Forward,
            budget,
        )?;
    }
    let bytes = (forwards.len() as u64)
        .checked_mul(size_of::<Handle>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedVertices, forwards.len() as u64, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.work(
        bytes
            .checked_add(2)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut retained = Vec::new();
    retained
        .try_reserve_exact(forwards.len())
        .map_err(|_| Fault::allocation(AT))?;
    retained.extend_from_slice(forwards);
    Ok(retained)
}

/// Select a checked gap only after every original future leaf has an
/// authenticated Forward attachment. Rest outcomes have no pending gaps.
///
/// # Errors
/// Refuses a gap outside the checked time and angular face inventory.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
fn check_original_outer_gap(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    forwards: &[Handle],
    gap: ScopedGapIndex,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedOriginalGap, Fault> {
    let piece = check_inventory_piece(cas, input, finite, pi, budget)?;
    check_scoped_gap(&piece, gap, budget)?;
    let retained = check_forward_attachments(cas, input, &piece.inventory, forwards, budget)?;
    Ok(CheckedOriginalGap {
        piece,
        forwards: retained,
        gap,
    })
}

/// A rest cell withholds every negative original conclusion.
fn check_scoped_gap(
    piece: &CheckedInventoryPiece,
    gap: ScopedGapIndex,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(piece.pending_gaps.len() as u64 + 1, AT)?;
    if !piece.pending_gaps.contains(&PendingGapRef { gap }) {
        return Err(invalid());
    }
    Ok(())
}

/// Determine an exact eventual outer boundary from every checked finite face
/// and a sufficient tail. A final open gap approaches its right face; a final
/// singleton gap also determines whether Full holds at that face.
///
/// # Errors
/// Refuses unresolved faces, a rest cell, a discontinuous tail or a gap at the
/// sufficient tail's closed beginning.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited by the pending union receipt owner")
)]
fn check_outer_original_boundary(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    tail: growth::PendingOuterTail,
    forwards: &[Handle],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedOuterOriginalBoundary, Fault> {
    budget.work(1, AT)?;
    if !matches!(input.root.scope, OriginalTimeScope::Ray) || finite.end != tail.begin() {
        return Err(invalid());
    }
    growth::check_tail_after_root(&tail, input.root.start, pi, budget)?;
    let piece = check_inventory_piece(cas, input, finite, pi, budget)?;
    check_boundary_scope(&piece, budget)?;
    budget.work(1, AT)?;
    if !piece
        .inventory
        .view(input)
        .contains_child(tail.child(), None, budget)?
    {
        return Err(invalid());
    }
    let retained = check_forward_attachments(cas, input, &piece.inventory, forwards, budget)?;
    let (boundary, full_at_boundary) =
        exact_finite_outer_boundary(&piece.piece, finite.start, finite.end, pi, budget)?;
    if piece
        .piece
        .singleton_gaps
        .iter()
        .any(|gap| gap.at == *finite.end)
    {
        return Err(invalid());
    }
    Ok(CheckedOuterOriginalBoundary {
        piece,
        forwards: retained,
        tail,
        boundary,
        full_at_boundary,
    })
}

/// A decided original boundary requires every time face and no rest source.
fn check_boundary_scope(piece: &CheckedInventoryPiece, budget: &mut Budget) -> Result<(), Fault> {
    budget.work(
        (piece.inventory.dispositions.rest.len() as u64)
            .checked_add(piece.piece.strata.len() as u64)
            .and_then(|visits| visits.checked_add(1))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    if !piece.inventory.dispositions.rest.is_empty()
        || piece.piece.strata.iter().any(Option::is_none)
    {
        return Err(invalid());
    }
    Ok(())
}

/// Upgrade an exact outer boundary to an exact physical boundary by proving
/// total Lifts for every original future leaf, including the tail's leaf.
///
/// # Errors
/// Refuses a missing Lift, changed leaf, wrong direction or unresolved face.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited by the pending union receipt owner")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "root, finite proof and branch lifts are independent premises"
)]
fn check_physical_original_boundary(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    tail: growth::PendingOuterTail,
    forwards: &[Handle],
    lifts: &[Handle],
    tail_leaf: u32,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedPhysicalOriginalBoundary, Fault> {
    let outer = check_outer_original_boundary(cas, input, finite, tail, forwards, pi, budget)?;
    select_tail_leaf(
        input,
        &outer.piece.inventory,
        &outer.tail,
        tail_leaf,
        budget,
    )?;
    let retained = check_lift_attachments(cas, input, &outer.piece.inventory, lifts, budget)?;
    Ok(CheckedPhysicalOriginalBoundary {
        outer,
        lifts: retained,
        tail_leaf,
    })
}

/// Take the greatest upper time face of all checked non-Full strata.
fn exact_finite_outer_boundary(
    faces: &PieceFaces,
    start: &PiAffine,
    end: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(PiAffine, bool), Fault> {
    budget.work(
        (faces.singleton_gaps.len() as u64)
            .checked_add(faces.open_gaps.len() as u64)
            .and_then(|count| count.checked_mul(3))
            .and_then(|count| count.checked_add(faces.strata.len() as u64 + 2))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    if faces.strata.iter().any(Option::is_none) || start.compare(end, pi, budget)? != Ordering::Less
    {
        return Err(invalid());
    }
    let mut boundary = start.clone();
    for gap in &faces.open_gaps {
        if gap.start.compare(start, pi, budget)? == Ordering::Less
            || gap.start.compare(&gap.end, pi, budget)? != Ordering::Less
            || gap.end.compare(end, pi, budget)? == Ordering::Greater
        {
            return Err(invalid());
        }
        if gap.end.compare(&boundary, pi, budget)? == Ordering::Greater {
            boundary = gap.end.clone();
        }
    }
    for gap in &faces.singleton_gaps {
        if gap.at.compare(start, pi, budget)? == Ordering::Less
            || gap.at.compare(end, pi, budget)? == Ordering::Greater
        {
            return Err(invalid());
        }
        if gap.at.compare(&boundary, pi, budget)? == Ordering::Greater {
            boundary = gap.at.clone();
        }
    }
    let full_at_boundary = !faces.singleton_gaps.iter().any(|gap| gap.at == boundary);
    Ok((boundary, full_at_boundary))
}

/// Bind every outer image to an original witness on the complete finite
/// window and bind the selected growing child to a physical sufficient tail.
/// The two checked pieces meet at the same exact time.
///
/// # Errors
/// Refuses a missing Lift, wrong bridge direction or unrelated tail leaf.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "root, finite faces and separately checked branch lifts"
)]
fn check_all_lifted_original_ray(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    tail: growth::PendingOuterTail,
    forwards: &[Handle],
    lifts: &[Handle],
    tail_leaf: u32,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedAllLiftedOriginalRay, Fault> {
    budget.work(1, AT)?;
    if !matches!(input.root.scope, OriginalTimeScope::Ray) || finite.end != tail.begin() {
        return Err(invalid());
    }
    growth::check_tail_after_root(&tail, input.root.start, pi, budget)?;
    let window = check_original_window(
        cas,
        input,
        finite,
        forwards,
        lifts,
        WindowConclusion::PhysicalFull,
        pi,
        budget,
    )?;
    select_tail_leaf(input, &window.piece.inventory, &tail, tail_leaf, budget)?;
    Ok(CheckedAllLiftedOriginalRay {
        window,
        tail,
        tail_leaf,
    })
}

/// Bind every covered image to a total original Lift in cover traversal order.
fn check_lift_attachments(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    inventory: &CheckedIdentityInventory,
    lifts: &[Handle],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let leaves = &inventory.dispositions.future;
    budget.work(leaves.len() as u64 + 1, AT)?;
    if lifts.len() != leaves.len() {
        return Err(invalid());
    }
    for ((position, map), bridge) in leaves.iter().zip(&inventory.maps).zip(lifts) {
        let (cell, child, branch) = checked_leaf_binding(input, *position, map)?;
        attachment::check_leaf_bridge(
            cas,
            input.root.original.question,
            cell,
            bridge,
            child,
            branch,
            Conclusion::Lifting,
            budget,
        )?;
    }
    let bytes = (lifts.len() as u64)
        .checked_mul(size_of::<Handle>() as u64)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedVertices, lifts.len() as u64, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.work(
        bytes
            .checked_add(2)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut retained = Vec::new();
    retained
        .try_reserve_exact(lifts.len())
        .map_err(|_| Fault::allocation(AT))?;
    retained.extend_from_slice(lifts);
    Ok(retained)
}

/// Add a checked Lift for one child whose image covers both the complete
/// finite prefix and the sufficient tail. This conservative first physical
/// form requires one lifted child to be Full throughout the requested ray.
///
/// # Errors
/// Refuses a Lift for a child or cell outside this exact original cover.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "independent root, finite face and Lift premises"
)]
fn check_physical_full_original_ray(
    cas: &Cas,
    input: &IdentityInventoryInput<'_>,
    finite: &PieceWindow<'_>,
    tail: growth::PendingOuterTail,
    forwards: &[Handle],
    lifted_leaf: u32,
    lift: Handle,
    lifted_window: window::PendingOuterWindow,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<CheckedPhysicalOriginalRay, Fault> {
    let outer = check_forward_original_ray(cas, input, finite, tail, forwards, pi, budget)?;
    window::check_window_tail_join(
        &lifted_window,
        &outer.pending.tail,
        input.root.start,
        pi,
        budget,
    )?;
    let (cell, branch) = select_tail_leaf(
        input,
        &outer.pending.piece.inventory,
        &outer.pending.tail,
        lifted_leaf,
        budget,
    )?;
    // One branch-local Lift cannot establish a physical conclusion for a
    // child whose other branches also contribute to the covered image.
    check_whole_child_lift(
        input.expected_children,
        input.receipts,
        outer.pending.tail.child(),
    )?;
    attachment::check_leaf_bridge(
        cas,
        input.root.original.question,
        cell,
        &lift,
        outer.pending.tail.child(),
        branch,
        Conclusion::Lifting,
        budget,
    )?;
    Ok(CheckedPhysicalOriginalRay {
        outer,
        lift,
        leaf: lifted_leaf,
        lifted_window,
    })
}

/// A single Lift can promote a child only when that child has one branch.
fn check_whole_child_lift(
    requests: &[FutureRayRequest],
    receipts: &[CheckedFutureRay],
    child: &CheckedFutureRay,
) -> Result<(), Fault> {
    if receipts
        .iter()
        .position(|receipt| receipt.handle() == child.handle())
        .and_then(|index| requests.get(index))
        .is_none_or(|request| request.branches.len() != 1)
    {
        return Err(invalid());
    }
    Ok(())
}

/// Select a reached original leaf whose whole child image supplies the tail.
fn select_tail_leaf<'a>(
    input: &'a IdentityInventoryInput<'_>,
    inventory: &CheckedIdentityInventory,
    tail: &growth::PendingOuterTail,
    lifted_leaf: u32,
    budget: &mut Budget,
) -> Result<(&'a Handle, [u32; 2]), Fault> {
    budget.work(2, AT)?;
    let position = inventory
        .dispositions
        .future
        .get(lifted_leaf as usize)
        .ok_or_else(invalid)?;
    let map = inventory
        .maps
        .get(lifted_leaf as usize)
        .ok_or_else(invalid)?;
    let (cell, cited, branch) = checked_leaf_binding(input, *position, map)?;
    if cited.handle() != tail.child().handle() {
        return Err(invalid());
    }
    Ok((cell, branch))
}

/// Resolve one checked cover leaf against its retained child and source map.
fn checked_leaf_binding<'a>(
    input: &'a IdentityInventoryInput<'_>,
    position: u32,
    map: &SourceCellMap,
) -> Result<(&'a Handle, &'a CheckedFutureRay, [u32; 2]), Fault> {
    let leaf = input.nodes.get(position as usize).ok_or_else(invalid)?;
    let cover::Form::Future { child } = &leaf.form else {
        return Err(invalid());
    };
    let cited = input.receipts.get(*child as usize).ok_or_else(invalid)?;
    let branch = map.child_branch.ok_or_else(invalid)?;
    Ok((&leaf.domain, cited, [map.original, branch]))
}

/// Exercise the closed singleton original form with an actual checked bridge.
///
/// # Panics
/// Panics only if a checked wrong-direction or wrong-kind bridge is accepted,
/// which the bridge graph owner cannot arrange.
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    reason = "the fixture supplies independent graph, child and bridge authorities"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the complete singleton fixture checks positive composition and three distinct refusals"
)]
pub(crate) fn check_single_leaf_full_ray(
    cas: &Cas,
    question: &Question,
    cell: &Handle,
    source: &FutureRayRequest,
    child: &CheckedFutureRay,
    forward: &Handle,
    lift: &Handle,
    start: &PiAffine,
    end: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let node = cover::Node {
        domain: cell.clone(),
        binders: question.variables.clone(),
        constraints: question.constraints.clone(),
        form: cover::Form::Future { child: 0 },
    };
    let cells = [ExpectedSourceCell {
        label: Rational::zero(),
        branch: source.branches.first().ok_or_else(invalid)?.clone(),
    }];
    let map = [SourceCellMap {
        original: 0,
        selector_value: Rational::zero(),
        selector_fact: 0,
        child_branch: Some(0),
    }];
    let root = ExpectedIdentityRoot {
        original: cover::Original {
            question,
            domain: cell,
            rest: None,
            child_count: 1,
        },
        sources: source,
        cells: &cells,
        selector: None,
        start,
        scope: OriginalTimeScope::Ray,
    };
    let expected_children = [source.clone()];
    let receipts = [child.clone()];
    let nodes = [node];
    let input = IdentityInventoryInput {
        root: &root,
        expected_children: &expected_children,
        receipts: &receipts,
        nodes: &nodes,
        cover_authorities: &[],
        selector_authorities: &[],
        maps: &map,
        rest_maps: &[],
        excluded_maps: &[],
    };
    let nonzero_fact = [SourceCellMap {
        selector_fact: 1,
        ..map[0].clone()
    }];
    let changed_fact = IdentityInventoryInput {
        maps: &nonzero_fact,
        ..input
    };
    assert!(
        check_identity_inventory(cas, &changed_fact, pi, budget).is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let wraps = [super::faces::WrapRange {
        first: Rational::one(),
        last: Rational::from_ratio(3, 1, budget)?,
    }];
    let cuts = [start.clone(), end.clone()];
    let finite = PieceWindow {
        wraps: &wraps,
        start,
        end,
        cuts: &cuts,
        max_copies: 3,
    };
    let tail = growth::check_outer_growth_tail(cas, source, child, end, pi, budget)?;
    let finite_root = ExpectedIdentityRoot {
        scope: OriginalTimeScope::Finite { end },
        ..root
    };
    let finite_input = IdentityInventoryInput {
        root: &finite_root,
        ..input
    };
    assert!(
        check_pending_outer_inventory_ray(cas, &finite_input, &finite, tail.clone(), pi, budget)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let lifted_window = window::check_outer_full_window(
        cas,
        &super::RayPieceInput {
            expected: &expected_children,
            children: &receipts,
            wraps: &wraps,
            start,
            end,
            cuts: &cuts,
            max_copies: 3,
        },
        pi,
        budget,
    )?;
    let physical = check_physical_full_original_ray(
        cas,
        &input,
        &finite,
        tail.clone(),
        std::slice::from_ref(forward),
        0,
        lift.clone(),
        lifted_window.clone(),
        pi,
        budget,
    )?;
    if physical.outer.pending.piece.inventory.dispositions.future != [0]
        || physical.outer.forwards != [forward.clone()]
        || physical.lift != *lift
        || physical.leaf != 0
        || physical.lifted_window.faces().strata.len() != 3
    {
        return Err(invalid());
    }
    let all_lifted = check_all_lifted_original_ray(
        cas,
        &input,
        &finite,
        tail.clone(),
        std::slice::from_ref(forward),
        std::slice::from_ref(lift),
        0,
        pi,
        budget,
    )?;
    if all_lifted.window.piece.inventory.dispositions.future != [0]
        || all_lifted.window.lifts != [lift.clone()]
        || all_lifted.tail_leaf != 0
    {
        return Err(invalid());
    }
    let outer_boundary = check_outer_original_boundary(
        cas,
        &input,
        &finite,
        tail.clone(),
        std::slice::from_ref(forward),
        pi,
        budget,
    )?;
    if outer_boundary.boundary != *start
        || !outer_boundary.full_at_boundary
        || outer_boundary.forwards != [forward.clone()]
        || outer_boundary.tail.child().handle() != child.handle()
        || outer_boundary.piece.piece.strata.len() != 3
    {
        return Err(invalid());
    }
    assert!(
        check_outer_original_boundary(cas, &input, &finite, tail.clone(), &[], pi, budget)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let later = PiAffine::rational(Rational::from_ratio(1002, 100, budget)?);
    let later_tail = growth::check_outer_growth_tail(cas, source, child, &later, pi, budget)?;
    assert!(
        check_outer_original_boundary(
            cas,
            &input,
            &finite,
            later_tail,
            std::slice::from_ref(forward),
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let physical_boundary = check_physical_original_boundary(
        cas,
        &input,
        &finite,
        tail.clone(),
        std::slice::from_ref(forward),
        std::slice::from_ref(lift),
        0,
        pi,
        budget,
    )?;
    if physical_boundary.outer.boundary != *start
        || !physical_boundary.outer.full_at_boundary
        || physical_boundary.lifts != [lift.clone()]
        || physical_boundary.tail_leaf != 0
    {
        return Err(invalid());
    }
    assert!(
        check_physical_original_boundary(
            cas,
            &input,
            &finite,
            tail.clone(),
            std::slice::from_ref(forward),
            &[],
            0,
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        check_physical_original_boundary(
            cas,
            &input,
            &finite,
            tail.clone(),
            std::slice::from_ref(forward),
            std::slice::from_ref(forward),
            0,
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        check_all_lifted_original_ray(
            cas,
            &input,
            &finite,
            tail.clone(),
            std::slice::from_ref(forward),
            &[],
            0,
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        check_all_lifted_original_ray(
            cas,
            &input,
            &finite,
            tail.clone(),
            std::slice::from_ref(forward),
            std::slice::from_ref(forward),
            0,
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        check_forward_original_ray(
            cas,
            &input,
            &finite,
            tail.clone(),
            std::slice::from_ref(child.handle()),
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind == crate::FaultKind::Invalid(crate::InvalidCode::Reference))
    );
    assert!(
        check_physical_full_original_ray(
            cas,
            &input,
            &finite,
            tail.clone(),
            std::slice::from_ref(forward),
            0,
            forward.clone(),
            lifted_window,
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let wrong_end = PiAffine::rational(Rational::from_ratio(1002, 100, budget)?);
    let wrong_cuts = [start.clone(), wrong_end.clone()];
    let wrong_window = window::check_outer_full_window(
        cas,
        &super::RayPieceInput {
            expected: &expected_children,
            children: &receipts,
            wraps: &wraps,
            start,
            end: &wrong_end,
            cuts: &wrong_cuts,
            max_copies: 3,
        },
        pi,
        budget,
    )?;
    assert!(
        check_physical_full_original_ray(
            cas,
            &input,
            &finite,
            tail,
            std::slice::from_ref(forward),
            0,
            lift.clone(),
            wrong_window,
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let gap_start = PiAffine::rational(source.reference.clone());
    let gap_end = PiAffine::rational(Rational::from_ratio(101, 100, budget)?);
    let gap_root = ExpectedIdentityRoot {
        start: &gap_start,
        scope: OriginalTimeScope::Finite { end: &gap_end },
        ..root
    };
    let gap_input = IdentityInventoryInput {
        root: &gap_root,
        ..input
    };
    let gap_wraps = [super::faces::WrapRange {
        first: Rational::zero(),
        last: Rational::zero(),
    }];
    let gap_cuts = [gap_start.clone(), gap_end.clone()];
    let gap_window = PieceWindow {
        wraps: &gap_wraps,
        start: &gap_start,
        end: &gap_end,
        cuts: &gap_cuts,
        max_copies: 1,
    };
    let checked_gap = check_original_outer_gap(
        cas,
        &gap_input,
        &gap_window,
        std::slice::from_ref(forward),
        ScopedGapIndex::Singleton(0),
        pi,
        budget,
    )?;
    let mut routed_gap_budget = Budget::new(crate::budget::Limits::blind_cubic())?;
    let routed_gap = check_original_window(
        cas,
        &gap_input,
        &gap_window,
        std::slice::from_ref(forward),
        &[],
        WindowConclusion::OuterGap(ScopedGapIndex::Singleton(0)),
        pi,
        &mut routed_gap_budget,
    )?;
    assert_eq!(
        routed_gap.conclusion,
        WindowConclusion::OuterGap(ScopedGapIndex::Singleton(0))
    );
    assert_eq!(
        routed_gap.forwards.as_slice(),
        std::slice::from_ref(forward)
    );
    assert_eq!(routed_gap_budget.usage().work, 1_045_960);
    let mut gap_short = crate::budget::Limits::blind_cubic();
    gap_short.work = 1_045_959;
    assert!(
        check_original_window(
            cas,
            &gap_input,
            &gap_window,
            std::slice::from_ref(forward),
            &[],
            WindowConclusion::OuterGap(ScopedGapIndex::Singleton(0)),
            pi,
            &mut Budget::new(gap_short)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ))
    );
    assert!(
        check_original_window(
            cas,
            &gap_input,
            &gap_window,
            std::slice::from_ref(forward),
            std::slice::from_ref(lift),
            WindowConclusion::OuterGap(ScopedGapIndex::Singleton(0)),
            pi,
            &mut Budget::new(crate::budget::Limits::blind_cubic())?,
        )
        .is_err()
    );
    assert!(
        check_original_window(
            cas,
            &gap_input,
            &gap_window,
            std::slice::from_ref(forward),
            std::slice::from_ref(lift),
            WindowConclusion::PhysicalFull,
            pi,
            &mut Budget::new(crate::budget::Limits::blind_cubic())?,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    if checked_gap.gap != ScopedGapIndex::Singleton(0)
        || checked_gap.piece.piece.singleton_gaps.is_empty()
        || checked_gap.forwards != [forward.clone()]
    {
        return Err(invalid());
    }
    let mut open_gap = check_original_outer_gap(
        cas,
        &gap_input,
        &gap_window,
        std::slice::from_ref(forward),
        ScopedGapIndex::Open(0),
        pi,
        budget,
    )?;
    if open_gap.gap != ScopedGapIndex::Open(0) || open_gap.piece.piece.open_gaps.is_empty() {
        return Err(invalid());
    }
    let (last_gap_face, _) =
        exact_finite_outer_boundary(&open_gap.piece.piece, &gap_start, &gap_end, pi, budget)?;
    if last_gap_face != gap_end {
        return Err(invalid());
    }
    let mut unresolved = open_gap.piece.piece.clone();
    unresolved.strata[0] = None;
    assert!(
        exact_finite_outer_boundary(&unresolved, &gap_start, &gap_end, pi, budget)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        check_original_outer_gap(
            cas,
            &gap_input,
            &gap_window,
            std::slice::from_ref(forward),
            ScopedGapIndex::Open(u32::MAX),
            pi,
            budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    open_gap.piece.piece.strata[0] = None;
    assert!(
        check_boundary_scope(&open_gap.piece, budget).is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    Ok(())
}

/// Exercise two actual source-coordinate leaves and choose the second child's tail.
///
/// # Panics
/// Panics only if a checked wrong-tail leaf is accepted, which the inventory
/// attachment owner cannot arrange.
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    reason = "the fixture keeps independent root, child, bridge and cover authorities"
)]
#[expect(
    clippy::too_many_lines,
    reason = "the positive and wrong-tail cases share the same two-leaf original frame"
)]
pub(super) fn check_two_leaf_full_ray(
    cas: &Cas,
    base: &super::fixture::Fixture,
    question: &Question,
    sources: &FutureRayRequest,
    children: &[FutureRayRequest; 2],
    receipts: &[CheckedFutureRay; 2],
    forwards: &[Handle; 2],
    lifts: &[Handle; 2],
    selectors: &[VerifiedWitness; 2],
    start: &PiAffine,
    end: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let cells = [
        ExpectedSourceCell {
            label: base.minus_one.clone(),
            branch: sources.branches[0].clone(),
        },
        ExpectedSourceCell {
            label: Rational::zero(),
            branch: sources.branches[1].clone(),
        },
    ];
    let maps = [
        SourceCellMap {
            original: 0,
            selector_value: base.minus_one.clone(),
            selector_fact: 0,
            child_branch: Some(0),
        },
        SourceCellMap {
            original: 1,
            selector_value: Rational::zero(),
            selector_fact: 1,
            child_branch: Some(0),
        },
    ];
    let original = Original {
        question,
        domain: &base.domain,
        rest: None,
        child_count: 2,
    };
    let root = ExpectedIdentityRoot {
        original,
        sources,
        cells: &cells,
        selector: Some(&base.k),
        start,
        scope: OriginalTimeScope::Ray,
    };
    let mut nodes = base.nodes.clone();
    for node in &mut nodes {
        node.binders.clone_from(&question.variables);
        node.constraints.clone_from(&question.constraints);
    }
    let authorities = [
        &base.bounds,
        &base.cover,
        &base.wide_bounds,
        &base.subsets[0],
        &base.subsets[1],
    ];
    let selector_authorities = [&selectors[0], &selectors[1]];
    let input = IdentityInventoryInput {
        root: &root,
        expected_children: children,
        receipts,
        nodes: &nodes,
        cover_authorities: &authorities,
        selector_authorities: &selector_authorities,
        maps: &maps,
        rest_maps: &[],
        excluded_maps: &[],
    };
    let wraps = [
        super::faces::WrapRange {
            first: Rational::one(),
            last: Rational::from_ratio(3, 1, budget)?,
        },
        super::faces::WrapRange {
            first: Rational::one(),
            last: Rational::from_ratio(3, 1, budget)?,
        },
    ];
    let cuts = [start.clone(), end.clone()];
    let finite = PieceWindow {
        wraps: &wraps,
        start,
        end,
        cuts: &cuts,
        max_copies: 6,
    };
    let mut outer_budget = Budget::new(crate::budget::Limits::blind_cubic())?;
    let outer_window = check_original_window(
        cas,
        &input,
        &finite,
        forwards,
        &[],
        WindowConclusion::OuterFull,
        pi,
        &mut outer_budget,
    )?;
    assert_eq!(outer_window.conclusion, WindowConclusion::OuterFull);
    assert_eq!(outer_window.forwards.as_slice(), forwards);
    assert_eq!(outer_window.lifts.len(), 0);
    assert_eq!(outer_budget.usage().work, 24_127_936);
    let mut outer_short = crate::budget::Limits::blind_cubic();
    outer_short.work = 24_127_935;
    assert!(
        check_original_window(
            cas,
            &input,
            &finite,
            forwards,
            &[],
            WindowConclusion::OuterFull,
            pi,
            &mut Budget::new(outer_short)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ))
    );
    assert!(
        check_original_window(
            cas,
            &input,
            &finite,
            forwards,
            lifts,
            WindowConclusion::OuterFull,
            pi,
            &mut Budget::new(crate::budget::Limits::blind_cubic())?,
        )
        .is_err()
    );
    let mut physical_budget = Budget::new(crate::budget::Limits::blind_cubic())?;
    let physical_window = check_original_window(
        cas,
        &input,
        &finite,
        forwards,
        lifts,
        WindowConclusion::PhysicalFull,
        pi,
        &mut physical_budget,
    )?;
    assert_eq!(physical_window.conclusion, WindowConclusion::PhysicalFull);
    assert_eq!(physical_window.lifts.as_slice(), lifts);
    assert_eq!(physical_window.piece.inventory.dispositions.future, [1, 2]);
    assert_eq!(physical_budget.usage().work, 24_128_075);
    let mut physical_short = crate::budget::Limits::blind_cubic();
    physical_short.work = 24_128_074;
    assert!(
        check_original_window(
            cas,
            &input,
            &finite,
            forwards,
            lifts,
            WindowConclusion::PhysicalFull,
            pi,
            &mut Budget::new(physical_short)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ))
    );
    assert!(
        check_original_window(
            cas,
            &input,
            &finite,
            forwards,
            &[],
            WindowConclusion::OuterGap(ScopedGapIndex::Singleton(0)),
            pi,
            &mut Budget::new(crate::budget::Limits::blind_cubic())?,
        )
        .is_err()
    );
    let tail = growth::check_outer_growth_tail(cas, &children[1], &receipts[1], end, pi, budget)?;
    let single_wrap = [wraps[1].clone()];
    let lifted_window = window::check_outer_full_window(
        cas,
        &super::RayPieceInput {
            expected: std::slice::from_ref(&children[1]),
            children: std::slice::from_ref(&receipts[1]),
            wraps: &single_wrap,
            start,
            end,
            cuts: &cuts,
            max_copies: 3,
        },
        pi,
        budget,
    )?;
    let physical = check_physical_full_original_ray(
        cas,
        &input,
        &finite,
        tail.clone(),
        forwards,
        1,
        lifts[1].clone(),
        lifted_window,
        pi,
        budget,
    )?;
    assert_eq!(
        physical.outer.pending.piece.inventory.dispositions.future,
        [1, 2]
    );
    assert_eq!(physical.leaf, 1);
    let all_lifted = check_all_lifted_original_ray(
        cas,
        &input,
        &finite,
        tail.clone(),
        forwards,
        lifts,
        1,
        pi,
        budget,
    )?;
    assert_eq!(all_lifted.tail_leaf, 1);
    assert_eq!(all_lifted.window.lifts.as_slice(), lifts);
    assert_eq!(all_lifted.tail.begin(), end);
    let mut wrong_budget = Budget::new(crate::budget::Limits::blind_cubic())?;
    assert!(
        check_all_lifted_original_ray(
            cas,
            &input,
            &finite,
            tail,
            forwards,
            lifts,
            0,
            pi,
            &mut wrong_budget,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    Ok(())
}

/// Bind one reached leaf disposition to a checked value of an original Integer
/// source selector. The independently supplied source inventory assigns the
/// value to a branch; this fact alone does not authenticate a future map.
pub(super) fn check_source_selector(
    cas: &Cas,
    original: &Original<'_>,
    leaf: &Node,
    selector: &Handle,
    value: &Rational,
    witness: &VerifiedWitness,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(original.question.variables.len() as u64 + 1, AT)?;
    let disposition = matches!(
        leaf.form,
        Form::Future { .. } | Form::Rest { .. } | Form::Excluded { .. }
    );
    if !disposition || !original.question.variables.contains(selector) || !value.is_integer() {
        return Err(invalid());
    }
    let binder = cas
        .state
        .expression(cas.checked(selector, budget)?, budget)?;
    if binder.sort != Sort::Value(AtomicSort::Integer) {
        return Err(invalid());
    }
    let application = theorem(cas, &[witness], 0, &original.question.context, budget)?;
    let Statement::PredicateFact { region, predicate } = application.judgment.statement else {
        return Err(invalid());
    };
    if region != leaf.domain {
        return Err(invalid());
    }
    let equality = crate::region_check::selector_predicate_arguments(
        cas,
        cas.checked(&predicate, budget)?,
        &PredicateKind::Equal,
        budget,
    )?;
    if equality.len() != 2 || equality[0] != selector.logical_id() {
        return Err(invalid());
    }
    let literal = cas.handle(equality[1]);
    if crate::integer::literal(cas, &literal, budget)?.as_ref() != Some(value) {
        return Err(invalid());
    }
    Ok(())
}

/// Prove a finite selector cover independently of a shared source frame.
/// Region guards may mention only the selector and constants. In the source
/// frame form, every graph coordinate, predicate, constraint and query remains
/// the same at each node; checked leaf bridges give the cover physical meaning.
/// This inventory check alone grants no inverse or physical lifting strength.
#[expect(
    clippy::too_many_lines,
    reason = "each original inventory condition is checked in order"
)]
pub(super) fn check_selector_product(
    cas: &Cas,
    original: &Original<'_>,
    nodes: &[Node],
    selector: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    let question = original.question;
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    let selector_expr = cas
        .state
        .expression(cas.checked(selector, budget)?, budget)?;
    let Operator::Free(key) = &selector_expr.operator else {
        return Err(invalid());
    };
    budget.work(question.queries.len() as u64 + 1, AT)?;
    let recoverable_queries = question.queries.iter().all(|query| query == selector);
    let independent_graph_scope = question.variables.len() == 1
        && question.variables[0] == *selector
        && recoverable_queries
        && question.solve_problem.is_none()
        && question.solve_domain.is_none()
        && context.assumptions.is_empty();
    let source_graph_scope = if independent_graph_scope {
        false
    } else {
        budget.work(
            (question.variables.len() as u64)
                .checked_add(question.queries.len() as u64)
                .ok_or_else(invalid)?,
            AT,
        )?;
        question.variables.len() > 1
            && question
                .variables
                .iter()
                .filter(|variable| *variable == selector)
                .count()
                == 1
            && !question.queries.is_empty()
            && question.solve_problem.is_none()
            && question.solve_domain.is_none()
            && context.assumptions.is_empty()
    };
    if !(independent_graph_scope || source_graph_scope)
        || selector_expr.sort != Sort::Value(AtomicSort::Integer)
    {
        return Err(invalid());
    }
    if source_graph_scope {
        authenticate_original_question(cas, question, budget)?;
    }
    if independent_graph_scope {
        for predicate in &question.predicates {
            authenticate_original_expression(cas, question, predicate, budget)?;
        }
        for denominator in &question.denominators {
            authenticate_original_expression(cas, question, denominator, budget)?;
        }
    }
    if let Some(rest) = original.rest {
        check_selector_predicate(cas, question, selector, rest, source_graph_scope, budget)?;
    }
    let capacity = nodes
        .len()
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, capacity as u64, AT)?;
    budget.work(
        (capacity as u64)
            .checked_add(2)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut stack = Vec::new();
    stack
        .try_reserve_exact(capacity)
        .map_err(|_| Fault::allocation(AT))?;
    stack.push(cas.checked(original.domain, budget)?);
    for node in nodes {
        stack.push(cas.checked(&node.domain, budget)?);
    }
    let mut visited = BTreeSet::new();
    let mut visits = 0_u64;
    while let Some(region_id) = stack.pop() {
        visits = visits
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::ProofNodes, AT))?;
        budget.check(BudgetKind::ProofNodes, visits, AT)?;
        budget.work(1, AT)?;
        if visited.contains(&region_id) {
            continue;
        }
        // A B-tree node holds at most eleven identities and twelve links.
        // 384 bytes per distinct identity bounds its allocation, including
        // the node header, before the next insertion can acquire storage.
        // Every node holds at least one identity, so N identities need at most N nodes.
        let next = visited
            .len()
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (next as u64)
                .checked_mul(384)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            AT,
        )?;
        visited.insert(region_id);
        let region = cas.state.region(region_id, budget)?;
        let valid_ambient = if source_graph_scope {
            region.ambient == AmbientDomain::Assignments
        } else if let AmbientDomain::Integer(region_key) = &region.ambient {
            budget.work(
                (key.len() as u64)
                    .checked_add(region_key.len() as u64)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
                AT,
            )?;
            region_key == key
        } else {
            false
        };
        if region.lies_over.is_some() || !region.scope.is_empty() || !valid_ambient {
            return Err(invalid());
        }
        match &region.expression {
            RegionExpr::Ambient | RegionExpr::Empty => {}
            RegionExpr::GuardTrue { base, predicate }
            | RegionExpr::GuardFalse { base, predicate } => {
                check_selector_predicate(
                    cas,
                    question,
                    selector,
                    &cas.handle(*predicate),
                    source_graph_scope,
                    budget,
                )?;
                push_region(&mut stack, *base, budget)?;
            }
            RegionExpr::Meet(parts) | RegionExpr::Union(parts) => {
                for part in parts {
                    push_region(&mut stack, *part, budget)?;
                }
            }
            RegionExpr::Difference { base, excluded } => {
                push_region(&mut stack, *base, budget)?;
                push_region(&mut stack, *excluded, budget)?;
            }
        }
    }
    Ok(())
}

/// Reuse original expression support for every argument of a region condition.
fn check_selector_predicate(
    cas: &Cas,
    question: &Question,
    selector: &Handle,
    predicate: &Handle,
    source_graph_scope: bool,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let node = cas.state.node(cas.checked(predicate, budget)?, budget)?;
    let arguments = match node {
        Vertex::Condition(condition) => condition.arguments.as_slice(),
        Vertex::Expression(expression)
            if expression.sort == Sort::Value(AtomicSort::Boolean)
                && matches!(&expression.operator, Operator::Predicate(_)) =>
        {
            authenticate_original_expression(cas, question, predicate, budget)?;
            expression.operands.as_slice()
        }
        _ => return Err(invalid()),
    };
    budget.work(arguments.len() as u64 + 1, AT)?;
    for argument in arguments {
        let argument = cas.handle(*argument);
        authenticate_original_expression(cas, question, &argument, budget)?;
        if source_graph_scope {
            budget.work(1, AT)?;
            let expression = cas
                .state
                .expression(cas.checked(&argument, budget)?, budget)?;
            if argument != *selector && !matches!(&expression.operator, Operator::Rational(_)) {
                return Err(invalid());
            }
        }
    }
    Ok(())
}

/// Pay for and bound one pending region edge before stacking it.
fn push_region(
    stack: &mut Vec<crate::LogicalId>,
    next: crate::LogicalId,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(2, AT)?;
    let count = stack
        .len()
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (count as u64)
            .checked_mul(std::mem::size_of::<crate::LogicalId>() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
        AT,
    )?;
    stack.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
    stack.push(next);
    Ok(())
}
#[cfg(test)]
mod tests {
    use super::super::cover::{Form, Original};
    use super::super::faces::{PieceWindow, WrapRange};
    use super::super::fixture::{Fixture, fixture};
    use super::super::{IdentitySourceInput, RayPieceInput, identity_source_lines};
    use super::*;
    use crate::budget::Limits;
    use crate::enclosure::lc_future_ray::{FutureRaySource, future_ray_test_request};
    use crate::enclosure::lc_joint::{Question, authenticate_original_question};
    use crate::proof_model::{ApplicationDraft, Certificate, Statement};
    use crate::rule::Primitive;
    use crate::testing::common::TestResult;
    use crate::{FaultKind, InvalidCode};

    fn budget() -> TestResult<Budget> {
        Ok(Budget::new(Limits::blind_cubic())?)
    }

    /// Checked Integer cells shared by the root, selector, and inventory controls.
    /// The same checked cover with two authenticated source rays and selector facts.
    struct SourceFixture {
        base: Fixture,
        selector: VerifiedWitness,
        zero_selector: VerifiedWitness,
        children: [FutureRayRequest; 2],
        receipts: [CheckedFutureRay; 2],
        source_root: FutureRayRequest,
        cells: [ExpectedSourceCell; 2],
        maps: [SourceCellMap; 2],
        pi: CheckedPiBounds,
        start: PiAffine,
        end: PiAffine,
    }

    fn source_fixture() -> TestResult<SourceFixture> {
        let mut base = fixture()?;
        let selector_statement = Statement::PredicateFact {
            region: base.nodes[1].domain.clone(),
            predicate: base.negative_equality.clone(),
        };
        let selector_certificate =
            crate::region_check::evidence(&mut base.cas, &selector_statement, &mut budget()?)?;
        let selector = base.cas.check_proof(
            &base.context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: base.context.clone(),
                conclusion: selector_statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(selector_certificate),
            }],
            &mut budget()?,
        )?;
        let zero_statement = Statement::PredicateFact {
            region: base.nodes[2].domain.clone(),
            predicate: base.zero_equality.clone(),
        };
        let zero_certificate =
            crate::region_check::evidence(&mut base.cas, &zero_statement, &mut budget()?)?;
        let zero_selector = base.cas.check_proof(
            &base.context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: base.context.clone(),
                conclusion: zero_statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(zero_certificate),
            }],
            &mut budget()?,
        )?;
        let first = future_ray_test_request(&base.cas)?;
        let mut second = first.clone();
        second.branches[0].id = 1;
        let first_ray = base.cas.construct_lc_future_ray(&first, &mut budget()?)?;
        let first_ray =
            base.cas
                .retain_checked_future_ray(first_ray, &base.context, &mut budget()?)?;
        let second_ray = base.cas.construct_lc_future_ray(&second, &mut budget()?)?;
        let second_ray =
            base.cas
                .retain_checked_future_ray(second_ray, &base.context, &mut budget()?)?;
        let FutureRaySource::Timing(source, _) = &first.branches[0].source else {
            return Err("expected timing source".into());
        };
        let pi = source.pi.clone().check(&mut budget()?)?;
        let start = PiAffine::rational(first.reference.clone());
        let end = PiAffine::rational(Rational::from_ratio(101, 100, &mut budget()?)?);
        let mut source_root = first.clone();
        source_root.branches.push(second.branches[0].clone());
        let cells = [
            ExpectedSourceCell {
                label: base.minus_one.clone(),
                branch: source_root.branches[0].clone(),
            },
            ExpectedSourceCell {
                label: Rational::zero(),
                branch: source_root.branches[1].clone(),
            },
        ];
        let maps = [
            SourceCellMap {
                original: 0,
                selector_value: base.minus_one.clone(),
                selector_fact: 0,
                child_branch: Some(0),
            },
            SourceCellMap {
                original: 1,
                selector_value: Rational::zero(),
                selector_fact: 1,
                child_branch: Some(0),
            },
        ];
        Ok(SourceFixture {
            base,
            selector,
            zero_selector,
            children: [first, second],
            receipts: [first_ray, second_ray],
            source_root,
            cells,
            maps,
            pi,
            start,
            end,
        })
    }

    #[test]
    /// ´test:unit:lc-future-union-single-root-decoder-compatibility´
    fn single_root_inspect_keeps_its_portable_bytes_and_work() -> TestResult {
        let fixture = source_fixture()?;
        let bytes = fixture.selector.bytes;
        let mut receiving = Cas::new(Limits::blind_cubic())?;
        let mut replay_budget = budget()?;
        let decoded = crate::wire_decode::inspect(&mut receiving, &bytes, &mut replay_budget)?;
        assert_eq!(decoded.bytes, bytes);
        assert_eq!(bytes.len(), 628);
        assert_eq!(replay_budget.usage().work, 90_074);
        Ok(())
    }

    #[test]
    /// ´test:unit:lc-future-union-physical-branch-completeness´
    #[expect(
        clippy::too_many_lines,
        reason = "two checked source branches exercise full inventory attachment"
    )]
    fn one_branch_lift_does_not_promote_two_branch_child() -> TestResult {
        let mut fixture = source_fixture()?;
        let mut request = future_ray_test_request(&fixture.base.cas)?;
        let reference = Rational::from_ratio(33, 10, &mut budget()?)?;
        request.reference = reference.clone();
        request.safe_reference = PiAffine::rational(reference);
        let FutureRaySource::Timing(source, certificate) = &mut request.branches[0].source else {
            return Err("expected timing source".into());
        };
        let initial = [
            Rational::from_ratio(-4, 1, &mut budget()?)?,
            Rational::from_ratio(17, 2, &mut budget()?)?,
        ];
        let time = [Rational::one(), Rational::one()];
        let phase = [
            Rational::from_ratio(-2, 1, &mut budget()?)?,
            Rational::from_ratio(2, 1, &mut budget()?)?,
        ];
        source.nominal = vec![Rational::one()];
        source.initial = initial.clone();
        source.initial_declarations = vec![initial];
        source.observations[0].time = time.clone();
        source.observations[0].time_declarations = vec![time];
        source.observations[0].phase = phase.clone();
        source.observations[0].phase_declarations = vec![phase];
        source.observations[0].lift_domain = [0, 1];
        let first_sum = Rational::from_ratio(74, 375, &mut budget()?)?.add(
            &Rational::from_ratio(1, 15_625, &mut budget()?)?,
            &mut budget()?,
        )?;
        let second_sum = Rational::from_ratio(1, 239, &mut budget()?)?.sub(
            &Rational::from_ratio(1, 40_955_757, &mut budget()?)?,
            &mut budget()?,
        )?;
        source.pi = crate::pi_bounds::PiBoundCertificate {
            version: 1,
            terms: [3, 2],
            sums: [first_sum, second_sum],
            lower: Rational::from_ratio(3141, 1000, &mut budget()?)?,
            upper: Rational::from_ratio(3142, 1000, &mut budget()?)?,
        };
        *certificate = fixture
            .base
            .cas
            .construct_lc_affine_timing(source, &mut budget()?)?
            .certificate(&fixture.base.cas, &mut budget()?)?;
        let mut second = request.branches[0].clone();
        second.id = 1;
        second.shift = 1;
        let FutureRaySource::Timing(source, certificate) = &mut second.source else {
            return Err("expected timing source".into());
        };
        source.observations[0].lift = 1;
        *certificate = fixture
            .base
            .cas
            .construct_lc_affine_timing(source, &mut budget()?)?
            .certificate(&fixture.base.cas, &mut budget()?)?;
        request.branches.push(second);
        let ray = fixture
            .base
            .cas
            .construct_lc_future_ray(&request, &mut budget()?)?;
        let checked = fixture.base.cas.retain_checked_future_ray(
            ray,
            &fixture.base.context,
            &mut budget()?,
        )?;
        assert!(
            check_whole_child_lift(
                std::slice::from_ref(&request),
                std::slice::from_ref(&checked),
                &checked,
            )
            .is_err()
        );
        let FutureRaySource::Timing(source, _) = &request.branches[0].source else {
            return Err("expected timing source".into());
        };
        let pi = source.pi.clone().check(&mut budget()?)?;
        // A closed full turn satisfies the growth law, so only the branch
        // count distinguishes the accepted and refused requests.
        let full_turn = [
            EndpointLine {
                intercept: PiAffine::rational(Rational::zero()),
                slope: Rational::zero(),
            },
            EndpointLine {
                intercept: PiAffine {
                    base: Rational::zero(),
                    pi: Rational::from_ratio(2, 1, &mut budget()?)?,
                },
                slope: Rational::zero(),
            },
        ];
        let mut single = request.clone();
        single.branches.truncate(1);
        growth::check_outer_growth_tail_from_lines(
            &single,
            &checked,
            &request.safe_reference,
            &full_turn,
            &pi,
            &mut budget()?,
        )?;
        assert!(
            growth::check_outer_growth_tail_from_lines(
                &request,
                &checked,
                &request.safe_reference,
                &full_turn,
                &pi,
                &mut budget()?,
            )
            .is_err()
        );
        fixture.with_input(|fixture, input| {
            let mut nodes = fixture.base.nodes.clone();
            nodes[2].form = Form::Future { child: 0 };
            let cells = [
                ExpectedSourceCell {
                    label: fixture.base.minus_one.clone(),
                    branch: request.branches[0].clone(),
                },
                ExpectedSourceCell {
                    label: Rational::zero(),
                    branch: request.branches[1].clone(),
                },
            ];
            let maps = [
                fixture.maps[0].clone(),
                SourceCellMap {
                    child_branch: Some(1),
                    ..fixture.maps[1].clone()
                },
            ];
            let start = PiAffine::rational(Rational::from_ratio(33, 10, &mut budget()?)?);
            let end = PiAffine::rational(Rational::from_ratio(18, 5, &mut budget()?)?);
            let root = ExpectedIdentityRoot {
                original: cover::Original {
                    child_count: 1,
                    ..input.root.original
                },
                sources: &request,
                cells: &cells,
                start: &start,
                scope: OriginalTimeScope::Finite { end: &end },
                ..*input.root
            };
            let expected_children = [request.clone()];
            let receipts = [checked.clone()];
            let revised = IdentityInventoryInput {
                root: &root,
                expected_children: &expected_children,
                receipts: &receipts,
                nodes: &nodes,
                maps: &maps,
                ..*input
            };
            let inventory =
                check_identity_inventory(&fixture.base.cas, &revised, &fixture.pi, &mut budget()?)?;
            assert_eq!(inventory.dispositions.future, [1, 2]);
            Ok(())
        })?;
        Ok(())
    }

    impl SourceFixture {
        fn with_input<T>(
            &self,
            control: impl FnOnce(&Self, &IdentityInventoryInput<'_>) -> TestResult<T>,
        ) -> TestResult<T> {
            let question = Question {
                context: self.base.context.clone(),
                variables: vec![self.base.k.clone()],
                constraints: Vec::new(),
                predicates: Vec::new(),
                denominators: Vec::new(),
                queries: Vec::new(),
                solve_problem: None,
                solve_domain: None,
            };
            let original = Original {
                question: &question,
                domain: &self.base.domain,
                rest: None,
                child_count: 2,
            };
            let root = ExpectedIdentityRoot {
                original,
                sources: &self.source_root,
                cells: &self.cells,
                selector: Some(&self.base.k),
                start: &self.start,
                scope: OriginalTimeScope::Finite { end: &self.end },
            };
            let authorities = [
                &self.base.bounds,
                &self.base.cover,
                &self.base.wide_bounds,
                &self.base.subsets[0],
                &self.base.subsets[1],
            ];
            let selectors = [&self.selector, &self.zero_selector];
            let input = IdentityInventoryInput {
                root: &root,
                expected_children: &self.children,
                receipts: &self.receipts,
                nodes: &self.base.nodes,
                cover_authorities: &authorities,
                selector_authorities: &selectors,
                maps: &self.maps,
                rest_maps: &[],
                excluded_maps: &[],
            };
            control(self, &input)
        }
    }

    /// ´test:unit:lc-future-union-pending-outer-ray´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the two covered source cells and independent refusal cases share one original frame"
    )]
    fn pending_inventory_joins_complete_faces_to_its_child_tail() -> TestResult {
        let fixture = source_fixture()?;
        fixture.with_input(|fixture, input| {
            let start = PiAffine::rational(Rational::from_ratio(10, 1, &mut budget()?)?);
            let end = PiAffine::rational(Rational::from_ratio(1001, 100, &mut budget()?)?);
            let root = ExpectedIdentityRoot {
                start: &start,
                scope: OriginalTimeScope::Ray,
                ..*input.root
            };
            let input = IdentityInventoryInput {
                root: &root,
                ..*input
            };
            let wraps = [
                WrapRange {
                    first: Rational::from_ratio(1, 1, &mut budget()?)?,
                    last: Rational::from_ratio(3, 1, &mut budget()?)?,
                },
                WrapRange {
                    first: Rational::from_ratio(1, 1, &mut budget()?)?,
                    last: Rational::from_ratio(3, 1, &mut budget()?)?,
                },
            ];
            let cuts = [start.clone(), end.clone()];
            let finite = PieceWindow {
                start: &start,
                end: &end,
                cuts: &cuts,
                wraps: &wraps,
                max_copies: 6,
            };
            let tail = growth::check_outer_growth_tail(
                &fixture.base.cas,
                &fixture.children[0],
                &fixture.receipts[0],
                &end,
                &fixture.pi,
                &mut budget()?,
            )?;
            let checked = check_pending_outer_inventory_ray(
                &fixture.base.cas,
                &input,
                &finite,
                tail.clone(),
                &fixture.pi,
                &mut budget()?,
            )?;
            assert_eq!(checked.piece.inventory.dispositions.future, vec![1, 2]);
            assert_eq!(checked.piece.piece.strata.len(), 3);
            assert_eq!(checked.tail.child().handle(), fixture.receipts[0].handle());
            let no_selector_root = ExpectedIdentityRoot {
                selector: None,
                ..root
            };
            let mut no_selector_maps = fixture.maps.clone();
            no_selector_maps[1].selector_fact = 0;
            let no_selector_input = IdentityInventoryInput {
                root: &no_selector_root,
                selector_authorities: &[],
                maps: &no_selector_maps,
                ..input
            };
            assert!(
                check_identity_inventory(
                    &fixture.base.cas,
                    &no_selector_input,
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(
                    |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
                )
            );
            let (cell, branch) =
                select_tail_leaf(&input, &checked.piece.inventory, &tail, 0, &mut budget()?)?;
            assert_eq!(cell, &fixture.base.nodes[1].domain);
            assert_eq!(branch, [0, 0]);
            assert!(
                select_tail_leaf(&input, &checked.piece.inventory, &tail, 1, &mut budget()?,)
                    .is_err_and(|fault| fault.kind
                        == FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
            );

            let wrong_end = PiAffine::rational(Rational::from_ratio(1002, 100, &mut budget()?)?);
            let wrong_tail = growth::check_outer_growth_tail(
                &fixture.base.cas,
                &fixture.children[0],
                &fixture.receipts[0],
                &wrong_end,
                &fixture.pi,
                &mut budget()?,
            )?;
            assert!(
                check_pending_outer_inventory_ray(
                    &fixture.base.cas,
                    &input,
                    &finite,
                    wrong_tail,
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(
                    |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
                )
            );
            let other = source_fixture()?;
            let foreign_tail = growth::check_outer_growth_tail(
                &other.base.cas,
                &other.children[0],
                &other.receipts[0],
                &end,
                &other.pi,
                &mut budget()?,
            )?;
            assert!(
                check_pending_outer_inventory_ray(
                    &fixture.base.cas,
                    &input,
                    &finite,
                    foreign_tail,
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(
                    |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
                )
            );
            let wrong_bridges = [
                fixture.receipts[0].handle().clone(),
                fixture.receipts[1].handle().clone(),
            ];
            assert!(
                check_forward_original_ray(
                    &fixture.base.cas,
                    &input,
                    &finite,
                    tail.clone(),
                    &[],
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(
                    |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
                )
            );
            assert!(
                check_forward_original_ray(
                    &fixture.base.cas,
                    &input,
                    &finite,
                    tail.clone(),
                    &wrong_bridges,
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(|fault| fault.kind == FaultKind::Invalid(InvalidCode::Reference))
            );
            let lifted_window = window::check_outer_full_window(
                &fixture.base.cas,
                &RayPieceInput {
                    expected: &fixture.children[..1],
                    children: &fixture.receipts[..1],
                    wraps: &wraps[..1],
                    start: &start,
                    end: &end,
                    cuts: &cuts,
                    max_copies: 3,
                },
                &fixture.pi,
                &mut budget()?,
            )?;
            assert!(
                check_physical_full_original_ray(
                    &fixture.base.cas,
                    &input,
                    &finite,
                    tail.clone(),
                    &wrong_bridges,
                    0,
                    wrong_bridges[0].clone(),
                    lifted_window,
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(|fault| fault.kind == FaultKind::Invalid(InvalidCode::Reference))
            );
            Ok(())
        })
    }

    /// ´test:unit:lc-future-union-selector-product´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the selector control keeps correlated, foreign and derived original frames distinct"
    )]
    fn selector_product_respects_original_questions() -> TestResult {
        let fixture = fixture()?;
        let Fixture {
            cas,
            context,
            domain,
            k,
            zero_expression,
            foreign_expression,
            nodes,
            ..
        } = fixture;
        let question = Question {
            context,
            variables: vec![k.clone()],
            constraints: Vec::new(),
            predicates: Vec::new(),
            denominators: Vec::new(),
            queries: Vec::new(),
            solve_problem: None,
            solve_domain: None,
        };
        let original = Original {
            question: &question,
            domain: &domain,
            rest: None,
            child_count: 2,
        };
        check_selector_product(&cas, &original, &nodes, &k, &mut budget()?)?;
        let correlated_question = Question {
            constraints: vec![zero_expression.clone(), zero_expression.clone()],
            predicates: vec![zero_expression.clone(), zero_expression.clone()],
            ..question.clone()
        };
        let correlated_original = Original {
            question: &correlated_question,
            ..original
        };
        let correlated_nodes: Vec<_> = nodes
            .iter()
            .cloned()
            .map(|mut node| {
                node.constraints = vec![zero_expression.clone(), zero_expression.clone()];
                node
            })
            .collect();
        check_selector_product(
            &cas,
            &correlated_original,
            &correlated_nodes,
            &k,
            &mut budget()?,
        )?;
        let foreign_question = Question {
            constraints: vec![foreign_expression.clone()],
            predicates: vec![foreign_expression.clone()],
            ..question.clone()
        };
        let foreign_original = Original {
            question: &foreign_question,
            ..original
        };
        let foreign_nodes: Vec<_> = nodes
            .iter()
            .cloned()
            .map(|mut node| {
                node.constraints = vec![foreign_expression.clone()];
                node
            })
            .collect();
        let foreign =
            check_selector_product(&cas, &foreign_original, &foreign_nodes, &k, &mut budget()?)
                .expect_err("an original predicate on an unbound key has no source map");
        assert_eq!(
            foreign.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let queried_question = Question {
            queries: vec![k.clone(), k.clone()],
            ..question.clone()
        };
        authenticate_original_question(&cas, &queried_question, &mut budget()?)?;
        let queried_original = Original {
            question: &queried_question,
            ..original
        };
        check_selector_product(&cas, &queried_original, &nodes, &k, &mut budget()?)?;
        let derived_question = Question {
            queries: vec![k.clone(), zero_expression],
            ..question.clone()
        };
        let derived_original = Original {
            question: &derived_question,
            ..original
        };
        let queried = check_selector_product(&cas, &derived_original, &nodes, &k, &mut budget()?)
            .expect_err("a derived query needs a checked original-to-child map");
        assert_eq!(
            queried.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-selector-region-walk-limits´
    #[test]
    fn selector_region_walk_visits_distinct_nodes_once() -> TestResult {
        let fixture = fixture()?;
        let question = Question {
            context: fixture.context.clone(),
            variables: vec![fixture.k.clone()],
            constraints: Vec::new(),
            predicates: Vec::new(),
            denominators: Vec::new(),
            queries: Vec::new(),
            solve_problem: None,
            solve_domain: None,
        };
        let original = Original {
            question: &question,
            domain: &fixture.domain,
            rest: None,
            child_count: 2,
        };
        let mut visit_limits = Limits::blind_cubic();
        visit_limits.proof_nodes = 8;
        check_selector_product(
            &fixture.cas,
            &original,
            &fixture.nodes,
            &fixture.k,
            &mut Budget::new(visit_limits)?,
        )?;
        let mut limits = Limits::blind_cubic();
        limits.staged_payload_bytes = 1536;
        check_selector_product(
            &fixture.cas,
            &original,
            &fixture.nodes,
            &fixture.k,
            &mut Budget::new(limits.clone())?,
        )?;
        limits.staged_payload_bytes = 1535;
        let short = check_selector_product(
            &fixture.cas,
            &original,
            &fixture.nodes,
            &fixture.k,
            &mut Budget::new(limits)?,
        )
        .expect_err("one byte below the four-region set ceiling");
        assert!(matches!(
            short.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        Ok(())
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the source control checks label and each distinct time-scope refusal"
    )]
    /// ´test:unit:lc-future-union-selector-label-time´
    fn selector_label_and_source_time_scope() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            let original = &input.root.original;
            let first = &fixture.children[0];
            let receipt = &fixture.receipts[0];
            let selector = &fixture.selector;
            check_source_selector(
                &fixture.base.cas,
                original,
                &fixture.base.nodes[1],
                &fixture.base.k,
                &fixture.base.minus_one,
                selector,
                &mut budget()?,
            )?;
            let mismatch = check_source_selector(
                &fixture.base.cas,
                original,
                &fixture.base.nodes[1],
                &fixture.base.k,
                &Rational::zero(),
                selector,
                &mut budget()?,
            )
            .expect_err("a source label must match the checked original cell");
            assert_eq!(
                mismatch.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let later_start = PiAffine::rational(Rational::from_ratio(1005, 1000, &mut budget()?)?);
            let mut later_root = first.clone();
            later_root.reference = Rational::from_ratio(1005, 1000, &mut budget()?)?;
            later_root.narrowed = true;
            let narrowed_edge = IdentitySourceInput {
                root: &later_root,
                expected_child: first,
                receipt,
                map: IdentitySourceMap {
                    original: 0,
                    child: 0,
                },
                start: &later_start,
            };
            assert_eq!(
                identity_source_lines(
                    &fixture.base.cas,
                    &narrowed_edge,
                    &fixture.pi,
                    &mut budget()?
                )?
                .len(),
                2
            );
            let mut implicit_root = later_root.clone();
            implicit_root.narrowed = false;
            let implicit = identity_source_lines(
                &fixture.base.cas,
                &IdentitySourceInput {
                    root: &implicit_root,
                    ..narrowed_edge
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("a later original reference requires explicit narrowing");
            assert_eq!(
                implicit.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let mut premature_root = first.clone();
            premature_root.reference = Rational::from_ratio(99, 100, &mut budget()?)?;
            let premature = identity_source_lines(
                &fixture.base.cas,
                &IdentitySourceInput {
                    root: &premature_root,
                    start: &fixture.start,
                    ..narrowed_edge
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("the root cannot begin before its authenticated child's safe window");
            assert_eq!(
                premature.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let early = identity_source_lines(
                &fixture.base.cas,
                &IdentitySourceInput {
                    start: &fixture.start,
                    ..narrowed_edge
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("an original ray beginning later cannot cover the requested time");
            assert_eq!(
                early.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            Ok(())
        })
    }

    #[test]
    /// ´test:unit:lc-future-union-source-attachment´
    fn source_cells_require_complete_child_attachment() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            let checked =
                check_identity_inventory(&fixture.base.cas, input, &fixture.pi, &mut budget()?)?;
            assert_eq!(checked.dispositions.future, [1, 2]);
            assert_eq!(checked.maps, fixture.maps);
            assert_eq!(checked.excluded_maps, Vec::new());
            let absent_child = [
                SourceCellMap {
                    child_branch: None,
                    ..fixture.maps[0].clone()
                },
                fixture.maps[1].clone(),
            ];
            let missing_branch = check_source_maps(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    maps: &absent_child,
                    ..*input
                },
                &checked.dispositions,
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("a future source cell needs a checked child branch");
            assert_eq!(
                missing_branch.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            check_complete_branches(
                input.expected_children,
                input.nodes,
                &checked.dispositions,
                |index| input.maps.get(index).and_then(|map| map.child_branch),
                &mut budget()?,
            )?;
            let wider_children = [fixture.source_root.clone(), fixture.children[1].clone()];
            let unattached = check_complete_branches(
                &wider_children,
                input.nodes,
                &checked.dispositions,
                |index| input.maps.get(index).and_then(|map| map.child_branch),
                &mut budget()?,
            )
            .expect_err("every child branch needs an attached original source cell");
            assert_eq!(
                unattached.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            Ok(())
        })
    }

    #[test]
    /// ´test:unit:lc-future-union-root-sources´
    fn source_cells_bind_independent_root_labels_and_fibres() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            check_identity_inventory(&fixture.base.cas, input, &fixture.pi, &mut budget()?)?;
            let wrong_cells = [
                ExpectedSourceCell {
                    label: Rational::zero(),
                    ..fixture.cells[0].clone()
                },
                ExpectedSourceCell {
                    label: fixture.base.minus_one.clone(),
                    ..fixture.cells[1].clone()
                },
            ];
            let wrong_root = ExpectedIdentityRoot {
                cells: &wrong_cells,
                ..*input.root
            };
            let bad_label = check_identity_inventory(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    root: &wrong_root,
                    ..*input
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("a checked cell must name its independent original source label");
            assert_eq!(
                bad_label.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let mut wrong_cell_branch = fixture.cells.clone();
            wrong_cell_branch[1].branch.id = 99;
            let wrong_branch_root = ExpectedIdentityRoot {
                cells: &wrong_cell_branch,
                ..*input.root
            };
            let bad_branch = check_identity_inventory(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    root: &wrong_branch_root,
                    ..*input
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("each source cell must match the independent root fibre");
            assert_eq!(
                bad_branch.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let mut extra_source = fixture.source_root.clone();
            let mut extra_branch = fixture.source_root.branches[0].clone();
            extra_branch.id = 2;
            extra_source.branches.push(extra_branch);
            let incomplete_root = ExpectedIdentityRoot {
                sources: &extra_source,
                ..*input.root
            };
            let missing = check_identity_inventory(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    root: &incomplete_root,
                    ..*input
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("every independently expected original source needs a mapped cell");
            assert_eq!(
                missing.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            Ok(())
        })
    }

    #[test]
    /// ´test:unit:lc-future-union-residual-occurrences´
    fn inventory_retains_residual_occurrences_and_queries() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            let question = input.root.original.question;
            let repeated = vec![
                fixture.base.zero_expression.clone(),
                fixture.base.zero_expression.clone(),
            ];
            let correlated_question = Question {
                constraints: repeated.clone(),
                predicates: repeated.clone(),
                ..question.clone()
            };
            let correlated_original = Original {
                question: &correlated_question,
                ..input.root.original
            };
            let correlated_nodes: Vec<_> = fixture
                .base
                .nodes
                .iter()
                .cloned()
                .map(|mut node| {
                    node.constraints = repeated.clone();
                    node
                })
                .collect();
            let residual_root = ExpectedIdentityRoot {
                original: correlated_original,
                ..*input.root
            };
            let residual = check_identity_inventory(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    root: &residual_root,
                    nodes: &correlated_nodes,
                    ..*input
                },
                &fixture.pi,
                &mut budget()?,
            )?;
            assert_eq!(residual.dispositions.future, [1, 2]);
            assert_eq!(residual.maps, fixture.maps);
            assert_eq!(residual.residual_constraints, repeated);
            assert_eq!(residual.residual_predicates, repeated);
            assert_eq!(residual.residual_denominators, Vec::new());
            let queried_question = Question {
                queries: vec![fixture.base.k.clone(), fixture.base.k.clone()],
                ..question.clone()
            };
            let queried_root = ExpectedIdentityRoot {
                original: Original {
                    question: &queried_question,
                    ..input.root.original
                },
                ..*input.root
            };
            let queried = check_identity_inventory(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    root: &queried_root,
                    ..*input
                },
                &fixture.pi,
                &mut budget()?,
            )?;
            assert_eq!(
                queried.recovered_queries,
                [fixture.base.k.clone(), fixture.base.k.clone()]
            );
            assert_eq!(queried.maps, fixture.maps);
            Ok(())
        })
    }

    #[test]
    /// ´test:unit:lc-future-union-gap-time-scope´
    fn inventory_time_scopes_gaps_to_original_window() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            let wraps = [
                WrapRange {
                    first: Rational::zero(),
                    last: Rational::zero(),
                },
                WrapRange {
                    first: Rational::zero(),
                    last: Rational::zero(),
                },
            ];
            let cuts = [fixture.start.clone(), fixture.end.clone()];
            let window = PieceWindow {
                wraps: &wraps,
                start: &fixture.start,
                end: &fixture.end,
                cuts: &cuts,
                max_copies: 2,
            };
            let piece = check_inventory_piece(
                &fixture.base.cas,
                input,
                &window,
                &fixture.pi,
                &mut budget()?,
            )?;
            assert_eq!(piece.inventory.dispositions.future, [1, 2]);
            assert_eq!(piece.inventory.maps, fixture.maps);
            assert_eq!(piece.piece.strata.len(), 3);
            assert_ne!(piece.piece.singleton_gaps, Vec::new());
            assert_eq!(
                piece.pending_gaps.len(),
                piece.piece.singleton_gaps.len() + piece.piece.open_gaps.len()
            );
            let later_end = PiAffine::rational(Rational::from_ratio(102, 100, &mut budget()?)?);
            let late_cuts = [fixture.end.clone(), later_end.clone()];
            let wrong_start = check_inventory_piece(
                &fixture.base.cas,
                input,
                &PieceWindow {
                    start: &fixture.end,
                    end: &later_end,
                    cuts: &late_cuts,
                    ..window
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("the inventory root fixes the requested original start");
            assert_eq!(
                wrong_start.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let wrong_end_cuts = [fixture.start.clone(), later_end.clone()];
            let wrong_end = check_inventory_piece(
                &fixture.base.cas,
                input,
                &PieceWindow {
                    end: &later_end,
                    cuts: &wrong_end_cuts,
                    ..window
                },
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("the inventory root fixes the requested original end");
            assert_eq!(
                wrong_end.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            Ok(())
        })
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the rest control checks admission, source ownership, and gap withholding"
    )]
    /// ´test:unit:lc-future-union-rest-source´
    fn rest_source_has_no_child_or_gap_exclusion() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            let mut rest = fixture.base.nodes.clone();
            rest[2].form = Form::Rest {
                predicate: fixture.base.zero_equality.clone(),
                authority: 5,
            };
            let rest_original = Original {
                rest: Some(&fixture.base.zero_equality),
                child_count: 1,
                ..input.root.original
            };
            let rest_root = ExpectedIdentityRoot {
                original: rest_original,
                ..*input.root
            };
            let rest_children = [fixture.children[0].clone()];
            let rest_receipts = [fixture.receipts[0].clone()];
            let rest_authorities = [
                &fixture.base.bounds,
                &fixture.base.cover,
                &fixture.base.wide_bounds,
                &fixture.base.subsets[0],
                &fixture.base.subsets[1],
                &fixture.zero_selector,
            ];
            let rest_maps = [fixture.maps[0].clone()];
            let rest_source_maps = [SourceCellMap {
                original: 1,
                selector_value: Rational::zero(),
                selector_fact: 1,
                child_branch: None,
            }];
            let rest_input = IdentityInventoryInput {
                root: &rest_root,
                expected_children: &rest_children,
                receipts: &rest_receipts,
                nodes: &rest,
                cover_authorities: &rest_authorities,
                selector_authorities: input.selector_authorities,
                maps: &rest_maps,
                rest_maps: &rest_source_maps,
                excluded_maps: &[],
            };
            let with_rest = check_identity_inventory(
                &fixture.base.cas,
                &rest_input,
                &fixture.pi,
                &mut budget()?,
            )?;
            assert_eq!(with_rest.dispositions.future, [1]);
            assert_eq!(with_rest.dispositions.rest, [2]);
            assert_eq!(with_rest.rest_maps, rest_source_maps);
            let invented_rest_child = [SourceCellMap {
                child_branch: Some(0),
                ..rest_source_maps[0].clone()
            }];
            let invented_branch = check_source_maps(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    rest_maps: &invented_rest_child,
                    ..rest_input
                },
                &with_rest.dispositions,
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("rest cannot acquire a future child branch");
            assert_eq!(
                invented_branch.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            check_source_maps(
                &fixture.base.cas,
                &rest_input,
                &with_rest.dispositions,
                &fixture.pi,
                &mut budget()?,
            )?;
            let wrong_rest_source = [SourceCellMap {
                original: 0,
                ..rest_source_maps[0].clone()
            }];
            let wrong_rest = check_source_maps(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    rest_maps: &wrong_rest_source,
                    ..rest_input
                },
                &with_rest.dispositions,
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("a rest leaf must retain its own original source label");
            assert_eq!(
                wrong_rest.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            let rest_wraps = [WrapRange {
                first: Rational::zero(),
                last: Rational::zero(),
            }];
            let cuts = [fixture.start.clone(), fixture.end.clone()];
            let rest_window = PieceWindow {
                wraps: &rest_wraps,
                start: &fixture.start,
                end: &fixture.end,
                cuts: &cuts,
                max_copies: 1,
            };
            let rest_piece = check_inventory_piece(
                &fixture.base.cas,
                &rest_input,
                &rest_window,
                &fixture.pi,
                &mut budget()?,
            )?;
            assert_eq!(rest_piece.pending_gaps, Vec::new());
            assert!(
                check_boundary_scope(&rest_piece, &mut budget()?)
                    .is_err_and(|fault| fault.kind
                        == FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
            );
            assert!(
                check_scoped_gap(&rest_piece, ScopedGapIndex::Singleton(0), &mut budget()?)
                    .is_err_and(|fault| fault.kind
                        == FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
            );
            assert!(
                check_original_outer_gap(
                    &fixture.base.cas,
                    &rest_input,
                    &rest_window,
                    &[],
                    ScopedGapIndex::Singleton(0),
                    &fixture.pi,
                    &mut budget()?,
                )
                .is_err_and(
                    |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
                )
            );
            Ok(())
        })
    }

    /// ´test:unit:lc-future-union-excluded-source-map´
    #[test]
    fn excluded_source_map_has_no_child() -> TestResult {
        let source = source_fixture()?;
        source.with_input(|fixture, input| {
            let checked =
                check_identity_inventory(&fixture.base.cas, input, &fixture.pi, &mut budget()?)?;
            assert_eq!(checked.dispositions.future, [1, 2]);
            // The cover checker separately authenticates the Empty disposition.
            // This isolates the source map after that disposition is supplied.
            let mut nodes = fixture.base.nodes.clone();
            nodes[2].form = Form::Excluded { authority: 0 };
            let mut dispositions = checked.dispositions;
            dispositions.future.pop();
            dispositions.excluded.push(2);
            let future_maps = [fixture.maps[0].clone()];
            let excluded = [SourceCellMap {
                child_branch: None,
                ..fixture.maps[1].clone()
            }];
            let mapped = IdentityInventoryInput {
                nodes: &nodes,
                maps: &future_maps,
                excluded_maps: &excluded,
                ..*input
            };
            check_source_maps(
                &fixture.base.cas,
                &mapped,
                &dispositions,
                &fixture.pi,
                &mut budget()?,
            )?;
            let child_claim = [fixture.maps[1].clone()];
            let refusal = check_source_maps(
                &fixture.base.cas,
                &IdentityInventoryInput {
                    excluded_maps: &child_claim,
                    ..mapped
                },
                &dispositions,
                &fixture.pi,
                &mut budget()?,
            )
            .expect_err("an excluded source cannot name a child");
            assert_eq!(
                refusal.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
            );
            Ok(())
        })
    }
}
