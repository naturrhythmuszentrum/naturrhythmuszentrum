// SPDX-License-Identifier: AGPL-3.0-only
//! Pending original-source inventory over independently checked future rays.

use super::faces::{
    EndpointLine, PieceFaces, PieceWindow, checked_lines_piece, copy_coefficient, invalid,
};
use super::{AT, IdentitySourceMap, authenticated_ray_lines, check_source_identity, cover};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{AmbientDomain, RegionExpr};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_ray::{FutureRayBranch, FutureRayRequest};
use crate::enclosure::lc_joint::{Question, authenticate_original_expression};
use crate::graph::{CheckedFutureRay, Vertex};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::pi_bounds::CheckedPiBounds;
use crate::proof_model::{Statement, VerifiedWitness};
use crate::{Cas, Fault, Handle, Rational};
use cover::{Form, Node, Original, theorem};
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
    /// Integer selector bound by every mapped future cell.
    selector: &'a Handle,
    /// Independently expected beginning of the original time question.
    start: &'a PiAffine,
    /// Independently expected end of the finite original time question.
    end: &'a PiAffine,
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

/// Checked finite identity inventory, with every original disposition kept.
/// This remains a private result until the distinct receipt authenticates its
/// requested time and angular proof.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the union receipt will retain these checked dispositions"
    )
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

/// A checked identity inventory and its original-time angular strata.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the union receipt will retain the scoped inventory"
    )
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
    check_selector_product(
        cas,
        &input.root.original,
        input.nodes,
        input.root.selector,
        budget,
    )?;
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
    check_complete_child_branches(input, &pending, budget)?;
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
            let fact = input
                .selector_authorities
                .get(map.selector_fact as usize)
                .ok_or_else(invalid)?;
            if input
                .root
                .cells
                .get(map.original as usize)
                .map(|cell| &cell.label)
                != Some(&map.selector_value)
            {
                return Err(invalid());
            }
            check_source_selector(
                cas,
                &input.root.original,
                node,
                input.root.selector,
                &map.selector_value,
                fact,
                budget,
            )?;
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
fn check_complete_child_branches(
    input: &IdentityInventoryInput<'_>,
    pending: &cover::Pending,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let branches = input
        .expected_children
        .iter()
        .try_fold(0_u64, |total, child| {
            total
                .checked_add(child.branches.len() as u64)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedEdges, AT))
        })?;
    budget.check(BudgetKind::StagedEdges, branches, AT)?;
    let comparisons = branches
        .checked_mul(input.maps.len() as u64)
        .and_then(|value| value.checked_add(branches))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(comparisons, AT)?;
    for (child_index, child) in input.expected_children.iter().enumerate() {
        for branch_index in 0..child.branches.len() {
            let branch_index = u32::try_from(branch_index).map_err(|_| invalid())?;
            let attached = pending.future.iter().zip(input.maps).any(|(node, map)| {
                input.nodes.get(*node as usize).is_some_and(|entry| {
                    matches!(
                        &entry.form,
                        cover::Form::Future { child } if *child as usize == child_index
                    ) && map.child_branch == Some(branch_index)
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
    if window.start != input.root.start || window.end != input.root.end {
        return Err(invalid());
    }
    let inventory = check_identity_inventory(cas, input, pi, budget)?;
    let piece = checked_lines_piece(&inventory.lines, window, pi, budget)?;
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
    let Vertex::Condition(equality) = cas.state.node(cas.checked(&predicate, budget)?, budget)?
    else {
        return Err(invalid());
    };
    if equality.kind != PredicateKind::Equal
        || equality.arguments.len() != 2
        || equality.arguments[0] != selector.logical_id()
    {
        return Err(invalid());
    }
    let literal = cas.handle(equality.arguments[1]);
    if crate::integer::literal(cas, &literal, budget)?.as_ref() != Some(value) {
        return Err(invalid());
    }
    Ok(())
}

/// Prove the first identity-source outer product. The graph root binds only
/// its Integer selector; predicates and denominators remain original
/// residuals, so this check grants no inverse or physical lifting strength.
/// The complete native fibre is independently supplied.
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
    if !independent_graph_scope || selector_expr.sort != Sort::Value(AtomicSort::Integer) {
        return Err(invalid());
    }
    for predicate in &question.predicates {
        authenticate_original_expression(cas, question, predicate, budget)?;
    }
    for denominator in &question.denominators {
        authenticate_original_expression(cas, question, denominator, budget)?;
    }
    if let Some(rest) = original.rest {
        check_selector_predicate(cas, question, rest, budget)?;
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
        let AmbientDomain::Integer(region_key) = &region.ambient else {
            return Err(invalid());
        };
        budget.work(
            (key.len() as u64)
                .checked_add(region_key.len() as u64)
                .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
            AT,
        )?;
        if region.lies_over.is_some() || !region.scope.is_empty() || region_key != key {
            return Err(invalid());
        }
        match &region.expression {
            RegionExpr::Ambient | RegionExpr::Empty => {}
            RegionExpr::GuardTrue { base, predicate }
            | RegionExpr::GuardFalse { base, predicate } => {
                check_selector_predicate(cas, question, &cas.handle(*predicate), budget)?;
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
    predicate: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let node = cas.state.node(cas.checked(predicate, budget)?, budget)?;
    let Vertex::Condition(condition) = node else {
        return Err(invalid());
    };
    budget.work(condition.arguments.len() as u64 + 1, AT)?;
    for argument in &condition.arguments {
        authenticate_original_expression(cas, question, &cas.handle(*argument), budget)?;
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
    use super::super::{IdentitySourceInput, identity_source_lines};
    use super::*;
    use crate::budget::Limits;
    use crate::enclosure::lc_future_ray::{FutureRaySource, future_ray_test_request};
    use crate::enclosure::lc_joint::{Question, authenticate_original_question};
    use crate::proof_model::{ApplicationDraft, Certificate, Statement};
    use crate::rule::Primitive;
    use crate::testing::common::TestResult;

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
                selector: &self.base.k,
                start: &self.start,
                end: &self.end,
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
            check_complete_child_branches(input, &checked.dispositions, &mut budget()?)?;
            let wider_children = [fixture.source_root.clone(), fixture.children[1].clone()];
            let unattached = check_complete_child_branches(
                &IdentityInventoryInput {
                    expected_children: &wider_children,
                    ..*input
                },
                &checked.dispositions,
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
