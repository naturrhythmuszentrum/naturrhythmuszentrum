// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded cover shapes beside the canonical typed dependency table.

use super::{AT, cover, faces::invalid, inventory};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_ray::{FutureRayRequest, FutureRaySource};
use crate::enclosure::lc_joint::Question;
use crate::encoding::Encoder;
use crate::proof_model::VerifiedWitness;
use crate::wire_read::Reader;
use crate::{Cas, Fault, Handle, InvalidCode, Rational};
use std::mem::size_of;

/// Visit semantic handles in the same order used by cover shape decoding.
fn handles(nodes: &[cover::Node], mut visit: impl FnMut(&Handle)) {
    for node in nodes {
        visit(&node.domain);
        for binder in &node.binders {
            visit(binder);
        }
        for constraint in &node.constraints {
            visit(constraint);
        }
        match &node.form {
            cover::Form::Identity(edge) => visit(&edge.cell),
            cover::Form::Split { edges, .. } => {
                for edge in edges {
                    visit(&edge.cell);
                }
            }
            cover::Form::IntegerCells { binder, edges, .. } => {
                visit(binder);
                for edge in edges {
                    visit(&edge.cell);
                }
            }
            cover::Form::Rest { predicate, .. } => visit(predicate),
            cover::Form::Excluded { .. } | cover::Form::Future { .. } => {}
        }
    }
}

/// Typed object roots corresponding to one cover transcript's handle visits.
pub(super) fn object_roots(
    nodes: &[cover::Node],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let mut count = 0_usize;
    handles(nodes, |_| count = count.saturating_add(1));
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (count as u64)
            .checked_mul(size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(count as u64, AT)?;
    let mut roots = Vec::new();
    roots
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    handles(nodes, |handle| roots.push(handle.clone()));
    Ok(roots)
}

/// Encode one edge's shape; its cell is in the ordered typed object roots.
fn edge(value: &cover::Edge, out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.count(value.target as usize)?;
    for optional in [value.within_parent, value.into_target] {
        out.byte(u8::from(optional.is_some()))?;
        if let Some(index) = optional {
            out.count(index as usize)?;
        }
    }
    Ok(())
}

/// Encode only bounded cover structure; graph handles use typed roots once.
pub(super) fn encode_cover(nodes: &[cover::Node], budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLFC01")?;
    out.count(nodes.len())?;
    for node in nodes {
        out.count(node.binders.len())?;
        out.count(node.constraints.len())?;
        match &node.form {
            cover::Form::Identity(value) => {
                out.byte(0)?;
                edge(value, &mut out)?;
            }
            cover::Form::Split {
                authority,
                disjoint,
                edges,
            } => {
                out.byte(1)?;
                out.count(*authority as usize)?;
                out.byte(u8::from(disjoint.is_some()))?;
                if let Some(index) = disjoint {
                    out.count(*index as usize)?;
                }
                for value in edges {
                    edge(value, &mut out)?;
                }
            }
            cover::Form::IntegerCells {
                lower,
                upper,
                bounds,
                cover,
                edges,
                ..
            } => {
                out.byte(2)?;
                out.number(lower)?;
                out.number(upper)?;
                out.count(*bounds as usize)?;
                out.count(*cover as usize)?;
                out.count(edges.len())?;
                for value in edges {
                    edge(value, &mut out)?;
                }
            }
            cover::Form::Excluded { authority } => {
                out.byte(3)?;
                out.count(*authority as usize)?;
            }
            cover::Form::Rest { authority, .. } => {
                out.byte(4)?;
                out.count(*authority as usize)?;
            }
            cover::Form::Future { child } => {
                out.byte(5)?;
                out.count(*child as usize)?;
            }
        }
    }
    Ok(out.finish())
}

/// Consume the next typed semantic object in the cover's fixed visit order.
fn next(objects: &[Handle], position: &mut usize) -> Result<Handle, Fault> {
    let value = objects.get(*position).ok_or_else(invalid)?;
    *position = position.checked_add(1).ok_or_else(invalid)?;
    Ok(value.clone())
}

/// Decode one edge with its separately typed cell reference.
fn read_edge(
    reader: &mut Reader<'_, '_>,
    objects: &[Handle],
    position: &mut usize,
) -> Result<cover::Edge, Fault> {
    let target = reader.index()?;
    let within_parent = if reader.boolean()? {
        Some(reader.index()?)
    } else {
        None
    };
    let into_target = if reader.boolean()? {
        Some(reader.index()?)
    } else {
        None
    };
    Ok(cover::Edge {
        cell: next(objects, position)?,
        target,
        within_parent,
        into_target,
    })
}

/// Decode the complete bounded cover and refuse unused graph references.
#[expect(
    clippy::too_many_lines,
    reason = "the five closed cover forms share one ordered object cursor"
)]
pub(super) fn decode_cover(
    bytes: &[u8],
    objects: &[Handle],
    budget: &mut Budget,
) -> Result<Vec<cover::Node>, Fault> {
    let mut reader = Reader::new(bytes, budget)?;
    if reader.take(8)? != b"NRZLFC01" {
        return Err(invalid());
    }
    let count = reader.count(
        BudgetKind::StagedVertices,
        13,
        size_of::<cover::Node>() as u64,
    )?;
    let mut nodes = Vec::new();
    nodes
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut position = 0;
    for _ in 0..count {
        let domain = next(objects, &mut position)?;
        let binder_count =
            reader.count(BudgetKind::MatrixEntries, 0, size_of::<Handle>() as u64)?;
        let constraint_count =
            reader.count(BudgetKind::MatrixEntries, 0, size_of::<Handle>() as u64)?;
        let mut binders = Vec::new();
        binders
            .try_reserve_exact(binder_count)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..binder_count {
            binders.push(next(objects, &mut position)?);
        }
        let mut constraints = Vec::new();
        constraints
            .try_reserve_exact(constraint_count)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..constraint_count {
            constraints.push(next(objects, &mut position)?);
        }
        let form = match reader.byte()? {
            0 => cover::Form::Identity(read_edge(&mut reader, objects, &mut position)?),
            1 => {
                let authority = reader.index()?;
                let disjoint = if reader.boolean()? {
                    Some(reader.index()?)
                } else {
                    None
                };
                cover::Form::Split {
                    authority,
                    disjoint,
                    edges: [
                        read_edge(&mut reader, objects, &mut position)?,
                        read_edge(&mut reader, objects, &mut position)?,
                    ],
                }
            }
            2 => {
                let binder = next(objects, &mut position)?;
                let lower = reader.rational()?;
                let upper = reader.rational()?;
                let bounds = reader.index()?;
                let cover = reader.index()?;
                let edge_count = reader.count(
                    BudgetKind::StagedVertices,
                    6,
                    size_of::<cover::Edge>() as u64,
                )?;
                let mut edges = Vec::new();
                edges
                    .try_reserve_exact(edge_count)
                    .map_err(|_| Fault::allocation(AT))?;
                for _ in 0..edge_count {
                    edges.push(read_edge(&mut reader, objects, &mut position)?);
                }
                cover::Form::IntegerCells {
                    binder,
                    lower,
                    upper,
                    bounds,
                    cover,
                    edges,
                }
            }
            3 => cover::Form::Excluded {
                authority: reader.index()?,
            },
            4 => cover::Form::Rest {
                predicate: next(objects, &mut position)?,
                authority: reader.index()?,
            },
            5 => cover::Form::Future {
                child: reader.index()?,
            },
            _ => return Err(invalid()),
        };
        nodes.push(cover::Node {
            domain,
            binders,
            constraints,
            form,
        });
    }
    reader.finished()?;
    if position != objects.len() {
        return Err(invalid());
    }
    Ok(nodes)
}

/// Independently expected inventory statement for portable replay.
#[derive(Clone, Copy)]
pub(crate) struct ExpectedInventory<'a> {
    /// Complete original graph question.
    pub(super) question: &'a Question,
    /// Original source request before child clipping.
    pub(super) sources: &'a FutureRayRequest,
    /// Original guarded domain.
    pub(super) domain: &'a Handle,
    /// Optional explicit original rest predicate.
    pub(super) rest: Option<&'a Handle>,
    /// Original Integer selector coordinate.
    pub(super) selector: &'a Handle,
    /// Complete child statements in declaration order.
    pub(super) children: &'a [FutureRayRequest],
    /// Complete typed map claims in future-leaf traversal order.
    pub(super) bridges: &'a [crate::wire_build::UnionBridgeClaim],
    /// Expected selector values for those leaves.
    pub(super) values: &'a [Rational],
    /// Original-to-child branch references.
    pub(super) branches: &'a [[u32; 2]],
    /// First requested original time.
    pub(super) start: &'a PiAffine,
}

/// Producer evidence for the same independently supplied inventory statement.
pub(crate) struct CandidateInventory<'a> {
    /// Canonical common source and child dependency record.
    pub(super) root: crate::wire_build::UnionRootClosure,
    /// Ordered typed pending bridge records.
    pub(super) bridges: &'a [crate::wire_build::UnionBridgeClosure],
    /// Complete original cover derivation.
    pub(super) nodes: &'a [cover::Node],
    /// Ordered checked proofs cited by the cover.
    pub(super) cover_authorities: &'a [&'a VerifiedWitness],
    /// Selector facts in future-leaf traversal order.
    pub(super) selector_facts: &'a [&'a VerifiedWitness],
    /// Independently expected inventory claim.
    pub(super) expected: ExpectedInventory<'a>,
}

/// Checked inventory and the graph dependencies it authenticated on replay.
pub(super) struct ReplayedInventory {
    /// Authenticated child receipts in declaration order.
    pub(super) children: Vec<crate::graph::CheckedFutureRay>,
    /// Authenticated map dependencies in leaf order.
    pub(super) bridges: Vec<Handle>,
    /// Checked cover nodes retained for the physical composition call.
    pub(super) nodes: Vec<cover::Node>,
    /// One already authenticated inventory and endpoint-line view.
    pub(super) checked: inventory::CheckedLeafBridgeInventory,
}

/// Export one canonical shared dependency table and bounded cover shape.
pub(super) fn encode_inventory(
    cas: &Cas,
    candidate: &CandidateInventory<'_>,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    if candidate.root.question != *candidate.expected.question
        || candidate.bridges.len() != candidate.expected.bridges.len()
        || candidate
            .bridges
            .iter()
            .zip(candidate.expected.bridges)
            .any(|(bridge, expected)| {
                bridge.claim != *expected || bridge.claim.start != *candidate.expected.start
            })
    {
        return Err(invalid());
    }
    let mut roots = Vec::new();
    roots.push(crate::wire_build::Entity::UnionRoot(std::sync::Arc::new(
        candidate.root.clone(),
    )));
    for bridge in candidate.bridges {
        roots.push(crate::wire_build::Entity::UnionBridge(Box::new(
            bridge.clone(),
        )));
    }
    for witness in candidate
        .cover_authorities
        .iter()
        .chain(candidate.selector_facts)
    {
        roots.push(crate::wire_build::Entity::Object(
            cas.checked(witness.proof(), budget)?,
        ));
    }
    for handle in [candidate.expected.domain, candidate.expected.selector]
        .into_iter()
        .chain(candidate.expected.rest)
    {
        roots.push(crate::wire_build::Entity::Object(
            cas.checked(handle, budget)?,
        ));
    }
    for handle in object_roots(candidate.nodes, budget)? {
        roots.push(crate::wire_build::Entity::Object(
            cas.checked(&handle, budget)?,
        ));
    }
    let (records, indices, rules, _) = crate::wire_build::indexed_roots(cas, roots, budget)?;
    let dependencies = crate::wire_build::envelope_roots(records, &indices, &rules, budget)?;
    let cover = encode_cover(candidate.nodes, budget)?;
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLFU01")?;
    out.count(dependencies.len())?;
    out.raw(&dependencies)?;
    out.count(cover.len())?;
    out.raw(&cover)?;
    out.count(candidate.cover_authorities.len())?;
    out.count(candidate.selector_facts.len())?;
    out.byte(u8::from(candidate.expected.rest.is_some()))?;
    out.count(candidate.expected.values.len())?;
    for value in candidate.expected.values {
        out.number(value)?;
    }
    out.count(candidate.expected.branches.len())?;
    for pair in candidate.expected.branches {
        out.count(pair[0] as usize)?;
        out.count(pair[1] as usize)?;
    }
    out.number(&candidate.expected.start.base)?;
    out.number(&candidate.expected.start.pi)?;
    Ok(out.finish())
}

/// Replay the shared closure and check every original future leaf atomically.
pub(super) fn replay_inventory(
    cas: &mut Cas,
    expected: &ExpectedInventory<'_>,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<ReplayedInventory, Fault> {
    cas.transaction(budget, |cas, budget| {
        replay_inventory_inner(cas, expected, bytes, budget)
    })
}

/// The transaction publishes no partial child, bridge or inventory on refusal.
#[expect(
    clippy::too_many_lines,
    reason = "each original claim field is compared before inventory admission"
)]
fn replay_inventory_inner(
    cas: &mut Cas,
    expected: &ExpectedInventory<'_>,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<ReplayedInventory, Fault> {
    let mut reader = Reader::new(bytes, budget)?;
    if reader.take(8)? != b"NRZLFU01" {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let length = reader.count(BudgetKind::WitnessBytes, 1, 0)?;
    let dependencies = reader.take(length)?;
    let decoded = crate::wire_decode::inspect_union_dependencies(cas, dependencies, reader.budget)?;
    let length = reader.count(BudgetKind::WitnessBytes, 1, 0)?;
    let cover_bytes = reader.take(length)?;
    let authority_count = reader.count(BudgetKind::ProofNodes, 0, 0)?;
    let selector_count = reader.count(BudgetKind::ProofNodes, 0, 0)?;
    let has_rest = reader.boolean()?;
    let value_count = reader.count(BudgetKind::MatrixEntries, 9, size_of::<Rational>() as u64)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(value_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..value_count {
        values.push(reader.rational()?);
    }
    let branch_count = reader.count(BudgetKind::MatrixEntries, 8, 8)?;
    let mut branches = Vec::new();
    branches
        .try_reserve_exact(branch_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..branch_count {
        branches.push([reader.index()?, reader.index()?]);
    }
    let start = PiAffine {
        base: reader.rational()?,
        pi: reader.rational()?,
    };
    reader.finished()?;
    if decoded.root.closure.question != *expected.question
        || decoded.root.sources != *expected.sources
        || decoded.bridges.len() != expected.bridges.len()
        || decoded
            .bridges
            .iter()
            .zip(expected.bridges)
            .any(|(bridge, claim)| bridge.claim != *claim || bridge.claim.start != start)
        || values != expected.values
        || branches != expected.branches
        || start != *expected.start
        || has_rest != expected.rest.is_some()
        || decoded.proofs.len() != authority_count.saturating_add(selector_count)
    {
        return Err(invalid());
    }
    let objects = &decoded.objects;
    if objects.len() < 2 + usize::from(has_rest)
        || objects[0] != *expected.domain
        || objects[1] != *expected.selector
    {
        return Err(invalid());
    }
    let cover_offset = 2 + usize::from(has_rest);
    if has_rest && Some(&objects[2]) != expected.rest {
        return Err(invalid());
    }
    let nodes = decode_cover(cover_bytes, &objects[cover_offset..], budget)?;
    let mut receipts = Vec::new();
    if decoded.root.closure.children.len() != expected.children.len() {
        return Err(invalid());
    }
    receipts
        .try_reserve_exact(expected.children.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (id, expected_child) in decoded.root.closure.children.iter().zip(expected.children) {
        let checked = cas.checked_future_ray_from_handle(&cas.handle(*id), budget)?;
        let (_, request, _, _) = cas.checked_future_ray(&checked, budget)?;
        if request != expected_child {
            return Err(invalid());
        }
        receipts.push(checked);
    }
    let mut bridge_handles = Vec::new();
    for bridge in &decoded.bridges {
        let checked = crate::enclosure::lc_future_fibre_map::replay_decoded_union_bridge(
            cas, bridge, budget,
        )?;
        bridge_handles.push(checked.judgment().clone());
    }
    let mut authorities = Vec::new();
    for proof in &decoded.proofs {
        authorities.push(crate::wire_decode::checked_proof_witness(
            cas,
            proof.clone(),
            budget,
        )?);
    }
    let (cover_authorities, selector_authorities) = authorities.split_at(authority_count);
    let cover_refs: Vec<_> = cover_authorities.iter().collect();
    let selector_refs: Vec<_> = selector_authorities.iter().collect();
    let original = cover::Original {
        question: expected.question,
        domain: expected.domain,
        rest: expected.rest,
        child_count: expected.children.len(),
    };
    let input = inventory::LeafBridgeInventoryInput {
        original,
        sources: expected.sources,
        start: &start,
        nodes: &nodes,
        cover_authorities: &cover_refs,
        selector: expected.selector,
        selector_values: &values,
        selector_facts: &selector_refs,
        expected_children: expected.children,
        receipts: &receipts,
        bridges: &bridge_handles,
        branches: &branches,
    };
    let first = expected.children.first().ok_or_else(invalid)?;
    let source = &first.branches.first().ok_or_else(invalid)?.source;
    let certificate = match source {
        FutureRaySource::Timing(request, _) => &request.pi,
        FutureRaySource::ClockPhase(request, _) => &request.pi,
        FutureRaySource::TimingClockPhase(request, _) => &request.pi,
    };
    let pi = certificate.check(budget)?;
    let checked = inventory::check_leaf_bridge_lines(cas, &input, &start, &pi, budget)?;
    Ok(ReplayedInventory {
        children: receipts,
        bridges: bridge_handles,
        nodes,
        checked,
    })
}
