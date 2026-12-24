// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical Kahn ordering of the reachable typed witness dependency DAG.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::Layer;
use crate::encoding::Encoder;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, size};
use crate::proof_model::{GuardedObligation, Judgment};
use crate::rule::Primitive;
use crate::wire_read::invalid;

/// Canonical DAG resource location.
const AT: Location = Location::new("typed witness DAG");

/// Local identities are used only for dependency lookup, never for wire ordering.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) enum Key {
    /// One store-local checked cell, independent of canonical structural order.
    Local(crate::local_cell::CellId),
    /// Synthetic statement of one local derivative cell.
    LocalStatement(crate::local_cell::CellId),
    /// Synthetic predicate over one local expression cell.
    LocalPredicate(crate::local_cell::CellId, crate::conditions::GuardKind),
    /// Complete local guarded tuple.
    LocalGuard(
        crate::local_cell::CellId,
        crate::conditions::GuardKind,
        LogicalId,
        LogicalId,
    ),
    /// Complete local theorem.
    LocalConclusion(crate::local_cell::CellId),
    /// Complete series statement and its qualified condition closure.
    SeriesStatement(LogicalId),
    /// Checked finite certificate with ordered mixed proof dependencies.
    SeriesCertificate(LogicalId),
    /// A semantic object or proof application.
    Object(LogicalId),
    /// Complete local guarded tuple.
    Guard(Vec<u8>),
    /// Complete statement and context, excluding residuals.
    Statement(Vec<u8>),
    /// A theorem with its reconstructed conditions.
    Conclusion(Vec<u8>),
    /// One union root scope and its ordered child certificate bindings.
    UnionRoot(Vec<u8>),
    /// One pending bridge tied to a shared union root and ordered graph paths.
    UnionBridge(Vec<u8>),
}

/// Reachable graph objects and synthetic theorem records.
#[derive(Clone, Debug)]
pub(crate) enum Entity {
    /// Immutable graph-owned local expression or derivative proof.
    Local(Box<crate::local_cell::LocalHandle>),
    /// Statement of a local derivative proof.
    LocalStatement(Box<crate::local_cell::LocalHandle>),
    /// Predicate over a checked local expression.
    LocalPredicate(Box<crate::local_cell::LocalGuard>),
    /// Complete local guarded tuple.
    LocalGuard(Box<crate::local_cell::LocalGuard>),
    /// Local checked conclusion with budgeted materialized conditions.
    LocalConclusion(Box<crate::local_cell::LocalConclusion>),
    /// Complete series statement and its qualified condition closure.
    SeriesStatement(LogicalId),
    /// Checked finite certificate with ordered mixed proof dependencies.
    SeriesCertificate(LogicalId),
    /// An admitted syntax/context object, or a proof naming an application.
    Object(LogicalId),
    /// A guarded predicate including its home and precise domain.
    Guard(Box<GuardedObligation>),
    /// A typed statement with its context and mathematical layer.
    Statement(Box<Judgment>),
    /// A theorem with its reconstructed conditions.
    Conclusion(Box<Conclusion>),
    /// Shared source scope and checked child references for a union root.
    UnionRoot(std::sync::Arc<UnionRootClosure>),
    /// A union-owned bridge whose graph paths require receiving-store replay.
    UnionBridge(Box<UnionBridgeClosure>),
}

/// Canonical inputs of one shared union root record.
#[derive(Clone, Debug)]
pub(crate) struct UnionRootClosure {
    /// Complete independently expected graph question shared by every bridge.
    pub(crate) question: crate::enclosure::lc_joint::Question,
    /// Original source request scope encoded once.
    pub(crate) scope: Vec<u8>,
    /// Ordered two-variant root certificate binding table.
    pub(crate) bindings: Vec<u8>,
    /// Already checked child judgments in their expected order.
    pub(crate) children: Vec<LogicalId>,
}

/// A pending bridge with typed dependency edges, not an accepted judgment.
#[derive(Clone, Debug)]
pub(crate) struct UnionBridgeClosure {
    /// The common root record, deduplicated by canonical dependency ordering.
    pub(crate) root: std::sync::Arc<UnionRootClosure>,
    /// Checked child position within that root's ordered child list.
    pub(crate) child: u32,
    /// Complete independently comparable attachment statement.
    pub(crate) claim: UnionBridgeClaim,
    /// Existing direction transcript; its version and path shape remain intact.
    pub(crate) transcript: Vec<u8>,
    /// Exact graph objects and proof roots in transcript key order.
    pub(crate) paths: Vec<LogicalId>,
}

/// Attachment fields whose values must match the caller's independent claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct UnionBridgeClaim {
    /// Exact original leaf domain.
    pub(crate) cell: crate::Handle,
    /// Original future time coordinate.
    pub(crate) future_time: crate::Handle,
    /// Physical and observation coordinates in declared roles.
    pub(crate) coordinates: UnionBridgeCoordinates,
    /// Original role positions.
    pub(crate) roles: Vec<u32>,
    /// Original constraint occurrence positions.
    pub(crate) occurrences: Vec<[u32; 2]>,
    /// Leaf-bound turn occurrence and guard ordinal pairs.
    pub(crate) leaf_guards: Vec<[u32; 2]>,
    /// Checked initial restriction associations.
    pub(crate) restrictions: Vec<UnionInitialRestriction>,
    /// Root and checked child branch positions.
    pub(crate) branch: [u32; 2],
    /// First requested original time.
    pub(crate) start: crate::enclosure::lc_affine_fibre::PiAffine,
    /// Direction tag, zero for Forward and one for Lifting.
    pub(crate) direction: u8,
}

/// Complete original coordinate role association.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct UnionBridgeCoordinates {
    /// Physical rate.
    pub(crate) rate: crate::Handle,
    /// Initial phase.
    pub(crate) initial: crate::Handle,
    /// Optional common clock offset.
    pub(crate) clock: Option<crate::Handle>,
    /// Optional common phase offset.
    pub(crate) offset: Option<crate::Handle>,
    /// Ordered observation coordinates.
    pub(crate) observations: Vec<UnionBridgeObservation>,
}

/// One observation's time, error and turn roles.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct UnionBridgeObservation {
    /// Optional independent timestamp.
    pub(crate) time: Option<crate::Handle>,
    /// Optional independent timestamp error.
    pub(crate) error: Option<crate::Handle>,
    /// Original Integer turn coordinate.
    pub(crate) turn: crate::Handle,
}

/// One exact ordered initial restriction association.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct UnionInitialRestriction {
    /// Original source occurrence position.
    pub(crate) source_position: u32,
    /// Original source version.
    pub(crate) source_version: u64,
    /// Initial coordinate role.
    pub(crate) initial_role: u32,
    /// Declaration position within that role.
    pub(crate) declaration: u32,
    /// Ordered original bound occurrence positions.
    pub(crate) root: [u32; 2],
    /// Rebuilt child occurrence position.
    pub(crate) child_occurrence: u32,
}

/// Large synthetic theorem fields are retained only by actual conclusion entities.
#[derive(Clone, Debug)]
pub(crate) struct Conclusion {
    /// Checked application root, absent only for expected-judgment keys.
    pub(crate) proof: Option<LogicalId>,
    /// Complete typed theorem and its residual obligations.
    pub(crate) judgment: Judgment,
    /// Qualified assumptions used by the proof.
    pub(crate) hypotheses: Vec<crate::domain_model::HypothesisRef>,
}

impl Entity {
    /// Keep ordinary graph references compact without omitting any theorem field.
    pub(crate) fn conclusion(
        proof: Option<LogicalId>,
        judgment: Judgment,
        hypotheses: Vec<crate::domain_model::HypothesisRef>,
    ) -> Self {
        Self::Conclusion(Box::new(Conclusion {
            proof,
            judgment,
            hypotheses,
        }))
    }
}

/// Measured symbolic record; reference byte positions are patched after dependencies are ready.
#[derive(Debug)]
pub(crate) struct Record {
    /// Wire kind independent of graph kind.
    pub(crate) tag: u8,
    /// Mathematical layer.
    pub(crate) layer: Layer,
    /// Existing exact distribution/test space, when applicable.
    pub(crate) space: Option<Entity>,
    /// Payload after the common prefix, with zero reference placeholders.
    pub(crate) payload: Vec<u8>,
    /// Canonical rational magnitude bits emitted in this record's payload.
    pub(crate) rational_bits: u64,
    /// Every strictly backward dependency and its payload position.
    pub(crate) references: Vec<(usize, Entity)>,
    /// Reference ranges whose members are mathematically unordered.
    pub(crate) sets: Vec<Vec<usize>>,
    /// Certificate rows aligned with unordered cover members.
    pub(crate) row_sets: Vec<(usize, usize, Vec<Entity>)>,
    /// An application contributes its exact primitive to the manifest.
    pub(crate) rule: Option<Primitive>,
}

/// Table-local indices never enter the request's immutable record cache.
#[derive(Debug)]
struct PendingRecord {
    /// Complete canonical source record with all original semantic and evidence edges.
    source: Arc<Record>,
    /// Manifest position, assigned independently for this table.
    rule_index: Option<u32>,
    /// Complete framed bytes once every child has an immutable index in this table.
    canonical: Option<Vec<u8>>,
}

/// Original typed closure measures, before canonical wire coalescing.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct OriginalMeasure {
    /// Distinct authenticated typed records reached from the request.
    pub(crate) vertices: u64,
    /// Top-level, selected-position and outgoing dependency uses.
    pub(crate) incidences: u64,
    /// Canonical numerator and denominator magnitude bits of those records.
    pub(crate) rational_bits: u64,
}

/// Saturating diagnostic visits in one charged syntax-key traversal.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct SyntaxVisits {
    /// Distinct source records actually described.
    pub(crate) records: u64,
    /// Outgoing typed dependencies visited by those records.
    pub(crate) references: u64,
}

impl OriginalMeasure {
    /// Checked root-owned remainder after the separately paid entry unit.
    pub(crate) fn remainder(self, supplied_bytes: u64) -> Result<u64, Fault> {
        self.vertices
            .checked_add(self.incidences)
            .and_then(|amount| amount.checked_add(self.rational_bits))
            .and_then(|amount| amount.checked_add(supplied_bytes))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
    }
}

/// Traverse original authenticated identities once, retaining graph-read charges.
#[expect(
    clippy::too_many_lines,
    reason = "the bounded worklist and its storage checks share one live closure"
)]
pub(crate) fn measure_originals<'a>(
    cas: &Cas,
    handles: impl Iterator<Item = &'a crate::graph::Handle>,
    positions: u64,
    budget: &mut Budget,
) -> Result<OriginalMeasure, Fault> {
    let mut pending = Vec::new();
    let mut measure = OriginalMeasure {
        incidences: positions,
        ..OriginalMeasure::default()
    };
    for handle in handles {
        let id = cas.checked(handle, budget)?;
        measure.incidences = measure
            .incidences
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        let next = pending
            .len()
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            size(next, AT)?
                .checked_mul(size_of::<(Entity, u64)>() as u64)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            AT,
        )?;
        pending.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        pending.push((Entity::Object(id), 0_u64));
    }
    let mut visited = BTreeSet::new();
    let mut visited_bytes = 0_u64;
    let mut edges = 0_u64;
    while let Some((entity, depth)) = pending.pop() {
        budget.check(BudgetKind::Depth, depth, AT)?;
        let key = key_with_charge(cas, &entity, budget, false)?;
        if visited.contains(&key) {
            continue;
        }
        // A tree node retains its key and bounded link/colour bookkeeping.
        let next_vertices = measure
            .vertices
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        budget.check(BudgetKind::Vertices, next_vertices, AT)?;
        visited_bytes = visited_bytes
            .checked_add(size_of::<Key>() as u64 + 4 * size_of::<usize>() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            Some(visited_bytes)
                .and_then(|bytes| {
                    bytes.checked_add(
                        size(pending.capacity(), AT)
                            .ok()?
                            .checked_mul(size_of::<(Entity, u64)>() as u64)?,
                    )
                })
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            AT,
        )?;
        visited.insert(key);
        measure.vertices = next_vertices;
        let record = crate::wire_records::describe_with_charge(cas, &entity, budget, false)?;
        measure.rational_bits = measure
            .rational_bits
            .checked_add(record.rational_bits)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        let dependencies = record
            .references
            .len()
            .checked_add(usize::from(record.space.is_some()))
            .and_then(|count| {
                record
                    .row_sets
                    .iter()
                    .try_fold(count, |sum, (_, _, row)| sum.checked_add(row.len()))
            })
            .ok_or_else(|| Fault::capacity(BudgetKind::Edges, AT))?;
        // Only this record is live: prior descriptions have been released.
        let record_bytes = live_record_bytes(&record)?;
        measure.incidences = measure
            .incidences
            .checked_add(size(dependencies, AT)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        edges = edges
            .checked_add(size(dependencies, AT)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::Edges, AT))?;
        budget.check(BudgetKind::Edges, edges, AT)?;
        let next_depth = depth
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::Depth, AT))?;
        if dependencies != 0 {
            budget.check(BudgetKind::Depth, next_depth, AT)?;
        }
        let pending_count = pending
            .len()
            .checked_add(dependencies)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            record_bytes
                .checked_add(visited_bytes)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?
                .checked_add(
                    size(pending_count, AT)?
                        .checked_mul(size_of::<(Entity, u64)>() as u64)
                        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
                )
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            AT,
        )?;
        pending
            .try_reserve(dependencies)
            .map_err(|_| Fault::allocation(AT))?;
        for (_, child) in record.references {
            pending.push((child, next_depth));
        }
        if let Some(space) = record.space {
            pending.push((space, next_depth));
        }
        for (_, _, row) in record.row_sets {
            pending.extend(row.into_iter().map(|child| (child, next_depth)));
        }
        let pending_bytes = size(pending.capacity(), AT)?
            .checked_mul(size_of::<(Entity, u64)>() as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            visited_bytes
                .checked_add(pending_bytes)
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            AT,
        )?;
    }
    Ok(measure)
}

/// Backing retained by the current description until its edges enter the worklist.
fn live_record_bytes(record: &Record) -> Result<u64, Fault> {
    let mut bytes = size_of::<Record>() as u64;
    for (capacity, width) in [
        (record.payload.capacity(), 1),
        (record.references.capacity(), size_of::<(usize, Entity)>()),
        (record.sets.capacity(), size_of::<Vec<usize>>()),
        (
            record.row_sets.capacity(),
            size_of::<(usize, usize, Vec<Entity>)>(),
        ),
    ] {
        bytes = bytes
            .checked_add(
                size(capacity, AT)?
                    .checked_mul(size(width, AT)?)
                    .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
            )
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    }
    for set in &record.sets {
        bytes = bytes
            .checked_add(size(set.capacity(), AT)?.saturating_mul(size_of::<usize>() as u64))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    }
    for (_, _, row) in &record.row_sets {
        bytes = bytes
            .checked_add(size(row.capacity(), AT)?.saturating_mul(size_of::<Entity>() as u64))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    }
    Ok(bytes)
}

impl PendingRecord {
    /// Retain one shared source without copying its payload or dependency arrays.
    const fn new(source: Arc<Record>) -> Self {
        Self {
            source,
            rule_index: None,
            canonical: None,
        }
    }
}

/// Bind every field of a bridge attachment into its table-local key.
fn bridge_claim_key(
    cas: &Cas,
    claim: &UnionBridgeClaim,
    out: &mut Encoder<'_>,
) -> Result<(), Fault> {
    for handle in [
        &claim.cell,
        &claim.future_time,
        &claim.coordinates.rate,
        &claim.coordinates.initial,
    ] {
        crate::graph::encode_id(cas.checked(handle, out.budget())?, out)?;
    }
    for optional in [&claim.coordinates.clock, &claim.coordinates.offset] {
        out.byte(u8::from(optional.is_some()))?;
        if let Some(handle) = optional {
            crate::graph::encode_id(cas.checked(handle, out.budget())?, out)?;
        }
    }
    out.count(claim.coordinates.observations.len())?;
    for observation in &claim.coordinates.observations {
        for optional in [&observation.time, &observation.error] {
            out.byte(u8::from(optional.is_some()))?;
            if let Some(handle) = optional {
                crate::graph::encode_id(cas.checked(handle, out.budget())?, out)?;
            }
        }
        crate::graph::encode_id(cas.checked(&observation.turn, out.budget())?, out)?;
    }
    out.count(claim.roles.len())?;
    for role in &claim.roles {
        out.count(*role as usize)?;
    }
    out.count(claim.occurrences.len())?;
    for pair in &claim.occurrences {
        out.count(pair[0] as usize)?;
        out.count(pair[1] as usize)?;
    }
    out.count(claim.leaf_guards.len())?;
    for pair in &claim.leaf_guards {
        out.count(pair[0] as usize)?;
        out.count(pair[1] as usize)?;
    }
    out.count(claim.restrictions.len())?;
    for restriction in &claim.restrictions {
        out.count(restriction.source_position as usize)?;
        out.unsigned(restriction.source_version)?;
        out.count(restriction.initial_role as usize)?;
        out.count(restriction.declaration as usize)?;
        out.count(restriction.root[0] as usize)?;
        out.count(restriction.root[1] as usize)?;
        out.count(restriction.child_occurrence as usize)?;
    }
    out.count(claim.branch[0] as usize)?;
    out.count(claim.branch[1] as usize)?;
    out.number(&claim.start.base)?;
    out.number(&claim.start.pi)?;
    out.byte(claim.direction)
}

/// Construct bounded local lookup keys without using them as canonical order keys.
#[expect(
    clippy::too_many_lines,
    reason = "the typed key dispatch keeps every entity in one canonical order"
)]
fn key_with_charge(
    cas: &Cas,
    value: &Entity,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Key, Fault> {
    let mut out = Encoder::new(budget, AT);
    if !charge_work {
        out = out.for_discovery();
    }
    Ok(match value {
        Entity::Local(handle) => {
            let cell = cas.local_cell(handle)?;
            if let crate::local_cell::CellContent::Derivative {
                imported: Some(witness),
                ..
            } = &cell.content
            {
                Key::Object(witness.proof().logical_id())
            } else {
                Key::Local(handle.id)
            }
        }
        Entity::LocalStatement(handle) => Key::LocalStatement(handle.id),
        Entity::LocalPredicate(guard) => Key::LocalPredicate(guard.term.id, guard.kind),
        Entity::LocalGuard(guard) => Key::LocalGuard(
            guard.term.id,
            guard.kind,
            guard.home.logical_id(),
            guard.region.logical_id(),
        ),
        Entity::LocalConclusion(value) => Key::LocalConclusion(value.proof.id),
        Entity::SeriesStatement(id) => Key::SeriesStatement(*id),
        Entity::SeriesCertificate(id) => Key::SeriesCertificate(*id),
        Entity::Object(id) => Key::Object(*id),
        Entity::Guard(value) => {
            crate::statement::guard(value, &mut out, crate::statement::handle)?;
            Key::Guard(out.finish())
        }
        Entity::Statement(value) => {
            let context = cas.checked(&value.context, out.budget())?;
            crate::graph::encode_id(context, &mut out)?;
            out.byte(value.layer.tag())?;
            out.byte(u8::from(value.space.is_some()))?;
            if let Some(space) = &value.space {
                let space_id = cas.checked(space, out.budget())?;
                crate::graph::encode_id(space_id, &mut out)?;
            }
            crate::statement::encode(&value.statement, &mut out, crate::statement::handle)?;
            Key::Statement(out.finish())
        }
        Entity::Conclusion(value) => {
            let Conclusion {
                proof,
                judgment,
                hypotheses,
            } = value.as_ref();
            out.byte(u8::from(proof.is_some()))?;
            if let Some(proof) = proof {
                crate::graph::encode_id(*proof, &mut out)?;
            }
            crate::statement::judgment(judgment, &mut out)?;
            for reference in hypotheses {
                crate::statement::handle(&reference.context, &mut out)?;
                out.unsigned(u64::from(reference.slot))?;
            }
            Key::Conclusion(out.finish())
        }
        Entity::UnionRoot(value) => {
            out.raw(b"NRZURK01")?;
            crate::enclosure::lc_joint::authenticate_original_question(
                cas,
                &value.question,
                out.budget(),
            )?;
            for count in [
                value.question.variables.len(),
                value.question.constraints.len(),
                value.question.predicates.len(),
                value.question.denominators.len(),
                value.question.queries.len(),
            ] {
                out.count(count)?;
            }
            out.byte(u8::from(value.question.solve_problem.is_some()))?;
            out.byte(u8::from(value.question.solve_domain.is_some()))?;
            for handle in value.question.handles() {
                crate::graph::encode_id(cas.checked(handle, out.budget())?, &mut out)?;
            }
            out.count(value.scope.len())?;
            out.raw(&value.scope)?;
            out.count(value.bindings.len())?;
            out.raw(&value.bindings)?;
            out.count(value.children.len())?;
            for child in &value.children {
                crate::graph::encode_id(*child, &mut out)?;
            }
            Key::UnionRoot(out.finish())
        }
        Entity::UnionBridge(value) => {
            out.raw(b"NRZUBK01")?;
            let root = key_with_charge(
                cas,
                &Entity::UnionRoot(std::sync::Arc::clone(&value.root)),
                out.budget(),
                charge_work,
            )?;
            let Key::UnionRoot(root) = root else {
                return Err(invalid());
            };
            out.count(root.len())?;
            out.raw(&root)?;
            out.count(value.child as usize)?;
            bridge_claim_key(cas, &value.claim, &mut out)?;
            out.count(value.transcript.len())?;
            out.raw(&value.transcript)?;
            out.count(value.paths.len())?;
            for path in &value.paths {
                crate::graph::encode_id(*path, &mut out)?;
            }
            Key::UnionBridge(out.finish())
        }
    })
}

/// Discover dependencies with an explicit bounded worklist.
fn gather(
    cas: &Cas,
    roots: Vec<Entity>,
    budget: &mut Budget,
    charge_work: bool,
    visits: &mut SyntaxVisits,
) -> Result<BTreeMap<Key, PendingRecord>, Fault> {
    crate::wire_memo::prepare(cas, budget);
    let mut records = BTreeMap::new();
    let mut pending = roots;
    let mut retained = 0_u64;
    while let Some(entity) = pending.pop() {
        let id = key_with_charge(cas, &entity, budget, charge_work)?;
        if records.contains_key(&id) {
            continue;
        }
        budget.check(
            BudgetKind::Vertices,
            size(records.len(), AT)?
                .checked_add(1)
                .ok_or_else(invalid)?,
            AT,
        )?;
        let imported_proof = if let Entity::Local(handle) = &entity {
            let cell = cas.local_cell(handle)?;
            if let crate::local_cell::CellContent::Derivative {
                imported: Some(witness),
                ..
            } = &cell.content
            {
                Some(witness.proof().logical_id())
            } else {
                None
            }
        } else {
            None
        };
        let record = if let Some(proof) = imported_proof {
            crate::wire_memo::record_with_charge(
                cas,
                &Entity::Object(proof),
                &id,
                budget,
                charge_work,
            )?
        } else if matches!(
            &entity,
            Entity::Local(_)
                | Entity::LocalStatement(_)
                | Entity::LocalPredicate(_)
                | Entity::LocalGuard(_)
                | Entity::LocalConclusion(_)
        ) {
            Arc::new(crate::wire_records::describe_with_charge(
                cas,
                &entity,
                budget,
                charge_work,
            )?)
        } else {
            crate::wire_memo::record_with_charge(cas, &entity, &id, budget, charge_work)?
        };
        visits.records = visits.records.saturating_add(1);
        visits.references = record.row_sets.iter().fold(
            visits
                .references
                .saturating_add(record.references.len() as u64)
                .saturating_add(u64::from(record.space.is_some())),
            |count, (_, _, row)| count.saturating_add(row.len() as u64),
        );
        let footprint = if budget.witness_records.enabled {
            crate::wire_memo::key_bytes(&id)?
                .checked_add(128)
                .ok_or_else(invalid)?
        } else {
            crate::wire_memo::footprint(&record)?
        };
        retained = retained.checked_add(footprint).ok_or_else(invalid)?;
        budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
        if charge_work && budget.witness_records.enabled {
            budget.work(1, AT)?;
        }
        let count = record
            .references
            .len()
            .checked_add(usize::from(record.space.is_some()))
            .ok_or_else(invalid)?;
        pending
            .try_reserve(count)
            .map_err(|_| Fault::allocation(AT))?;
        for (_, child) in &record.references {
            pending.push(child.clone());
        }
        if let Some(space) = &record.space {
            pending.push(space.clone());
        }
        for (_, _, members) in &record.row_sets {
            pending
                .try_reserve(members.len())
                .map_err(|_| Fault::allocation(AT))?;
            pending.extend(members.iter().cloned());
        }
        records.insert(id, PendingRecord::new(record));
    }
    Ok(records)
}

/// Patch one ready descriptor using assigned child indices and structural set-member order.
#[cfg(test)]
fn ready(
    cas: &Cas,
    record: &Record,
    assigned: &BTreeMap<Key, (u32, Vec<u8>)>,
    rule_index: Option<u32>,
    budget: &mut Budget,
) -> Result<Option<Vec<u8>>, Fault> {
    ready_with_charge(cas, record, assigned, rule_index, budget, true)
}

/// Resolve one ready record with the selected discovery Work mode.
fn ready_with_charge(
    cas: &Cas,
    record: &Record,
    assigned: &BTreeMap<Key, (u32, Vec<u8>)>,
    rule_index: Option<u32>,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Option<Vec<u8>>, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut indices = Vec::new();
        indices
            .try_reserve_exact(record.references.len())
            .map_err(|_| Fault::allocation(AT))?;
        for (_, entity) in &record.references {
            let id = key_with_charge(cas, entity, budget, charge_work)?;
            let Some(value) = assigned.get(&id) else {
                return Ok(None);
            };
            indices.push(value);
        }
        let space = if let Some(space) = &record.space {
            let Some(value) = assigned.get(&key_with_charge(cas, space, budget, charge_work)?)
            else {
                return Ok(None);
            };
            Some(value.0)
        } else {
            None
        };
        if !distinct_local_sources(cas, record, assigned, budget, charge_work)? {
            return Ok(None);
        }
        if charge_work {
            budget.work(size(record.payload.len(), AT)?, AT)?;
        }
        let mut payload = Vec::new();
        payload
            .try_reserve_exact(record.payload.len())
            .map_err(|_| Fault::allocation(AT))?;
        payload.extend_from_slice(&record.payload);
        if let Some(index) = rule_index {
            payload
                .get_mut(..4)
                .ok_or_else(invalid)?
                .copy_from_slice(&index.to_le_bytes());
        }
        for positions in &record.sets {
            let mut values = Vec::new();
            values
                .try_reserve_exact(positions.len())
                .map_err(|_| Fault::allocation(AT))?;
            for position in positions {
                values.push(*indices.get(*position).ok_or_else(invalid)?);
            }
            if charge_work {
                budget.work(
                    size(values.len(), AT)?
                        .checked_mul(size(payload.len(), AT)?)
                        .ok_or_else(invalid)?,
                    AT,
                )?;
            }
            values.sort_by(|left, right| left.1.cmp(&right.1));
            for (position, value) in positions.iter().zip(values) {
                *indices.get_mut(*position).ok_or_else(invalid)? = value;
            }
        }
        for ((offset, _), (index, _)) in record.references.iter().zip(indices) {
            let end = offset.checked_add(4).ok_or_else(invalid)?;
            payload
                .get_mut(*offset..end)
                .ok_or_else(invalid)?
                .copy_from_slice(&index.to_le_bytes());
        }
        reorder_rows(cas, record, assigned, &mut payload, budget, charge_work)?;
        dedup_local_residual_set(record, &mut payload)?;
        let mut out = Encoder::witness(budget, AT);
        if !charge_work {
            out = out.for_discovery();
        }
        out.byte(record.tag)?;
        let length = payload
            .len()
            .checked_add(if space.is_some() { 10 } else { 6 })
            .ok_or_else(invalid)?;
        out.count(length)?;
        crate::wire::index(1, &mut out)?;
        out.byte(record.layer.tag())?;
        out.byte(u8::from(space.is_some()))?;
        if let Some(space) = space {
            crate::wire::index(space, &mut out)?;
        }
        out.raw(&payload)?;
        Ok(Some(out.finish()))
    })
}

/// Recheck repeated source operands after structural indices replace local identities.
fn distinct_local_sources(
    cas: &Cas,
    record: &Record,
    assigned: &BTreeMap<Key, (u32, Vec<u8>)>,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<bool, Fault> {
    let Some((_, Entity::LocalStatement(proof))) = record.references.first() else {
        return Ok(true);
    };
    if record.tag != 11 {
        return Ok(true);
    }
    let proof = cas.local_cell(proof)?;
    let crate::local_cell::CellContent::Derivative { function, .. } = &proof.content else {
        return Err(invalid());
    };
    let function = cas.local_cell(function)?;
    let crate::local_cell::CellContent::Expression { operands, .. } = &function.content else {
        return Err(invalid());
    };
    let mut seen = BTreeSet::new();
    for operand in operands {
        if charge_work {
            budget.work(size(seen.len(), AT)?.saturating_add(1), AT)?;
        }
        let Some((index, _)) = assigned.get(&Key::Local(operand.id)) else {
            return Ok(false);
        };
        if !seen.insert(*index) {
            return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
        }
    }
    Ok(true)
}

/// Coalesce local conclusion guards after structural sorting makes equal indices adjacent.
/// This record has one unordered set with a four-byte count immediately before its members.
fn dedup_local_residual_set(record: &Record, payload: &mut Vec<u8>) -> Result<(), Fault> {
    if record.tag != 12 || !matches!(record.references.first(), Some((_, Entity::Local(_)))) {
        return Ok(());
    }
    let Some(positions) = record.sets.first() else {
        return Ok(());
    };
    let Some(first) = positions.first() else {
        return Ok(());
    };
    let first_offset = record.references.get(*first).ok_or_else(invalid)?.0;
    let count_offset = first_offset.checked_sub(4).ok_or_else(invalid)?;
    let mut unique = 0_usize;
    let mut previous: Option<[u8; 4]> = None;
    for position in positions {
        let original = record.references.get(*position).ok_or_else(invalid)?.0;
        let end = original.checked_add(4).ok_or_else(invalid)?;
        let value: [u8; 4] = payload
            .get(original..end)
            .ok_or_else(invalid)?
            .try_into()
            .map_err(|_| invalid())?;
        if previous == Some(value) {
            continue;
        }
        let target = first_offset
            .checked_add(unique.checked_mul(4).ok_or_else(invalid)?)
            .ok_or_else(invalid)?;
        payload
            .get_mut(target..target + 4)
            .ok_or_else(invalid)?
            .copy_from_slice(&value);
        unique += 1;
        previous = Some(value);
    }
    let removed = positions.len().checked_sub(unique).ok_or_else(invalid)?;
    if removed != 0 {
        let start = first_offset
            .checked_add(unique.checked_mul(4).ok_or_else(invalid)?)
            .ok_or_else(invalid)?;
        let end = start
            .checked_add(removed.checked_mul(4).ok_or_else(invalid)?)
            .ok_or_else(invalid)?;
        payload.drain(start..end);
        payload
            .get_mut(count_offset..count_offset + 4)
            .ok_or_else(invalid)?
            .copy_from_slice(&u32::try_from(unique).map_err(|_| invalid())?.to_le_bytes());
    }
    Ok(())
}

/// Encoded records, root index and the exact set of referenced primitive schemas.
type CanonicalTable = (Vec<Vec<u8>>, u32, BTreeSet<Primitive>);

/// Canonical record indices retained for exact dependency inventory views.
pub(crate) type Assignments = BTreeMap<Key, (u32, Vec<u8>)>;

/// One canonical table together with its already computed local-to-portable index map.
pub(crate) type IndexedTable = (Vec<Vec<u8>>, u32, BTreeSet<Primitive>, Assignments);

/// A shared table and ordered portable indices for every requested root.
pub(crate) type IndexedRoots = (Vec<Vec<u8>>, Vec<u32>, BTreeSet<Primitive>, Assignments);

/// Preserve the ordinary export cost while exposing indices to inventory callers.
fn table(cas: &Cas, root: Entity, budget: &mut Budget) -> Result<CanonicalTable, Fault> {
    let (records, root, rules, _) = indexed_table_with_charge(cas, root, budget, true)?;
    Ok((records, root, rules))
}

/// Build the same canonical table under a discovery prepayment.
fn table_discovery(cas: &Cas, root: Entity, budget: &mut Budget) -> Result<CanonicalTable, Fault> {
    let (records, root, rules, _) = indexed_table_with_charge(cas, root, budget, false)?;
    Ok((records, root, rules))
}

/// Export a canonical dependency table; no local allocation order participates in selection.
pub(crate) fn indexed_table(
    cas: &Cas,
    root: Entity,
    budget: &mut Budget,
) -> Result<IndexedTable, Fault> {
    indexed_table_with_charge(cas, root, budget, true)
}

/// Index the canonical table with the selected discovery Work mode.
fn indexed_table_with_charge(
    cas: &Cas,
    root: Entity,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<IndexedTable, Fault> {
    indexed_table_with_visits(cas, root, budget, charge_work, &mut SyntaxVisits::default())
}

/// Keep diagnostic counts on the same charged table path without changing its tariff.
fn indexed_table_with_visits(
    cas: &Cas,
    root: Entity,
    budget: &mut Budget,
    charge_work: bool,
    visits: &mut SyntaxVisits,
) -> Result<IndexedTable, Fault> {
    let (records, mut roots, rules, assigned) =
        indexed_roots_with_visits(cas, vec![root], budget, charge_work, visits)?;
    Ok((records, roots.pop().ok_or_else(invalid)?, rules, assigned))
}

/// Index one shared dependency closure for ordered independent roots.
/// Equal roots and dependencies receive the same canonical record index.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the portable union receipt consumes shared roots")
)]
pub(crate) fn indexed_roots(
    cas: &Cas,
    roots: Vec<Entity>,
    budget: &mut Budget,
) -> Result<IndexedRoots, Fault> {
    indexed_roots_with_visits(cas, roots, budget, true, &mut SyntaxVisits::default())
}

/// Preserve the ordinary canonical order while retaining every requested root index.
fn indexed_roots_with_visits(
    cas: &Cas,
    roots: Vec<Entity>,
    budget: &mut Budget,
    charge_work: bool,
    visits: &mut SyntaxVisits,
) -> Result<IndexedRoots, Fault> {
    if roots.is_empty() {
        return Err(invalid());
    }
    if roots.len() > 1 {
        budget.check(BudgetKind::StagedVertices, roots.len() as u64, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (roots.len() as u64)
                .checked_mul(std::mem::size_of::<Entity>() as u64)
                .ok_or_else(invalid)?,
            AT,
        )?;
        budget.work(roots.len() as u64, AT)?;
    }
    let mut keys = Vec::new();
    keys.try_reserve_exact(roots.len())
        .map_err(|_| Fault::allocation(AT))?;
    let mut held = 0_u64;
    for root in &roots {
        let key = key_with_charge(cas, root, budget, charge_work)?;
        if roots.len() > 1 {
            held = held
                .checked_add(crate::wire_memo::key_bytes(&key)?)
                .ok_or_else(invalid)?;
            budget.check(BudgetKind::StagedPayloadBytes, held, AT)?;
        }
        keys.push(key);
    }
    let mut records = gather(cas, roots, budget, charge_work, visits)?;
    let rules: BTreeSet<_> = records
        .values()
        .filter_map(|record| record.source.rule)
        .collect();
    let mut manifest: Vec<_> = rules.iter().copied().collect();
    manifest.sort_by_key(|rule| rule.specification().key);
    for record in records.values_mut() {
        if let Some(rule) = record.source.rule {
            let index = manifest
                .iter()
                .position(|value| *value == rule)
                .ok_or_else(invalid)?;
            let index = u32::try_from(index).map_err(|_| invalid())?;
            record.rule_index = Some(index);
        }
    }
    let (bytes, assigned) = order_with_charge(cas, records, budget, charge_work)?;
    let root_indices = keys
        .iter()
        .map(|key| assigned.get(key).map(|value| value.0).ok_or_else(invalid))
        .collect::<Result<Vec<_>, _>>()?;
    Ok((bytes, root_indices, rules, assigned))
}

/// Reuse complete ready descriptors and collect every key tied for the minimum.
/// Assigning the whole content class together makes parent readiness independent of serials.
#[cfg(test)]
fn take_ready(
    cas: &Cas,
    records: &mut BTreeMap<Key, PendingRecord>,
    assigned: &Assignments,
    budget: &mut Budget,
) -> Result<(Vec<Key>, Vec<u8>), Fault> {
    take_ready_with_charge(cas, records, assigned, budget, true)
}

/// Select the same ready record with the selected discovery Work mode.
fn take_ready_with_charge(
    cas: &Cas,
    records: &mut BTreeMap<Key, PendingRecord>,
    assigned: &Assignments,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<(Vec<Key>, Vec<u8>), Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut least: Option<&Vec<u8>> = None;
        let mut keys = Vec::new();
        for (id, record) in records.iter_mut() {
            if charge_work {
                budget.work(1, AT)?;
            }
            if record.canonical.is_none() {
                record.canonical = ready_with_charge(
                    cas,
                    &record.source,
                    assigned,
                    record.rule_index,
                    budget,
                    charge_work,
                )?;
            }
            let Some(candidate) = &record.canonical else {
                continue;
            };
            if least.is_some_and(|previous| candidate > previous) {
                continue;
            }
            if least.is_none_or(|previous| candidate < previous) {
                least = Some(candidate);
                keys.clear();
            }
            keys.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
            keys.push(id.clone());
        }
        let mut descriptor = None;
        for id in &keys {
            let record = records.remove(id).ok_or_else(invalid)?;
            if descriptor.is_none() {
                descriptor = record.canonical;
            }
        }
        Ok((keys, descriptor.ok_or_else(invalid)?))
    })
}

/// Encode a theorem DAG with a sorted manifest; table-local framing patches primitive indices.
pub(crate) fn encode(cas: &Cas, proof: LogicalId, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    encode_with_charge(cas, proof, budget, true)
}

/// Export one graph-owned local conclusion through the ordinary structural orderer.
pub(crate) fn encode_local(
    cas: &Cas,
    conclusion: crate::local_cell::LocalConclusion,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let (records, root, rules) = table(cas, Entity::LocalConclusion(Box::new(conclusion)), budget)?;
    envelope_with_charge(records, root, &rules, crate::wire::MAGIC, budget, true)
}

/// Candidate-only portable bytes retain every non-Work proof and byte check.
pub(crate) fn encode_discovery(
    cas: &Cas,
    proof: LogicalId,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    encode_with_charge(cas, proof, budget, false)
}

/// Encode a checked proof with the selected discovery Work mode.
fn encode_with_charge(
    cas: &Cas,
    proof: LogicalId,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Vec<u8>, Fault> {
    let _attribution = crate::work_observation::Scope::phase("witness encoding");
    crate::work_observation::observe!(budget, crate::error::Location::new(""), {
        let application =
            crate::proof_view::application_with_charge(cas, proof, budget, charge_work)?;
        let root = if matches!(
            application.judgment.statement,
            crate::proof_model::Statement::Series(_)
        ) {
            Entity::Object(proof)
        } else {
            Entity::conclusion(
                Some(proof),
                application.judgment,
                application.conditions.hypotheses,
            )
        };
        let (records, root, rules) = if charge_work {
            table(cas, root, budget)?
        } else {
            table_discovery(cas, root, budget)?
        };
        envelope_with_charge(
            records,
            root,
            &rules,
            crate::wire::MAGIC,
            budget,
            charge_work,
        )
    })
}

/// A portable theorem comparison includes precisely its complete context and residual tuple set.
pub(crate) fn judgment_key(
    cas: &Cas,
    judgment: &Judgment,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    judgment_key_with_charge(cas, judgment, budget, true)
}

/// Candidate-only judgment comparison under the snapshot entry prepayment.
pub(crate) fn judgment_key_discovery(
    cas: &Cas,
    judgment: &Judgment,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    judgment_key_with_charge(cas, judgment, budget, false)
}

/// Encode a complete judgment key with the selected discovery Work mode.
fn judgment_key_with_charge(
    cas: &Cas,
    judgment: &Judgment,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Vec<u8>, Fault> {
    let _attribution = crate::work_observation::Scope::phase("judgment comparison");
    crate::work_observation::observe!(budget, crate::error::Location::new(""), {
        let root = Entity::conclusion(None, judgment.clone(), Vec::new());
        let (records, root, rules) = if charge_work {
            table(cas, root, budget)?
        } else {
            table_discovery(cas, root, budget)?
        };
        envelope_with_charge(records, root, &rules, b"NRZJDG04", budget, charge_work)
    })
}

/// Build a complete portable syntax key without exposing allocation-dependent logical identifiers.
pub(crate) fn syntax_key(cas: &Cas, id: LogicalId, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    syntax_key_with_visits(cas, id, budget, &mut SyntaxVisits::default())
}

/// Return charged syntax bytes and bounded realization visits for a scope caller.
pub(crate) fn syntax_key_with_visits(
    cas: &Cas,
    id: LogicalId,
    budget: &mut Budget,
    visits: &mut SyntaxVisits,
) -> Result<Vec<u8>, Fault> {
    let (records, root, rules, _) =
        indexed_table_with_visits(cas, Entity::Object(id), budget, true, visits)?;
    envelope(records, root, &rules, b"NRZSYN04", budget)
}

/// Frame the already canonical records with their exact primitive manifest.
pub(crate) fn envelope<I>(
    records: I,
    root: u32,
    rules: &BTreeSet<Primitive>,
    magic: &[u8],
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault>
where
    I: IntoIterator,
    I::IntoIter: ExactSizeIterator,
    I::Item: AsRef<[u8]>,
{
    envelope_with_charge(records, root, rules, magic, budget, true)
}

/// Frame canonical records with the selected discovery Work mode.
fn envelope_with_charge<I>(
    records: I,
    root: u32,
    rules: &BTreeSet<Primitive>,
    magic: &[u8],
    budget: &mut Budget,
    charge_work: bool,
) -> Result<Vec<u8>, Fault>
where
    I: IntoIterator,
    I::IntoIter: ExactSizeIterator,
    I::Item: AsRef<[u8]>,
{
    let mut out = Encoder::witness(budget, AT);
    if !charge_work {
        out = out.for_discovery();
    }
    table_prefix(records, rules, magic, &mut out)?;
    crate::wire::index(root, &mut out)?;
    Ok(out.finish())
}

/// Frame one canonical dependency table with its ordered object roots.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the portable union receipt uses shared roots")
)]
pub(crate) fn envelope_roots(
    records: Vec<Vec<u8>>,
    roots: &[u32],
    rules: &BTreeSet<Primitive>,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(budget, AT);
    table_prefix(records, rules, b"NRZDEP05", &mut out)?;
    out.count(roots.len())?;
    for root in roots {
        crate::wire::index(*root, &mut out)?;
    }
    Ok(out.finish())
}

/// Write the common manifest and record body without selecting a root.
fn table_prefix<I>(
    records: I,
    rules: &BTreeSet<Primitive>,
    magic: &[u8],
    out: &mut Encoder<'_>,
) -> Result<(), Fault>
where
    I: IntoIterator,
    I::IntoIter: ExactSizeIterator,
    I::Item: AsRef<[u8]>,
{
    let records = records.into_iter();
    let mut manifest: Vec<_> = rules.iter().map(|rule| rule.specification()).collect();
    manifest.sort_by_key(|rule| rule.key);
    out.raw(magic)?;
    out.count(manifest.len())?;
    for rule in &manifest {
        out.name(rule.key)?;
        crate::wire::index(rule.version, out)?;
    }
    out.count(records.len())?;
    for record in records {
        out.raw(record.as_ref())?;
    }
    Ok(())
}

/// Keep exact cell rows aligned with the portable structural order of cover members.
fn reorder_rows(
    cas: &Cas,
    record: &Record,
    assigned: &BTreeMap<Key, (u32, Vec<u8>)>,
    payload: &mut [u8],
    budget: &mut Budget,
    charge_work: bool,
) -> Result<(), Fault> {
    for (start, width, members) in &record.row_sets {
        let length = width.checked_mul(members.len()).ok_or_else(invalid)?;
        let end = start.checked_add(length).ok_or_else(invalid)?;
        budget.check(BudgetKind::StagedPayloadBytes, size(length, AT)?, AT)?;
        if charge_work {
            budget.work(
                size(length, AT)?
                    .checked_mul(size(members.len(), AT)?)
                    .ok_or_else(invalid)?,
                AT,
            )?;
        }
        let source = payload.get(*start..end).ok_or_else(invalid)?.to_vec();
        let mut order = Vec::new();
        order
            .try_reserve_exact(members.len())
            .map_err(|_| Fault::allocation(AT))?;
        for (position, member) in members.iter().enumerate() {
            let descriptor = &assigned
                .get(&key_with_charge(cas, member, budget, charge_work)?)
                .ok_or_else(invalid)?
                .1;
            order.push((descriptor, position));
        }
        order.sort_by(|left, right| left.0.cmp(right.0));
        for (target, (_, original)) in order.into_iter().enumerate() {
            let from = original.checked_mul(*width).ok_or_else(invalid)?;
            let source_end = from.checked_add(*width).ok_or_else(invalid)?;
            let target = start
                .checked_add(target.checked_mul(*width).ok_or_else(invalid)?)
                .ok_or_else(invalid)?;
            let target_end = target.checked_add(*width).ok_or_else(invalid)?;
            payload
                .get_mut(target..target_end)
                .ok_or_else(invalid)?
                .copy_from_slice(source.get(from..source_end).ok_or_else(invalid)?);
        }
    }
    Ok(())
}

/// Assign canonical indices in structural Kahn order, coalescing byte-identical records.
#[cfg(test)]
fn order(
    cas: &Cas,
    records: BTreeMap<Key, PendingRecord>,
    budget: &mut Budget,
) -> Result<(Vec<Vec<u8>>, Assignments), Fault> {
    order_with_charge(cas, records, budget, true)
}

/// Order the same canonical records with the selected discovery Work mode.
fn order_with_charge(
    cas: &Cas,
    mut records: BTreeMap<Key, PendingRecord>,
    budget: &mut Budget,
    charge_work: bool,
) -> Result<(Vec<Vec<u8>>, Assignments), Fault> {
    let mut assigned = BTreeMap::new();
    let mut unique = BTreeMap::new();
    let mut bytes = Vec::new();
    while !records.is_empty() {
        let (keys, descriptor) =
            take_ready_with_charge(cas, &mut records, &assigned, budget, charge_work)?;
        let index = if let Some(index) = unique.get(&descriptor) {
            *index
        } else {
            let index = u32::try_from(bytes.len()).map_err(|_| invalid())?;
            bytes.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
            bytes.push(descriptor.clone());
            unique.insert(descriptor.clone(), index);
            index
        };
        for id in keys {
            assigned.insert(id, (index, descriptor.clone()));
        }
    }
    Ok((bytes, assigned))
}

#[cfg(test)]
mod tests {
    use super::{Entity, Key, PendingRecord, Record, order, ready};
    use crate::budget::{Budget, Limits};
    use crate::domain_model::Layer;
    use crate::graph::{Cas, LogicalId, VertexKind};
    use std::collections::BTreeMap;
    use std::sync::Arc;

    /// Two roots share one canonical dependency table and retain their input order.
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the shared table controls cover distinct malformed encodings"
    )]
    fn indexed_roots_share_ordered_dependencies() -> Result<(), Box<dyn std::error::Error>> {
        use crate::domain_model::HeaderDraft;
        use crate::graph::{Draft, Reference};
        use crate::model::{AtomicSort, Environment, Operator, Sort};
        use crate::syntax::ExpressionDraft;
        use crate::testing::native::admit;
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let header = admit(
            &mut cas,
            Draft::Header(HeaderDraft::Core(Environment::default())),
        )?;
        let mut roots = Vec::new();
        for value in [crate::Rational::zero(), crate::Rational::one()] {
            let expression = admit(
                &mut cas,
                Draft::Expression(ExpressionDraft {
                    space: None,
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    sort: Sort::Value(AtomicSort::Scalar(crate::model::Field::Real)),
                    operator: Operator::Rational(value),
                    binding: None,
                    operands: Vec::new(),
                }),
            )?;
            roots.push(Entity::Object(expression.logical_id()));
        }
        let (records, indices, rules, _) = super::indexed_roots(
            &cas,
            vec![roots[0].clone(), roots[1].clone(), roots[0].clone()],
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        assert_eq!(indices.len(), 3);
        assert_eq!(indices[0], indices[2]);
        assert_ne!(indices[0], indices[1]);
        assert_eq!(records.len(), 5);
        let mut legacy_budget = Budget::new(Limits::blind_cubic())?;
        let legacy = super::indexed_table(&cas, roots[0].clone(), &mut legacy_budget)?;
        let mut shared_budget = Budget::new(Limits::blind_cubic())?;
        let shared = super::indexed_roots(&cas, vec![roots[0].clone()], &mut shared_budget)?;
        assert_eq!(legacy.0, shared.0);
        assert_eq!(legacy.1, shared.1[0]);
        assert_eq!(legacy_budget.usage().work, shared_budget.usage().work);
        let bytes = super::envelope_roots(
            records.clone(),
            &indices,
            &rules,
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        let mut receiver = Cas::new(Limits::blind_cubic())?;
        let decoded = crate::wire_decode::inspect_roots(
            &mut receiver,
            &bytes,
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        assert_eq!(decoded.len(), 3);
        assert_eq!(decoded[0], decoded[2]);
        assert_ne!(decoded[0], decoded[1]);
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(
            crate::wire_decode::inspect_roots(
                &mut Cas::new(Limits::blind_cubic())?,
                &trailing,
                &mut Budget::new(Limits::blind_cubic())?
            )
            .is_err()
        );
        let duplicate = super::envelope_roots(
            vec![records[0].clone(), records[0].clone()],
            &[1],
            &rules,
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        assert!(
            crate::wire_decode::inspect_roots(
                &mut Cas::new(Limits::blind_cubic())?,
                &duplicate,
                &mut Budget::new(Limits::blind_cubic())?
            )
            .is_err()
        );
        let mut cyclic_records = records.clone();
        let (position, expression) = cyclic_records
            .iter_mut()
            .enumerate()
            .find(|(_, record)| record.first() == Some(&3))
            .ok_or("expression record")?;
        expression
            .get_mut(11..15)
            .ok_or("expression header reference")?
            .copy_from_slice(&u32::try_from(position)?.to_le_bytes());
        let cyclic = super::envelope_roots(
            cyclic_records,
            &indices,
            &rules,
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        assert!(
            crate::wire_decode::inspect_roots(
                &mut Cas::new(Limits::blind_cubic())?,
                &cyclic,
                &mut Budget::new(Limits::blind_cubic())?
            )
            .is_err()
        );
        let reversed = super::envelope_roots(
            records.into_iter().rev().collect(),
            &indices,
            &rules,
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        assert!(
            crate::wire_decode::inspect_roots(
                &mut Cas::new(Limits::blind_cubic())?,
                &reversed,
                &mut Budget::new(Limits::blind_cubic())?
            )
            .is_err()
        );
        Ok(())
    }

    /// Large synthetic judgments never inflate the ordinary dependency-slot representation.
    /// ´claim:cas:wire-entity-reference-storage´
    /// ´test:unit:wire-entity-reference-storage´
    #[test]
    fn wire_entity_reference_storage() {
        assert!(std::mem::size_of::<Entity>() <= 32);
        assert!(std::mem::size_of::<(usize, Entity)>() <= 40);
    }

    /// Ready descriptors use child structural bytes rather than local serial order.
    /// ´test:unit:ready-reference-order´
    #[test]
    fn ready_reference_order() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        let mut budget = Budget::new(Limits::default())?;
        let left = LogicalId {
            kind: VertexKind::Region,
            serial: 9,
        };
        let right = LogicalId {
            kind: VertexKind::Region,
            serial: 2,
        };
        let record = Record {
            tag: 1,
            layer: Layer::Logic,
            space: None,
            payload: vec![0; 8],
            rational_bits: 0,
            references: vec![(0, Entity::Object(left)), (4, Entity::Object(right))],
            sets: vec![vec![0, 1]],
            row_sets: Vec::new(),
            rule: None,
        };
        let mut assigned = BTreeMap::new();
        assigned.insert(Key::Object(left), (7, vec![2]));
        assert!(ready(&cas, &record, &assigned, None, &mut budget)?.is_none());
        assigned.insert(Key::Object(right), (4, vec![1]));
        let descriptor =
            ready(&cas, &record, &assigned, None, &mut budget)?.ok_or("ready record withheld")?;
        assert_eq!(
            descriptor.get(11..),
            Some([4, 0, 0, 0, 7, 0, 0, 0].as_slice())
        );
        Ok(())
    }

    /// Independent ready records retain their complete descriptors until their canonical turn.
    /// ´test:unit:ready-descriptor-reuse-keeps-exact-bytes´
    #[test]
    fn ready_descriptor_reuse_keeps_exact_bytes() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        let mut records = BTreeMap::new();
        let mut expected = Vec::new();
        let assigned = BTreeMap::new();
        for tag in [1, 2, 3] {
            let record = independent_record(tag);
            expected.push(
                ready(
                    &cas,
                    &record,
                    &assigned,
                    None,
                    &mut Budget::new(Limits::default())?,
                )?
                .ok_or("descriptor")?,
            );
            records.insert(
                Key::Guard(vec![tag]),
                super::PendingRecord::new(Arc::new(record)),
            );
        }
        let (_, first) = super::take_ready(
            &cas,
            &mut records,
            &assigned,
            &mut Budget::new(Limits::default())?,
        )?;
        assert_eq!(first, expected[0]);
        for (index, ceiling) in [(1, 2), (2, 1)] {
            let mut refused = Budget::new(Limits {
                work: ceiling - 1,
                ..Limits::default()
            })?;
            assert!(super::take_ready(&cas, &mut records, &assigned, &mut refused).is_err());
            let mut exact = Budget::new(Limits {
                work: ceiling,
                ..Limits::default()
            })?;
            let (_, actual) = super::take_ready(&cas, &mut records, &assigned, &mut exact)?;
            assert_eq!(actual, expected[index]);
            assert_eq!(exact.usage().work, ceiling);
        }
        Ok(())
    }

    /// Complete payload and layer differences remain different even after both records become ready.
    /// ´test:unit:ready-descriptor-reuse-separates-content´
    #[test]
    fn ready_descriptor_reuse_separates_content() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        let mut records = BTreeMap::new();
        let assigned = BTreeMap::new();
        let mut expected = Vec::new();
        for change in 0_u8..4 {
            let mut record = independent_record(1);
            record.payload[0] = change;
            if change == 3 {
                record.layer = Layer::Pointwise;
            }
            expected.push(
                ready(
                    &cas,
                    &record,
                    &assigned,
                    None,
                    &mut Budget::new(Limits::default())?,
                )?
                .ok_or("descriptor")?,
            );
            records.insert(
                Key::Guard(vec![change]),
                super::PendingRecord::new(Arc::new(record)),
            );
        }
        expected.sort();
        expected.dedup();
        assert_eq!(expected.len(), 4);
        for descriptor in expected {
            let (_, actual) = super::take_ready(
                &cas,
                &mut records,
                &assigned,
                &mut Budget::new(Limits::default())?,
            )?;
            assert_eq!(actual, descriptor);
        }
        Ok(())
    }

    /// Every insufficient ordering Work limit refuses without publishing a partial table.
    /// ´claim:cas:ordering-refuses-below-every-work-boundary´
    /// ´test:unit:ordering-refuses-below-every-work-boundary´
    #[test]
    fn ordering_refuses_below_every_work_boundary() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        let mut budget = Budget::new(Limits::default())?;
        let expected = order(&cas, ordering_boundary_records(), &mut budget)?;
        let work = budget.usage().work;
        assert!(work > 0);
        for limit in 0..work {
            let mut refused = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            assert!(
                order(&cas, ordering_boundary_records(), &mut refused).is_err(),
                "ordering accepted Work limit {limit} below {work}"
            );
        }
        let mut exact = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        assert_eq!(
            order(&cas, ordering_boundary_records(), &mut exact)?,
            expected
        );
        assert_eq!(exact.usage().work, work);
        Ok(())
    }

    /// Distinct object keys with identical descriptors share one backward reference index.
    /// ´claim:cas:ordering-coalesces-identical-records´
    /// ´test:unit:ordering-coalesces-identical-records´
    #[test]
    fn ordering_coalesces_identical_records() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        let mut budget = Budget::new(Limits::default())?;
        let left = LogicalId {
            kind: VertexKind::Region,
            serial: 0,
        };
        let right = LogicalId {
            kind: VertexKind::Region,
            serial: 1,
        };
        let root = LogicalId {
            kind: VertexKind::Region,
            serial: 2,
        };
        let mut records = BTreeMap::new();
        for id in [left, right] {
            records.insert(
                Key::Object(id),
                PendingRecord::new(Arc::new(independent_record(1))),
            );
        }
        let mut record = independent_record(2);
        record.payload = vec![0; 8];
        record.references = vec![(0, Entity::Object(left)), (4, Entity::Object(right))];
        records.insert(Key::Object(root), PendingRecord::new(Arc::new(record)));
        let (bytes, assigned) = order(&cas, records, &mut budget)?;
        assert_eq!(bytes.len(), 2);
        assert_eq!(assigned.get(&Key::Object(left)).ok_or("left index")?.0, 0);
        assert_eq!(assigned.get(&Key::Object(right)).ok_or("right index")?.0, 0);
        let (index, descriptor) = assigned.get(&Key::Object(root)).ok_or("root index")?;
        assert_eq!(*index, 1);
        assert_eq!(descriptor.get(11..), Some([0; 8].as_slice()));
        assert_eq!(bytes.get(1), Some(descriptor));
        Ok(())
    }

    /// Tied leaves release both lower-sorting parents independently of allocation serials.
    /// ´claim:cas:ordering-tied-leaves-ignore-allocation-order´
    /// ´test:unit:ordering-tied-leaves-ignore-allocation-order´
    #[test]
    fn ordering_tied_leaves_ignore_allocation_order() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        let mut tables = Vec::new();
        for reverse in [false, true] {
            let mut budget = Budget::new(Limits::default())?;
            let (bytes, assigned) = order(&cas, tied_leaf_records(reverse), &mut budget)?;
            for serial in 0..2 {
                let key = Key::Object(LogicalId {
                    kind: VertexKind::Occurrence,
                    serial,
                });
                assert_eq!(assigned.get(&key).ok_or("leaf index")?.0, 0);
            }
            tables.push(bytes);
        }
        assert_eq!(tables[0], tables[1]);
        assert_eq!(
            tables[0],
            vec![
                vec![3, 6, 0, 0, 0, 1, 0, 0, 0, 0, 0],
                vec![1, 10, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
                vec![2, 10, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
            ]
        );
        Ok(())
    }

    /// Coalescing tied keys refuses every insufficient Work budget without a partial table.
    /// ´claim:cas:ordering-tied-leaves-work-boundaries´
    /// ´test:unit:ordering-tied-leaves-work-boundaries´
    #[test]
    fn ordering_tied_leaves_work_boundaries() -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::default())?;
        for reverse in [false, true] {
            let mut budget = Budget::new(Limits::default())?;
            let expected = order(&cas, tied_leaf_records(reverse), &mut budget)?;
            let work = budget.usage().work;
            for limit in 0..work {
                let mut refused = Budget::new(Limits {
                    work: limit,
                    ..Limits::default()
                })?;
                let rejected = order(&cas, tied_leaf_records(reverse), &mut refused).is_err();
                assert!(
                    rejected,
                    "ordering accepted Work limit {limit} below {work}"
                );
            }
            let mut exact = Budget::new(Limits {
                work,
                ..Limits::default()
            })?;
            assert_eq!(
                order(&cas, tied_leaf_records(reverse), &mut exact)?,
                expected
            );
            assert_eq!(exact.usage().work, work);
        }
        Ok(())
    }

    /// Reverse only the serials of identical leaves, retaining each parent's content.
    fn tied_leaf_records(reverse: bool) -> BTreeMap<Key, PendingRecord> {
        let mut records = BTreeMap::new();
        for serial in 0_u8..2 {
            let leaf = LogicalId {
                kind: VertexKind::Occurrence,
                serial: u64::from(if reverse { 1 - serial } else { serial }),
            };
            let mut record = independent_record(3);
            record.payload.clear();
            records.insert(Key::Object(leaf), PendingRecord::new(Arc::new(record)));
            let mut parent = independent_record(serial + 1);
            parent.payload = vec![0; 4];
            parent.references.push((0, Entity::Object(leaf)));
            records.insert(
                Key::Object(LogicalId {
                    kind: VertexKind::Expression,
                    serial: u64::from(serial),
                }),
                PendingRecord::new(Arc::new(parent)),
            );
        }
        records
    }

    /// Both unordered members and certificate rows exceed the sort's small-input path.
    fn ordering_boundary_records() -> BTreeMap<Key, PendingRecord> {
        let mut records = BTreeMap::new();
        let mut root = independent_record(2);
        root.payload = vec![0; 128];
        root.payload.extend(0_u8..32);
        let mut members = Vec::new();
        for serial in 0_u8..32 {
            let id = LogicalId {
                kind: VertexKind::Region,
                serial: u64::from(serial),
            };
            let mut leaf = independent_record(1);
            leaf.payload = vec![(serial * 5) % 32];
            records.insert(Key::Object(id), PendingRecord::new(Arc::new(leaf)));
            root.references
                .push((usize::from(serial) * 4, Entity::Object(id)));
            members.push(Entity::Object(id));
        }
        root.sets.push((0..32).collect());
        root.row_sets.push((128, 1, members));
        records.insert(
            Key::Object(LogicalId {
                kind: VertexKind::Region,
                serial: 32,
            }),
            PendingRecord::new(Arc::new(root)),
        );
        records
    }

    /// Synthetic independent records isolate ordering from graph admission.
    fn independent_record(tag: u8) -> Record {
        Record {
            tag,
            layer: Layer::Logic,
            space: None,
            payload: vec![tag; 64],
            rational_bits: 0,
            references: Vec::new(),
            sets: Vec::new(),
            row_sets: Vec::new(),
            rule: None,
        }
    }
}
