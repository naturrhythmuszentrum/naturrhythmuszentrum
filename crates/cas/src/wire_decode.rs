// SPDX-License-Identifier: AGPL-3.0-only
//! Independent bounded import of the sole typed witness language.

use std::collections::BTreeSet;

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{HypothesisRef, Layer};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, size};
use crate::proof_model::{ApplicationDraft, GuardedObligation, Judgment, VerifiedWitness};
use crate::rule::{PRIMITIVES, Primitive};
use crate::wire_read::{Reader, invalid};

/// Static untrusted-input location.
const AT: Location = Location::new("typed witness import");

/// Only earlier, successfully admitted records can be referenced.
#[derive(Debug)]
pub(crate) enum Decoded {
    /// Untrusted finite series statement with complete declared conditions.
    SeriesStatement(Box<crate::series::portable::Claim>),
    /// Mathematical graph object, never a receipt.
    Object(Handle),
    /// Complete guarded predicate.
    Guard(GuardedObligation),
    /// Typed proposition with empty residuals until conclusion reconstruction.
    Statement(Judgment),
    /// Independently checked application proof.
    Application(Handle),
    /// Complete checked root theorem.
    Conclusion(VerifiedWitness),
    /// Validated shared original source and its canonical child references.
    UnionRoot(std::sync::Arc<DecodedUnionRoot>),
    /// Typed bridge dependencies pending path replay against the shared root.
    UnionBridge(Box<DecodedUnionBridge>),
}

/// A pending union root after every child has been checked in this store.
#[derive(Clone, Debug)]
pub(crate) struct DecodedUnionRoot {
    /// Canonical source scope, binding table and child identities.
    pub(crate) closure: crate::wire_build::UnionRootClosure,
    /// Source request reconstructed from the checked root binding table.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the union receipt consumes the checked source scope"
        )
    )]
    pub(crate) sources: crate::enclosure::lc_future_ray::FutureRayRequest,
}

/// No bridge authority is granted until its occurrence paths are replayed.
#[derive(Clone, Debug)]
pub(crate) struct DecodedUnionBridge {
    /// The common decoded root and checked child ordering.
    pub(crate) root: std::sync::Arc<DecodedUnionRoot>,
    /// Child position in that ordering.
    pub(crate) child: u32,
    /// Complete decoded attachment claim awaiting independent comparison.
    pub(crate) claim: crate::wire_build::UnionBridgeClaim,
    /// Direction transcript in the existing bridge encoding.
    pub(crate) transcript: Vec<u8>,
    /// Typed graph references in the transcript's canonical key order.
    pub(crate) paths: Vec<Handle>,
}

/// One canonical table containing the shared root, pending bridges and proofs.
#[derive(Clone, Debug)]
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the union receipt consumes these decoded dependencies"
    )
)]
pub(crate) struct DecodedUnionDependencies {
    /// Original question and reconstructed source scope.
    pub(crate) root: std::sync::Arc<DecodedUnionRoot>,
    /// Ordered bridge records, still requiring expected-claim comparison.
    pub(crate) bridges: Vec<DecodedUnionBridge>,
    /// Ordered cover, selector and face proof roots.
    pub(crate) proofs: Vec<Handle>,
    /// Ordered semantic objects used by the cover transcript.
    pub(crate) objects: Vec<Handle>,
}

/// A typed reference cannot target a later record or the wrong record category.
pub(crate) fn reference<'a>(
    reader: &mut Reader<'_, '_>,
    records: &'a [Decoded],
) -> Result<&'a Decoded, Fault> {
    let index = usize::try_from(reader.index()?).map_err(|_| invalid())?;
    records.get(index).ok_or_else(invalid)
}

/// Read an earlier semantic object reference.
pub(crate) fn object(reader: &mut Reader<'_, '_>, records: &[Decoded]) -> Result<Handle, Fault> {
    let Decoded::Object(value) = reference(reader, records)? else {
        return Err(invalid());
    };
    Ok(value.clone())
}

/// Reopen one already decoded proof root as a scoped checked witness.
pub(crate) fn checked_proof_witness(
    cas: &Cas,
    proof: Handle,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    let application = crate::proof_view::application(cas, cas.checked(&proof, budget)?, budget)?;
    Ok(VerifiedWitness {
        proof,
        judgment: application.judgment,
        hypotheses: application.conditions.hypotheses,
        bytes: Vec::new(),
    })
}

/// Read an explicitly absent or present semantic object.
pub(crate) fn optional(
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
) -> Result<Option<Handle>, Fault> {
    if reader.boolean()? {
        Ok(Some(object(reader, records)?))
    } else {
        Ok(None)
    }
}

/// Bound a semantic object vector before reservation or iteration.
pub(crate) fn objects(
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
    kind: BudgetKind,
) -> Result<Vec<Handle>, Fault> {
    let count = reader.count(kind, 4, 64)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        result.push(object(reader, records)?);
    }
    Ok(result)
}

/// Read a sorted manifest containing only executable exact semantic versions.
fn manifest(reader: &mut Reader<'_, '_>) -> Result<Vec<Primitive>, Fault> {
    let count = reader.count(BudgetKind::ProofNodes, 8, 64)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut previous = String::new();
    for _ in 0..count {
        let key = reader.name()?;
        let version = reader.index()?;
        if key <= previous {
            return Err(invalid());
        }
        let primitive = PRIMITIVES
            .iter()
            .find(|rule| {
                let spec = rule.specification();
                spec.key == key && spec.version == version && spec.available
            })
            .copied()
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedVersion, AT))?;
        previous = key;
        result.push(primitive);
    }
    Ok(result)
}

/// Reconstruct the entire table, then require exact canonical bytes before the caller publishes it.
pub(crate) fn inspect(
    cas: &mut Cas,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    let _attribution = crate::work_observation::Scope::phase("wire admission");
    crate::work_observation::observe!(budget, AT, {
        magic(bytes)?;
        let mut reader = Reader::new(bytes, budget)?;
        reader.take(8)?;
        let records = table_records(cas, &mut reader)?;
        let root = usize::try_from(reader.index()?).map_err(|_| invalid())?;
        reader.finished()?;
        let Decoded::Conclusion(witness) = records.get(root).ok_or_else(invalid)? else {
            return Err(invalid());
        };
        if witness.bytes != bytes {
            return Err(invalid());
        }
        Ok(witness.clone())
    })
}

/// Admit the same canonical record language with ordered object roots.
/// A producer must still compare the independently expected claim after import.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the portable union receipt imports shared roots")
)]
pub(crate) fn inspect_roots(
    cas: &mut Cas,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    if !bytes.starts_with(b"NRZDEP05") {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let mut reader = Reader::new(bytes, budget)?;
    reader.take(8)?;
    let records = table_records(cas, &mut reader)?;
    let count = reader.count(BudgetKind::Vertices, 4, 64)?;
    if count == 0 {
        return Err(invalid());
    }
    let mut roots = Vec::new();
    roots
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let index = usize::try_from(reader.index()?).map_err(|_| invalid())?;
        let Decoded::Object(handle) = records.get(index).ok_or_else(invalid)? else {
            return Err(invalid());
        };
        roots.push(handle.clone());
    }
    reader.finished()?;
    let entities = roots
        .iter()
        .map(|handle| crate::wire_build::Entity::Object(handle.logical_id()))
        .collect();
    let (records, indices, rules, _) = crate::wire_build::indexed_roots(cas, entities, budget)?;
    if crate::wire_build::envelope_roots(records, &indices, &rules, budget)? != bytes {
        return Err(invalid());
    }
    Ok(roots)
}

/// Import ordered checked ray roots for a dependent union replay.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the union receipt imports ordered checked child roots"
    )
)]
pub(crate) fn inspect_checked_future_ray_roots(
    cas: &mut Cas,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<Vec<crate::graph::CheckedFutureRay>, Fault> {
    let roots = inspect_roots(cas, bytes, budget)?;
    let mut children = Vec::new();
    children
        .try_reserve_exact(roots.len())
        .map_err(|_| Fault::allocation(AT))?;
    for root in &roots {
        children.push(cas.checked_future_ray_from_handle(root, budget)?);
    }
    Ok(children)
}

/// Import one canonical union root record after its checked child dependencies.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the union receipt imports its shared root record")
)]
pub(crate) fn inspect_union_root(
    cas: &mut Cas,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<std::sync::Arc<DecodedUnionRoot>, Fault> {
    if !bytes.starts_with(b"NRZDEP05") {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let mut reader = Reader::new(bytes, budget)?;
    reader.take(8)?;
    let mut records = table_records(cas, &mut reader)?;
    if reader.count(BudgetKind::Vertices, 4, 64)? != 1 {
        return Err(invalid());
    }
    let root = usize::try_from(reader.index()?).map_err(|_| invalid())?;
    reader.finished()?;
    if root >= records.len() {
        return Err(invalid());
    }
    let Decoded::UnionRoot(root) = records.swap_remove(root) else {
        return Err(invalid());
    };
    let entities = vec![crate::wire_build::Entity::UnionRoot(std::sync::Arc::new(
        root.closure.clone(),
    ))];
    let (records, indices, rules, _) = crate::wire_build::indexed_roots(cas, entities, budget)?;
    if crate::wire_build::envelope_roots(records, &indices, &rules, budget)? != bytes {
        return Err(invalid());
    }
    Ok(root)
}

/// Decode a typed bridge closure without treating its pending paths as proof.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the union receipt replays the pending bridge")
)]
pub(crate) fn inspect_union_bridge(
    cas: &mut Cas,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<DecodedUnionBridge, Fault> {
    if !bytes.starts_with(b"NRZDEP05") {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let mut reader = Reader::new(bytes, budget)?;
    reader.take(8)?;
    let mut records = table_records(cas, &mut reader)?;
    if reader.count(BudgetKind::Vertices, 4, 64)? != 1 {
        return Err(invalid());
    }
    let root = usize::try_from(reader.index()?).map_err(|_| invalid())?;
    reader.finished()?;
    if root >= records.len() {
        return Err(invalid());
    }
    let Decoded::UnionBridge(bridge) = records.swap_remove(root) else {
        return Err(invalid());
    };
    let entities = vec![crate::wire_build::Entity::UnionBridge(Box::new(
        crate::wire_build::UnionBridgeClosure {
            root: std::sync::Arc::new(bridge.root.closure.clone()),
            child: bridge.child,
            claim: bridge.claim.clone(),
            transcript: bridge.transcript.clone(),
            paths: bridge.paths.iter().map(Handle::logical_id).collect(),
        },
    ))];
    let (records, indices, rules, _) = crate::wire_build::indexed_roots(cas, entities, budget)?;
    if crate::wire_build::envelope_roots(records, &indices, &rules, budget)? != bytes {
        return Err(invalid());
    }
    Ok(*bridge)
}

/// Import one canonical multi-root dependency table for a union receipt.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the union receipt imports the complete closure")
)]
pub(crate) fn inspect_union_dependencies(
    cas: &mut Cas,
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<DecodedUnionDependencies, Fault> {
    if !bytes.starts_with(b"NRZDEP05") {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let mut reader = Reader::new(bytes, budget)?;
    reader.take(8)?;
    let records = table_records(cas, &mut reader)?;
    let count = reader.count(BudgetKind::Vertices, 4, 64)?;
    if count == 0 {
        return Err(invalid());
    }
    let mut roots = Vec::new();
    roots
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let index = usize::try_from(reader.index()?).map_err(|_| invalid())?;
        roots.push(records.get(index).ok_or_else(invalid)?);
    }
    reader.finished()?;
    let Some(Decoded::UnionRoot(root)) = roots.first() else {
        return Err(invalid());
    };
    let root = std::sync::Arc::clone(root);
    let mut bridges = Vec::new();
    let mut proofs = Vec::new();
    let mut objects = Vec::new();
    let mut seen_object = false;
    for entry in roots.iter().skip(1) {
        match entry {
            Decoded::UnionBridge(bridge) if proofs.is_empty() && !seen_object => {
                if bridge.root.closure.question != root.closure.question
                    || bridge.root.closure.scope != root.closure.scope
                    || bridge.root.closure.bindings != root.closure.bindings
                    || bridge.root.closure.children != root.closure.children
                {
                    return Err(invalid());
                }
                bridges.push((**bridge).clone());
            }
            Decoded::Application(proof) if !seen_object => proofs.push(proof.clone()),
            Decoded::Conclusion(witness) if !seen_object => {
                proofs.push(witness.proof().clone());
            }
            Decoded::Object(object) => {
                seen_object = true;
                objects.push(object.clone());
            }
            _ => return Err(invalid()),
        }
    }
    let mut entities = Vec::new();
    entities
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let shared_root = std::sync::Arc::new(root.closure.clone());
    entities.push(crate::wire_build::Entity::UnionRoot(std::sync::Arc::clone(
        &shared_root,
    )));
    for bridge in &bridges {
        entities.push(crate::wire_build::Entity::UnionBridge(Box::new(
            crate::wire_build::UnionBridgeClosure {
                root: std::sync::Arc::clone(&shared_root),
                child: bridge.child,
                claim: bridge.claim.clone(),
                transcript: bridge.transcript.clone(),
                paths: bridge.paths.iter().map(Handle::logical_id).collect(),
            },
        )));
    }
    for proof in &proofs {
        entities.push(crate::wire_build::Entity::Object(proof.logical_id()));
    }
    for object in &objects {
        entities.push(crate::wire_build::Entity::Object(object.logical_id()));
    }
    let (records, indices, rules, _) = crate::wire_build::indexed_roots(cas, entities, budget)?;
    if crate::wire_build::envelope_roots(records, &indices, &rules, budget)? != bytes {
        return Err(invalid());
    }
    Ok(DecodedUnionDependencies {
        root,
        bridges,
        proofs,
        objects,
    })
}

/// Decode one shared manifest and record body for either root trailer.
fn table_records(cas: &mut Cas, reader: &mut Reader<'_, '_>) -> Result<Vec<Decoded>, Fault> {
    let manifest = manifest(reader)?;
    let count = reader.count(BudgetKind::Vertices, 11, 512)?;
    let mut records = Vec::new();
    records
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut unique = BTreeSet::new();
    for _ in 0..count {
        let tag = reader.byte()?;
        let length = reader.count(BudgetKind::WitnessBytes, 1, 2)?;
        let payload = reader.take(length)?;
        reader.budget.work(
            size(payload.len(), AT)?
                .checked_mul(size(unique.len(), AT)?.checked_add(1).ok_or_else(invalid)?)
                .ok_or_else(invalid)?,
            AT,
        )?;
        if !unique.insert((tag, payload)) {
            return Err(invalid());
        }
        let mut part = Reader::new(payload, reader.budget)?;
        if part.index()? != 1 {
            return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
        }
        let layer = match part.byte()? {
            0 => Layer::Logic,
            1 => Layer::Pointwise,
            2 => Layer::Distribution,
            _ => return Err(invalid()),
        };
        let space = optional(&mut part, &records)?;
        if let Some(space) = &space {
            let id = cas.checked(space, part.budget)?;
            cas.state.space(id, part.budget)?;
        }
        let record = decode(cas, tag, layer, space, &mut part, &records, &manifest)?;
        part.finished()?;
        records.push(record);
    }
    Ok(records)
}

/// Interpret only the admitted record language, never serialized proof-status flags.
fn decode(
    cas: &mut Cas,
    tag: u8,
    layer: Layer,
    space: Option<Handle>,
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
    manifest: &[Primitive],
) -> Result<Decoded, Fault> {
    match tag {
        0..=8 | 13..=38 => {
            crate::wire_objects::decode(cas, tag, layer, space.as_ref(), reader, records)
                .map(Decoded::Object)
        }
        9 => {
            let value = GuardedObligation {
                home: object(reader, records)?,
                scope: reader.scope()?,
                layer,
                space,
                region: object(reader, records)?,
                predicate: object(reader, records)?,
            };
            crate::statement::validate_guard(cas, &value, reader.budget)?;
            Ok(Decoded::Guard(value))
        }
        10 => {
            let value = Judgment {
                context: object(reader, records)?,
                layer,
                space,
                statement: crate::wire_statement::statement(reader, records)?,
                residuals: Vec::new(),
            };
            crate::proof_view::validate_judgment(cas, &value, reader.budget)?;
            Ok(Decoded::Statement(value))
        }
        39..=41 => crate::series::portable::decode(
            cas,
            tag,
            layer,
            space.as_ref(),
            reader,
            records,
            manifest,
        ),
        42 => checked_future_ray(cas, layer, space.as_ref(), reader, records),
        43 => union_root(cas, layer, space.as_ref(), reader, records),
        44 => union_bridge(layer, space.as_ref(), reader, records),
        11 => application(cas, layer, space.as_ref(), reader, records, manifest),
        12 => conclusion(cas, layer, space.as_ref(), reader, records),
        _ => Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT)),
    }
}

/// Reconstruct one root source using earlier checked child records only.
fn union_root(
    cas: &mut Cas,
    layer: Layer,
    space: Option<&Handle>,
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
) -> Result<Decoded, Fault> {
    if layer != Layer::Logic || space.is_some() {
        return Err(invalid());
    }
    let question = crate::enclosure::lc_joint::Question {
        context: object(reader, records)?,
        variables: objects(reader, records, BudgetKind::MatrixEntries)?,
        constraints: objects(reader, records, BudgetKind::MatrixEntries)?,
        predicates: objects(reader, records, BudgetKind::MatrixEntries)?,
        denominators: objects(reader, records, BudgetKind::MatrixEntries)?,
        queries: objects(reader, records, BudgetKind::MatrixEntries)?,
        solve_problem: optional(reader, records)?,
        solve_domain: optional(reader, records)?,
    };
    crate::enclosure::lc_joint::authenticate_original_question(cas, &question, reader.budget)?;
    let scope_len = reader.count(BudgetKind::WitnessBytes, 1, 1)?;
    let scope = reader.take(scope_len)?;
    let table_len = reader.count(BudgetKind::WitnessBytes, 1, 1)?;
    let table = reader.take(table_len)?;
    let count = reader.count(BudgetKind::Vertices, 4, 64)?;
    let mut children = Vec::new();
    children
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut identities = Vec::new();
    identities
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let handle = object(reader, records)?;
        children.push(cas.checked_future_ray_from_handle(&handle, reader.budget)?);
        identities.push(handle.logical_id());
    }
    let original = crate::enclosure::lc_future_ray::decode_original_scope(scope, reader.budget)?;
    let bindings = crate::enclosure::lc_future_union::dependencies::decode_root_bindings(
        table,
        original.branches.len(),
        reader.budget,
    )?;
    let sources = crate::enclosure::lc_future_union::dependencies::reconstruct_root_sources(
        cas,
        scope,
        &children,
        &bindings,
        reader.budget,
    )?;
    Ok(Decoded::UnionRoot(std::sync::Arc::new(DecodedUnionRoot {
        closure: crate::wire_build::UnionRootClosure {
            question,
            scope: scope.to_vec(),
            bindings: table.to_vec(),
            children: identities,
        },
        sources,
    })))
}

/// Keep one bridge pending until its independently expected claim is available.
fn union_bridge(
    layer: Layer,
    space: Option<&Handle>,
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
) -> Result<Decoded, Fault> {
    if layer != Layer::Logic || space.is_some() {
        return Err(invalid());
    }
    let Decoded::UnionRoot(root) = reference(reader, records)? else {
        return Err(invalid());
    };
    let child = reader.index()?;
    if child as usize >= root.closure.children.len() {
        return Err(invalid());
    }
    let claim = union_bridge_claim(reader, records)?;
    let length = reader.count(BudgetKind::WitnessBytes, 1, 0)?;
    if length < 8 {
        return Err(invalid());
    }
    let transcript = reader.take(length)?;
    if !transcript.starts_with(b"NRZLFBM1")
        && !transcript.starts_with(b"NRZLFBM2")
        && !transcript.starts_with(b"NRZLFBI1")
    {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let paths = bridge_paths(reader, records)?;
    Ok(Decoded::UnionBridge(Box::new(DecodedUnionBridge {
        root: std::sync::Arc::clone(root),
        child,
        claim,
        transcript: transcript.to_vec(),
        paths,
    })))
}

/// A bridge path may cite original objects or earlier checked proof applications.
fn bridge_paths(reader: &mut Reader<'_, '_>, records: &[Decoded]) -> Result<Vec<Handle>, Fault> {
    let count = reader.count(BudgetKind::ProofNodes, 4, 64)?;
    let mut paths = Vec::new();
    paths
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        paths.push(match reference(reader, records)? {
            Decoded::Object(handle) | Decoded::Application(handle) => handle.clone(),
            Decoded::Conclusion(witness) => witness.proof().clone(),
            _ => return Err(invalid()),
        });
    }
    Ok(paths)
}

/// Decode every typed attachment field before the bridge can be rechecked.
fn union_bridge_claim(
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
) -> Result<crate::wire_build::UnionBridgeClaim, Fault> {
    use crate::wire_build::{
        UnionBridgeClaim, UnionBridgeCoordinates, UnionBridgeObservation, UnionInitialRestriction,
    };
    let cell = object(reader, records)?;
    let future_time = object(reader, records)?;
    let rate = object(reader, records)?;
    let initial = object(reader, records)?;
    let clock = optional(reader, records)?;
    let offset = optional(reader, records)?;
    let count = reader.count(BudgetKind::MatrixEntries, 5, 64)?;
    let mut observations = Vec::new();
    observations
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        observations.push(UnionBridgeObservation {
            time: optional(reader, records)?,
            error: optional(reader, records)?,
            turn: object(reader, records)?,
        });
    }
    let role_count = reader.count(BudgetKind::MatrixEntries, 4, 4)?;
    let mut roles = Vec::new();
    roles
        .try_reserve_exact(role_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..role_count {
        roles.push(reader.index()?);
    }
    let occurrence_count = reader.count(BudgetKind::MatrixEntries, 8, 8)?;
    let mut occurrences = Vec::new();
    occurrences
        .try_reserve_exact(occurrence_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..occurrence_count {
        occurrences.push([reader.index()?, reader.index()?]);
    }
    let guard_count = reader.count(BudgetKind::MatrixEntries, 8, 8)?;
    let mut leaf_guards = Vec::new();
    leaf_guards
        .try_reserve_exact(guard_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..guard_count {
        leaf_guards.push([reader.index()?, reader.index()?]);
    }
    let restriction_count = reader.count(BudgetKind::MatrixEntries, 32, 32)?;
    let mut restrictions = Vec::new();
    restrictions
        .try_reserve_exact(restriction_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..restriction_count {
        restrictions.push(UnionInitialRestriction {
            source_position: reader.index()?,
            source_version: reader.unsigned()?,
            initial_role: reader.index()?,
            declaration: reader.index()?,
            root: [reader.index()?, reader.index()?],
            child_occurrence: reader.index()?,
        });
    }
    let branch = [reader.index()?, reader.index()?];
    let start = crate::enclosure::lc_affine_fibre::PiAffine {
        base: reader.rational()?,
        pi: reader.rational()?,
    };
    let direction = reader.byte()?;
    if direction > 1 {
        return Err(invalid());
    }
    Ok(UnionBridgeClaim {
        cell,
        future_time,
        coordinates: UnionBridgeCoordinates {
            rate,
            initial,
            clock,
            offset,
            observations,
        },
        roles,
        occurrences,
        leaf_guards,
        restrictions,
        branch,
        start,
        direction,
    })
}

/// Recheck a portable child theorem before its graph judgment is published.
fn checked_future_ray(
    cas: &mut Cas,
    layer: Layer,
    space: Option<&Handle>,
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
) -> Result<Decoded, Fault> {
    if layer != Layer::Logic || space.is_some() {
        return Err(invalid());
    }
    let context = object(reader, records)?;
    let original_len = reader.count(BudgetKind::WitnessBytes, 1, 1)?;
    let original = reader.take(original_len)?;
    let source_len = reader.count(BudgetKind::WitnessBytes, 1, 1)?;
    let sources = reader.take(source_len)?;
    let proposal_len = reader.count(BudgetKind::WitnessBytes, 1, 1)?;
    let proposal = reader.take(proposal_len)?;
    let request =
        crate::enclosure::lc_future_ray::decode_request_scopes(original, sources, reader.budget)?;
    if crate::enclosure::lc_future_ray::request_scope(&request, reader.budget)? != original
        || crate::enclosure::lc_future_ray::certificate_scope(&request, reader.budget)? != sources
    {
        return Err(invalid());
    }
    let certificate =
        crate::enclosure::lc_future_ray::FutureRayCertificate::from_bytes(proposal, reader.budget)?;
    let receipt = cas.check_lc_future_ray(&request, &certificate, reader.budget)?;
    let checked = cas.retain_checked_future_ray(receipt, &context, reader.budget)?;
    Ok(Decoded::Object(checked.handle().clone()))
}

/// Invoke the same independent primitive matcher on already checked premise records.
fn application(
    cas: &mut Cas,
    layer: Layer,
    space: Option<&Handle>,
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
    manifest: &[Primitive],
) -> Result<Decoded, Fault> {
    let _attribution = crate::work_observation::Scope::phase("application reconstruction");
    crate::work_observation::observe!(reader.budget, crate::error::Location::new(""), {
        let rule = *manifest
            .get(usize::try_from(reader.index()?).map_err(|_| invalid())?)
            .ok_or_else(invalid)?;
        let Decoded::Statement(judgment) = reference(reader, records)? else {
            return Err(invalid());
        };
        if judgment.layer != layer || judgment.space.as_ref() != space {
            return Err(invalid());
        }
        let count = reader.count(BudgetKind::ProofNodes, 4, 512)?;
        crate::proof_view::premise_arity(cas, rule, &judgment.statement, count, reader.budget, AT)?;
        let mut ids = Vec::new();
        ids.try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..count {
            let proof = crate::series::portable::proof(reader, records)?;
            ids.push(cas.checked(proof, reader.budget)?);
        }
        let bytes = crate::proof_view::premises_bytes(cas, &ids, reader.budget, AT)?;
        let substitutions = crate::wire_statement::substitutions(reader, records)?;
        let certificate = crate::wire_statement::certificate(reader, records)?;
        let local: Vec<_> = (0..count)
            .map(|index| u32::try_from(index).map_err(|_| invalid()))
            .collect::<Result<_, _>>()?;
        let draft = ApplicationDraft {
            rule,
            context: judgment.context.clone(),
            conclusion: judgment.statement.clone(),
            premises: local,
            substitutions,
            certificate,
        };
        reader.budget.with_retained_payload(bytes, AT, |budget| {
            let mut premises = Vec::new();
            premises
                .try_reserve_exact(count)
                .map_err(|_| Fault::allocation(AT))?;
            for id in &ids {
                premises.push(crate::proof_view::application(cas, *id, budget)?);
            }
            #[cfg(test)]
            let before = budget.usage();
            let mut checked =
                crate::scoped_check::check_application(cas, &draft, &premises, budget)?;
            #[cfg(test)]
            crate::testing::replay_answer::record(rule, &before, &budget.usage())?;
            checked.premises = ids;
            Ok(Decoded::Application(cas.publish_scoped(checked, budget)?))
        })
    })
}

/// Compare reconstructed conditions and qualified hypotheses before sealing the root theorem.
fn conclusion(
    cas: &Cas,
    layer: Layer,
    space: Option<&Handle>,
    reader: &mut Reader<'_, '_>,
    records: &[Decoded],
) -> Result<Decoded, Fault> {
    let _attribution = crate::work_observation::Scope::phase("conclusion reconstruction");
    crate::work_observation::observe!(reader.budget, crate::error::Location::new(""), {
        if !reader.boolean()? {
            return Err(invalid());
        }
        let Decoded::Application(proof) = reference(reader, records)? else {
            return Err(invalid());
        };
        let Decoded::Statement(statement) = reference(reader, records)? else {
            return Err(invalid());
        };
        let mut expected = statement.clone();
        let count = reader.count(BudgetKind::ConditionAtoms, 4, 512)?;
        expected
            .residuals
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..count {
            let Decoded::Guard(guard) = reference(reader, records)? else {
                return Err(invalid());
            };
            expected.residuals.push(guard.clone());
        }
        let count = reader.count(BudgetKind::ConditionAtoms, 12, 96)?;
        let mut hypotheses = Vec::new();
        hypotheses
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..count {
            hypotheses.push(HypothesisRef {
                context: object(reader, records)?,
                slot: reader.small()?,
            });
        }
        let witness = cas.seal_scoped(proof, reader.budget)?;
        expected.residuals = crate::statement::union(cas, &expected.residuals, reader.budget)?;
        if expected.layer != layer
            || expected.space.as_ref() != space
            || expected != witness.judgment
            || hypotheses != witness.hypotheses
        {
            return Err(Fault::invalid(InvalidCode::ConditionMismatch, AT));
        }
        Ok(Decoded::Conclusion(witness))
    })
}

/// Reject every noncurrent magic before any record, manifest or replay-store allocation.
pub(crate) fn magic(bytes: &[u8]) -> Result<(), Fault> {
    if bytes.get(..8) != Some(crate::wire::MAGIC.as_slice()) {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    Ok(())
}

#[cfg(test)]
#[path = "tests/premise_ownership.rs"]
mod premise_ownership;
