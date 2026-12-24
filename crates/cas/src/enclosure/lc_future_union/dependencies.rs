// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical ordered bridge references for a pending union receipt.
//!
//! The enclosing receipt still checks each bridge against its independently
//! expected original cell, child and direction. This list conveys no authority
//! from a local handle or a matching byte string alone.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the union receipt will own the dependency closure"
    )
)]

use super::AT;
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_ray::{self, FutureRayBranch, FutureRayRequest, FutureRaySource};
use crate::encoding::Encoder;
use crate::graph::CheckedFutureRay;
use crate::wire_read::Reader;
use crate::{Cas, Fault, Handle, InvalidCode};
use std::mem::size_of;

/// Portable ordered bridge-reference encoding revision.
const VERSION: u8 = 1;

/// One root-branch certificate source in the shared union closure.
#[derive(Debug)]
pub enum RootBranchBinding<'a> {
    /// Reuse an already checked child branch with identical original request.
    Child {
        /// Position of the already checked child judgment.
        child: usize,
        /// Position of its identical original source branch.
        branch: usize,
    },
    /// Check one distinct root-branch certificate exactly once.
    Own(&'a [u8]),
}

/// Encode the root certificate authority table once beside its source scope.
pub(crate) fn encode_root_bindings(
    bindings: &[RootBranchBinding<'_>],
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZURB01")?;
    out.count(bindings.len())?;
    for binding in bindings {
        match binding {
            RootBranchBinding::Child { child, branch } => {
                out.byte(0)?;
                out.count(*child)?;
                out.count(*branch)?;
            }
            RootBranchBinding::Own(bytes) => {
                out.byte(1)?;
                out.count(bytes.len())?;
                out.raw(bytes)?;
            }
        }
    }
    Ok(out.finish())
}

/// Decode only ordered, bounded table entries; authority comes from reconstruction.
pub(crate) fn decode_root_bindings<'a>(
    bytes: &'a [u8],
    expected_count: usize,
    budget: &mut Budget,
) -> Result<Vec<RootBranchBinding<'a>>, Fault> {
    let mut reader = Reader::new(bytes, budget)?;
    if reader.take(8)? != b"NRZURB01" {
        return Err(invalid());
    }
    let count = reader.count(
        BudgetKind::MatrixEntries,
        1,
        size_of::<RootBranchBinding<'_>>() as u64,
    )?;
    if count != expected_count {
        return Err(invalid());
    }
    let mut bindings = Vec::new();
    bindings
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        bindings.push(match reader.byte()? {
            0 => RootBranchBinding::Child {
                child: reader.index()? as usize,
                branch: reader.index()? as usize,
            },
            1 => {
                let length = reader.count(BudgetKind::WitnessBytes, 1, 0)?;
                RootBranchBinding::Own(reader.take(length)?)
            }
            _ => return Err(invalid()),
        });
    }
    reader.finished()?;
    Ok(bindings)
}

/// Bind every ordered root source branch to authenticated fibre evidence.
pub(crate) fn reconstruct_root_sources(
    cas: &mut Cas,
    scope: &[u8],
    children: &[CheckedFutureRay],
    bindings: &[RootBranchBinding<'_>],
    budget: &mut Budget,
) -> Result<FutureRayRequest, Fault> {
    let original = lc_future_ray::decode_original_scope(scope, budget)?;
    if original.branches.len() != bindings.len() {
        return Err(invalid());
    }
    budget.check(BudgetKind::StagedVertices, bindings.len() as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (bindings.len() as u64)
            .checked_mul(size_of::<FutureRayBranch>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(bindings.len() as u64, AT)?;
    let mut branches = Vec::new();
    branches
        .try_reserve_exact(bindings.len())
        .map_err(|_| Fault::allocation(AT))?;
    for ((id, shift, source), binding) in original.branches.into_iter().zip(bindings) {
        let mut first_match = None;
        for (child_index, checked) in children.iter().enumerate() {
            let (_, request, _, _) = cas.checked_future_ray(checked, budget)?;
            for (branch_index, candidate) in request.branches.iter().enumerate() {
                budget.work(1, AT)?;
                if source.same_request(&candidate.source) {
                    first_match = Some((child_index, branch_index));
                    break;
                }
            }
            if first_match.is_some() {
                break;
            }
        }
        let bound = match binding {
            RootBranchBinding::Child { child, branch } => {
                if first_match != Some((*child, *branch)) {
                    return Err(invalid());
                }
                let checked = children.get(*child).ok_or_else(invalid)?;
                let (_, request, _, _) = cas.checked_future_ray(checked, budget)?;
                let candidate = request.branches.get(*branch).ok_or_else(invalid)?;
                if !source.same_request(&candidate.source) {
                    return Err(invalid());
                }
                candidate.source.clone()
            }
            RootBranchBinding::Own(bytes) => {
                if first_match.is_some() {
                    return Err(invalid());
                }
                let tag = source.tag();
                let candidate = source.with_certificate(tag, bytes, budget)?;
                match &candidate {
                    FutureRaySource::Timing(request, certificate) => {
                        cas.check_lc_affine_timing(request, certificate, budget)?;
                    }
                    FutureRaySource::ClockPhase(request, certificate) => {
                        cas.check_lc_affine_clock_phase(request, certificate, budget)?;
                    }
                    FutureRaySource::TimingClockPhase(request, certificate) => {
                        cas.check_lc_affine_timing_clock_phase(request, certificate, budget)?;
                    }
                }
                candidate
            }
        };
        branches.push(FutureRayBranch {
            id,
            shift,
            source: bound,
        });
    }
    let request = FutureRayRequest {
        form: original.form,
        reference: original.reference,
        safe_reference: original.safe_reference,
        narrowed: original.narrowed,
        epoch: original.epoch,
        branches,
    };
    if lc_future_ray::request_scope(&request, budget)? != scope {
        return Err(invalid());
    }
    Ok(request)
}

/// Directional use of one checked bridge in the parent conclusion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Role {
    /// Original source to future image.
    Forward,
    /// Future image to original source.
    Lift,
}

impl Role {
    /// Portable role byte.
    const fn code(self) -> u8 {
        match self {
            Self::Forward => 0,
            Self::Lift => 1,
        }
    }
}

/// Refusal for a malformed portable bridge-reference list.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Encode checked bridge proof keys in the exact order required by a parent.
///
/// # Errors
/// Refuses a foreign or wrong-kind bridge and any over-limit dependency list.
pub(super) fn encode(
    cas: &Cas,
    bridges: &[(Role, &Handle)],
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let count = u32::try_from(bridges.len()).map_err(|_| invalid())?;
    budget.work(
        (bridges.len() as u64).checked_add(1).ok_or_else(invalid)?,
        AT,
    )?;
    let ref_bytes = (bridges.len() as u64)
        .checked_mul((size_of::<&[u8]>() + size_of::<(Role, u32)>()) as u64)
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedVertices, bridges.len() as u64, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, ref_bytes, AT)?;
    let mut verified: Vec<&[u8]> = Vec::new();
    verified
        .try_reserve_exact(bridges.len())
        .map_err(|_| Fault::allocation(AT))?;
    let mut references = Vec::new();
    references
        .try_reserve_exact(bridges.len())
        .map_err(|_| Fault::allocation(AT))?;
    let mut total = 9_u64
        .checked_add((bridges.len() as u64).checked_mul(5).ok_or_else(invalid)?)
        .ok_or_else(invalid)?;
    for (role, bridge) in bridges {
        let bytes = cas.lc_future_fibre_map_wire(bridge, budget)?;
        u32::try_from(bytes.len()).map_err(|_| invalid())?;
        let mut existing = None;
        for (index, candidate) in verified.iter().enumerate() {
            budget.work(
                (bytes.len() as u64)
                    .checked_add(candidate.len() as u64)
                    .ok_or_else(invalid)?,
                AT,
            )?;
            if *candidate == bytes {
                existing = Some(u32::try_from(index).map_err(|_| invalid())?);
                break;
            }
        }
        let index = if let Some(index) = existing {
            index
        } else {
            total = total
                .checked_add(4)
                .and_then(|value| value.checked_add(bytes.len() as u64))
                .ok_or_else(invalid)?;
            let index = u32::try_from(verified.len()).map_err(|_| invalid())?;
            verified.push(bytes);
            index
        };
        references.push((*role, index));
    }
    budget.check(BudgetKind::WitnessBytes, total, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        total.checked_add(ref_bytes).ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(total, AT)?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(usize::try_from(total).map_err(|_| invalid())?)
        .map_err(|_| Fault::allocation(AT))?;
    output.push(VERSION);
    output.extend_from_slice(
        &u32::try_from(verified.len())
            .map_err(|_| invalid())?
            .to_le_bytes(),
    );
    for bytes in verified {
        let length = u32::try_from(bytes.len()).map_err(|_| invalid())?;
        output.extend_from_slice(&length.to_le_bytes());
        output.extend_from_slice(bytes);
    }
    output.extend_from_slice(&count.to_le_bytes());
    for (role, index) in references {
        output.push(role.code());
        output.extend_from_slice(&index.to_le_bytes());
    }
    Ok(output)
}

/// Match a portable ordered bridge list against separately supplied checked handles.
///
/// The parent must still check each handle's original question, leaf cell,
/// child ray and map direction before admitting any union conclusion.
///
/// # Errors
/// Refuses missing, reordered, wrong-kind or malformed dependencies.
pub(super) fn matches(
    cas: &Cas,
    bytes: &[u8],
    bridges: &[(Role, &Handle)],
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.check(BudgetKind::WitnessBytes, bytes.len() as u64, AT)?;
    let work = (bytes.len() as u64)
        .checked_add(bridges.len() as u64)
        .and_then(|value| value.checked_add(1))
        .ok_or_else(invalid)?;
    budget.work(work, AT)?;
    if bytes.first() != Some(&VERSION) {
        return Err(invalid());
    }
    let mut cursor = 1_usize;
    let table_count = usize::try_from(read_u32(bytes, &mut cursor)?).map_err(|_| invalid())?;
    if table_count > bridges.len() {
        return Err(invalid());
    }
    budget.check(BudgetKind::StagedVertices, table_count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (table_count as u64)
            .checked_mul(size_of::<&[u8]>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut table: Vec<&[u8]> = Vec::new();
    table
        .try_reserve_exact(table_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..table_count {
        let length = usize::try_from(read_u32(bytes, &mut cursor)?).map_err(|_| invalid())?;
        let end = cursor.checked_add(length).ok_or_else(invalid)?;
        let proposed = bytes.get(cursor..end).ok_or_else(invalid)?;
        for prior in &table {
            budget.work(
                (prior.len() as u64)
                    .checked_add(proposed.len() as u64)
                    .ok_or_else(invalid)?,
                AT,
            )?;
            if *prior == proposed {
                return Err(invalid());
            }
        }
        table.push(proposed);
        cursor = end;
    }
    let count = usize::try_from(read_u32(bytes, &mut cursor)?).map_err(|_| invalid())?;
    if count != bridges.len() {
        return Err(invalid());
    }
    budget.work(table_count as u64, AT)?;
    let mut next = 0_usize;
    for (role, bridge) in bridges {
        let proposed_role = *bytes.get(cursor).ok_or_else(invalid)?;
        cursor = cursor.checked_add(1).ok_or_else(invalid)?;
        let index = usize::try_from(read_u32(bytes, &mut cursor)?).map_err(|_| invalid())?;
        if index > next {
            return Err(invalid());
        }
        let proposed = table.get(index).ok_or_else(invalid)?;
        let checked = cas.lc_future_fibre_map_wire(bridge, budget)?;
        budget.work(checked.len() as u64, AT)?;
        if proposed_role != role.code() || *proposed != checked {
            return Err(invalid());
        }
        if index == next {
            next = next.checked_add(1).ok_or_else(invalid)?;
        }
    }
    if next != table_count {
        return Err(invalid());
    }
    if cursor != bytes.len() {
        return Err(invalid());
    }
    Ok(())
}

/// Read one length or count while preserving the bounded cursor.
fn read_u32(bytes: &[u8], cursor: &mut usize) -> Result<u32, Fault> {
    let end = cursor.checked_add(4).ok_or_else(invalid)?;
    let raw: [u8; 4] = bytes
        .get(*cursor..end)
        .ok_or_else(invalid)?
        .try_into()
        .map_err(|_| invalid())?;
    *cursor = end;
    Ok(u32::from_le_bytes(raw))
}

#[cfg(test)]
mod root_source_tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
    use crate::enclosure::lc_future_ray::FutureRaySource;
    use crate::graph::{Draft, Reference};
    use crate::model::Environment;

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the canonical child and owned-root variants share one receiving-store control"
    )]
    fn shared_root_branch_reuses_only_identical_checked_child()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let request = lc_future_ray::future_ray_test_request(&cas)?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let handles = cas.admit(
            &[
                Draft::Header(HeaderDraft::Core(Environment::default())),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Local(0),
                    admissible: Reference::Local(1),
                    assumptions: Vec::new(),
                }),
            ],
            &mut budget,
        )?;
        let receipt = cas.construct_lc_future_ray(&request, &mut budget)?;
        let child = cas.retain_checked_future_ray(receipt, &handles[2], &mut budget)?;
        let cover_nodes = vec![super::super::cover::Node {
            domain: handles[1].clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: super::super::cover::Form::Future { child: 0 },
        }];
        let cover_roots = super::super::wire::object_roots(&cover_nodes, &mut budget)?;
        let cover_bytes = super::super::wire::encode_cover(&cover_nodes, &mut budget)?;
        assert_eq!(
            super::super::wire::decode_cover(&cover_bytes, &cover_roots, &mut budget)?,
            cover_nodes
        );
        let scope = lc_future_ray::request_scope(&request, &mut budget)?;
        let table = encode_root_bindings(
            &[RootBranchBinding::Child {
                child: 0,
                branch: 0,
            }],
            &mut budget,
        )?;
        let decoded = decode_root_bindings(&table, 1, &mut budget)?;
        let rebuilt = reconstruct_root_sources(
            &mut cas,
            &scope,
            std::slice::from_ref(&child),
            &decoded,
            &mut budget,
        )?;
        assert_eq!(rebuilt, request);
        let closure = crate::wire_build::UnionRootClosure {
            question: crate::enclosure::lc_joint::Question {
                context: handles[2].clone(),
                variables: Vec::new(),
                constraints: Vec::new(),
                predicates: Vec::new(),
                denominators: Vec::new(),
                queries: Vec::new(),
                solve_problem: None,
                solve_domain: None,
            },
            scope: scope.clone(),
            bindings: table.clone(),
            children: vec![child.handle().logical_id()],
        };
        let (records, roots, rules, _) = crate::wire_build::indexed_roots(
            &cas,
            vec![crate::wire_build::Entity::UnionRoot(std::sync::Arc::new(
                closure.clone(),
            ))],
            &mut budget,
        )?;
        let bytes = crate::wire_build::envelope_roots(records, &roots, &rules, &mut budget)?;
        let imported = crate::wire_decode::inspect_union_root(
            &mut Cas::new(Limits::blind_cubic())?,
            &bytes,
            &mut budget,
        )?;
        assert_eq!(imported.sources, request);
        let bridge = crate::wire_build::UnionBridgeClosure {
            root: std::sync::Arc::new(closure),
            child: 0,
            claim: crate::wire_build::UnionBridgeClaim {
                cell: handles[1].clone(),
                future_time: handles[2].clone(),
                coordinates: crate::wire_build::UnionBridgeCoordinates {
                    rate: handles[2].clone(),
                    initial: handles[2].clone(),
                    clock: None,
                    offset: None,
                    observations: Vec::new(),
                },
                roles: Vec::new(),
                occurrences: Vec::new(),
                leaf_guards: Vec::new(),
                restrictions: Vec::new(),
                branch: [0, 0],
                start: crate::enclosure::lc_affine_fibre::PiAffine::rational(
                    crate::Rational::zero(),
                ),
                direction: 0,
            },
            transcript: b"NRZLFBM1".to_vec(),
            paths: vec![handles[2].logical_id()],
        };
        let shared_root = std::sync::Arc::clone(&bridge.root);
        let many: Vec<_> = (0_u8..32)
            .map(|index| {
                let mut item = bridge.clone();
                item.transcript.push(index);
                item.transcript.extend_from_slice(&[index; 4_096]);
                item
            })
            .collect();
        assert!(
            many.iter()
                .all(|item| std::sync::Arc::ptr_eq(&item.root, &shared_root))
        );
        let mut many_roots = vec![crate::wire_build::Entity::UnionRoot(shared_root)];
        many_roots.extend(
            many.into_iter()
                .map(|item| crate::wire_build::Entity::UnionBridge(Box::new(item))),
        );
        let (records, roots, rules, assigned) =
            crate::wire_build::indexed_roots(&cas, many_roots.clone(), &mut budget)?;
        let union_keys: Vec<_> = assigned
            .keys()
            .filter(|key| {
                matches!(
                    key,
                    crate::wire_build::Key::UnionRoot(_) | crate::wire_build::Key::UnionBridge(_)
                )
            })
            .collect();
        assert_eq!(union_keys.len(), 33);
        let first = crate::wire_memo::key_bytes(union_keys[0])?
            + crate::wire_memo::key_bytes(union_keys[1])?;
        let initial = (many_roots.len() * std::mem::size_of::<crate::wire_build::Entity>()) as u64;
        let all = union_keys.iter().try_fold(0_u64, |sum, key| {
            Ok::<_, crate::Fault>(sum + crate::wire_memo::key_bytes(key)?)
        })?;
        let staged_limit = all - 1;
        assert!(staged_limit >= first.max(initial));
        let mut single = Budget::new(Limits {
            staged_payload_bytes: staged_limit,
            ..Limits::blind_cubic()
        })?;
        crate::wire_build::indexed_roots(&cas, many_roots[..2].to_vec(), &mut single)?;
        let mut short = Budget::new(Limits {
            staged_payload_bytes: staged_limit,
            ..Limits::blind_cubic()
        })?;
        assert!(
            crate::wire_build::indexed_roots(&cas, many_roots, &mut short).is_err_and(
                |fault| matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted {
                        budget: crate::budget::BudgetKind::StagedPayloadBytes,
                        ..
                    }
                )
            )
        );
        let many_bytes = crate::wire_build::envelope_roots(records, &roots, &rules, &mut budget)?;
        let decoded = crate::wire_decode::inspect_union_dependencies(
            &mut Cas::new(Limits::blind_cubic())?,
            &many_bytes,
            &mut budget,
        )?;
        assert_eq!(decoded.bridges.len(), 32);
        let (records, roots, rules, _) = crate::wire_build::indexed_roots(
            &cas,
            vec![crate::wire_build::Entity::UnionBridge(Box::new(bridge))],
            &mut budget,
        )?;
        let bytes = crate::wire_build::envelope_roots(records, &roots, &rules, &mut budget)?;
        let fresh_pending = crate::wire_decode::inspect_union_bridge(
            &mut Cas::new(Limits::blind_cubic())?,
            &bytes,
            &mut budget,
        )?;
        assert_eq!(fresh_pending.child, 0);
        let pending = crate::wire_decode::inspect_union_bridge(&mut cas, &bytes, &mut budget)?;
        assert_eq!(pending.child, 0);
        assert_eq!(pending.paths.len(), 1);
        let (records, roots, rules, _) = crate::wire_build::indexed_roots(
            &cas,
            vec![
                crate::wire_build::Entity::UnionRoot(std::sync::Arc::new(
                    pending.root.closure.clone(),
                )),
                crate::wire_build::Entity::UnionBridge(Box::new(
                    crate::wire_build::UnionBridgeClosure {
                        root: std::sync::Arc::new(pending.root.closure.clone()),
                        child: pending.child,
                        claim: pending.claim.clone(),
                        transcript: pending.transcript.clone(),
                        paths: pending.paths.iter().map(Handle::logical_id).collect(),
                    },
                )),
                crate::wire_build::Entity::Object(handles[1].logical_id()),
            ],
            &mut budget,
        )?;
        let bytes = crate::wire_build::envelope_roots(records, &roots, &rules, &mut budget)?;
        let closure = crate::wire_decode::inspect_union_dependencies(
            &mut Cas::new(Limits::blind_cubic())?,
            &bytes,
            &mut budget,
        )?;
        assert_eq!(closure.root.sources, request);
        assert_eq!(closure.bridges.len(), 1);
        assert_eq!(closure.proofs.len(), 0);
        assert_eq!(closure.objects.len(), 1);
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert!(
            crate::wire_decode::inspect_union_dependencies(
                &mut Cas::new(Limits::blind_cubic())?,
                &trailing,
                &mut budget,
            )
            .is_err()
        );
        let mut unknown = bytes;
        unknown[7] = b'6';
        assert!(
            crate::wire_decode::inspect_union_dependencies(
                &mut Cas::new(Limits::blind_cubic())?,
                &unknown,
                &mut budget,
            )
            .is_err()
        );
        assert!(decode_root_bindings(&table, 2, &mut budget).is_err());
        let mut trailing = table.clone();
        trailing.push(0);
        assert!(decode_root_bindings(&trailing, 1, &mut budget).is_err());
        assert!(
            reconstruct_root_sources(
                &mut cas,
                &scope,
                std::slice::from_ref(&child),
                &[RootBranchBinding::Child {
                    child: 0,
                    branch: 1
                }],
                &mut budget,
            )
            .is_err()
        );
        let FutureRaySource::Timing(_, certificate) = &request.branches[0].source else {
            return Err("expected timing source".into());
        };
        let own = certificate.to_bytes(&mut budget)?;
        let table = encode_root_bindings(&[RootBranchBinding::Own(&own)], &mut budget)?;
        let decoded = decode_root_bindings(&table, 1, &mut budget)?;
        assert!(
            reconstruct_root_sources(
                &mut cas,
                &scope,
                std::slice::from_ref(&child),
                &decoded,
                &mut budget,
            )
            .is_err()
        );
        let rebuilt = reconstruct_root_sources(&mut cas, &scope, &[], &decoded, &mut budget)?;
        assert_eq!(rebuilt, request);
        Ok(())
    }
}
