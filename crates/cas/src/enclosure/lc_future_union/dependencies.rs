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
use crate::{Cas, Fault, Handle, InvalidCode};
use std::mem::size_of;

/// Portable ordered bridge-reference encoding revision.
const VERSION: u8 = 1;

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
