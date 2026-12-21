// SPDX-License-Identifier: AGPL-3.0-only
//! Total coordinate-frame and time-independence preflight for candidate maps.

#![cfg_attr(
    not(test),
    expect(dead_code, reason = "the bridge judgment consumes checked map support")
)]

use super::{AT, ExtendedFrame, MapBodies, child::ChildFibre, invalid};
use crate::budget::{Budget, BudgetKind};
use crate::graph::LogicalId;
use crate::model::Operator;
use crate::{Cas, Fault, Handle};
use std::mem::size_of;

/// Copy the complete timing graph identity map, including timestamps and
/// turns. This is a source-fibre map, not an inverse to timestamp elimination.
pub(super) fn identity(coordinates: &[Handle], budget: &mut Budget) -> Result<MapBodies, Fault> {
    let count = u64::try_from(coordinates.len()).map_err(|_| invalid())?;
    budget.check(
        BudgetKind::StagedVertices,
        count.checked_mul(2).ok_or_else(invalid)?,
        AT,
    )?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count
            .checked_mul(2)
            .and_then(|n| n.checked_mul(size_of::<Handle>() as u64))
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(count.checked_mul(4).ok_or_else(invalid)?, AT)?;
    let mut forward = Vec::new();
    let mut lifting = Vec::new();
    forward
        .try_reserve_exact(coordinates.len())
        .map_err(|_| Fault::allocation(AT))?;
    lifting
        .try_reserve_exact(coordinates.len())
        .map_err(|_| Fault::allocation(AT))?;
    forward.extend_from_slice(coordinates);
    lifting.extend_from_slice(coordinates);
    Ok(MapBodies {
        forward,
        lifting,
        denominators: Vec::new(),
    })
}

/// Verify that each component has its target coordinate sort, depends only on
/// its source frame and has no future-time key. The only possible division is
/// by the exact physical rate retained as the map's denominator obligation.
/// This grants no definedness or domain-transport conclusion by itself.
pub(super) fn check(
    cas: &Cas,
    frame: &ExtendedFrame,
    fibre: &ChildFibre,
    map: &MapBodies,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let original = &fibre.original.coordinates;
    let child = &fibre.variables;
    budget.work(
        u64::try_from(original.len())
            .map_err(|_| invalid())?
            .checked_add(u64::try_from(child.len()).map_err(|_| invalid())?)
            .and_then(|value| value.checked_add(1))
            .ok_or_else(invalid)?,
        AT,
    )?;
    if original.len() != map.lifting.len()
        || child.len() != map.forward.len()
        || map.denominators != std::slice::from_ref(&frame.original.rate)
    {
        return Err(invalid());
    }
    for (body, target) in map.forward.iter().zip(child) {
        component(cas, frame, body, target, original, false, budget)?;
    }
    for (body, target) in map.lifting.iter().zip(original) {
        component(cas, frame, body, target, child, true, budget)?;
    }
    Ok(())
}

/// Inspect one complete expression DAG through its admitted unfolded size.
/// Shared children may be visited twice; that multiplicity is prepaid.
fn component(
    cas: &Cas,
    frame: &ExtendedFrame,
    body: &Handle,
    target: &Handle,
    allowed: &[Handle],
    may_divide: bool,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let body_id = cas.checked(body, budget)?;
    let target_node = cas.state.expression(cas.checked(target, budget)?, budget)?;
    let body_node = cas.state.expression(body_id, budget)?;
    if body_node.sort != target_node.sort || body_node.header != frame.header.logical_id() {
        return Err(invalid());
    }
    let nodes = body_node.unfolded;
    budget.check(BudgetKind::ProofNodes, nodes, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        nodes
            .checked_mul(size_of::<LogicalId>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(
        nodes
            .checked_mul(
                u64::try_from(allowed.len())
                    .map_err(|_| invalid())?
                    .checked_add(4)
                    .ok_or_else(invalid)?,
            )
            .ok_or_else(invalid)?,
        AT,
    )?;
    let capacity = usize::try_from(nodes).map_err(|_| invalid())?;
    let mut stack = Vec::new();
    stack
        .try_reserve_exact(capacity)
        .map_err(|_| Fault::allocation(AT))?;
    stack.push(body_id);
    let mut visited = 0_u64;
    while let Some(id) = stack.pop() {
        visited = visited.checked_add(1).ok_or_else(invalid)?;
        if visited > nodes {
            return Err(invalid());
        }
        let expression = cas.state.expression(id, budget)?;
        if expression.header != frame.header.logical_id() || !expression.scope.is_empty() {
            return Err(invalid());
        }
        match &expression.operator {
            Operator::Free(_) => {
                if id == frame.future_time.logical_id()
                    || !allowed.iter().any(|value| value.logical_id() == id)
                {
                    return Err(invalid());
                }
            }
            Operator::Rational(_)
            | Operator::Constant(_)
            | Operator::Neg
            | Operator::Add
            | Operator::Sub
            | Operator::Mul => {}
            Operator::Div => {
                if !may_divide
                    || expression.operands.get(1) != Some(&frame.original.rate.logical_id())
                {
                    return Err(invalid());
                }
            }
            _ => return Err(invalid()),
        }
        let next = stack
            .len()
            .checked_add(expression.operands.len())
            .ok_or_else(invalid)?;
        if next > capacity {
            return Err(invalid());
        }
        stack.extend_from_slice(&expression.operands);
    }
    Ok(())
}
