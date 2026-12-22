// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical candidate transcript for one checked graph-to-fibre implication.

#![cfg_attr(
    not(test),
    expect(dead_code, reason = "the registered bridge retains this transcript")
)]

use super::{AT, ExpectedAttachment, direction, invalid, steps};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::{lc_future_ray, lc_joint};
use crate::encoding::Encoder;
use crate::{Cas, Fault, Handle};
use std::mem::size_of;

/// Capture the canonical syntax of one live dependency while prior keys remain staged.
fn key(
    cas: &Cas,
    handle: &Handle,
    keys: &mut Vec<Vec<u8>>,
    live: &mut u64,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let bytes = budget.with_retained_payload(*live, AT, |budget| {
        crate::wire_build::syntax_key(cas, cas.checked(handle, budget)?, budget)
    })?;
    *live = live
        .checked_add(bytes.capacity() as u64)
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedPayloadBytes, *live, AT)?;
    budget.work(1, AT)?;
    keys.push(bytes);
    Ok(())
}

/// Count the typed references that become one ordered portable dependency list.
fn handle_count(paths: &[direction::OccurrencePath<'_>]) -> Result<u64, Fault> {
    let mut count = 0_u64;
    for path in paths {
        for link in &path.links {
            let extra = match link.step {
                steps::Step::SameOccurrence | steps::Step::StrictWeakening => 0,
                steps::Step::RegionMeet { .. }
                | steps::Step::EqualityTransport { .. }
                | steps::Step::CommonTranslation { .. } => 1,
                steps::Step::PositiveScale { .. } | steps::Step::PositiveDivide { .. } => 2,
                steps::Step::FixedInteger { authority, .. } => match authority {
                    steps::FixedIntegerAuthority::Fact(_) => 2,
                    steps::FixedIntegerAuthority::GuardPath { inclusion, .. } => 2_u64
                        .checked_add(u64::try_from(inclusion.edges.len()).map_err(|_| invalid())?)
                        .ok_or_else(invalid)?,
                },
            };
            count = count.checked_add(3 + extra).ok_or_else(invalid)?;
        }
    }
    Ok(count)
}

/// Append every proof and graph expression in one fixed positional order.
fn capture_paths(
    cas: &Cas,
    paths: &[direction::OccurrencePath<'_>],
    keys: &mut Vec<Vec<u8>>,
    live: &mut u64,
    budget: &mut Budget,
) -> Result<(), Fault> {
    for path in paths {
        for link in &path.links {
            for handle in [
                &link.implication.source,
                &link.implication.target,
                &link.implication.domain,
            ] {
                key(cas, handle, keys, live, budget)?;
            }
            match link.step {
                steps::Step::SameOccurrence | steps::Step::StrictWeakening => {}
                steps::Step::RegionMeet { subset } => {
                    key(cas, subset.proof(), keys, live, budget)?;
                }
                steps::Step::EqualityTransport { equality }
                | steps::Step::CommonTranslation { equality } => {
                    key(cas, equality.proof(), keys, live, budget)?;
                }
                steps::Step::PositiveScale { rate, positive }
                | steps::Step::PositiveDivide { rate, positive } => {
                    key(cas, rate, keys, live, budget)?;
                    key(cas, positive.proof(), keys, live, budget)?;
                }
                steps::Step::FixedInteger {
                    coordinate,
                    authority,
                    ..
                } => {
                    key(cas, coordinate, keys, live, budget)?;
                    match authority {
                        steps::FixedIntegerAuthority::Fact(fact) => {
                            key(cas, fact.proof(), keys, live, budget)?;
                        }
                        steps::FixedIntegerAuthority::GuardPath {
                            equality,
                            inclusion,
                        } => {
                            key(cas, equality, keys, live, budget)?;
                            for edge in &inclusion.edges {
                                key(cas, edge.proof(), keys, live, budget)?;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Encode path shape separately from the ordered canonical graph references.
fn paths(values: &[direction::OccurrencePath<'_>], out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.count(values.len())?;
    for path in values {
        out.count(path.source as usize)?;
        out.count(path.links.len())?;
        for link in &path.links {
            match link.step {
                steps::Step::SameOccurrence => out.byte(0)?,
                steps::Step::RegionMeet { .. } => out.byte(1)?,
                steps::Step::EqualityTransport { .. } => out.byte(2)?,
                steps::Step::StrictWeakening => out.byte(3)?,
                steps::Step::PositiveScale { .. } => out.byte(4)?,
                steps::Step::PositiveDivide { .. } => out.byte(5)?,
                steps::Step::CommonTranslation { .. } => out.byte(6)?,
                steps::Step::FixedInteger {
                    value, authority, ..
                } => {
                    match authority {
                        steps::FixedIntegerAuthority::Fact(_) => out.byte(7)?,
                        steps::FixedIntegerAuthority::GuardPath { inclusion, .. } => {
                            out.byte(8)?;
                            out.count(inclusion.edges.len())?;
                        }
                    }
                    out.number(value)?;
                }
            }
        }
    }
    Ok(())
}

/// Encode the independent expected root, authenticated child transcript and
/// one direction's complete finite proof path. A receiver must reconstruct
/// this encoding from its own graph and run the same checker before retention.
pub(super) fn encode(
    cas: &Cas,
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    local: &[direction::OccurrencePath<'_>],
    root: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    budget.work(1, AT)?;
    let question = lc_joint::original_scope(cas, expected.question, budget)?;
    let source = lc_future_ray::request_scope(expected.sources, budget)?;
    let (context, _, _, child_key) = cas.checked_future_ray(expected.checked, budget)?;
    if context != &expected.question.context {
        return Err(invalid());
    }
    budget.work(child_key.len() as u64, AT)?;
    let child_key = child_key.to_vec();
    let path_count = handle_count(local)?
        .checked_add(handle_count(root)?)
        .ok_or_else(invalid)?;
    let count = path_count.checked_add(2).ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    let headers = count
        .checked_mul(size_of::<Vec<u8>>() as u64)
        .ok_or_else(invalid)?;
    let mut live = headers
        .checked_add(question.capacity() as u64)
        .and_then(|n| n.checked_add(source.capacity() as u64))
        .and_then(|n| n.checked_add(child_key.capacity() as u64))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedPayloadBytes, live, AT)?;
    budget.work(count.checked_mul(2).ok_or_else(invalid)?, AT)?;
    let mut keys = Vec::new();
    keys.try_reserve_exact(usize::try_from(count).map_err(|_| invalid())?)
        .map_err(|_| Fault::allocation(AT))?;
    key(cas, expected.cell, &mut keys, &mut live, budget)?;
    key(cas, expected.future_time, &mut keys, &mut live, budget)?;
    capture_paths(cas, local, &mut keys, &mut live, budget)?;
    capture_paths(cas, root, &mut keys, &mut live, budget)?;
    if keys.len() != usize::try_from(count).map_err(|_| invalid())? {
        return Err(invalid());
    }
    budget.with_retained_payload(live, AT, |budget| {
        let mut out = Encoder::witness(budget, AT);
        out.raw(b"NRZLFBM1")?;
        out.byte(match direction {
            direction::Direction::Forward => 0,
            direction::Direction::Lifting => 1,
        })?;
        for scope in [&question, &source, &child_key] {
            out.count(scope.len())?;
            out.raw(scope)?;
        }
        out.count(expected.branch[0] as usize)?;
        out.count(expected.branch[1] as usize)?;
        out.number(&expected.start.base)?;
        out.number(&expected.start.pi)?;
        out.count(expected.roles.len())?;
        for role in expected.roles {
            out.count(*role as usize)?;
        }
        out.count(expected.occurrences.len())?;
        for pair in expected.occurrences {
            out.count(pair[0] as usize)?;
            out.count(pair[1] as usize)?;
        }
        paths(local, &mut out)?;
        paths(root, &mut out)?;
        out.count(keys.len())?;
        for key in &keys {
            out.count(key.len())?;
            out.raw(key)?;
        }
        Ok(out.finish())
    })
}

/// Bind two independently checked direction transcripts under an additional
/// disjoint invertibility tag. Neither component is weakened or reinterpreted.
pub(super) fn invertible(
    forward: &[u8],
    lifting: &[u8],
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    budget.work(1, AT)?;
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLFBI1")?;
    out.count(forward.len())?;
    out.raw(forward)?;
    out.count(lifting.len())?;
    out.raw(lifting)?;
    Ok(out.finish())
}
