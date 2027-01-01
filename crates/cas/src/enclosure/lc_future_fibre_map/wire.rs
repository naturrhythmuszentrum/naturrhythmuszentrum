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
use crate::wire_read::Reader;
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
                steps::Step::LinearOrder {
                    coordinates,
                    turn,
                    premises,
                    ..
                } => {
                    let mut extra = 1_u64
                        .checked_add(coordinates.len() as u64)
                        .and_then(|n| n.checked_add(u64::from(turn.is_some()) * 2))
                        .ok_or_else(invalid)?;
                    for premise in premises {
                        extra = extra
                            .checked_add(1 + u64::from(premise.scaled.is_some()) * 2)
                            .ok_or_else(invalid)?;
                    }
                    extra
                }
            };
            count = count.checked_add(3 + extra).ok_or_else(invalid)?;
        }
    }
    Ok(count)
}

/// Append every proof and graph expression in one fixed positional order.
fn visit_handles(
    paths: &[direction::OccurrencePath<'_>],
    mut visit: impl FnMut(&Handle) -> Result<(), Fault>,
) -> Result<(), Fault> {
    for path in paths {
        for link in &path.links {
            for handle in [
                &link.implication.source,
                &link.implication.target,
                &link.implication.domain,
            ] {
                visit(handle)?;
            }
            match link.step {
                steps::Step::SameOccurrence | steps::Step::StrictWeakening => {}
                steps::Step::RegionMeet { subset } => {
                    visit(subset.proof())?;
                }
                steps::Step::EqualityTransport { equality }
                | steps::Step::CommonTranslation { equality } => {
                    visit(equality.proof())?;
                }
                steps::Step::PositiveScale { rate, positive }
                | steps::Step::PositiveDivide { rate, positive } => {
                    visit(rate)?;
                    visit(positive.proof())?;
                }
                steps::Step::FixedInteger {
                    coordinate,
                    authority,
                    ..
                } => {
                    visit(coordinate)?;
                    match authority {
                        steps::FixedIntegerAuthority::Fact(fact) => {
                            visit(fact.proof())?;
                        }
                        steps::FixedIntegerAuthority::GuardPath {
                            equality,
                            inclusion,
                        } => {
                            visit(equality)?;
                            for edge in &inclusion.edges {
                                visit(edge.proof())?;
                            }
                        }
                    }
                }
                steps::Step::LinearOrder {
                    rate,
                    coordinates,
                    turn,
                    premises,
                    ..
                } => {
                    visit(rate)?;
                    for coordinate in coordinates {
                        visit(coordinate)?;
                    }
                    if let Some(selected) = turn {
                        visit(selected.coordinate)?;
                        visit(selected.equality)?;
                    }
                    for premise in premises {
                        visit(premise.predicate)?;
                        if let Some((scaled, positive)) = premise.scaled {
                            visit(scaled)?;
                            visit(positive.proof())?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Capture the same handles as canonical syntax keys without changing M1 visits.
fn capture_paths(
    cas: &Cas,
    paths: &[direction::OccurrencePath<'_>],
    keys: &mut Vec<Vec<u8>>,
    live: &mut u64,
    budget: &mut Budget,
) -> Result<(), Fault> {
    visit_handles(paths, |handle| key(cas, handle, keys, live, budget))
}

/// Copy the complete expected attachment into a typed enclosing claim.
pub(crate) fn claim(
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    budget: &mut Budget,
) -> Result<crate::wire_build::UnionBridgeClaim, Fault> {
    use crate::wire_build::{
        UnionBridgeClaim, UnionBridgeCoordinates, UnionBridgeObservation, UnionInitialRestriction,
    };
    let count = expected
        .coordinates
        .observations
        .len()
        .checked_add(expected.roles.len())
        .and_then(|n| n.checked_add(expected.occurrences.len()))
        .and_then(|n| n.checked_add(expected.leaf_guards.len()))
        .and_then(|n| n.checked_add(expected.initial_restrictions.len()))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
    budget.work(count as u64, AT)?;
    let mut observations = Vec::new();
    observations
        .try_reserve_exact(expected.coordinates.observations.len())
        .map_err(|_| Fault::allocation(AT))?;
    for observation in &expected.coordinates.observations {
        observations.push(UnionBridgeObservation {
            time: observation.time.clone(),
            error: observation.error.clone(),
            turn: observation.turn.clone(),
        });
    }
    Ok(UnionBridgeClaim {
        cell: expected.cell.clone(),
        future_time: expected.future_time.clone(),
        coordinates: UnionBridgeCoordinates {
            rate: expected.coordinates.rate.clone(),
            initial: expected.coordinates.initial.clone(),
            clock: expected.coordinates.clock.clone(),
            offset: expected.coordinates.offset.clone(),
            observations,
        },
        roles: expected.roles.to_vec(),
        occurrences: expected.occurrences.to_vec(),
        leaf_guards: expected
            .leaf_guards
            .iter()
            .map(|guard| [guard.occurrence, guard.ordinal])
            .collect(),
        restrictions: expected
            .initial_restrictions
            .iter()
            .map(|restriction| UnionInitialRestriction {
                source_position: restriction.source_position,
                source_version: restriction.source_version,
                initial_role: restriction.initial_role,
                declaration: restriction.declaration,
                root: restriction.root,
                child_occurrence: restriction.child_occurrence,
            })
            .collect(),
        branch: expected.branch,
        start: expected.start.clone(),
        direction: match direction {
            direction::Direction::Forward => 0,
            direction::Direction::Lifting => 1,
        },
    })
}

/// Ordered typed references for a union-owned bridge record.
pub(crate) fn typed_references(
    expected: &ExpectedAttachment<'_>,
    local: &[direction::OccurrencePath<'_>],
    root: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let count = handle_count(local)?
        .checked_add(handle_count(root)?)
        .and_then(|value| value.checked_add(2))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    budget.work(count, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count
            .checked_mul(size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(usize::try_from(count).map_err(|_| invalid())?)
        .map_err(|_| Fault::allocation(AT))?;
    result.push(expected.cell.clone());
    result.push(expected.future_time.clone());
    visit_handles(local, |handle| {
        result.push(handle.clone());
        Ok(())
    })?;
    visit_handles(root, |handle| {
        result.push(handle.clone());
        Ok(())
    })?;
    if result.len() != usize::try_from(count).map_err(|_| invalid())? {
        return Err(invalid());
    }
    Ok(result)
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
                steps::Step::LinearOrder {
                    coordinates,
                    turn,
                    premises,
                    pi,
                    ..
                } => {
                    out.byte(9)?;
                    out.count(coordinates.len())?;
                    if let Some(selected) = turn {
                        out.byte(1)?;
                        out.count(selected.ordinal as usize)?;
                        out.number(selected.literal)?;
                    } else {
                        out.byte(0)?;
                    }
                    out.count(premises.len())?;
                    for premise in premises {
                        out.count(premise.ordinal as usize)?;
                        out.number(premise.multiplier)?;
                        out.byte(u8::from(premise.scaled.is_some()))?;
                    }
                    if let Some(pi) = pi {
                        out.byte(1)?;
                        out.count(pi.version as usize)?;
                        out.count(pi.terms[0] as usize)?;
                        out.count(pi.terms[1] as usize)?;
                        for value in [&pi.sums[0], &pi.sums[1], &pi.lower, &pi.upper] {
                            out.number(value)?;
                        }
                    } else {
                        out.byte(0)?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Encode the independent expected root, authenticated child transcript and
/// one direction's complete finite proof path. A receiver must reconstruct
/// this encoding from its own graph and run the same checker before retention.
#[expect(
    clippy::too_many_lines,
    reason = "the versioned bridge transcript has one canonical writer"
)]
pub(super) fn encode(
    cas: &Cas,
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    local: &[direction::OccurrencePath<'_>],
    root: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    budget.work(1, AT)?;
    if !expected.extended_associations()
        && local.iter().chain(root).any(|path| {
            path.links
                .iter()
                .any(|link| matches!(link.step, steps::Step::LinearOrder { .. }))
        })
    {
        return Err(invalid());
    }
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
    if !expected.leaf_guards.is_empty() {
        budget.work(
            u64::try_from(expected.occurrences.len())
                .map_err(|_| invalid())?
                .checked_mul(
                    u64::try_from(expected.leaf_guards.len())
                        .map_err(|_| invalid())?
                        .checked_add(2)
                        .ok_or_else(invalid)?,
                )
                .ok_or_else(invalid)?,
            AT,
        )?;
    }
    budget.with_retained_payload(live, AT, |budget| {
        let mut out = Encoder::witness(budget, AT);
        out.raw(if expected.extended_associations() {
            b"NRZLFBM2"
        } else {
            b"NRZLFBM1"
        })?;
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
        for (index, pair) in expected.occurrences.iter().enumerate() {
            if expected.leaf_guards.is_empty() {
                out.count(pair[0] as usize)?;
            } else if let Some(reference) = expected
                .leaf_guards
                .iter()
                .find(|reference| reference.occurrence as usize == index)
            {
                out.byte(1)?;
                out.count(reference.ordinal as usize)?;
            } else {
                out.byte(0)?;
                out.count(pair[0] as usize)?;
            }
            out.count(pair[1] as usize)?;
        }
        if !expected.initial_restrictions.is_empty() {
            out.count(expected.initial_restrictions.len())?;
            for restriction in expected.initial_restrictions {
                out.count(restriction.source_position as usize)?;
                out.raw(&restriction.source_version.to_le_bytes())?;
                out.count(restriction.initial_role as usize)?;
                out.count(restriction.declaration as usize)?;
                out.count(restriction.root[0] as usize)?;
                out.count(restriction.root[1] as usize)?;
                out.count(restriction.child_occurrence as usize)?;
            }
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
    let forward_version = forward.get(..8).ok_or_else(invalid)?;
    let lifting_version = lifting.get(..8).ok_or_else(invalid)?;
    if forward_version != lifting_version
        || (forward_version != b"NRZLFBM1" && forward_version != b"NRZLFBM2")
    {
        return Err(invalid());
    }
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLFBI1")?;
    out.count(forward.len())?;
    out.raw(forward)?;
    out.count(lifting.len())?;
    out.raw(lifting)?;
    Ok(out.finish())
}

/// Check the transcript's ordered syntax keys against typed graph references.
/// The enclosing record must still reconstruct each step and replay its proof.
pub(crate) fn check_typed_references(
    cas: &Cas,
    expected: &ExpectedAttachment<'_>,
    bytes: &[u8],
    references: &[Handle],
    budget: &mut Budget,
) -> Result<ParsedPaths, Fault> {
    let mut reader = Reader::new(bytes, budget)?;
    let version = reader.take(8)?;
    let expected_version = if expected.extended_associations() {
        b"NRZLFBM2"
    } else {
        b"NRZLFBM1"
    };
    if version != expected_version {
        return Err(invalid());
    }
    if reader.byte()? > 1 {
        return Err(invalid());
    }
    for _ in 0..3 {
        let count = reader.count(BudgetKind::WitnessBytes, 1, 0)?;
        reader.take(count)?;
    }
    reader.index()?;
    reader.index()?;
    reader.rational()?;
    reader.rational()?;
    let roles = reader.count(BudgetKind::MatrixEntries, 4, 0)?;
    if roles != expected.roles.len() {
        return Err(invalid());
    }
    for _ in 0..roles {
        reader.index()?;
    }
    let occurrences = reader.count(BudgetKind::MatrixEntries, 4, 0)?;
    if occurrences != expected.occurrences.len() {
        return Err(invalid());
    }
    for _ in 0..occurrences {
        if !expected.leaf_guards.is_empty() && reader.byte()? > 1 {
            return Err(invalid());
        }
        reader.index()?;
        reader.index()?;
    }
    if !expected.initial_restrictions.is_empty() {
        let count = reader.count(BudgetKind::MatrixEntries, 29, 0)?;
        if count != expected.initial_restrictions.len() {
            return Err(invalid());
        }
        for _ in 0..count {
            reader.index()?;
            reader.take(8)?;
            for _ in 0..5 {
                reader.index()?;
            }
        }
    }
    let local = read_paths(&mut reader, version == b"NRZLFBM2")?;
    let root = read_paths(&mut reader, version == b"NRZLFBM2")?;
    let count = reader.count(BudgetKind::ProofNodes, 4, 0)?;
    if count != references.len() {
        return Err(invalid());
    }
    for reference in references {
        let length = reader.count(BudgetKind::WitnessBytes, 1, 0)?;
        let key = reader.take(length)?;
        let id = cas.checked(reference, reader.budget)?;
        let actual = crate::wire_build::syntax_key(cas, id, reader.budget)?;
        reader.budget.work(length as u64, AT)?;
        if key != actual {
            return Err(invalid());
        }
    }
    reader.finished()?;
    Ok(ParsedPaths { local, root })
}

/// A checked path shape whose graph edges are supplied by typed table entries.
pub(crate) struct ParsedPaths {
    /// Local occurrence paths in target order.
    pub(crate) local: Vec<ParsedPath>,
    /// Root occurrence paths in target order.
    pub(crate) root: Vec<ParsedPath>,
}

/// One ordered occurrence and its closed step shapes.
pub(crate) struct ParsedPath {
    /// Original source occurrence position.
    pub(crate) source: u32,
    /// Ordered local steps for this target occurrence.
    pub(crate) links: Vec<ParsedStep>,
}

/// Only syntax and exact scalar fields live in the bridge transcript.
pub(crate) enum ParsedStep {
    /// Identical source and target predicates.
    SameOccurrence,
    /// Checked region inclusion.
    RegionMeet,
    /// Checked equality transport.
    EqualityTransport,
    /// Strict comparison weakened to an inclusive comparison.
    StrictWeakening,
    /// Comparison multiplied by a positive rate.
    PositiveScale,
    /// Comparison divided by a positive rate.
    PositiveDivide,
    /// Equal translation of both comparison operands.
    CommonTranslation,
    /// Integer value authenticated by a proof fact.
    FixedFact(crate::Rational),
    /// Integer value authenticated by a complete true-face path.
    FixedGuard(crate::Rational, usize),
    /// Closed bounded linear-order combination.
    LinearOrder(Box<ParsedLinearOrder>),
}

/// Bounded scalar shape of one linear-order combination.
pub(crate) struct ParsedLinearOrder {
    /// Original coordinate count.
    pub(crate) coordinates: usize,
    /// Optional selected turn guard ordinal and literal.
    pub(crate) turn: Option<(u32, crate::Rational)>,
    /// Ordered guard ordinals, multipliers and scale tags.
    pub(crate) premises: Vec<(u32, crate::Rational, bool)>,
    /// Independently checked pi certificate, when cited.
    pub(crate) pi: Option<crate::pi_bounds::PiBoundCertificate>,
}

/// Decode bounded path syntax before the typed key table begins.
fn read_paths(reader: &mut Reader<'_, '_>, extended: bool) -> Result<Vec<ParsedPath>, Fault> {
    let paths = reader.records::<ParsedPath>(BudgetKind::ProofNodes, 8)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(paths)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..paths {
        let source = reader.index()?;
        let links = reader.records::<ParsedStep>(BudgetKind::ProofNodes, 1)?;
        let mut steps = Vec::new();
        steps
            .try_reserve_exact(links)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..links {
            let step = match reader.byte()? {
                0 => ParsedStep::SameOccurrence,
                1 => ParsedStep::RegionMeet,
                2 => ParsedStep::EqualityTransport,
                3 => ParsedStep::StrictWeakening,
                4 => ParsedStep::PositiveScale,
                5 => ParsedStep::PositiveDivide,
                6 => ParsedStep::CommonTranslation,
                7 => ParsedStep::FixedFact(reader.rational()?),
                8 => {
                    let edges = reader.count(BudgetKind::ProofNodes, 4, 0)?;
                    ParsedStep::FixedGuard(reader.rational()?, edges)
                }
                9 => {
                    if !extended {
                        return Err(invalid());
                    }
                    let coordinates = reader.count(BudgetKind::MatrixEntries, 4, 0)?;
                    let turn = if reader.boolean()? {
                        Some((reader.index()?, reader.rational()?))
                    } else {
                        None
                    };
                    let premises = reader
                        .records::<(u32, crate::Rational, bool)>(BudgetKind::ProofNodes, 13)?;
                    let mut parsed = Vec::new();
                    parsed
                        .try_reserve_exact(premises)
                        .map_err(|_| Fault::allocation(AT))?;
                    for _ in 0..premises {
                        parsed.push((reader.index()?, reader.rational()?, reader.boolean()?));
                    }
                    let pi = if reader.boolean()? {
                        Some(crate::pi_bounds::PiBoundCertificate {
                            version: reader.index()?,
                            terms: [reader.index()?, reader.index()?],
                            sums: [reader.rational()?, reader.rational()?],
                            lower: reader.rational()?,
                            upper: reader.rational()?,
                        })
                    } else {
                        None
                    };
                    reader.record::<ParsedLinearOrder>()?;
                    ParsedStep::LinearOrder(Box::new(ParsedLinearOrder {
                        coordinates,
                        turn,
                        premises: parsed,
                        pi,
                    }))
                }
                _ => return Err(invalid()),
            };
            steps.push(step);
        }
        result.push(ParsedPath {
            source,
            links: steps,
        });
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::{
        AT, Budget, BudgetKind, Fault, ParsedLinearOrder, ParsedPath, ParsedStep, Reader,
        read_paths, size_of,
    };
    use crate::budget::Limits;
    use crate::testing::common::TestResult;
    use crate::testing::work_trace::{observed, without_observation};
    use crate::{FaultKind, Rational};

    /// One source with one extended order, no turn, premises or pi certificate.
    const ORDER: [u8; 23] = [
        1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    ];

    /// Compare the same decoder result and retained ledger with both dispatchers.
    fn decode(bytes: &[u8], limits: &Limits) -> TestResult<(Result<usize, FaultKind>, u64)> {
        let run = || -> TestResult<_> {
            let mut budget = Budget::new(limits.clone())?;
            let mut reader = Reader::new(bytes, &mut budget)?;
            let result = read_paths(&mut reader, true)
                .map(|paths| paths.len())
                .map_err(|fault| fault.kind);
            Ok((result, budget.usage()))
        };
        let plain = without_observation(run)?;
        let (enabled, _) = observed(256, run);
        assert_eq!(enabled?, plain);
        Ok((plain.0, plain.1.work))
    }

    /// A tight byte ceiling takes precedence over a simultaneous Work refusal.
    fn admission(bytes: &[u8], storage: u64, spent: u64) -> TestResult {
        let staged = BudgetKind::StagedPayloadBytes;
        for (limit, expected) in [
            (
                storage - 1,
                Fault::exhausted(staged, storage - 1, storage, AT),
            ),
            (
                storage,
                Fault::exhausted(BudgetKind::Work, spent, spent + 1, AT),
            ),
        ] {
            let limits = Limits {
                staged_payload_bytes: limit,
                work: spent,
                ..Limits::blind_cubic()
            };
            assert_eq!(decode(bytes, &limits)?, (Err(expected.kind), spent));
        }
        Ok(())
    }

    /// Concrete storage widths used by the supported target's admission ledger.
    /// ´test:unit:path-record-widths´
    #[test]
    #[cfg(target_arch = "x86_64")]
    fn path_record_widths() {
        assert_eq!(size_of::<ParsedPath>(), 32);
        assert_eq!(size_of::<ParsedStep>(), 80);
        assert_eq!(size_of::<(u32, Rational, bool)>(), 80);
        assert_eq!(size_of::<ParsedLinearOrder>(), 416);
    }

    /// Empty and simple lists pay their headers and declared records.
    /// ´test:unit:path-vector-admission´
    #[test]
    fn path_vector_admission() -> TestResult {
        let limits = Limits::blind_cubic();
        assert_eq!(decode(&[0; 4], &limits)?, (Ok(0), 4));
        let mut path = [0; 13];
        path[0] = 1;
        assert_eq!(decode(&path[..12], &limits)?, (Ok(1), 13));
        path[8] = 1;
        assert_eq!(decode(&path, &limits)?, (Ok(1), 15));
        let invalid = Err(crate::wire_read::invalid().kind);
        assert_eq!(decode(&path[..11], &limits)?, (invalid, 4));
        assert_eq!(decode(&path[..12], &limits)?, (invalid, 13));
        let paths = size_of::<ParsedPath>() as u64;
        let steps = paths + size_of::<ParsedStep>() as u64;
        admission(&path, paths, 4)?;
        admission(&path, steps, 13)?;
        let mut premise = ORDER[..22].to_vec();
        premise[18] = 1;
        premise.extend_from_slice(&[0; 12]);
        assert_eq!(decode(&premise, &Limits::blind_cubic())?, (invalid, 24));
        premise.push(0);
        let storage = steps + size_of::<(u32, Rational, bool)>() as u64;
        admission(&premise, storage, 24)
    }

    /// A malformed suffix retains even the unfilled records of admitted lists.
    /// ´test:unit:path-partial-fill-prepays-declared-records´
    #[test]
    fn path_partial_fill_prepays_declared_records() -> TestResult {
        let mut paths = [0; 20];
        paths[0] = 2;
        paths[16] = 1;
        let mut steps = [0; 15];
        steps[0] = 1;
        steps[8] = 3;
        steps[13] = 255;
        let mut premises = ORDER[..22].to_vec();
        premises[18] = 2;
        let ordinal_and_zero = [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1];
        premises.extend_from_slice(&ordinal_and_zero);
        premises.push(0);
        premises.extend_from_slice(&ordinal_and_zero);
        let invalid = Err(crate::wire_read::invalid().kind);
        assert_eq!(decode(&paths, &Limits::blind_cubic())?, (invalid, 22));
        assert_eq!(
            decode(&steps, &Limits::blind_cubic())?,
            (Err(super::invalid().kind), 18)
        );
        let (result, spent) = decode(&premises, &Limits::blind_cubic())?;
        assert_eq!(result, invalid);
        premises.push(2);
        assert_eq!(
            decode(&premises, &Limits::blind_cubic())?,
            (invalid, spent + 1)
        );
        Ok(())
    }

    /// Only a complete optional certificate can reach singleton admission.
    /// ´test:unit:linear-order-admission´
    #[test]
    fn linear_order_admission() -> TestResult {
        let storage =
            size_of::<ParsedPath>() + size_of::<ParsedStep>() + size_of::<ParsedLinearOrder>();
        admission(&ORDER, storage as u64, 25)?;
        let limits = Limits {
            staged_payload_bytes: storage as u64,
            work: 26,
            ..Limits::blind_cubic()
        };
        assert_eq!(decode(&ORDER, &limits)?, (Ok(1), 26));
        let mut pi = ORDER;
        pi[22] = 1;
        let mut input = pi.to_vec();
        for field in [4, 4, 4, 10, 10, 10, 10] {
            let (result, spent) = decode(&input, &Limits::blind_cubic())?;
            assert_eq!(result, Err(crate::wire_read::invalid().kind));
            let limited = Limits {
                work: spent,
                ..Limits::blind_cubic()
            };
            assert_eq!(decode(&input, &limited)?, (result, spent));
            input.extend_from_slice(&[0, 0, 0, 0, 0, 1, 0, 0, 0, 1][..field]);
        }
        assert_eq!(decode(&input, &Limits::blind_cubic())?.0, Ok(1));
        Ok(())
    }
}
