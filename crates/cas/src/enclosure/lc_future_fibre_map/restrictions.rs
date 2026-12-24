// SPDX-License-Identifier: AGPL-3.0-only
//! Independently expected initial-source differences in a leaf bridge.

use super::{AT, ExpectedAttachment, Fibre, InitialRestriction, invalid};
use crate::budget::Budget;
use crate::enclosure::lc_affine_fibre::{
    ClockPhaseSourceKind, TimingClockPhaseSourceKind, TimingSourceKind,
};
use crate::enclosure::lc_future_ray::FutureRaySource;
use crate::{Fault, Rational};
use std::cmp::Ordering;

/// Verify that a checked child's only source changes are listed restrictions.
#[expect(
    clippy::too_many_lines,
    reason = "the three source variants share one closed difference policy"
)]
pub(super) fn check(
    expected: &ExpectedAttachment<'_>,
    original: &FutureRaySource,
    child: &FutureRaySource,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(expected.initial_restrictions.len() as u64 + 1, AT)?;
    match (original, child) {
        (FutureRaySource::Timing(old, _), FutureRaySource::Timing(new, _)) => {
            let positions: Vec<_> = old
                .source_order
                .iter()
                .enumerate()
                .filter_map(|(position, slot)| {
                    (slot.kind == TimingSourceKind::Initial).then_some((position, slot.declaration))
                })
                .collect();
            check_intervals(
                expected,
                &old.initial_declarations,
                &new.initial_declarations,
                [&old.initial, &new.initial],
                &positions,
                &old.source_versions,
                budget,
            )?;
            let mut normalized = new.clone();
            normalized.initial.clone_from(&old.initial);
            normalized
                .initial_declarations
                .clone_from(&old.initial_declarations);
            normalize_turns(
                expected,
                &old.observations,
                &new.observations,
                |item| item.lift_domain,
                |item, domain| item.lift_domain = domain,
                &mut normalized.observations,
            )?;
            if normalized != *old {
                return Err(invalid());
            }
        }
        (FutureRaySource::ClockPhase(old, _), FutureRaySource::ClockPhase(new, _)) => {
            let positions: Vec<_> = old
                .source_order
                .iter()
                .enumerate()
                .filter_map(|(position, slot)| {
                    (slot.kind == ClockPhaseSourceKind::Initial)
                        .then_some((position, slot.declaration))
                })
                .collect();
            check_intervals(
                expected,
                &old.initial_declarations,
                &new.initial_declarations,
                [&old.initial, &new.initial],
                &positions,
                &old.source_versions,
                budget,
            )?;
            let mut normalized = new.clone();
            normalized.initial.clone_from(&old.initial);
            normalized
                .initial_declarations
                .clone_from(&old.initial_declarations);
            normalize_turns(
                expected,
                &old.observations,
                &new.observations,
                |item| item.lift_domain,
                |item, domain| item.lift_domain = domain,
                &mut normalized.observations,
            )?;
            if normalized != *old {
                return Err(invalid());
            }
        }
        (FutureRaySource::TimingClockPhase(old, _), FutureRaySource::TimingClockPhase(new, _)) => {
            let positions: Vec<_> = old
                .source_order
                .iter()
                .enumerate()
                .filter_map(|(position, slot)| {
                    (slot.kind == TimingClockPhaseSourceKind::Initial)
                        .then_some((position, slot.declaration))
                })
                .collect();
            check_intervals(
                expected,
                &old.initial_declarations,
                &new.initial_declarations,
                [&old.initial, &new.initial],
                &positions,
                &old.source_versions,
                budget,
            )?;
            let mut normalized = new.clone();
            normalized.initial.clone_from(&old.initial);
            normalized
                .initial_declarations
                .clone_from(&old.initial_declarations);
            normalize_turns(
                expected,
                &old.observations,
                &new.observations,
                |item| item.lift_domain,
                |item, domain| item.lift_domain = domain,
                &mut normalized.observations,
            )?;
            if normalized != *old {
                return Err(invalid());
            }
        }
        _ => return Err(invalid()),
    }
    Ok(())
}

/// Compare separately rebuilt source fibres before any direction is granted.
pub(super) fn check_fibres(
    expected: &ExpectedAttachment<'_>,
    original: &Fibre,
    child: &Fibre,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(original.occurrences.len() as u64 + 1, AT)?;
    if original.coordinates != child.coordinates
        || original.rate_positive != child.rate_positive
        || original.phase != child.phase
        || original.physical_phase != child.physical_phase
        || original.future_phase != child.future_phase
        || original.occurrences.len() != child.occurrences.len()
        || original.occurrences.len() != expected.occurrences.len()
    {
        return Err(invalid());
    }
    for (index, (old, new)) in original
        .occurrences
        .iter()
        .zip(&child.occurrences)
        .enumerate()
    {
        if old.source_position != new.source_position || old.version != new.version {
            return Err(invalid());
        }
        let initial = expected
            .initial_restrictions
            .iter()
            .any(|item| item.source_position as usize == index);
        let turn = expected
            .leaf_guards
            .iter()
            .any(|item| item.occurrence as usize == index);
        if initial {
            continue;
        }
        if old.lower != new.lower || (!turn && old.upper != new.upper) {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Identify precisely the endpoint positions changed by one checked restriction.
pub(super) fn changed_endpoints(
    expected: &ExpectedAttachment<'_>,
    association: &InitialRestriction,
    budget: &mut Budget,
) -> Result<[bool; 2], Fault> {
    budget.work(1, AT)?;
    let original = &expected
        .sources
        .branches
        .get(expected.branch[0] as usize)
        .ok_or_else(invalid)?
        .source;
    let child = &expected
        .child
        .branches
        .get(expected.branch[1] as usize)
        .ok_or_else(invalid)?
        .source;
    let declaration = association.declaration as usize;
    let (old, new) = match (original, child) {
        (FutureRaySource::Timing(old, _), FutureRaySource::Timing(new, _)) => (
            old.initial_declarations.get(declaration),
            new.initial_declarations.get(declaration),
        ),
        (FutureRaySource::ClockPhase(old, _), FutureRaySource::ClockPhase(new, _)) => (
            old.initial_declarations.get(declaration),
            new.initial_declarations.get(declaration),
        ),
        (FutureRaySource::TimingClockPhase(old, _), FutureRaySource::TimingClockPhase(new, _)) => (
            old.initial_declarations.get(declaration),
            new.initial_declarations.get(declaration),
        ),
        _ => return Err(invalid()),
    };
    let old = old.ok_or_else(invalid)?;
    let new = new.ok_or_else(invalid)?;
    Ok([old[0] != new[0], old[1] != new[1]])
}

/// Restore the original lift-domain fields after checking their turn association.
fn normalize_turns<T>(
    expected: &ExpectedAttachment<'_>,
    original: &[T],
    child: &[T],
    domain: impl Fn(&T) -> [i64; 2],
    mut set_domain: impl FnMut(&mut T, [i64; 2]),
    normalized: &mut [T],
) -> Result<(), Fault> {
    if original.len() != child.len() || original.len() != normalized.len() {
        return Err(invalid());
    }
    for (index, ((old, new), copy)) in original.iter().zip(child).zip(normalized).enumerate() {
        if domain(old) != domain(new) {
            let turn = expected
                .occurrences
                .len()
                .checked_sub(original.len())
                .and_then(|base| base.checked_add(index))
                .ok_or_else(invalid)?;
            if !expected
                .leaf_guards
                .iter()
                .any(|reference| reference.occurrence as usize == turn)
            {
                return Err(invalid());
            }
        }
        set_domain(copy, domain(old));
    }
    Ok(())
}

/// Match every changed initial declaration to one ordered original association.
fn check_intervals(
    expected: &ExpectedAttachment<'_>,
    original: &[[Rational; 2]],
    child: &[[Rational; 2]],
    effective: [&[Rational; 2]; 2],
    initial_slots: &[(usize, usize)],
    versions: &[u64],
    budget: &mut Budget,
) -> Result<(), Fault> {
    if original.len() != child.len() || child.is_empty() {
        return Err(invalid());
    }
    let [old_lower, old_upper] = intersection(original, budget)?;
    let [lower, upper] = intersection(child, budget)?;
    if &effective[0][0] != old_lower
        || &effective[0][1] != old_upper
        || &effective[1][0] != lower
        || &effective[1][1] != upper
    {
        return Err(invalid());
    }
    if initial_slots.len() != original.len() {
        return Err(invalid());
    }
    for declaration in 0..original.len() {
        budget.work(initial_slots.len() as u64, AT)?;
        if initial_slots
            .iter()
            .filter(|(_, current)| *current == declaration)
            .count()
            != 1
        {
            return Err(invalid());
        }
    }
    let mut changed = 0;
    for &(position, declaration) in initial_slots {
        let old = original.get(declaration).ok_or_else(invalid)?;
        let new = child.get(declaration).ok_or_else(invalid)?;
        if old == new {
            continue;
        }
        let association = expected
            .initial_restrictions
            .get(changed)
            .ok_or_else(invalid)?;
        let root = expected.occurrences.get(position).ok_or_else(invalid)?;
        if association.declaration as usize != declaration
            || association.source_position as usize != position
            || versions.get(position) != Some(&association.source_version)
            || expected.roles.get(1) != Some(&association.initial_role)
            || expected.coordinates.initial.logical_id()
                != expected
                    .question
                    .variables
                    .get(association.initial_role as usize)
                    .ok_or_else(invalid)?
                    .logical_id()
            || association.child_occurrence as usize != position
            || association.root != *root
            || new[0].compare(&old[0], budget)? == Ordering::Less
            || new[1].compare(&old[1], budget)? == Ordering::Greater
            || new[0].compare(&new[1], budget)? == Ordering::Greater
        {
            return Err(invalid());
        }
        changed += 1;
    }
    if changed != expected.initial_restrictions.len() {
        return Err(invalid());
    }
    Ok(())
}

/// Compute the nonempty intersection of a checked declaration list.
fn intersection<'a>(
    intervals: &'a [[Rational; 2]],
    budget: &mut Budget,
) -> Result<[&'a Rational; 2], Fault> {
    let first = intervals.first().ok_or_else(invalid)?;
    let mut lower = &first[0];
    let mut upper = &first[1];
    for interval in intervals.iter().skip(1) {
        if interval[0].compare(lower, budget)? == Ordering::Greater {
            lower = &interval[0];
        }
        if interval[1].compare(upper, budget)? == Ordering::Less {
            upper = &interval[1];
        }
    }
    if lower.compare(upper, budget)? == Ordering::Greater {
        return Err(invalid());
    }
    Ok([lower, upper])
}
