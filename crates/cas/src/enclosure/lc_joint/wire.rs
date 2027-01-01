// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical complete-original scope and bounded composition transcript.

use super::{AT, Direction, Form, Guard, Recipe, invalid, original};
use crate::budget::{Budget, BudgetKind};
use crate::encoding::Encoder;
use crate::wire_read::Reader;
use crate::{Cas, Fault};

/// Bind every original occurrence to canonical syntax, independent of store ids.
pub(super) fn scope(
    cas: &Cas,
    question: &original::Question,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    scope_with_owner(cas, question, budget, super::JointOwner::Ordinary)
}

/// Construct scope under an explicit local replay owner.
pub(super) fn scope_with_owner(
    cas: &Cas,
    question: &original::Question,
    budget: &mut Budget,
    owner: super::JointOwner,
) -> Result<Vec<u8>, Fault> {
    original::authenticate_with_owner(cas, question, budget, owner)?;
    let count = question
        .variables
        .len()
        .saturating_add(question.constraints.len())
        .saturating_add(question.predicates.len())
        .saturating_add(question.denominators.len())
        .saturating_add(question.queries.len())
        .saturating_add(1)
        .saturating_add(usize::from(question.solve_problem.is_some()))
        .saturating_add(usize::from(question.solve_domain.is_some()));
    let headers = (count as u64).saturating_mul(size_of::<Vec<u8>>() as u64);
    budget.check(BudgetKind::StagedPayloadBytes, headers, AT)?;
    super::local_work(budget, 1, owner)?;
    let mut blobs = Vec::new();
    blobs
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut live = headers;
    for handle in question.handles() {
        let blob = budget.with_retained_payload(live, AT, |budget| {
            crate::wire_build::syntax_key(cas, cas.checked(handle, budget)?, budget)
        })?;
        live = live.saturating_add(blob.capacity() as u64);
        budget.check(BudgetKind::StagedPayloadBytes, live, AT)?;
        blobs.push(blob);
    }
    budget.with_retained_payload(live, AT, |budget| {
        let mut out = Encoder::witness(budget, AT);
        out.raw(b"NRZLJQS2")?;
        out.count(question.variables.len())?;
        out.count(question.constraints.len())?;
        out.count(question.predicates.len())?;
        out.count(question.denominators.len())?;
        out.count(question.queries.len())?;
        for blob in &blobs {
            out.count(blob.len())?;
            out.raw(blob)?;
        }
        Ok(out.finish())
    })
}

/// Encode one original Boolean face.
fn guard(value: Guard, out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.count(value.predicate as usize)?;
    out.byte(u8::from(value.positive))
}

/// Encode a bounded ordered index inventory.
fn indices(values: &[u32], out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.count(values.len())?;
    for &value in values {
        out.count(value as usize)?;
    }
    Ok(())
}

/// Keep every implication tag disjoint in the portable proposal.
const fn direction(value: Direction) -> u8 {
    match value {
        Direction::OriginalToCover => 0,
        Direction::ParameterToOriginal => 1,
        Direction::ReverseRecovery => 2,
        Direction::Exclusion => 3,
        Direction::Structural => 4,
        Direction::Existence => 5,
        Direction::Projection => 6,
    }
}

/// Decode one implication without treating an unknown tag as coverage.
fn read_direction(reader: &mut Reader<'_, '_>) -> Result<Direction, Fault> {
    match reader.byte()? {
        0 => Ok(Direction::OriginalToCover),
        1 => Ok(Direction::ParameterToOriginal),
        2 => Ok(Direction::ReverseRecovery),
        3 => Ok(Direction::Exclusion),
        4 => Ok(Direction::Structural),
        5 => Ok(Direction::Existence),
        6 => Ok(Direction::Projection),
        _ => Err(invalid()),
    }
}

/// Encode all untrusted proposal forms after their complete original scope.
#[expect(
    clippy::too_many_lines,
    reason = "the closed form inventory is encoded in one match"
)]
pub(super) fn encode(scope: &[u8], forms: &[Form], budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    budget.check(BudgetKind::ProofNodes, forms.len() as u64, AT)?;
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLJCP2")?;
    out.count(scope.len())?;
    out.raw(scope)?;
    out.count(forms.len())?;
    for form in forms {
        match form {
            Form::Leaf {
                authority,
                recipe,
                premise,
                variables,
                constraints,
                direction: claim,
            } => {
                out.byte(0)?;
                out.count(*authority as usize)?;
                out.byte(match recipe {
                    Recipe::SourceSubstitution => 0,
                    Recipe::SolveTransport => 1,
                    Recipe::FamilyCoverage => 2,
                    Recipe::SolveMembership => 3,
                    Recipe::EmptyCoverage => 4,
                    Recipe::ScaleBand => 5,
                    Recipe::ScaleInterval => 6,
                })?;
                out.count(premise.len())?;
                out.raw(premise)?;
                indices(variables, &mut out)?;
                indices(constraints, &mut out)?;
                out.byte(direction(*claim))?;
            }
            Form::Restriction {
                child,
                guard: face,
                original_constraint,
                direction: claim,
            } => {
                out.byte(1)?;
                out.count(*child as usize)?;
                guard(*face, &mut out)?;
                out.byte(u8::from(*original_constraint))?;
                out.byte(direction(*claim))?;
            }
            Form::ChangeOfCoordinates {
                child,
                forward,
                reverse,
                theorem,
                direction: claim,
            } => {
                out.byte(2)?;
                out.count(*child as usize)?;
                indices(forward, &mut out)?;
                indices(reverse, &mut out)?;
                match theorem {
                    Some(index) => {
                        out.byte(1)?;
                        out.count(*index as usize)?;
                    }
                    None => out.byte(0)?,
                }
                out.byte(direction(*claim))?;
            }
            Form::CoveredUnion {
                children,
                coverage,
                direction: claim,
            } => {
                out.byte(3)?;
                indices(children, &mut out)?;
                match coverage {
                    Some(index) => {
                        out.byte(1)?;
                        out.count(*index as usize)?;
                    }
                    None => out.byte(0)?,
                }
                out.byte(direction(*claim))?;
            }
            Form::Join {
                left,
                right,
                omitted,
                residuals,
                shared,
                direction: claim,
            } => {
                out.byte(4)?;
                out.count(*left as usize)?;
                out.count(*right as usize)?;
                indices(omitted, &mut out)?;
                indices(residuals, &mut out)?;
                out.count(shared.len())?;
                for pair in shared {
                    out.count(pair[0] as usize)?;
                    out.count(pair[1] as usize)?;
                }
                out.byte(direction(*claim))?;
            }
        }
    }
    Ok(out.finish())
}

/// Decode one bounded index vector, retaining every original position.
fn read_indices(reader: &mut Reader<'_, '_>) -> Result<Vec<u32>, Fault> {
    let count = reader.count(BudgetKind::MatrixEntries, 4, 4)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        values.push(reader.index()?);
    }
    Ok(values)
}

/// Decode the untrusted transcript against the independently rebuilt scope.
#[expect(
    clippy::too_many_lines,
    reason = "the five form tags share one checked wire cursor and node order"
)]
pub(super) fn decode(bytes: &[u8], scope: &[u8], budget: &mut Budget) -> Result<Vec<Form>, Fault> {
    let mut reader = Reader::new(bytes, budget)?;
    if reader.take(8)? != b"NRZLJCP2" {
        return Err(invalid());
    }
    let length = reader.index()? as usize;
    if reader.take(length)? != scope {
        return Err(invalid());
    }
    let count = reader.records::<Form>(BudgetKind::ProofNodes, 7)?;
    let mut forms = Vec::new();
    forms
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let form = match reader.byte()? {
            0 => {
                let authority = reader.index()?;
                let recipe = match reader.byte()? {
                    0 => Recipe::SourceSubstitution,
                    1 => Recipe::SolveTransport,
                    2 => Recipe::FamilyCoverage,
                    3 => Recipe::SolveMembership,
                    4 => Recipe::EmptyCoverage,
                    5 => Recipe::ScaleBand,
                    6 => Recipe::ScaleInterval,
                    _ => return Err(invalid()),
                };
                let length = reader.count(BudgetKind::WitnessBytes, 1, 1)?;
                let mut premise = Vec::new();
                premise
                    .try_reserve_exact(length)
                    .map_err(|_| Fault::allocation(AT))?;
                premise.extend_from_slice(reader.take(length)?);
                let variables = read_indices(&mut reader)?;
                let constraints = read_indices(&mut reader)?;
                Form::Leaf {
                    authority,
                    recipe,
                    premise,
                    variables,
                    constraints,
                    direction: read_direction(&mut reader)?,
                }
            }
            1 => {
                let child = reader.index()?;
                let predicate = reader.index()?;
                let positive = reader.byte()?;
                let original_constraint = reader.byte()?;
                if positive > 1 || original_constraint > 1 {
                    return Err(invalid());
                }
                Form::Restriction {
                    child,
                    guard: Guard {
                        predicate,
                        positive: positive != 0,
                    },
                    original_constraint: original_constraint != 0,
                    direction: read_direction(&mut reader)?,
                }
            }
            2 => {
                let child = reader.index()?;
                let forward = read_indices(&mut reader)?;
                let reverse = read_indices(&mut reader)?;
                let theorem = match reader.byte()? {
                    0 => None,
                    1 => Some(reader.index()?),
                    _ => return Err(invalid()),
                };
                Form::ChangeOfCoordinates {
                    child,
                    forward,
                    reverse,
                    theorem,
                    direction: read_direction(&mut reader)?,
                }
            }
            3 => Form::CoveredUnion {
                children: read_indices(&mut reader)?,
                coverage: match reader.byte()? {
                    0 => None,
                    1 => Some(reader.index()?),
                    _ => return Err(invalid()),
                },
                direction: read_direction(&mut reader)?,
            },
            4 => {
                let left = reader.index()?;
                let right = reader.index()?;
                let omitted = read_indices(&mut reader)?;
                let residuals = read_indices(&mut reader)?;
                let count = reader.count(BudgetKind::MatrixEntries, 8, 8)?;
                let mut shared = Vec::new();
                shared
                    .try_reserve_exact(count)
                    .map_err(|_| Fault::allocation(AT))?;
                for _ in 0..count {
                    shared.push((reader.index()?, reader.index()?).into());
                }
                Form::Join {
                    left,
                    right,
                    omitted,
                    residuals,
                    shared,
                    direction: read_direction(&mut reader)?,
                }
            }
            _ => return Err(invalid()),
        };
        forms.push(form);
    }
    reader.finished()?;
    Ok(forms)
}
