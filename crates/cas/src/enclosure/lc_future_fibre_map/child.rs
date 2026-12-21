// SPDX-License-Identifier: AGPL-3.0-only
//! Checker-built affine child graph before elimination or projection.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the bridge judgment consumes the rebuilt child fibre"
    )
)]

use super::{AT, ExtendedFrame, Fibre, FutureRayForm, FutureRaySource, MapBodies, Occurrence};
use super::{affine_future_phase, domain, elaborate, free_key, graph_term, invalid};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{AmbientDomain, RegionDraft, RegionExpr};
use crate::graph::{Draft, Reference};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::substitution::Substitution;
use crate::{Cas, Fault, Handle};
use std::mem::size_of;

/// Full child predicates in its own ordered graph coordinate frame. This is
/// only the comparison target for a checked map, not a child image theorem.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ChildFibre {
    /// Full original source rebuilt in this extended graph header.
    pub original: Fibre,
    /// Ordered affine variables, including every fixed turn.
    pub variables: Vec<Handle>,
    /// Every source declaration in original occurrence order.
    pub occurrences: Vec<Occurrence>,
    /// Positivity premise as expressed in the child frame.
    pub rate_positive: Handle,
    /// Narrow or plain future phase from the authenticated child source.
    pub future_phase: Handle,
}

/// Build the child source domain from every independently reconstructed strip.
/// This graph region is a comparison target; it does not claim that a map
/// reaches the child from the original guarded source.
pub(super) fn domain(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    fibre: &ChildFibre,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    domain_predicates(
        cas,
        &frame.header,
        &frame.original.rate,
        &fibre.rate_positive,
        &fibre.occurrences,
        budget,
    )
}

/// Same full source fibre in the extended original coordinate frame.
pub(super) fn original_domain(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    fibre: &ChildFibre,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    domain_predicates(
        cas,
        &frame.header,
        &frame.original.rate,
        &fibre.original.rate_positive,
        &fibre.original.occurrences,
        budget,
    )
}

/// Retain the timing graph before the timestamp projection. Its map is the
/// exact identity on every original timestamp and turn coordinate.
pub(super) fn identity(fibre: &Fibre, budget: &mut Budget) -> Result<ChildFibre, Fault> {
    let coordinates = u64::try_from(fibre.coordinates.len()).map_err(|_| invalid())?;
    let occurrences = u64::try_from(fibre.occurrences.len()).map_err(|_| invalid())?;
    let phase =
        u64::try_from(fibre.phase.len() + fibre.physical_phase.len()).map_err(|_| invalid())?;
    let handles = coordinates
        .checked_mul(2)
        .and_then(|n| n.checked_add(phase))
        .ok_or_else(invalid)?;
    let strips = occurrences.checked_mul(2).ok_or_else(invalid)?;
    budget.check(
        BudgetKind::StagedVertices,
        handles.checked_add(strips).ok_or_else(invalid)?,
        AT,
    )?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        handles
            .checked_mul(size_of::<Handle>() as u64)
            .and_then(|bytes| {
                strips
                    .checked_mul(size_of::<Occurrence>() as u64)
                    .and_then(|extra| bytes.checked_add(extra))
            })
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(
        handles
            .checked_add(strips)
            .and_then(|n| n.checked_mul(2))
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut variables = Vec::new();
    let mut original_coordinates = Vec::new();
    variables
        .try_reserve_exact(fibre.coordinates.len())
        .map_err(|_| Fault::allocation(AT))?;
    original_coordinates
        .try_reserve_exact(fibre.coordinates.len())
        .map_err(|_| Fault::allocation(AT))?;
    variables.extend_from_slice(&fibre.coordinates);
    original_coordinates.extend_from_slice(&fibre.coordinates);
    let mut strips = Vec::new();
    let mut original_occurrences = Vec::new();
    strips
        .try_reserve_exact(fibre.occurrences.len())
        .map_err(|_| Fault::allocation(AT))?;
    original_occurrences
        .try_reserve_exact(fibre.occurrences.len())
        .map_err(|_| Fault::allocation(AT))?;
    strips.extend_from_slice(&fibre.occurrences);
    original_occurrences.extend_from_slice(&fibre.occurrences);
    let mut phase = Vec::new();
    let mut physical_phase = Vec::new();
    phase
        .try_reserve_exact(fibre.phase.len())
        .map_err(|_| Fault::allocation(AT))?;
    physical_phase
        .try_reserve_exact(fibre.physical_phase.len())
        .map_err(|_| Fault::allocation(AT))?;
    phase.extend_from_slice(&fibre.phase);
    physical_phase.extend_from_slice(&fibre.physical_phase);
    Ok(ChildFibre {
        original: Fibre {
            coordinates: original_coordinates,
            occurrences: original_occurrences,
            rate_positive: fibre.rate_positive.clone(),
            phase,
            physical_phase,
            future_phase: fibre.future_phase.clone(),
        },
        variables,
        occurrences: strips,
        rate_positive: fibre.rate_positive.clone(),
        future_phase: fibre.future_phase.clone(),
    })
}

/// Exact identity domain for the timing graph without introducing affine
/// child coordinates.
pub(super) fn identity_domain(
    cas: &mut Cas,
    header: &Handle,
    rate: &Handle,
    fibre: &ChildFibre,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    domain_predicates(
        cas,
        header,
        rate,
        &fibre.rate_positive,
        &fibre.occurrences,
        budget,
    )
}

/// Form either side without dropping repeated original declarations.
fn domain_predicates(
    cas: &mut Cas,
    header: &Handle,
    rate: &Handle,
    rate_positive: &Handle,
    occurrences: &[Occurrence],
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let count = occurrences.len();
    budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
    budget.work(
        (count as u64)
            .checked_mul(2)
            .and_then(|value| value.checked_add(2))
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut current = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    for predicate in std::iter::once(rate_positive).chain(
        occurrences
            .iter()
            .flat_map(|item| [&item.lower, &item.upper]),
    ) {
        current = domain::guard(
            cas,
            header,
            &AmbientDomain::Assignments,
            &current,
            predicate,
            budget,
        )?;
    }
    let nonzero = graph_term(
        cas,
        header,
        Operator::Predicate(PredicateKind::NonZero),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(rate),
        budget,
    )?;
    domain::guard(
        cas,
        header,
        &AmbientDomain::Assignments,
        &current,
        &nonzero,
        budget,
    )
}

/// Rebuild the full child source fibre by the checker-generated inverse map.
/// Every occurrence is preserved separately; no child polygon is consulted.
pub(super) fn rebuild(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    source: &FutureRaySource,
    form: FutureRayForm,
    map: &MapBodies,
    budget: &mut Budget,
) -> Result<ChildFibre, Fault> {
    let original = elaborate(
        cas,
        &frame.header,
        source,
        form,
        &frame.original,
        &frame.future_time,
        budget,
    )?;
    if original.coordinates.len() != map.lifting.len()
        || original.coordinates.len() != map.forward.len()
    {
        return Err(invalid());
    }
    let count = original.coordinates.len();
    let occurrences = original.occurrences.len();
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(BudgetKind::ProofNodes, occurrences as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (count as u64)
            .checked_mul(size_of::<Substitution>() as u64)
            .and_then(|bytes| {
                bytes.checked_add(
                    (occurrences as u64).saturating_mul(size_of::<Occurrence>() as u64),
                )
            })
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work((count as u64).saturating_add(occurrences as u64 * 2), AT)?;
    let mut substitution = Vec::new();
    substitution
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for (variable, body) in original.coordinates.iter().zip(&map.lifting) {
        substitution.push(Substitution {
            key: free_key(cas, variable, budget)?,
            replacement: body.clone(),
        });
    }
    substitution.sort_by(|left, right| left.key.cmp(&right.key));
    let mut translated = Vec::new();
    translated
        .try_reserve_exact(occurrences)
        .map_err(|_| Fault::allocation(AT))?;
    for occurrence in &original.occurrences {
        translated.push(Occurrence {
            source_position: occurrence.source_position,
            version: occurrence.version,
            lower: cas.substitute(&occurrence.lower, &substitution, budget)?,
            upper: cas.substitute(&occurrence.upper, &substitution, budget)?,
        });
    }
    let rate_positive = cas.substitute(&original.rate_positive, &substitution, budget)?;
    let future_phase = affine_future_phase(cas, frame, form, budget)?;
    let mut variables = Vec::new();
    variables
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    variables.extend([
        frame.original.rate.clone(),
        frame.child.gamma.clone(),
        frame.original.offset.clone().ok_or_else(invalid)?,
        frame.child.z.clone(),
    ]);
    variables.extend(frame.child.errors.iter().cloned());
    variables.extend(
        frame
            .original
            .observations
            .iter()
            .map(|item| item.turn.clone()),
    );
    if variables.len() != count {
        return Err(invalid());
    }
    Ok(ChildFibre {
        original,
        variables,
        occurrences: translated,
        rate_positive,
        future_phase,
    })
}
