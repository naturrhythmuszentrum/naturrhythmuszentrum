// SPDX-License-Identifier: AGPL-3.0-only
//! Request-derived wrapper effort and separate concrete storage ceilings.

use super::LcJointOriginalError;
use crate::Budget;
use nrz_cas::{
    Cas, Location, Rational, enclosure::lc_affine_fibre::TimingRequest, limits::BudgetKind,
};

/// Resource site for wrapper prepayment.
pub(super) const AT: Location = Location::new("LC joint original elaboration");

/// Debit one caller unit before inspecting a request.
pub(super) fn entry(budget: &mut Budget) -> Result<(), LcJointOriginalError> {
    budget.work(1, AT)?;
    Ok(())
}

/// Prepay bounded wrapper events and check concrete staging and output ceilings.
pub(super) fn prepare(
    timing: &TimingRequest,
    reference: &Rational,
    budget: &mut Budget,
) -> Result<u64, LcJointOriginalError> {
    let sources = timing.source_order.len() as u64;
    let observations = timing.observations.len() as u64;
    let records = sources
        .saturating_add(observations.saturating_mul(4))
        .saturating_add(5);
    let visits = sources
        .saturating_mul(2)
        .saturating_add(observations.saturating_mul(8));
    let literal_bytes = std::iter::once(reference)
        .chain(timing.nominal.iter())
        .chain(timing.pi.sums.iter())
        .chain([&timing.pi.lower, &timing.pi.upper])
        .chain(timing.rate.iter())
        .chain(timing.initial.iter())
        .chain(timing.rate_declarations.iter().flatten())
        .chain(timing.initial_declarations.iter().flatten())
        .chain(timing.observations.iter().flat_map(|row| {
            row.time
                .iter()
                .chain(row.phase.iter())
                .chain(row.time_declarations.iter().flatten())
                .chain(row.phase_declarations.iter().flatten())
        }))
        .map(|r| {
            let (n, d) = r.component_bits();
            n.div_ceil(8).saturating_add(d.div_ceil(8))
        })
        .fold(
            (timing.epoch.len() as u64).saturating_add(sources.saturating_mul(8)),
            u64::saturating_add,
        );
    let allocations = 8_u64.saturating_add(observations.saturating_mul(2));
    let edges = records.saturating_mul(2);
    let work = records
        .saturating_add(visits)
        .saturating_add(literal_bytes)
        .saturating_add(allocations.saturating_mul(2))
        .saturating_add(edges.saturating_mul(2));
    budget.work(work, AT)?;
    // Each declaration retains two constraints in both predicate lists of two
    // question copies, besides its bounds, slot, version and position maps.
    let bytes = records
        .saturating_mul(256)
        .saturating_add(sources.saturating_mul(256))
        .saturating_add(literal_bytes.saturating_mul(4))
        .saturating_add(4096);
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(bytes)
}

/// Bound the retained wrapper alongside the receiving graph after admission.
pub(super) fn finish(bytes: u64, cas: &Cas, budget: &Budget) -> Result<(), LcJointOriginalError> {
    budget.check(
        BudgetKind::OutputBytes,
        bytes.saturating_add(cas.counts().payload_bytes),
        AT,
    )?;
    Ok(())
}
