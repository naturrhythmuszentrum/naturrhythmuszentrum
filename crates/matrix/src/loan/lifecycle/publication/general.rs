// SPDX-License-Identifier: AGPL-3.0-only
//! General handback validates one closed selected subset before moving any native owner.

use super::super::general::{GeneralCore, GeneralHandbackOutcome, OwnedGeneralLoan};
use crate::{
    Heap,
    heap::{
        descriptors::DescriptorRecord,
        resources::{ResourcePlan, ResourcePolicy},
    },
    loan::{
        ExecutionAccount, LoanError, charge,
        payload::{PublishedChannel, bit, set},
        reader::{GeneralBundlePin, GeneralPublishedTile},
        registry::{
            GeneralBundle, GeneralHeaderDebit, GeneralPublishedChannel,
            GeneralQualifiedMaskVersion, GeneralState, GeneralTerminal,
        },
        vector,
    },
    mask::storage::Native,
};
use nrz_bindings::ManagedRole;
use std::rc::Rc;

/// A repairable refusal keeps the original declaration, slabs, pins and prepaid receipt.
pub(in crate::loan) fn handback(
    heap: &mut Heap,
    mut loan: OwnedGeneralLoan,
    account: &mut ExecutionAccount,
) -> GeneralHandbackOutcome {
    if let Err(error) = account.authenticate(loan.core.identity.account) {
        return GeneralHandbackOutcome::Repair(error, loan);
    }
    if let Some(detached) = loan.sincos.as_ref() {
        let Some(payload) = loan.core.bundle.sincos.get() else {
            return GeneralHandbackOutcome::Repair(LoanError::WrongLoan, loan);
        };
        let complete = loan
            .core
            .channels
            .iter()
            .all(|channel| channel.extent.rows() == 1 && bit(&channel.payload.components, 0));
        let result = account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "named sincos publication",
            |budget| {
                crate::loan::retained_sincos::validate_named_point_publication(
                    payload,
                    &loan.core.external,
                    loan.core.declaration.inventory(),
                    loan.core.declaration.original(),
                    loan.core.identity.account,
                    bit(&detached.demand, 0),
                    bit(&detached.ready, 0),
                    complete,
                    budget,
                )
            },
        );
        if let Err(error) = result {
            return GeneralHandbackOutcome::Repair(error, loan);
        }
    }
    let prepared =
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general handback", |budget| {
                prepare(heap, &mut loan.core, budget)
            });
    let (selected, revision) = match prepared {
        Ok(selected) => selected,
        Err(error) => return GeneralHandbackOutcome::Repair(error, loan),
    };
    GeneralHandbackOutcome::Published(install(heap, loan, &selected, revision))
}

/// All errors occur before the irreversible publication move.
fn prepare(
    heap: &Heap,
    core: &mut GeneralCore,
    budget: &mut nrz_bindings::Budget,
) -> Result<(Vec<bool>, u64), LoanError> {
    let before = budget.usage().work;
    let span = tracing::span!(target: "nrz::work", tracing::Level::TRACE, "general handback preparation",
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        interval_start = before, interval_end = tracing::field::Empty);
    let _entered = span.enter();
    let result = prepare_inner(heap, core, budget);
    let after = budget.usage().work;
    span.record("interval_end", after);
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        phase = "preparation", action = "finished", count = 1_u64, unit = "objects",
        interval_start = before, interval_end = after,
        outcome = if result.is_ok() { "completed" } else { "refused" }, complete = true, loss = false);
    result
}

/// Validate the admitted structure and payload under the parent Work phase.
#[expect(
    clippy::too_many_lines,
    reason = "preparation keeps its semantic checks in their established order"
)]
fn prepare_inner(
    heap: &Heap,
    core: &mut GeneralCore,
    budget: &mut nrz_bindings::Budget,
) -> Result<(Vec<bool>, u64), LoanError> {
    let identity = core.identity;
    let group = heap.loans.general_group(identity)?;
    let current = matches!(&group.state, GeneralState::Out(witness)
        if witness.ptr_eq(&Rc::downgrade(&core.witness)));
    if !current || core.bundle.payload.get().is_some() {
        return Err(LoanError::WrongLoan);
    }
    let vertices = core.roots.len();
    charge(budget, 1)?;
    if group.channels.len() != core.channels.len() {
        return Err(LoanError::LayoutMismatch);
    }
    let mut measured_vertices = 0_usize;
    let mut components = 0_usize;
    for channel in &core.channels {
        measured_vertices = measured_vertices
            .checked_add(channel.extent.rows())
            .ok_or(LoanError::CountOverflow)?;
        components = components
            .checked_add(
                channel
                    .extent
                    .rows()
                    .checked_mul(channel.extent.columns())
                    .ok_or(LoanError::CountOverflow)?,
            )
            .ok_or(LoanError::CountOverflow)?;
    }
    if measured_vertices != vertices {
        return Err(LoanError::LayoutMismatch);
    }
    let remainder = core
        .channels
        .len()
        .checked_add(vertices)
        .and_then(|total| total.checked_add(components))
        .ok_or(LoanError::CountOverflow)?;
    charge(budget, remainder)?;
    let auth = heap
        .authenticate_general_reservations(identity)
        .and_then(|()| heap.authenticate_general_debits(identity, false));
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        phase = "authentication", action = "check", count = group.channels.len() + group.debits.len(),
        unit = "objects", interval_start = budget.usage().work, interval_end = budget.usage().work,
        outcome = if auth.is_ok() { "completed" } else { "refused" }, complete = true, loss = false);
    auth?;
    let revision = heap.loans.terminal_revision()?;
    let _ = heap.resource_work()?;
    let preflight = heap.preflight_resources(
        ResourcePlan {
            scratch: vertices,
            ..ResourcePlan::default()
        },
        ResourcePolicy::from_budget(budget),
    );
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        phase = "preflight", action = "check", count = 1_u64, unit = "checks",
        interval_start = budget.usage().work, interval_end = budget.usage().work,
        outcome = if preflight.is_ok() { "completed" } else { "refused" }, complete = true, loss = false);
    preflight?;
    let acquired = vector(vertices);
    tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        phase = "temporary lifecycle", action = if acquired.is_ok() { "acquired" } else { "attempted" }, count = 1_u64,
        unit = "objects", interval_start = budget.usage().work, interval_end = budget.usage().work,
        outcome = if acquired.is_ok() { "completed" } else { "refused" }, complete = true, loss = false);
    let mut complete = acquired?;
    for channel in &core.channels {
        let rows = channel.extent.rows();
        let columns = channel.extent.columns();
        for cell in 0..rows {
            let mut ready = true;
            for component in 0..columns {
                ready &= bit(&channel.payload.components, cell + rows * component);
            }
            complete.push(ready);
        }
    }
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        phase = "component flags", action = "inspect", count = components,
        unit = "components", interval_start = budget.usage().work, interval_end = budget.usage().work,
        outcome = "completed", complete = true, loss = false);
    let selected =
        core.incidence
            .closed(&complete, &core.roots, &core.external_coverage, budget)?;
    complete.copy_from_slice(selected);
    let mut checked_components = 0_usize;
    for (ordinal, channel) in core.channels.iter().enumerate() {
        let role = core.declaration.inventory().channels()[ordinal].role();
        let rows = channel.extent.rows();
        for cell in 0..rows {
            let vertex = core.incidence.vertex(ordinal, cell)?;
            if !complete[vertex] {
                continue;
            }
            for component in 0..channel.extent.columns() {
                checked_components += 1;
                let address = channel.layout.components.index(cell, component)?;
                let valid = match channel.format {
                    crate::storage::Format::Binary32 => {
                        let value: f32 = channel.payload.matrix.read(address)?;
                        value.is_finite()
                            && (role == ManagedRole::Value
                                || role == ManagedRole::Parameter
                                || value >= 0.0)
                    }
                    crate::storage::Format::Binary64 => {
                        let value: f64 = channel.payload.matrix.read(address)?;
                        value.is_finite()
                            && (role == ManagedRole::Value
                                || role == ManagedRole::Parameter
                                || value >= 0.0)
                    }
                };
                if !valid {
                    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
                        phase = "selected payload", action = "check", count = checked_components,
                        unit = "components", interval_start = budget.usage().work, interval_end = budget.usage().work,
                        outcome = "refused", complete = true, loss = false);
                    return Err(LoanError::InvalidGeneralPayload {
                        ordinal,
                        cell,
                        component,
                    });
                }
            }
        }
    }
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general handback preparation", tariff_revision = 1_u64,
        phase = "selected payload", action = "check", count = checked_components,
        unit = "components", interval_start = budget.usage().work, interval_end = budget.usage().work,
        outcome = "completed", complete = true, loss = false);
    let shells_ready = core
        .channels
        .iter_mut()
        .all(|channel| Rc::get_mut(&mut channel.mask).is_some());
    if !shells_ready {
        return Err(LoanError::WrongLoan);
    }
    if revision <= heap.loans.revision {
        return Err(LoanError::CountOverflow);
    }
    Ok((complete, revision))
}

/// No allocation or validation remains after the selected subset has been accepted.
#[expect(
    clippy::too_many_lines,
    reason = "publication moves all prepared general owners in one transaction"
)]
/// # Panics
/// Panics only if a checked prefix row, private shell or prepaid cleanup receipt is corrupt,
/// which the completed preparation cannot arrange.
fn install(
    heap: &mut Heap,
    loan: OwnedGeneralLoan,
    selected: &[bool],
    revision: u64,
) -> GeneralPublishedTile {
    let mut core = *loan.core;
    let identity = core.identity;
    let released_tracking = core
        .channels
        .iter()
        .try_fold(0_usize, |count, channel| {
            count.checked_add(
                usize::from(!channel.payload.components.is_empty())
                    + usize::from(!channel.payload.complete.is_empty()),
            )
        })
        .expect("checked tracking acquisition count");
    for (ordinal, channel) in core.channels.iter_mut().enumerate() {
        let mask = Rc::get_mut(&mut channel.mask).expect("private mask shell was checked");
        for cell in 0..channel.extent.rows() {
            let vertex = core
                .incidence
                .vertex(ordinal, cell)
                .expect("checked prefix row");
            set(&mut mask.words, cell, selected[vertex]);
        }
    }
    for (ordinal, channel) in core.channels.into_vec().into_iter().enumerate() {
        let [payload, components, complete] = channel.payload.tokens;
        drop(channel.payload.components);
        drop(channel.payload.complete);
        heap.loans.release(components.slot, components.key);
        heap.loans.release(complete.slot, complete.key);
        core.qualified[ordinal] = Some(GeneralQualifiedMaskVersion {
            identity: crate::loan::registry::GeneralChannelIdentity {
                group: identity,
                ordinal,
                channel: channel.occupation.channel,
            },
            layout: channel.occupation.layout,
            mask: channel.occupation.mask,
        });
        if let Ok(entry) = heap.masks.layouts.get_mut(channel.occupation.layout.key) {
            *entry = Native::Published {
                owner: Rc::clone(&channel.layout),
                managed: true,
            };
        }
        if let Ok(entry) = heap.masks.masks.get_mut(channel.occupation.mask.key) {
            *entry = Native::Published {
                owner: Rc::clone(&channel.mask),
                managed: true,
            };
        }
        if let Ok(DescriptorRecord::GeneralChannel(record)) =
            heap.descriptors.slots.get_mut(channel.occupation.channel)
        {
            record.filled = true;
        }
        core.published.push(GeneralPublishedChannel {
            occupation: channel.occupation,
            axis: channel.axis,
            extent: channel.extent,
            format: channel.format,
            layout: channel.layout,
            mask: channel.mask,
            payload: PublishedChannel {
                matrix: channel.payload.matrix,
                token: payload,
            },
        });
    }
    let coverage_nonempty = !core.external_coverage.is_empty();
    drop(core.roots);
    drop(core.external_coverage);
    heap.symbols.publish(std::mem::take(&mut core.covers));
    for token in core.discarded {
        heap.loans.release(token.slot, token.key);
    }
    let released = GeneralHeaderDebit::publication_release_allocations(
        released_tracking,
        !core.published.is_empty(),
        coverage_nonempty,
    )
    .expect("checked publication acquisition count");
    core.cleanup.allocations = core
        .cleanup
        .allocations
        .checked_sub(released)
        .expect("prepaid guarded allocations cover publication release");
    let bundle = GeneralBundle {
        identity,
        declaration: core.declaration,
        channels: core.published.into_boxed_slice(),
        qualified: core.qualified.into_boxed_slice(),
        incidence: core.incidence,
        external: core.external,
        selections: core.selections,
        cleanup: core.cleanup,
    };
    core.bundle
        .payload
        .set(bundle)
        .expect("private bundle shell was checked");
    if let Some(group) = heap
        .loans
        .groups
        .get_mut(identity.root.slot)
        .and_then(Option::as_mut)
        .and_then(crate::loan::registry::GroupEntry::general_mut)
    {
        group.state = GeneralState::Published(Rc::clone(&core.bundle));
        group.outcome = GeneralTerminal::Published;
        group.delivered = true;
    }
    drop(core.witness);
    for token in core.headers {
        heap.loans.release(token.slot, token.key);
    }
    heap.loans.revision = revision;
    heap.loans.pending -= 1;
    GeneralPublishedTile {
        pin: GeneralBundlePin {
            record: core.initial,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::loan::{GeneralLoanRequest, GeneralScalarFormat, declaration::one_general_channel};
    use nrz_bindings::{Budget, Limits};

    /// Preparation and its closure child keep each refused Work prefix.
    /// ´test:unit:loan-general-handback-entry-and-remainder´
    #[test]
    fn handback_entry_and_remainder() -> Result<(), Box<dyn std::error::Error>> {
        for format in [GeneralScalarFormat::Binary32, GeneralScalarFormat::Binary64] {
            let mut heap = Heap::new(crate::HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
            let mut semantic = Budget::new(Limits::default())?;
            let request = one_general_channel(&heap, &mut account, &mut semantic, format)?;
            let mut loan = match heap.request_general_loan(request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
            };
            for (allowance, spent) in [(0, 0), (1, 1), (3, 1), (4, 4), (5, 5), (6, 5)] {
                let mut budget = Budget::new(Limits {
                    work: allowance,
                    ..Limits::default()
                })?;
                crate::loan::fault::reset_reads();
                assert!(matches!(
                    prepare(&heap, &mut loan.core, &mut budget),
                    Err(LoanError::Budget(_))
                ));
                assert_eq!(budget.usage().work, spent);
                assert_eq!(crate::loan::fault::reads(), 0);
            }
            let mut exact = Budget::new(Limits {
                work: 7,
                ..Limits::default()
            })?;
            assert_eq!(prepare(&heap, &mut loan.core, &mut exact)?.0, [false]);
            assert_eq!(exact.usage().work, 7);

            let admitted = loan.core.channels[0].extent;
            loan.core.channels[0].extent = crate::Extent::new(1, usize::MAX)?;
            let mut overflow = Budget::new(Limits::default())?;
            assert!(matches!(
                prepare(&heap, &mut loan.core, &mut overflow),
                Err(LoanError::CountOverflow)
            ));
            assert_eq!(overflow.usage().work, 1);
            loan.core.channels[0].extent = admitted;

            loan.core.roots.clear();
            let mut malformed = Budget::new(Limits::default())?;
            crate::loan::fault::reset_reads();
            assert!(matches!(
                prepare(&heap, &mut loan.core, &mut malformed),
                Err(LoanError::LayoutMismatch)
            ));
            assert_eq!(malformed.usage().work, 1);
            assert_eq!(crate::loan::fault::reads(), 0);
            loan.core.roots.push(true);
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_)
            ));
        }
        Ok(())
    }
}
