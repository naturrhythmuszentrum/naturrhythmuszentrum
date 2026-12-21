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
    let identity = core.identity;
    let group = heap.loans.general_group(identity)?;
    let current = matches!(&group.state, GeneralState::Out(witness)
        if witness.ptr_eq(&Rc::downgrade(&core.witness)));
    if !current || core.bundle.payload.get().is_some() {
        return Err(LoanError::WrongLoan);
    }
    let vertices = core.roots.len();
    charge(budget, group.channels.len() + group.debits.len() + 3)?;
    heap.authenticate_general_reservations(identity)?;
    heap.authenticate_general_debits(identity, false)?;
    let revision = heap.loans.terminal_revision()?;
    charge(budget, heap.resource_work()?)?;
    heap.preflight_resources(
        ResourcePlan {
            scratch: vertices,
            ..ResourcePlan::default()
        },
        ResourcePolicy::from_budget(budget),
    )?;
    charge(budget, 2)?;
    let mut complete = vector(vertices)?;
    for channel in &core.channels {
        let rows = channel.extent.rows();
        let columns = channel.extent.columns();
        for cell in 0..rows {
            let mut ready = true;
            for component in 0..columns {
                charge(budget, 1)?;
                ready &= bit(&channel.payload.components, cell + rows * component);
            }
            complete.push(ready);
        }
    }
    let selected =
        core.incidence
            .closed(&complete, &core.roots, &core.external_coverage, budget)?;
    complete.copy_from_slice(selected);
    for (ordinal, channel) in core.channels.iter().enumerate() {
        let role = core.declaration.inventory().channels()[ordinal].role();
        let rows = channel.extent.rows();
        for cell in 0..rows {
            let vertex = core.incidence.vertex(ordinal, cell)?;
            if !complete[vertex] {
                continue;
            }
            for component in 0..channel.extent.columns() {
                charge(budget, 1)?;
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
                    return Err(LoanError::InvalidGeneralPayload {
                        ordinal,
                        cell,
                        component,
                    });
                }
            }
        }
    }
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
