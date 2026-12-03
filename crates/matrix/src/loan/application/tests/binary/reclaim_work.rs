// SPDX-License-Identifier: AGPL-3.0-only
//! One bounded scan event funds binary reclamation before removal.

use super::{
    BinaryElementwise, Limits, TestResult, admit, candidate, fixture, leave, published, ready,
};
use crate::loan::fault;
use crate::{ExecutionAccount, Heap, LoanTicket, ScanCursor, ScanOutcome};

/// Publish through the public lifecycle, retire demand and reconcile every expired pin index.
fn expired(function: BinaryElementwise) -> TestResult<(Heap, ExecutionAccount, LoanTicket)> {
    let mut setup = fixture(1, 1, [1; 2], 2, false, function, Limits::default())?;
    let demand = setup.request.demand;
    let owner = candidate(
        ready(admit(
            &mut setup.heap,
            setup.request,
            function,
            &mut setup.account,
        ))?,
        &mut setup.account,
    )?;
    let (tile, receipt) = published(setup.heap.publish_application(owner, &mut setup.account))?;
    setup.heap.retire_mask(demand, &mut setup.account.ledger)?;
    drop(tile);
    assert!(matches!(
        setup
            .heap
            .reconcile_detached(&mut setup.account, 1000, None),
        ScanOutcome::Complete
    ));
    assert_eq!(setup.heap.loans.groups.len(), 5);
    assert!(setup.heap.loans.pins.iter().all(Option::is_none));
    assert_eq!(receipt.ticket().identity.root.slot, 2);
    Ok((setup.heap, setup.account, receipt.ticket()))
}

/// The public diagnostic view pins the stopped position and whether another pass is required.
fn cursor(stopped: ScanCursor, heap: &Heap, next: usize, changed: bool) {
    assert_eq!(
        format!("{stopped:?}"),
        format!(
            "ScanCursor {{ scope: {}, revision: {}, reclaim: true, next: {next}, end: 5, changed: {changed} }}",
            heap.scope, heap.loans.revision,
        )
    );
}

/// A complete bounded pass costs one event, including its repeated changed pass.
#[test]
fn binary_reclaim_complete_pass_literal_work_neighbours() -> TestResult {
    for function in [BinaryElementwise::Product, BinaryElementwise::Quotient] {
        for available in [1, 0] {
            let (mut heap, mut account, _) = expired(function)?;
            let limits = account.limits().clone();
            leave(&mut account, available)?;
            let before = account.usage().work;
            match heap.reclaim(&mut account, 1000, None) {
                ScanOutcome::Complete => assert_eq!(available, 1),
                ScanOutcome::WorkExhausted(stopped) => {
                    assert_eq!(available, 0);
                    cursor(stopped, &heap, 0, false);
                }
                other => return Err(format!("{other:?}").into()),
            }
            assert_eq!(account.usage().work - before, available);
            assert_eq!(account.limits(), &limits);
            if available == 1 {
                assert!(heap.loans.groups.iter().all(Option::is_none));
                assert!(heap.loans.debits.iter().all(Option::is_none));
                assert_eq!(heap.loans.elements()?, [0; 2]);
            } else {
                assert!(heap.loans.groups.iter().any(Option::is_some));
            }
        }
    }
    Ok(())
}

/// The result's continued scan pays one event before validation and removal.
#[test]
fn binary_reclaim_result_root_literal_work_neighbours() -> TestResult {
    for function in [BinaryElementwise::Product, BinaryElementwise::Quotient] {
        for available in [1, 0] {
            let (mut heap, mut account, ticket) = expired(function)?;
            let ScanOutcome::Pending(stopped) = heap.reclaim(&mut account, 2, None) else {
                return Err("two source removals must leave the result pending".into());
            };
            cursor(stopped, &heap, 2, true);
            assert!(heap.loans.groups[..2].iter().all(Option::is_none));
            let released = fault::numerical_releases();
            let bytes = heap.resource_bytes()?;
            let limits = account.limits().clone();
            leave(&mut account, available)?;
            let before = account.usage().work;
            match heap.reclaim(&mut account, 1, Some(stopped)) {
                ScanOutcome::Pending(stopped) => {
                    assert_eq!(available, 1);
                    cursor(stopped, &heap, 3, true);
                }
                ScanOutcome::WorkExhausted(stopped) => {
                    assert_eq!(available, 0);
                    cursor(stopped, &heap, 2, true);
                }
                other => return Err(format!("{other:?}").into()),
            }
            let removed = available == 1;
            assert_eq!(account.usage().work - before, u64::from(removed));
            assert_eq!(heap.loans.groups[2].is_none(), removed);
            assert_eq!(
                heap.descriptors
                    .slots
                    .at(ticket.identity.root.slot)
                    .ok_or("root")?
                    .1
                    .is_none(),
                removed
            );
            let slabs = usize::from(removed) * 3;
            assert_eq!(
                fault::numerical_releases(),
                [
                    released[0] + slabs,
                    released[1] + slabs,
                    released[2] + 64 * slabs
                ]
            );
            if removed {
                assert!(heap.resource_bytes()? < bytes);
                assert!(heap.loans.debits.iter().all(Option::is_none));
            } else {
                assert_eq!(heap.resource_bytes()?, bytes);
            }
            assert_eq!(account.limits(), &limits);
        }
    }
    Ok(())
}
