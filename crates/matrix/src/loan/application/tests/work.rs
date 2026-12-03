// SPDX-License-Identifier: AGPL-3.0-only
//! Literal fixed-metadata totals accompany the independently specified traversal counts.

use super::{Fixture, TestResult, candidate, fixture, fixture_with_heap_limits, ready};
use crate::{
    ApplicationCancellation, ApplicationError, ApplicationPublication, ApplicationRequest,
    LoanError,
};
use nrz_bindings::Limits;

/// A pointwise application reuses vacant source rows and reaches a 22-row backing.
#[test]
fn pointwise_admission_record_limit_neighbours() -> TestResult {
    for (limit, success) in [(22, true), (21, false)] {
        let Fixture {
            mut heap,
            mut account,
            request,
        } = fixture_with_heap_limits::<f64>(
            3,
            1,
            1,
            2,
            false,
            Limits::default(),
            crate::HeapLimits::default().with_inventory_records(limit),
        )?;
        let ticket = request.input.ticket()?;
        let before = heap.loans.debits.capacity();
        match heap.request_pointwise_square(request, &mut account) {
            ApplicationRequest::ApplicationReady(owner) => {
                assert!(success);
                assert_eq!(heap.loans.debits.capacity(), 22);
                assert!(matches!(
                    heap.cancel_application(owner, &mut account),
                    ApplicationCancellation::ApplicationCancelled(_)
                ));
            }
            ApplicationRequest::ApplicationRefused(
                ApplicationError::Loan(LoanError::Heap(crate::HeapError::Capacity)),
                request,
            ) => {
                assert!(!success);
                assert_eq!(request.input.ticket()?, ticket);
                assert_eq!(heap.loans.debits.capacity(), before);
            }
            other @ ApplicationRequest::ApplicationRefused(..) => {
                return Err(format!("{other:?}").into());
            }
        }
    }
    Ok(())
}

/// Leave the literal boundary on the original account, retaining its nonzero prior usage.
fn leave(account: &mut crate::ExecutionAccount, remaining: u64) -> TestResult {
    account.ledger.work(
        account.limits().work - account.usage().work - remaining,
        crate::loan::AT,
    )?;
    Ok(())
}
/// Fresh host geometry has h descriptor/group rows, one layout, two masks and 3*h+6 debits.
/// Request/current checks and bounded planning events: 4*h+31, plus the structural 2*L prefix.
/// Cleanup: 19+11*I allocations, 26 records, h+13 non-pin edges, 27 cancellation steps.
/// Preparation: 26 records, h+13 edges, one initial pin creation and h+3 slot visits.
/// Thus fixed admission is 6*h+159+11*I; explicit loops are 5*L+3*t+(h+7)q+C.
/// ´test:unit:pointwise-admission-literal-work-neighbours-with-prior-usage´
#[test]
fn pointwise_admission_literal_work_neighbours_with_prior_usage() -> TestResult {
    for (cells, components, channels, required) in [
        (3, 1, 1, 205),
        (3, 1, 2, 212),
        (3, 1, 3, 219),
        (0, 1, 3, 177),
        (1, 1, 3, 207),
        (63, 1, 3, 579),
        (64, 1, 3, 585),
        (65, 1, 3, 604),
        (65, 3, 3, 1260),
    ] {
        for spare in [false, true] {
            for succeeds in [false, true] {
                let Fixture {
                    mut heap,
                    mut account,
                    request,
                } = fixture::<f64>(cells, components, channels, 2, false, Limits::default())?;
                if spare {
                    spare_admission_backings(&mut heap, channels)?;
                }
                let ticket = request.input.ticket()?;
                leave(&mut account, required - u64::from(!succeeds))?;
                let before = account.usage().work;
                let injection =
                    crate::loan::fault::Injection::after(if succeeds { usize::MAX } else { 0 });
                match heap.request_pointwise_square(request, &mut account) {
                    ApplicationRequest::ApplicationReady(owner) => {
                        assert!(succeeds);
                        assert_eq!(account.usage().work - before, required);
                        assert!(matches!(
                            heap.cancel_application(owner, &mut account),
                            ApplicationCancellation::ApplicationCancelled(_)
                        ));
                    }
                    ApplicationRequest::ApplicationRefused(
                        ApplicationError::Loan(LoanError::Budget(_)),
                        request,
                    ) => {
                        assert!(!succeeds);
                        assert_eq!(request.input.ticket()?, ticket);
                        assert_eq!(crate::loan::fault::Injection::attempts(), 0);
                        assert_eq!(
                            account.usage().work - before,
                            u64::try_from(4 * channels + 31 + 2 * cells * components)?
                        );
                    }
                    ApplicationRequest::ApplicationRefused(
                        ApplicationError::Loan(LoanError::AllocationRefused),
                        _,
                    ) => panic!("Work refusal reached allocation"),
                    other @ ApplicationRequest::ApplicationRefused(..) => {
                        return Err(format!("{other:?}").into());
                    }
                }
                drop(injection);
            }
        }
    }
    Ok(())
}
/// Change only physical capacity; keep all prior source and vacancy counts fixed.
fn spare_admission_backings(heap: &mut crate::Heap, channels: usize) -> TestResult {
    drop(
        heap.descriptors
            .slots
            .prepare(channels, heap.limits.descriptors)?,
    );
    drop(heap.masks.layouts.prepare(1, heap.limits.descriptors)?);
    drop(heap.masks.masks.prepare(1, heap.limits.descriptors)?);
    heap.loans.groups.try_reserve_exact(channels)?;
    heap.loans.debits.try_reserve_exact(64)?;
    heap.loans.pins.try_reserve_exact(1)?;
    Ok(())
}
/// Publication authenticates 25 owner facts; one common inventory event and shell cleanup cost 5.
/// Current source costs 3*h+12, evidence 1, shells 4 and prepared records 9: fixed 3*h+57.
/// The independent loops are 3*L+7*q+1+C+3*kz, including normalization at zero capacity.
/// ´test:unit:pointwise-publication-literal-work-neighbours-and-repeated-attempts´
#[test]
fn pointwise_publication_literal_work_neighbours_and_repeated_attempts() -> TestResult {
    for (cells, channels, required) in [(3, 1, 89), (3, 2, 92), (3, 3, 95), (0, 3, 67)] {
        for succeeds in [false, true] {
            let Fixture {
                mut heap,
                mut account,
                request,
            } = fixture::<f64>(cells, 1, channels, 2, false, Limits::default())?;
            let owner = candidate(
                ready(heap.request_pointwise_square(request, &mut account))?,
                &mut account,
            )?;
            // One complete failed shell attempt pays the same performed validation inventory.
            let injection = crate::loan::fault::Injection::after(0);
            let before = account.usage().work;
            let owner = match heap.publish_application(owner, &mut account) {
                ApplicationPublication::ApplicationRepair(
                    ApplicationError::Loan(LoanError::AllocationRefused),
                    owner,
                ) => owner,
                other => return Err(format!("{other:?}").into()),
            };
            assert_eq!(account.usage().work - before, required);
            drop(injection);
            leave(&mut account, required - u64::from(!succeeds))?;
            let before = account.usage().work;
            match heap.publish_application(owner, &mut account) {
                ApplicationPublication::ApplicationPublished(tile, _) => {
                    assert!(succeeds);
                    assert_eq!(account.usage().work - before, required);
                    drop(tile);
                }
                ApplicationPublication::ApplicationRepair(
                    ApplicationError::Loan(LoanError::Budget(_)),
                    owner,
                ) => {
                    assert!(!succeeds);
                    assert_eq!(account.usage().work - before, required - 9);
                    assert!(matches!(
                        heap.cancel_application(owner, &mut account),
                        ApplicationCancellation::ApplicationCancelled(_)
                    ));
                }
                other => return Err(format!("{other:?}").into()),
            }
        }
    }
    Ok(())
}
