// SPDX-License-Identifier: AGPL-3.0-only
//! Independent rational Square extrema and original-coordinate controls.

use super::TestResult;
use crate::{
    Coverage, ExecutionAccount, ExecutionLimits, GeneralTileReader, HandbackOutcome, Heap,
    HeapLimits, HostChannel, HostTileDeclaration, LoanRequest, PointwiseRequest,
    SquarePairAdmission, SquarePairCancellation, SquarePairCellOutcome, SquarePairError,
    SquarePairEvaluation, SquarePairNumericalError, SquarePairPublication, SquarePairRequest,
};
use nrz_bindings::{
    BindingSymbols, Budget, Descriptor, Limits, ManagedChannel, ManagedTarget, SquarePairSymbols,
};
use std::mem::size_of;

struct Setup {
    heap: Heap,
    account: ExecutionAccount,
    request: SquarePairRequest,
}

fn host(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: BindingSymbols,
    axis: crate::CellAxis,
    cells: &[[f64; 3]],
) -> TestResult<(crate::BundlePin<f64>, crate::MaskVersion)> {
    let declaration =
        HostTileDeclaration::<f64>::check(symbols, axis, Coverage::RepresentedInputs, account)?;
    let mut loan = match heap.request_loan(declaration, account) {
        LoanRequest::Granted(loan) => loan,
        other @ LoanRequest::Refused(_) => return Err(format!("host admission: {other:?}").into()),
    };
    for (cell, [center, total, error]) in cells.iter().copied().enumerate() {
        loan.write_cell(HostChannel::Center, cell, &[center], account)?;
        loan.write_cell(HostChannel::Total, cell, &[total], account)?;
        loan.write_cell(HostChannel::Error, cell, &[error], account)?;
    }
    let (tile, receipt) = match heap.handback(loan, account) {
        HandbackOutcome::Published(tile, receipt) => (tile, receipt),
        other => return Err(format!("host handback: {other:?}").into()),
    };
    let layout = receipt
        .filled(HostChannel::Center)
        .ok_or("center mask")?
        .native()
        .layout();
    let demand = heap.create_mask(layout, &[0, 1, 2, 3], &mut account.ledger)?;
    Ok((tile.into_pin(), demand))
}

fn setup(fixed: bool) -> TestResult<Setup> {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut symbolic = Budget::new(Limits::default())?;
    let source_symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [5, 1], [true, true], &mut symbolic)?;
    let output_symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [5, 1], [true, true], &mut symbolic)?;
    let coordinate_symbols = if fixed {
        BindingSymbols::declare(&Descriptor::ratio(), [5, 1], [true, true], &mut symbolic)?
    } else {
        source_symbols.clone()
    };
    let axis = heap.create_cell_axis(5, &mut symbolic)?;
    let mut budget = Budget::new(Limits::default())?;
    budget.work(3, crate::loan::AT)?;
    let mut account = ExecutionAccount::new(budget)?;
    // On S=[-1,2], y=s² has range [0,4], while dy/ds=2s has extrema -2,4.
    // At nominal s₀=1/2 with original error 1/4, the nominal box is [1/4,3/4].
    // Its square spans [1/16,9/16] and derivative spans [1/2,3/2], so the
    // displacements from y=1/4 and d=1 are at least 5/16 and 1/2.
    // The affine derivative's endpoint monotonicity gives these rational extrema
    // independently of the CAS constructor and of the candidate's interval routine.
    let source_values = [
        [0.5, 1.5, 0.25],
        [0.0, 0.0, 0.0],
        [f64::MAX, 0.0, 0.0],
        [1.0, 0.0, 0.0],
        [3.0, 0.0, 0.0],
    ];
    let (input, demand) = host(
        &mut heap,
        &mut account,
        source_symbols.clone(),
        axis,
        &source_values,
    )?;
    let coordinate = if fixed {
        Some(
            host(
                &mut heap,
                &mut account,
                coordinate_symbols.clone(),
                axis,
                &[[1.0, 0.0, 0.0]; 5],
            )?
            .0,
        )
    } else {
        None
    };
    let destination = HostTileDeclaration::<f64>::check(
        output_symbols.clone(),
        axis,
        Coverage::RepresentedInputs,
        &mut account,
    )?;
    let declarations = crate::kernel_testing::owner()?;
    let domain = crate::kernel_testing::axis(1)?;
    let codomain = crate::kernel_testing::axis(5)?;
    let input_shape = crate::kernel_testing::shape(&declarations, &domain, &codomain)?;
    let output_shape = crate::kernel_testing::shape(&declarations, &domain, &codomain)?;
    let operation = crate::OperationDraft::map_elementwise(
        input_shape,
        output_shape,
        crate::Elementwise::Square,
    )?
    .check(ExecutionLimits::default())?;
    let symbols = SquarePairSymbols::check(
        &source_symbols,
        &coordinate_symbols,
        &output_symbols,
        &mut symbolic,
    )?;
    let request = SquarePairRequest::check(
        PointwiseRequest {
            operation,
            input,
            destination,
            demand,
            limits: ExecutionLimits::default(),
        },
        coordinate,
        symbols,
    )?;
    Ok(Setup {
        heap,
        account,
        request,
    })
}

fn complete(setup: Setup) -> TestResult<(Heap, ExecutionAccount, crate::SquarePairPublished)> {
    let Setup {
        mut heap,
        mut account,
        request,
    } = setup;
    let owner = match heap.request_square_pair(request, &mut account) {
        SquarePairAdmission::Ready(owner) => owner,
        other @ SquarePairAdmission::Refused(..) => {
            return Err(format!("Square admission: {other:?}").into());
        }
    };
    let owner = match owner.evaluate(&mut account) {
        SquarePairEvaluation::Evaluated(owner) => owner,
        other @ SquarePairEvaluation::Rejected(..) => {
            return Err(format!("Square evaluation: {other:?}").into());
        }
    };
    let published = match heap.publish_square_pair(owner, &mut account) {
        SquarePairPublication::Published(published) => published,
        other @ SquarePairPublication::Repair(..) => {
            return Err(format!("Square publication: {other:?}").into());
        }
    };
    Ok((heap, account, published))
}

fn readings(
    reader: &GeneralTileReader<'_>,
    cell: usize,
    account: &mut ExecutionAccount,
) -> TestResult<[f64; 6]> {
    let mut values = [0.0; 6];
    for (ordinal, value) in values.iter_mut().enumerate() {
        *value = reader.read_f64(ordinal, cell, 0, account)?;
    }
    Ok(values)
}

/// Six channel records, six target vectors of five entries, and thirty target edges.
fn square_inventory_backing_bytes() -> usize {
    let cells = 5;
    6 * size_of::<ManagedChannel>()
        + 6 * cells * size_of::<Vec<ManagedTarget>>()
        + 6 * cells * size_of::<ManagedTarget>()
}

/// The moved inventory is no longer a second Square-wrapper staged backing.
fn square_scratch_bytes() -> usize {
    let cells = 5;
    6 * cells * size_of::<bool>()
        + cells * size_of::<crate::loan::ExternalPinSelection>()
        + 6 * size_of::<crate::loan::GeneralChannelGeometry>()
}

/// The 77 Work pins `prepare_square_pair` alone: membership and admission have their own pins.
/// It counts 42 common checks and 35 paired root/evaluation visits for five cells.
/// ´test:unit:square-derivative-request-work-and-byte-boundaries´
#[test]
fn square_derivative_request_work_and_byte_boundaries() -> TestResult {
    let required_work = 1 + (3 + 8 + 4 + 3 + 3) + 2 * 5 + 4 + 6 + 7 * 5;
    assert_eq!(required_work, 77);
    for (work_short, bytes_short) in [(false, false), (true, false), (false, true)] {
        let Setup {
            heap,
            mut account,
            request,
        } = setup(false)?;
        let scratch = square_scratch_bytes();
        assert_eq!(size_of::<crate::loan::ExternalPinSelection>(), 24);
        assert_eq!(size_of::<crate::loan::GeneralChannelGeometry>(), 96);
        assert_eq!(size_of::<ManagedChannel>(), 48);
        assert_eq!(size_of::<Vec<ManagedTarget>>(), 24);
        assert_eq!(size_of::<ManagedTarget>(), 24);
        assert_eq!(scratch, 726);
        assert_eq!(
            request
                .inventory()
                .ok_or("missing Square inventory")?
                .backing_bytes(),
            square_inventory_backing_bytes()
        );
        assert_eq!(square_inventory_backing_bytes(), 1728);
        assert_eq!(scratch + square_inventory_backing_bytes(), 2454);
        let prior = account.usage().work;
        let limits = Limits {
            work: prior + required_work - u64::from(work_short),
            staged_payload_bytes: u64::try_from(scratch - usize::from(bytes_short))?,
            ..Limits::default()
        };
        account.ledger = Budget::new(limits)?;
        account.ledger.work(prior, crate::loan::AT)?;
        let result = heap.prepare_square_pair(&request, &mut account);
        match (work_short, bytes_short) {
            (false, false) => {
                assert!(result.is_ok(), "{result:?}");
                assert_eq!(account.usage().work, prior + required_work);
            }
            (true, false) | (false, true) => {
                assert!(matches!(
                    result,
                    Err(SquarePairError::Loan(crate::LoanError::Budget(_)))
                ));
                assert_eq!(account.usage().work, prior + required_work - 7 * 5);
            }
            _ => return Err("unplanned boundary case".into()),
        }
    }
    Ok(())
}

/// A late allocation refusal drops the prepared prefix and preserves earlier Work.
/// ´test:unit:square-derivative-late-allocation-prefix´
#[test]
fn square_derivative_late_allocation_prefix() -> TestResult {
    let Setup {
        heap,
        mut account,
        request,
    } = setup(false)?;
    let before_bytes = heap.resource_bytes()?;
    let prior = account.usage().work;
    let injection = crate::loan::fault::Injection::after(2);
    let result = heap.prepare_square_pair(&request, &mut account);
    assert!(matches!(
        result,
        Err(SquarePairError::Loan(crate::LoanError::AllocationRefused))
    ));
    assert_eq!(crate::loan::fault::Injection::attempts(), 3);
    drop(injection);
    assert_eq!(account.usage().work, prior + 77);
    assert_eq!(heap.resource_bytes()?, before_bytes);

    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(false)?;
    let injection = crate::loan::fault::Injection::after(usize::MAX);
    let owner = match heap.request_square_pair(request, &mut account) {
        SquarePairAdmission::Ready(owner) => owner,
        other @ SquarePairAdmission::Refused(..) => {
            return Err(format!("calibration admission: {other:?}").into());
        }
    };
    let final_allocation = crate::loan::fault::Injection::attempts() - 1;
    drop(injection);
    assert!(matches!(
        heap.cancel_square_pair(owner, &mut account),
        SquarePairCancellation::Cancelled(_)
    ));

    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(false)?;
    let before = heap.loans.elements()?;
    let prior = account.usage().work;
    let injection = crate::loan::fault::Injection::after(final_allocation);
    let outcome = heap.request_square_pair(request, &mut account);
    let attempts = crate::loan::fault::Injection::attempts();
    let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
    drop(injection);
    let returned = match outcome {
        SquarePairAdmission::Refused(
            SquarePairError::Loan(crate::LoanError::AllocationRefused),
            returned,
        ) => returned,
        other => return Err(format!("late Square admission: {other:?}").into()),
    };
    assert_eq!(
        returned
            .inventory()
            .ok_or("missing returned Square inventory")?
            .backing_bytes(),
        square_inventory_backing_bytes()
    );
    assert_eq!(attempts, final_allocation + 1);
    assert!(acquired > 0);
    assert_eq!(acquired, retained + destroyed);
    assert_eq!(heap.loans.elements()?, before);
    assert!(account.usage().work > prior);
    Ok(())
}

/// A refused membership preparation returns the moved checked inventory to its caller.
/// ´test:unit:square-derivative-membership-refusal-returns-inventory´
#[test]
fn square_derivative_membership_refusal_returns_inventory() -> TestResult {
    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(false)?;
    let prior = account.usage().work;
    account.ledger = Budget::new(Limits {
        work: prior + 77,
        ..Limits::default()
    })?;
    account.ledger.work(prior, crate::loan::AT)?;
    let returned = match heap.request_square_pair(request, &mut account) {
        SquarePairAdmission::Refused(
            SquarePairError::Loan(crate::LoanError::Budget(_)),
            returned,
        ) => returned,
        other => return Err(format!("membership refusal: {other:?}").into()),
    };
    assert_eq!(account.usage().work, prior + 77);
    assert!(returned.symbols().identity_seed());
    assert_eq!(
        returned
            .inventory()
            .ok_or("missing returned Square inventory")?
            .backing_bytes(),
        square_inventory_backing_bytes()
    );
    Ok(())
}

/// The paired value and derivative enclose rational extrema and preserve later success.
/// ´test:unit:square-derivative-pair-rational-range-and-sparse-completion´
#[test]
fn square_derivative_pair_rational_range_and_sparse_completion() -> TestResult {
    let (heap, mut account, published) = complete(setup(false)?)?;
    assert!(matches!(
        published.first_failure(),
        Some((
            2,
            SquarePairCellOutcome::Refused(SquarePairNumericalError::Value(_))
        ))
    ));
    let reader = published.reader(&heap, &mut account)?;
    for ordinal in 0..6 {
        assert!(reader.contains(ordinal, 0, &mut account)?);
        assert!(reader.contains(ordinal, 1, &mut account)?);
        assert!(!reader.contains(ordinal, 2, &mut account)?);
        assert!(reader.contains(ordinal, 3, &mut account)?);
        assert!(!reader.contains(ordinal, 4, &mut account)?);
    }
    let broad = readings(&reader, 0, &mut account)?;
    assert_eq!(broad[0], 0.25);
    assert!(broad[0] - broad[1] <= 0.0 && broad[0] + broad[1] >= 4.0);
    assert!(broad[2] >= 5.0 / 16.0 && broad[2] <= broad[1]);
    assert_eq!(broad[3], 1.0);
    assert!(broad[3] - broad[4] <= -2.0 && broad[3] + broad[4] >= 4.0);
    assert!(broad[5] >= 0.5 && broad[5] <= broad[4]);
    let zero = readings(&reader, 1, &mut account)?;
    assert_eq!(zero[3..], [0.0, 0.0, 0.0]);
    assert_eq!(readings(&reader, 3, &mut account)?[3], 2.0);
    let pin = published.into_pin();
    assert!(matches!(
        pin.first_failure(),
        Some((
            2,
            SquarePairCellOutcome::Refused(SquarePairNumericalError::Value(_))
        ))
    ));
    drop(heap);
    assert_eq!(
        pin.historical_reader(&mut account)?
            .read_f64(3, 0, 0, &mut account)?,
        1.0
    );
    Ok(())
}

/// A distinct checked host parameter has exactly zero derivative after value admission.
/// ´test:unit:square-derivative-fixed-parameter-exact-zero´
#[test]
fn square_derivative_fixed_parameter_exact_zero() -> TestResult {
    let (heap, mut account, published) = complete(setup(true)?)?;
    let reader = published.reader(&heap, &mut account)?;
    let broad = readings(&reader, 0, &mut account)?;
    assert_eq!(broad[3..], [0.0, 0.0, 0.0]);
    assert!(broad[0] - broad[1] <= 0.0 && broad[0] + broad[1] >= 4.0);
    assert!(matches!(
        published.first_failure(),
        Some((
            2,
            SquarePairCellOutcome::Refused(SquarePairNumericalError::Value(_))
        ))
    ));
    Ok(())
}

/// A checked Square proof cannot authorize another operation or another original coordinate.
/// ´test:unit:square-derivative-original-authority-refusals´
#[test]
fn square_derivative_original_authority_refusals() -> TestResult {
    let mut wrong_operation = setup(false)?;
    let declarations = crate::kernel_testing::owner()?;
    let domain = crate::kernel_testing::axis(1)?;
    let codomain = crate::kernel_testing::axis(5)?;
    let input_shape = crate::kernel_testing::shape(&declarations, &domain, &codomain)?;
    let output_shape = crate::kernel_testing::shape(&declarations, &domain, &codomain)?;
    wrong_operation.request.value.operation = crate::OperationDraft::map_elementwise(
        input_shape,
        output_shape,
        crate::Elementwise::SquareRoot,
    )?
    .check(ExecutionLimits::default())?;
    assert!(matches!(
        wrong_operation
            .heap
            .request_square_pair(wrong_operation.request, &mut wrong_operation.account),
        SquarePairAdmission::Refused(SquarePairError::Application(_), _)
    ));

    let mut wrong_coordinate = setup(true)?;
    wrong_coordinate.request.coordinate = None;
    assert!(matches!(
        wrong_coordinate
            .heap
            .request_square_pair(wrong_coordinate.request, &mut wrong_coordinate.account),
        SquarePairAdmission::Refused(SquarePairError::Authority, _)
    ));

    let mut substituted_coordinate = setup(true)?;
    let mut symbolic = Budget::new(Limits::default())?;
    let other_symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [5, 1], [true, true], &mut symbolic)?;
    let other_axis = substituted_coordinate.request.value.destination.axis;
    substituted_coordinate.request.coordinate = Some(
        host(
            &mut substituted_coordinate.heap,
            &mut substituted_coordinate.account,
            other_symbols,
            other_axis,
            &[[0.0, 0.0, 0.0]; 5],
        )?
        .0,
    );
    assert!(matches!(
        substituted_coordinate.heap.request_square_pair(
            substituted_coordinate.request,
            &mut substituted_coordinate.account
        ),
        SquarePairAdmission::Refused(SquarePairError::Authority, _)
    ));

    let mut extra_coordinate = setup(false)?;
    extra_coordinate.request.coordinate = Some(extra_coordinate.heap.retain_pin(
        &extra_coordinate.request.value.input,
        &mut extra_coordinate.account,
    )?);
    assert!(matches!(
        extra_coordinate
            .heap
            .request_square_pair(extra_coordinate.request, &mut extra_coordinate.account),
        SquarePairAdmission::Refused(SquarePairError::Authority, _)
    ));

    Ok(())
}

/// A ready pair cancels through the general owner without publishing any channel prefix.
/// ´test:unit:square-derivative-general-owner-cancellation´
#[test]
fn square_derivative_general_owner_cancellation() -> TestResult {
    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(false)?;
    let owner = match heap.request_square_pair(request, &mut account) {
        SquarePairAdmission::Ready(owner) => owner,
        other @ SquarePairAdmission::Refused(..) => {
            return Err(format!("Square admission: {other:?}").into());
        }
    };
    assert!(matches!(
        heap.cancel_square_pair(owner, &mut account),
        SquarePairCancellation::Cancelled(_)
    ));
    Ok(())
}
