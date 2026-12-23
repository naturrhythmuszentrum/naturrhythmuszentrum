// SPDX-License-Identifier: AGPL-3.0-only
//! Independent rational Square extrema and original-coordinate controls.

use super::TestResult;
use crate::{
    Coverage, ExecutionAccount, ExecutionLimits, GeneralTileReader, HandbackOutcome, Heap,
    HeapLimits, HostChannel, HostTileDeclaration, LoanRequest, PointwiseRequest,
    UnaryPairAdmission, UnaryPairCancellation, UnaryPairCellOutcome,
    UnaryPairContinuationAdmission, UnaryPairContinuationEvaluation,
    UnaryPairContinuationPublication, UnaryPairContinuationRequest, UnaryPairError,
    UnaryPairEvaluation, UnaryPairNumericalError, UnaryPairPublication, UnaryPairRequest,
};
use nrz_bindings::{
    BindingSymbols, Budget, Descriptor, Limits, LocalUnaryMember, ManagedChannel, ManagedTarget,
    UnaryPairSymbols,
};
use std::{mem::size_of, rc::Rc};

struct Setup {
    heap: Heap,
    account: ExecutionAccount,
    request: UnaryPairRequest,
}

const FIXED_COORDINATE_CENTER: f64 = 1.0;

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
    setup_with_error(fixed, 0.25)
}

fn square_source_values(error: f64) -> [[f64; 3]; 5] {
    [
        [0.5, 1.5, error],
        [0.0, 0.0, 0.0],
        [f64::MAX, 0.0, 0.0],
        [1.0, 0.0, 0.0],
        [3.0, 0.0, 0.0],
    ]
}

fn setup_with_error(fixed: bool, error: f64) -> TestResult<Setup> {
    setup_with_member(fixed, error, LocalUnaryMember::Square)
}

fn setup_with_member(fixed: bool, error: f64, member: LocalUnaryMember) -> TestResult<Setup> {
    let (heap, account, request) = setup_with_member_using(
        fixed,
        error,
        member,
        |value, coordinate, symbols, symbolic| {
            Ok(UnaryPairRequest::check(
                value, coordinate, symbols, symbolic,
            )?)
        },
    )?;
    Ok(Setup {
        heap,
        account,
        request,
    })
}

fn setup_with_member_using<T>(
    fixed: bool,
    error: f64,
    member: LocalUnaryMember,
    build: impl FnOnce(
        PointwiseRequest<f64>,
        Option<crate::BundlePin<f64>>,
        UnaryPairSymbols,
        &mut Budget,
    ) -> TestResult<T>,
) -> TestResult<(Heap, ExecutionAccount, T)> {
    let source_values = if member == LocalUnaryMember::Reciprocal {
        [
            [2.0, 0.5, error],
            [-2.0, 0.5, error],
            [4.0, 0.0, 0.0],
            [1.0, 0.0, 0.0],
            [3.0, 0.0, 0.0],
        ]
    } else {
        square_source_values(error)
    };
    setup_with_member_source_using(fixed, member, source_values, build)
}

fn setup_with_member_source_using<T>(
    fixed: bool,
    member: LocalUnaryMember,
    source_values: [[f64; 3]; 5],
    build: impl FnOnce(
        PointwiseRequest<f64>,
        Option<crate::BundlePin<f64>>,
        UnaryPairSymbols,
        &mut Budget,
    ) -> TestResult<T>,
) -> TestResult<(Heap, ExecutionAccount, T)> {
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
                &[[FIXED_COORDINATE_CENTER, 0.0, 0.0]; 5],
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
        if member == LocalUnaryMember::Reciprocal {
            crate::Elementwise::Reciprocal
        } else {
            crate::Elementwise::Square
        },
    )?
    .check(ExecutionLimits::default())?;
    let symbols = UnaryPairSymbols::check_member(
        member,
        &source_symbols,
        &coordinate_symbols,
        &output_symbols,
        &mut symbolic,
    )?;
    let value = PointwiseRequest {
        operation,
        input,
        destination,
        demand,
        limits: ExecutionLimits::default(),
    };
    let result = build(value, coordinate, symbols, &mut symbolic)?;
    Ok((heap, account, result))
}

/// The generic Square arm reproduces the former entries' six binary64 readings.
/// The literals were captured by running the root and continuation entries at
/// 925aebcd71ce97e7ab82365e19242e13d7caa92e on these same selected cells.
/// ´test:unit:unary-pair-square-association-parity´
#[test]
#[expect(
    clippy::unreadable_literal,
    clippy::too_many_lines,
    reason = "the former entries' complete decimal bit arrays stay beside the parity run"
)]
fn unary_pair_square_association_parity() -> TestResult {
    const ROOT: [[[u64; 6]; 3]; 2] = [
        [
            [
                4598175219545276416,
                4615626668101337095,
                4599301119452119047,
                4607182418800017408,
                4613937818241073157,
                4602678819172646917,
            ],
            [0, 0, 0, 0, 0, 0],
            [
                4607182418800017408,
                4375247037990436865,
                4375247037990436865,
                4611686018427387904,
                4377498837804122113,
                4377498837804122113,
            ],
        ],
        [
            [
                4598175219545276416,
                4615626668101337095,
                4599301119452119047,
                0,
                0,
                0,
            ],
            [0, 0, 0, 0, 0, 0],
            [
                4607182418800017408,
                4375247037990436865,
                4375247037990436865,
                0,
                0,
                0,
            ],
        ],
    ];
    const CONTINUED: [[[u64; 6]; 3]; 2] = [
        [
            [
                4589168020290535424,
                4625161632937410583,
                4598245588289454093,
                4602678819172646912,
                4629559679448514581,
                4608026843730149390,
            ],
            [0, 0, 0, 0, 0, 0],
            [
                4607182418800017408,
                4385380137152020481,
                4385380137152020481,
                4616189618054758400,
                4394387336406761473,
                4394387336406761473,
            ],
        ],
        [
            [
                4589168020290535424,
                4625161632937410583,
                4598245588289454093,
                0,
                0,
                0,
            ],
            [0, 0, 0, 0, 0, 0],
            [
                4607182418800017408,
                4385380137152020481,
                4385380137152020481,
                0,
                0,
                0,
            ],
        ],
    ];
    for (index, fixed) in [false, true].into_iter().enumerate() {
        let (heap, mut account, published) = complete(setup(fixed)?)?;
        let reader = published.reader(&heap, &mut account)?;
        for (cell_index, cell) in [0, 1, 3].into_iter().enumerate() {
            assert_eq!(
                readings(&reader, cell, &mut account)?.map(f64::to_bits),
                ROOT[index][cell_index]
            );
        }
        let (mut heap, mut account, request) = continuation_setup(fixed)?;
        let owner = match heap.request_unary_pair_continuation(request, &mut account) {
            UnaryPairContinuationAdmission::Ready(owner) => owner,
            other @ UnaryPairContinuationAdmission::Refused(..) => {
                return Err(format!("continuation admission: {other:?}").into());
            }
        };
        let owner = match owner.evaluate(&mut account) {
            UnaryPairContinuationEvaluation::Evaluated(owner) => owner,
            other @ UnaryPairContinuationEvaluation::Rejected(..) => {
                return Err(format!("continuation evaluation: {other:?}").into());
            }
        };
        let published = match heap.publish_unary_pair_continuation(owner, &mut account) {
            UnaryPairContinuationPublication::Published(value) => value,
            other @ UnaryPairContinuationPublication::Repair(..) => {
                return Err(format!("continuation publication: {other:?}").into());
            }
        };
        let reader = published.reader(&heap, &mut account)?;
        for (cell_index, cell) in [0, 1, 3].into_iter().enumerate() {
            assert_eq!(
                readings(&reader, cell, &mut account)?.map(f64::to_bits),
                CONTINUED[index][cell_index]
            );
        }
    }
    Ok(())
}

/// A checked Reciprocal association reaches the admitted native arm in both seed roles.
/// ´test:unit:unary-pair-reciprocal-native-root´
#[test]
fn unary_pair_reciprocal_native_root() -> TestResult {
    for fixed in [false, true] {
        let (heap, mut account, published) = complete(setup_with_member(
            fixed,
            0.25,
            LocalUnaryMember::Reciprocal,
        )?)?;
        let reader = published.reader(&heap, &mut account)?;
        let positive = readings(&reader, 0, &mut account)?;
        let negative = readings(&reader, 1, &mut account)?;
        assert_eq!(positive[0], 0.5);
        assert_eq!(negative[0], -0.5);
        assert_eq!(positive[3], if fixed { 0.0 } else { -0.25 });
        assert_eq!(negative[3], if fixed { 0.0 } else { -0.25 });
        for value in [positive, negative] {
            let sign = if value[0] > 0.0 { 1.0 } else { -1.0 };
            let total = if sign > 0.0 {
                (2.0 / 5.0, 2.0 / 3.0)
            } else {
                (-2.0 / 3.0, -2.0 / 5.0)
            };
            let nominal = if sign > 0.0 {
                (4.0 / 9.0, 4.0 / 7.0)
            } else {
                (-4.0 / 7.0, -4.0 / 9.0)
            };
            assert!(value[0] - value[1] <= total.0 && value[0] + value[1] >= total.1);
            assert!(value[0] - value[2] <= nominal.0 && value[0] + value[2] >= nominal.1);
            if fixed {
                assert_eq!(&value[3..], &[0.0, 0.0, 0.0]);
            } else {
                assert!(value[3] - value[4] <= -4.0 / 9.0);
                assert!(value[3] + value[4] >= -4.0 / 25.0);
                assert!(value[3] - value[5] <= -16.0 / 49.0);
                assert!(value[3] + value[5] >= -16.0 / 81.0);
            }
        }
    }
    Ok(())
}

/// The authored Reciprocal rows retain independently fixed inputs and actual paired outcomes.
/// ´test:unit:unary-pair-reciprocal-corpus-native-readings´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "each authored case ties inputs to its native outcome"
)]
fn unary_pair_reciprocal_corpus_native_readings() -> TestResult {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../data/golden/scalar-derivatives.json");
    let payload = nrz_docgen::golden::read(
        std::fs::File::open(path)?,
        nrz_docgen::golden::Limits::default(),
        &mut Budget::new(Limits {
            work: 2_000_000_000,
            literal_bytes: 4096,
            integer_exponent: 1074,
            ..Limits::default()
        })?,
    )?;
    let rows = payload.value()["entries"].as_array().ok_or("corpus rows")?;
    assert_eq!(rows.len(), 18);
    let ordinary = [
        [2.0, 0.5, 0.25],
        [-2.0, 0.5, 0.25],
        [4.0, 0.0, 0.0],
        [1.0, 0.0, 0.0],
        [3.0, 0.0, 0.0],
    ];
    for (name, fixed, center, radius, error) in [
        ("positive-family", false, 1.5, 0.5, 0.25),
        ("negative-family", false, -1.5, 0.5, 0.25),
        ("point-nominal", false, 1.5, 0.5, 0.0),
        ("singleton", false, 1.0, 0.0, 0.0),
        ("fixed", true, 1.5, 0.5, 0.25),
        ("crossing", false, 0.0, 1.0, 0.0),
        ("touching", false, 1.0, 1.0, 0.0),
        (
            "derivative-overflow",
            false,
            f64::from_bits(0x1a70_0000_0000_0000),
            0.0,
            0.0,
        ),
        ("top", false, f64::MAX, 0.0, 0.0),
        ("positive-subnormal", false, f64::from_bits(1), 0.0, 0.0),
        (
            "fixed-positive-subnormal",
            true,
            f64::from_bits(1),
            0.0,
            0.0,
        ),
        (
            "negative-subnormal",
            false,
            f64::from_bits((1 << 63) | 1),
            0.0,
            0.0,
        ),
    ] {
        let id = format!("reciprocal-{name}");
        let row = rows
            .iter()
            .find(|row| row["id"] == id)
            .ok_or("reciprocal row")?;
        for (field, value) in ["center", "total", "error"]
            .into_iter()
            .zip([center, radius, error])
        {
            assert_eq!(
                row["original"]["input"][field],
                format!("0x{:016x}", value.to_bits()),
                "{id} {field}"
            );
        }
        assert_eq!(
            row["original"]["operand"]["role"],
            if fixed {
                "fixed-parameter"
            } else {
                "coordinate"
            }
        );
        if fixed {
            for scope in ["total", "nominal"] {
                assert_eq!(row["original"]["coordinate"][scope][0], "1");
                assert_eq!(row["original"]["coordinate"][scope][1], "1");
            }
        }
        assert_eq!(
            row["original"]["law_revision"],
            "d48e6e10b2a4497f12301c30c3bc43e5188b5201"
        );
        assert_eq!(
            row["original"]["schedule_revision"],
            "d48e6e10b2a4497f12301c30c3bc43e5188b5201"
        );
        let mut cells = ordinary;
        cells[0] = [center, radius, error];
        let (heap, account, request) = setup_with_member_source_using(
            fixed,
            LocalUnaryMember::Reciprocal,
            cells,
            |value, coordinate, symbols, symbolic| {
                Ok(UnaryPairRequest::check(
                    value, coordinate, symbols, symbolic,
                )?)
            },
        )?;
        let (heap, mut account, published) = complete(Setup {
            heap,
            account,
            request,
        })?;
        if let Some((cell, outcome)) = published.first_failure() {
            assert_eq!(*cell, 0);
            let (reason, channel) = match outcome {
                UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(
                    crate::KernelError::Domain {
                        reason: crate::DomainReason::ZeroInDivisor,
                        ..
                    },
                )) => ("domain", "value"),
                UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(
                    crate::KernelError::Domain {
                        reason: crate::DomainReason::UnboundedImage,
                        ..
                    },
                )) => ("finite-representation", "value"),
                UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Derivative(
                    nrz_scalar::ArithmeticFailure::Overflow,
                )) => ("finite-representation", "derivative"),
                _ => return Err(format!("unexpected {id} outcome {outcome:?}").into()),
            };
            assert_eq!(row["outcome"]["kind"], "refusal");
            assert_eq!(row["outcome"]["reason"], reason);
            assert_eq!(row["outcome"]["channel"], channel);
        } else {
            let reader = published.reader(&heap, &mut account)?;
            let values = readings(&reader, 0, &mut account)?;
            assert_eq!(row["outcome"]["kind"], "enclosure");
            for (field, value) in ["center", "total", "error"].into_iter().zip(&values[3..]) {
                assert_eq!(
                    row["outcome"]["native"][field],
                    format!("0x{:016x}", value.to_bits()),
                    "{id} {field}"
                );
            }
        }
    }
    let mut cells = ordinary;
    cells[0] = [
        f64::from_bits(0x2000_0000_0000_0000),
        f64::from_bits(1),
        0.0,
    ];
    let (heap, account, request) = setup_with_member_source_using(
        false,
        LocalUnaryMember::Reciprocal,
        cells,
        |value, coordinate, symbols, symbolic| {
            Ok(UnaryPairRequest::check(
                value, coordinate, symbols, symbolic,
            )?)
        },
    )?;
    let (_, _, published) = complete(Setup {
        heap,
        account,
        request,
    })?;
    assert!(
        published.first_failure().is_none(),
        "a plausible derivative refusal may be false"
    );
    Ok(())
}

/// A proof about another input kind with the same output refuses for a fixed operand.
/// ´test:unit:unary-pair-fixed-input-descriptor-authority´
#[test]
fn unary_pair_fixed_input_descriptor_authority() -> TestResult {
    for member in [LocalUnaryMember::Square, LocalUnaryMember::Reciprocal] {
        let (heap, mut account, request) = setup_with_member_using(
            true,
            0.25,
            member,
            |mut value, coordinate, symbols, symbolic| {
                let original = value.operation.inputs.clone();
                let mut inputs = original.to_vec();
                inputs[0].quantity = Descriptor::new(
                    nrz_bindings::Kind::Ratio,
                    nrz_bindings::Measure::coulomb(),
                    nrz_bindings::Role::Difference,
                )?;
                value.operation.inputs = Rc::from(inputs);
                let mut request = UnaryPairRequest::check(value, coordinate, symbols, symbolic)?;
                request.value.operation.inputs = original;
                Ok(request)
            },
        )?;
        let before = account.usage().work;
        let refusal = heap.prepare_unary_pair(&request, &mut account);
        assert!(
            matches!(refusal, Err(UnaryPairError::Authority)),
            "{refusal:?}"
        );
        // The request passes the whole host contract; only its retained proof is foreign.
        assert_eq!(account.usage().work - before, 42);
    }
    Ok(())
}

/// A wrong host input keeps the contract's original refusal before proof authentication.
/// ´test:unit:unary-pair-wrong-fixed-input-contract-cause´
#[test]
fn unary_pair_wrong_fixed_input_contract_cause() -> TestResult {
    for member in [LocalUnaryMember::Square, LocalUnaryMember::Reciprocal] {
        let Setup {
            heap,
            mut account,
            mut request,
        } = setup_with_member(true, 0.25, member)?;
        let mut inputs = request.value.operation.inputs.to_vec();
        inputs[0].quantity = Descriptor::new(
            nrz_bindings::Kind::Ratio,
            nrz_bindings::Measure::coulomb(),
            nrz_bindings::Role::Difference,
        )?;
        request.value.operation.inputs = Rc::from(inputs);
        let before = account.usage().work;
        let refusal = heap.prepare_unary_pair(&request, &mut account);
        assert!(
            matches!(
                refusal,
                Err(UnaryPairError::Application(
                    crate::loan::application::ApplicationError::Loan(
                        crate::LoanError::UnsupportedContract
                    )
                ))
            ),
            "{refusal:?}"
        );
        assert_eq!(account.usage().work - before, 36);
    }
    Ok(())
}

/// The request builder charges its caller before and throughout symbolic preparation.
/// ´test:unit:unary-pair-root-builder-work-boundary´
#[test]
fn unary_pair_root_builder_work_boundary() -> TestResult {
    let (_, _, spent) = setup_with_member_using(
        false,
        0.25,
        LocalUnaryMember::Square,
        |value, coordinate, symbols, symbolic| {
            let before = symbolic.usage().work;
            let _request = UnaryPairRequest::check(value, coordinate, symbols, symbolic)?;
            Ok(symbolic.usage().work - before)
        },
    )?;
    assert_eq!(spent, 24_848);
    for (allowance, success) in [(spent, true), (spent - 1, false)] {
        let (_, _, used) = setup_with_member_using(
            false,
            0.25,
            LocalUnaryMember::Square,
            |value, coordinate, symbols, _| {
                let mut symbolic = Budget::new(Limits {
                    work: 7 + allowance,
                    ..Limits::default()
                })?;
                symbolic.work(7, crate::loan::AT)?;
                let result = UnaryPairRequest::check(value, coordinate, symbols, &mut symbolic);
                if success {
                    assert!(result.is_ok(), "{result:?}");
                } else {
                    assert!(matches!(
                        result,
                        Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
                    ));
                }
                Ok(symbolic.usage().work)
            },
        )?;
        assert_eq!(used, 7 + allowance);
    }
    Ok(())
}

/// Two Work units pay the wrapper and chain entry; declaration checking then refuses.
/// ´test:unit:unary-pair-root-builder-declaration-budget-refusal´
#[test]
fn unary_pair_root_builder_declaration_budget_refusal() -> TestResult {
    let (_, _, spent) = setup_with_member_using(
        false,
        0.25,
        LocalUnaryMember::Square,
        |value, coordinate, symbols, _| {
            let mut symbolic = Budget::new(Limits {
                work: 2,
                ..Limits::default()
            })?;
            let result = UnaryPairRequest::check(value, coordinate, symbols, &mut symbolic);
            assert!(matches!(
                result,
                Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
            ));
            Ok(symbolic.usage().work)
        },
    )?;
    assert_eq!(spent, 2);
    Ok(())
}

fn complete(setup: Setup) -> TestResult<(Heap, ExecutionAccount, crate::UnaryPairPublished)> {
    let Setup {
        mut heap,
        mut account,
        request,
    } = setup;
    let owner = match heap.request_unary_pair(request, &mut account) {
        UnaryPairAdmission::Ready(owner) => owner,
        other @ UnaryPairAdmission::Refused(..) => {
            return Err(format!("Square admission: {other:?}").into());
        }
    };
    let owner = match owner.evaluate(&mut account) {
        UnaryPairEvaluation::Evaluated(owner) => owner,
        other @ UnaryPairEvaluation::Rejected(..) => {
            return Err(format!("Square evaluation: {other:?}").into());
        }
    };
    let published = match heap.publish_unary_pair(owner, &mut account) {
        UnaryPairPublication::Published(published) => published,
        other @ UnaryPairPublication::Repair(..) => {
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

/// Render retained derivative channels as their exact binary64 bit spellings.
fn derivative_bits(values: [f64; 6]) -> [String; 3] {
    [values[3], values[4], values[5]].map(|value| format!("0x{:016x}", value.to_bits()))
}

/// Six channel records, six target vectors of five entries, and thirty target edges.
fn square_inventory_backing_bytes() -> usize {
    let cells = 5;
    6 * size_of::<ManagedChannel>()
        + 6 * cells * size_of::<Vec<ManagedTarget>>()
        + 6 * cells * size_of::<ManagedTarget>()
}

/// The request stages root flags, selections, geometries and its retained chain slot.
fn square_scratch_bytes() -> usize {
    let cells = 5;
    6 * cells * size_of::<bool>()
        + cells * size_of::<crate::loan::ExternalPinSelection>()
        + 6 * size_of::<crate::loan::GeneralChannelGeometry>()
        + size_of::<std::rc::Rc<nrz_bindings::CheckedLocalChain>>()
}

/// The 81 Work pins `prepare_unary_pair` alone: 42 common checks,
/// 4 chain checks and 35 paired visits; membership keeps its own pin.
/// ´test:unit:square-derivative-request-work-and-byte-boundaries´
#[test]
fn square_derivative_request_work_and_byte_boundaries() -> TestResult {
    let required_work = 1 + (3 + 8 + 4 + 3 + 3) + 4 + 2 * 5 + 4 + 6 + 7 * 5;
    assert_eq!(required_work, 81);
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
        assert_eq!(scratch, 734);
        assert_eq!(
            request
                .inventory()
                .ok_or("missing Square inventory")?
                .backing_bytes(),
            square_inventory_backing_bytes()
        );
        assert_eq!(square_inventory_backing_bytes(), 1728);
        assert_eq!(scratch + square_inventory_backing_bytes(), 2462);
        let prior = account.usage().work;
        let limits = Limits {
            work: prior + required_work - u64::from(work_short),
            staged_payload_bytes: u64::try_from(scratch)? - u64::from(bytes_short),
            ..Limits::default()
        };
        account.ledger = Budget::new(limits)?;
        account.ledger.work(prior, crate::loan::AT)?;
        let result = heap.prepare_unary_pair(&request, &mut account);
        match (work_short, bytes_short) {
            (false, false) => {
                assert!(result.is_ok(), "{result:?}");
                assert_eq!(account.usage().work, prior + required_work);
            }
            (true, false) | (false, true) => {
                assert!(matches!(
                    result,
                    Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
                ));
                assert_eq!(account.usage().work, prior + required_work - 7 * 5);
            }
            _ => return Err("unplanned boundary case".into()),
        }
    }
    Ok(())
}

/// A spent native handoff prefix remains a budget refusal, not an evidence mismatch.
/// ´test:unit:unary-pair-root-handoff-work-refusal´
#[test]
fn unary_pair_root_handoff_work_refusal() -> TestResult {
    let Setup {
        heap,
        mut account,
        request,
    } = setup(false)?;
    let prior = account.usage().work;
    // The 42 contract checks and the handoff entry unit succeed.
    let allowed = 42 + 1;
    account.ledger = Budget::new(Limits {
        work: prior + allowed,
        ..Limits::default()
    })?;
    account.ledger.work(prior, crate::loan::AT)?;
    assert!(matches!(
        heap.prepare_unary_pair(&request, &mut account),
        Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
    ));
    assert_eq!(account.usage().work, prior + allowed);
    Ok(())
}

/// A checked root from another seed fails against this request before the handoff.
/// ´test:unit:unary-pair-root-proof-mismatch-refusal´
#[test]
fn unary_pair_root_proof_mismatch_refusal() -> TestResult {
    let Setup {
        heap,
        mut account,
        mut request,
    } = setup(false)?;
    let other = setup(true)?;
    request.replace_chain_for_test(other.request.chain_for_test());
    let prior = account.usage().work;
    assert!(matches!(
        heap.prepare_unary_pair(&request, &mut account),
        Err(UnaryPairError::Authority)
    ));
    // The 42 common checks precede proof authentication.
    assert_eq!(account.usage().work, prior + 42);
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
    let result = heap.prepare_unary_pair(&request, &mut account);
    assert!(matches!(
        result,
        Err(UnaryPairError::Loan(crate::LoanError::AllocationRefused))
    ));
    assert_eq!(crate::loan::fault::Injection::attempts(), 3);
    drop(injection);
    assert_eq!(account.usage().work, prior + 81);
    assert_eq!(heap.resource_bytes()?, before_bytes);

    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(false)?;
    let injection = crate::loan::fault::Injection::after(usize::MAX);
    let owner = match heap.request_unary_pair(request, &mut account) {
        UnaryPairAdmission::Ready(owner) => owner,
        other @ UnaryPairAdmission::Refused(..) => {
            return Err(format!("calibration admission: {other:?}").into());
        }
    };
    let final_allocation = crate::loan::fault::Injection::attempts() - 1;
    drop(injection);
    assert!(matches!(
        heap.cancel_unary_pair(owner, &mut account),
        UnaryPairCancellation::Cancelled(_)
    ));

    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(false)?;
    let before = heap.loans.elements()?;
    let prior = account.usage().work;
    let injection = crate::loan::fault::Injection::after(final_allocation);
    let outcome = heap.request_unary_pair(request, &mut account);
    let attempts = crate::loan::fault::Injection::attempts();
    let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
    drop(injection);
    let returned = match outcome {
        UnaryPairAdmission::Refused(
            UnaryPairError::Loan(crate::LoanError::AllocationRefused),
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
        work: prior + 81,
        ..Limits::default()
    })?;
    account.ledger.work(prior, crate::loan::AT)?;
    let returned = match heap.request_unary_pair(request, &mut account) {
        UnaryPairAdmission::Refused(
            UnaryPairError::Loan(crate::LoanError::Budget(_)),
            returned,
        ) => returned,
        other => return Err(format!("membership refusal: {other:?}").into()),
    };
    assert_eq!(account.usage().work, prior + 81);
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
            UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(_))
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
            UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(_))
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
            UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(_))
        ))
    ));
    Ok(())
}

/// The admitted corpus retains the exact bits of the paired native derivative readings.
/// # Panics
/// Panics only if a published reading, refusal channel or admitted row changes.
/// ´test:unit:square-derivative-corpus-native-readings´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the six corpus rows share one native setup and exact reading control"
)]
fn square_derivative_corpus_native_readings() -> TestResult {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../data/golden/scalar-derivatives.json");
    let payload = nrz_docgen::golden::read(
        std::fs::File::open(path)?,
        nrz_docgen::golden::Limits::default(),
        &mut Budget::new(Limits {
            work: 2_000_000_000,
            literal_bytes: 4096,
            integer_exponent: 1074,
            ..Limits::default()
        })?,
    )?;
    assert_eq!(
        payload.format(),
        nrz_docgen::golden::PayloadFormat::ScalarDerivatives
    );
    let rows = payload.value()["entries"].as_array().ok_or("corpus rows")?;
    assert_eq!(rows.len(), 18);

    let (coordinate_heap, mut coordinate_account, coordinate) = complete(setup(false)?)?;
    let coordinate_reader = coordinate.reader(&coordinate_heap, &mut coordinate_account)?;
    let broad = readings(&coordinate_reader, 0, &mut coordinate_account)?;
    let zero = readings(&coordinate_reader, 1, &mut coordinate_account)?;
    assert!(matches!(
        coordinate.first_failure(),
        Some((
            2,
            UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(_))
        ))
    ));
    assert!(!coordinate_reader.contains(3, 2, &mut coordinate_account)?);

    let (point_heap, mut point_account, point) = complete(setup_with_error(false, 0.0)?)?;
    let point_reader = point.reader(&point_heap, &mut point_account)?;
    let point_values = readings(&point_reader, 0, &mut point_account)?;

    let (fixed_heap, mut fixed_account, fixed) = complete(setup(true)?)?;
    let fixed_reader = fixed.reader(&fixed_heap, &mut fixed_account)?;
    let fixed_values = readings(&fixed_reader, 0, &mut fixed_account)?;
    assert!(matches!(
        fixed.first_failure(),
        Some((
            2,
            UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(_))
        ))
    ));
    assert!(!fixed_reader.contains(3, 2, &mut fixed_account)?);

    for row in rows.iter().filter(|row| {
        row["id"]
            .as_str()
            .is_some_and(|id| id.starts_with("square-"))
    }) {
        let id = row["id"].as_str().ok_or("corpus id")?;
        let (cell, error, fixed_role) = match id {
            "square-coordinate-family" => (0, 0.25, false),
            "square-coordinate-point" => (0, 0.0, false),
            "square-coordinate-zero" => (1, 0.25, false),
            "square-fixed-family" => (0, 0.25, true),
            "square-coordinate-overflow" => (2, 0.25, false),
            "square-fixed-overflow" => (2, 0.25, true),
            _ => return Err(format!("unexpected corpus row {id}").into()),
        };
        for (field, value) in ["center", "total", "error"]
            .into_iter()
            .zip(square_source_values(error)[cell])
        {
            assert_eq!(
                row["original"]["input"][field],
                format!("0x{:016x}", value.to_bits()),
                "{id} original input {field}"
            );
        }
        assert_eq!(
            row["original"]["operand"]["role"],
            if fixed_role {
                "fixed-parameter"
            } else {
                "coordinate"
            },
            "{id} operand role"
        );
        if fixed_role {
            let represented = crate::kernel_oracle::Rational::binary(FIXED_COORDINATE_CENTER)?;
            let center = if represented.denominator == 1 {
                represented.numerator.to_string()
            } else {
                format!("{}/{}", represented.numerator, represented.denominator)
            };
            for scope in ["total", "nominal"] {
                assert_eq!(
                    row["original"]["coordinate"][scope][0].as_str(),
                    Some(center.as_str()),
                    "{id} fixed coordinate {scope} lower"
                );
                assert_eq!(
                    row["original"]["coordinate"][scope][1].as_str(),
                    Some(center.as_str()),
                    "{id} fixed coordinate {scope} upper"
                );
            }
        }
        let values = match id {
            "square-coordinate-family" => Some(broad),
            "square-coordinate-point" => Some(point_values),
            "square-coordinate-zero" => Some(zero),
            "square-fixed-family" => Some(fixed_values),
            "square-coordinate-overflow" | "square-fixed-overflow" => {
                assert_eq!(row["outcome"]["kind"], "refusal");
                assert_eq!(row["outcome"]["channel"], "value");
                assert!(row["outcome"].get("native").is_none());
                None
            }
            _ => return Err(format!("unexpected corpus row {id}").into()),
        };
        if let Some(values) = values {
            let actual = derivative_bits(values);
            let expected = ["center", "total", "error"].map(|field| {
                row["outcome"]["native"][field]
                    .as_str()
                    .unwrap_or("missing native bit field")
                    .to_owned()
            });
            assert_eq!(actual, expected, "{id} derivative bits");
        }
    }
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
            .request_unary_pair(wrong_operation.request, &mut wrong_operation.account),
        UnaryPairAdmission::Refused(UnaryPairError::Application(_), _)
    ));

    let mut wrong_coordinate = setup(true)?;
    wrong_coordinate.request.coordinate = None;
    assert!(matches!(
        wrong_coordinate
            .heap
            .request_unary_pair(wrong_coordinate.request, &mut wrong_coordinate.account),
        UnaryPairAdmission::Refused(UnaryPairError::Authority, _)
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
        substituted_coordinate.heap.request_unary_pair(
            substituted_coordinate.request,
            &mut substituted_coordinate.account
        ),
        UnaryPairAdmission::Refused(UnaryPairError::Authority, _)
    ));

    let mut extra_coordinate = setup(false)?;
    extra_coordinate.request.coordinate = Some(extra_coordinate.heap.retain_pin(
        &extra_coordinate.request.value.input,
        &mut extra_coordinate.account,
    )?);
    assert!(matches!(
        extra_coordinate
            .heap
            .request_unary_pair(extra_coordinate.request, &mut extra_coordinate.account),
        UnaryPairAdmission::Refused(UnaryPairError::Authority, _)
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
    let owner = match heap.request_unary_pair(request, &mut account) {
        UnaryPairAdmission::Ready(owner) => owner,
        other @ UnaryPairAdmission::Refused(..) => {
            return Err(format!("Square admission: {other:?}").into());
        }
    };
    assert!(matches!(
        heap.cancel_unary_pair(owner, &mut account),
        UnaryPairCancellation::Cancelled(_)
    ));
    Ok(())
}

fn continuation_setup(
    fixed: bool,
) -> TestResult<(Heap, ExecutionAccount, UnaryPairContinuationRequest)> {
    continuation_setup_members(fixed, LocalUnaryMember::Square, LocalUnaryMember::Square)
}

fn continuation_setup_members(
    fixed: bool,
    root: LocalUnaryMember,
    next: LocalUnaryMember,
) -> TestResult<(Heap, ExecutionAccount, UnaryPairContinuationRequest)> {
    continuation_setup_members_using(
        fixed,
        root,
        next,
        |pin, operation, destination, demand, symbolic| {
            UnaryPairContinuationRequest::check(
                pin,
                operation,
                destination,
                demand,
                ExecutionLimits::default(),
                symbolic,
            )
            .map_err(|(error, _)| format!("continuation check: {error}").into())
        },
    )
}

fn continuation_setup_using<T>(
    fixed: bool,
    build: impl FnOnce(
        crate::UnaryPairPin,
        crate::CheckedOperation,
        HostTileDeclaration<f64>,
        crate::MaskVersion,
        &mut Budget,
    ) -> TestResult<T>,
) -> TestResult<(Heap, ExecutionAccount, T)> {
    continuation_setup_members_using(
        fixed,
        LocalUnaryMember::Square,
        LocalUnaryMember::Square,
        build,
    )
}

fn continuation_setup_members_using<T>(
    fixed: bool,
    root: LocalUnaryMember,
    next: LocalUnaryMember,
    build: impl FnOnce(
        crate::UnaryPairPin,
        crate::CheckedOperation,
        HostTileDeclaration<f64>,
        crate::MaskVersion,
        &mut Budget,
    ) -> TestResult<T>,
) -> TestResult<(Heap, ExecutionAccount, T)> {
    continuation_from_setup(setup_with_member(fixed, 0.25, root)?, next, build)
}

fn continuation_from_setup<T>(
    setup: Setup,
    next: LocalUnaryMember,
    build: impl FnOnce(
        crate::UnaryPairPin,
        crate::CheckedOperation,
        HostTileDeclaration<f64>,
        crate::MaskVersion,
        &mut Budget,
    ) -> TestResult<T>,
) -> TestResult<(Heap, ExecutionAccount, T)> {
    let (mut heap, mut account, published) = complete(setup)?;
    let pin = published.into_pin();
    let axis = pin.axis()?;
    let layout = pin.layout()?;
    let mut symbolic = Budget::new(Limits::default())?;
    let output =
        BindingSymbols::declare(&Descriptor::ratio(), [5, 1], [true, true], &mut symbolic)?;
    let destination =
        HostTileDeclaration::<f64>::check(output, axis, Coverage::RepresentedInputs, &mut account)?;
    let declarations = crate::kernel_testing::owner()?;
    let domain = crate::kernel_testing::axis(1)?;
    let codomain = crate::kernel_testing::axis(5)?;
    let input_shape = crate::kernel_testing::shape(&declarations, &domain, &codomain)?;
    let output_shape = crate::kernel_testing::shape(&declarations, &domain, &codomain)?;
    let operation = crate::OperationDraft::map_elementwise(
        input_shape,
        output_shape,
        if next == LocalUnaryMember::Reciprocal {
            crate::Elementwise::Reciprocal
        } else {
            crate::Elementwise::Square
        },
    )?
    .check(ExecutionLimits::default())?;
    let demand = heap.create_mask(layout, &[0, 1, 2, 3], &mut account.ledger)?;
    let result = build(pin, operation, destination, demand, &mut symbolic)?;
    Ok((heap, account, result))
}

/// Both ordered mixed chains retain the original coordinate and fixed seed.
/// At s=1, (s²)⁻¹ and (s⁻¹)² both have value 1 and derivative −2.
/// ´test:unit:unary-pair-reciprocal-mixed-continuations´
#[test]
fn unary_pair_reciprocal_mixed_continuations() -> TestResult {
    for (root, next) in [
        (LocalUnaryMember::Square, LocalUnaryMember::Reciprocal),
        (LocalUnaryMember::Reciprocal, LocalUnaryMember::Square),
    ] {
        for fixed in [false, true] {
            let (mut heap, mut account, request) = continuation_setup_members(fixed, root, next)?;
            let owner = match heap.request_unary_pair_continuation(request, &mut account) {
                UnaryPairContinuationAdmission::Ready(owner) => owner,
                other @ UnaryPairContinuationAdmission::Refused(..) => {
                    return Err(format!("mixed admission: {other:?}").into());
                }
            };
            let owner = match owner.evaluate(&mut account) {
                UnaryPairContinuationEvaluation::Evaluated(owner) => owner,
                other @ UnaryPairContinuationEvaluation::Rejected(..) => {
                    return Err(format!("mixed evaluation: {other:?}").into());
                }
            };
            let published = match heap.publish_unary_pair_continuation(owner, &mut account) {
                UnaryPairContinuationPublication::Published(value) => value,
                other @ UnaryPairContinuationPublication::Repair(..) => {
                    return Err(format!("mixed publication: {other:?}").into());
                }
            };
            if root == LocalUnaryMember::Square {
                assert!(matches!(
                    published.first_failure(),
                    Some((
                        0,
                        UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(
                            crate::KernelError::Domain {
                                reason: crate::DomainReason::ZeroInDivisor,
                                ..
                            }
                        ))
                    ))
                ));
            }
            let reader = published.reader(&heap, &mut account)?;
            let actual = readings(&reader, 3, &mut account)?;
            assert_eq!(actual[0], 1.0);
            assert_eq!(actual[3], if fixed { 0.0 } else { -2.0 });
        }
    }
    Ok(())
}

/// Square→Reciprocal encloses 1/s² and −2/s³ on the original total and nominal boxes.
/// For s∈[3/2,5/2] the extrema are [4/25,4/9] and [−16/27,−16/125].
/// The nominal s∈[7/4,9/4] gives [16/81,16/49] and [−128/343,−128/729].
/// ´test:unit:unary-pair-reciprocal-original-nominal-mixed´
#[test]
fn unary_pair_reciprocal_original_nominal_mixed() -> TestResult {
    let cells = [
        [2.0, 0.5, 0.25],
        [3.0, 0.25, 0.125],
        [4.0, 0.0, 0.0],
        [1.0, 0.0, 0.0],
        [3.0, 0.0, 0.0],
    ];
    let (heap, account, request) = setup_with_member_source_using(
        false,
        LocalUnaryMember::Square,
        cells,
        |value, coordinate, symbols, symbolic| {
            Ok(UnaryPairRequest::check(
                value, coordinate, symbols, symbolic,
            )?)
        },
    )?;
    let (mut heap, mut account, request) = continuation_from_setup(
        Setup {
            heap,
            account,
            request,
        },
        LocalUnaryMember::Reciprocal,
        |pin, operation, destination, demand, symbolic| {
            UnaryPairContinuationRequest::check(
                pin,
                operation,
                destination,
                demand,
                ExecutionLimits::default(),
                symbolic,
            )
            .map_err(|(error, _)| format!("continuation check: {error}").into())
        },
    )?;
    let owner = match heap.request_unary_pair_continuation(request, &mut account) {
        UnaryPairContinuationAdmission::Ready(owner) => owner,
        other @ UnaryPairContinuationAdmission::Refused(..) => {
            return Err(format!("mixed admission: {other:?}").into());
        }
    };
    let owner = match owner.evaluate(&mut account) {
        UnaryPairContinuationEvaluation::Evaluated(owner) => owner,
        other @ UnaryPairContinuationEvaluation::Rejected(..) => {
            return Err(format!("mixed evaluation: {other:?}").into());
        }
    };
    let published = match heap.publish_unary_pair_continuation(owner, &mut account) {
        UnaryPairContinuationPublication::Published(value) => value,
        other @ UnaryPairContinuationPublication::Repair(..) => {
            return Err(format!("mixed publication: {other:?}").into());
        }
    };
    let reader = published.reader(&heap, &mut account)?;
    let actual = readings(&reader, 0, &mut account)?;
    assert_eq!(actual[0], 0.25);
    assert!(actual[0] - actual[1] <= 4.0 / 25.0);
    assert!(actual[0] + actual[1] >= 4.0 / 9.0);
    assert!(actual[0] - actual[2] <= 16.0 / 81.0);
    assert!(actual[0] + actual[2] >= 16.0 / 49.0);
    assert!(actual[2] < actual[1]);
    assert_eq!(actual[3], -0.25);
    assert!(actual[3] - actual[4] <= -16.0 / 27.0);
    assert!(actual[3] + actual[4] >= -16.0 / 125.0);
    assert!(actual[3] - actual[5] <= -128.0 / 343.0);
    assert!(actual[3] + actual[5] >= -128.0 / 729.0);
    assert!(actual[5] < actual[4]);
    Ok(())
}

/// Reciprocal uses the 81 common root Work or 21 more fixed-coordinate pin visits;
/// the continuation uses 78 common Work or 22 more fixed-source visits.
/// Both stage 734 direct bytes: flags, selections, geometries and one chain slot.
/// ´test:unit:unary-pair-reciprocal-work-and-byte-boundaries´
#[test]
fn unary_pair_reciprocal_work_and_byte_boundaries() -> TestResult {
    for fixed in [false, true] {
        let root_work =
            1 + (3 + 8 + 4 + 3 + 3) + 4 + 2 * 5 + 4 + 6 + 7 * 5 + if fixed { 21 } else { 0 };
        let continuation_work =
            1 + 1 + 4 + (3 + 8 + 4 + 3 + 3) + 2 * 5 + 6 + 7 * 5 + if fixed { 22 } else { 0 };
        for (work_short, bytes_short) in [(false, false), (true, false), (false, true)] {
            let Setup {
                heap,
                mut account,
                request,
            } = setup_with_member(fixed, 0.25, LocalUnaryMember::Reciprocal)?;
            let prior = account.usage().work;
            account.ledger = Budget::new(Limits {
                work: prior + root_work - u64::from(work_short),
                staged_payload_bytes: 734 - u64::from(bytes_short),
                ..Limits::default()
            })?;
            account.ledger.work(prior, crate::loan::AT)?;
            let result = heap.prepare_unary_pair(&request, &mut account);
            if work_short || bytes_short {
                assert!(matches!(
                    result,
                    Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
                ));
                assert_eq!(account.usage().work, prior + root_work - 7 * 5);
            } else {
                assert!(result.is_ok(), "{result:?}");
                assert_eq!(account.usage().work, prior + root_work);
            }
        }
        for root in [LocalUnaryMember::Square, LocalUnaryMember::Reciprocal] {
            for (work_short, bytes_short) in [(false, false), (true, false), (false, true)] {
                let (heap, mut account, request) =
                    continuation_setup_members(fixed, root, LocalUnaryMember::Reciprocal)?;
                let prior = account.usage().work;
                account.ledger = Budget::new(Limits {
                    work: prior + continuation_work - u64::from(work_short),
                    staged_payload_bytes: 734 - u64::from(bytes_short),
                    ..Limits::default()
                })?;
                account.ledger.work(prior, crate::loan::AT)?;
                let result = heap.prepare_unary_pair_continuation(&request, &mut account);
                if work_short || bytes_short {
                    assert!(matches!(
                        result,
                        Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
                    ));
                    assert_eq!(account.usage().work, prior + continuation_work - 7 * 5);
                } else {
                    assert!(result.is_ok(), "{result:?}");
                    assert_eq!(account.usage().work, prior + continuation_work);
                }
            }
        }
    }
    Ok(())
}

/// Zero-containing boxes refuse on value, and a finite value with unbounded q²
/// refuses on derivative even when the fixed seed would otherwise be zero.
/// ´test:unit:unary-pair-reciprocal-value-and-derivative-refusals´
#[test]
fn unary_pair_reciprocal_value_and_derivative_refusals() -> TestResult {
    let ordinary = [
        [2.0, 0.5, 0.25],
        [-2.0, 0.5, 0.25],
        [4.0, 0.0, 0.0],
        [1.0, 0.0, 0.0],
        [3.0, 0.0, 0.0],
    ];
    for fixed in [false, true] {
        for (center, total, derivative_failure) in [
            (0.0, 0.0, false),
            (1.0, 1.0, false),
            (1.0e-200, 0.0, true),
            (f64::MIN_POSITIVE / 4.0, 0.0, false),
            (f64::MAX, 0.0, false),
        ] {
            let mut cells = ordinary;
            cells[0] = [center, total, 0.0];
            let (heap, account, request) = setup_with_member_source_using(
                fixed,
                LocalUnaryMember::Reciprocal,
                cells,
                |value, coordinate, symbols, symbolic| {
                    Ok(UnaryPairRequest::check(
                        value, coordinate, symbols, symbolic,
                    )?)
                },
            )?;
            let (_, _, published) = complete(Setup {
                heap,
                account,
                request,
            })?;
            if derivative_failure {
                assert!(matches!(
                    published.first_failure(),
                    Some((
                        0,
                        UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Derivative(_))
                    ))
                ));
            } else if center.is_subnormal() || center > 1.0 {
                assert!(
                    matches!(
                        published.first_failure(),
                        Some((
                            0,
                            UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(
                                crate::KernelError::Domain {
                                    reason: crate::DomainReason::UnboundedImage,
                                    ..
                                }
                            ))
                        ))
                    ),
                    "{:?}",
                    published.first_failure()
                );
            } else {
                assert!(matches!(
                    published.first_failure(),
                    Some((
                        0,
                        UnaryPairCellOutcome::Refused(UnaryPairNumericalError::Value(
                            crate::KernelError::Domain {
                                reason: crate::DomainReason::ZeroInDivisor,
                                ..
                            }
                        ))
                    ))
                ));
            }
        }
    }
    Ok(())
}

/// Each symbolic request builder has its own caller Work boundary and one-below refusal.
/// The root terms are entry plus local.start; continuation is entry, association and local.append.
/// ´test:unit:unary-pair-reciprocal-builder-work-boundaries´
#[test]
fn unary_pair_reciprocal_builder_work_boundaries() -> TestResult {
    for fixed in [false, true] {
        let expected_root = if fixed { 42_348 } else { 33_509 };
        for (allowance, success) in [(expected_root, true), (expected_root - 1, false)] {
            let (_, _, used) = setup_with_member_using(
                fixed,
                0.25,
                LocalUnaryMember::Reciprocal,
                |value, coordinate, symbols, _| {
                    let mut symbolic = Budget::new(Limits {
                        work: 7 + allowance,
                        ..Limits::default()
                    })?;
                    symbolic.work(7, crate::loan::AT)?;
                    let result = UnaryPairRequest::check(value, coordinate, symbols, &mut symbolic);
                    if success {
                        assert!(result.is_ok(), "{result:?}");
                    } else {
                        assert!(matches!(
                            result,
                            Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
                        ));
                    }
                    Ok(symbolic.usage().work)
                },
            )?;
            if success {
                assert_eq!(used, 7 + allowance);
            } else {
                assert!(used > 7 && used <= 7 + allowance, "{used}");
            }
        }
        for root in [LocalUnaryMember::Square, LocalUnaryMember::Reciprocal] {
            let expected = match (fixed, root) {
                (false, LocalUnaryMember::Square) => 17_033,
                (false, LocalUnaryMember::Reciprocal) => 18_179,
                (true, LocalUnaryMember::Square) => 17_031,
                (true, LocalUnaryMember::Reciprocal) => 17_315,
            };
            for (allowance, success) in [(expected, true), (expected - 1, false)] {
                let (_, _, used) = continuation_setup_members_using(
                    fixed,
                    root,
                    LocalUnaryMember::Reciprocal,
                    |pin, operation, destination, demand, _| {
                        let mut symbolic = Budget::new(Limits {
                            work: 7 + allowance,
                            ..Limits::default()
                        })?;
                        symbolic.work(7, crate::loan::AT)?;
                        let result = UnaryPairContinuationRequest::check(
                            pin,
                            operation,
                            destination,
                            demand,
                            ExecutionLimits::default(),
                            &mut symbolic,
                        );
                        if success {
                            assert!(result.is_ok(), "{result:?}");
                        } else {
                            assert!(matches!(
                                result,
                                Err((UnaryPairError::Loan(crate::LoanError::Budget(_)), _))
                            ));
                        }
                        Ok(symbolic.usage().work)
                    },
                )?;
                if success {
                    assert_eq!(used, 7 + allowance);
                } else {
                    assert!(used > 7 && used <= 7 + allowance, "{used}");
                }
            }
        }
    }
    Ok(())
}

/// A checked continuation transfers its symbolic composition Work to the caller.
/// ´test:unit:unary-pair-continuation-builder-work-boundary´
#[test]
fn unary_pair_continuation_builder_work_boundary() -> TestResult {
    let (_, _, spent) =
        continuation_setup_using(false, |pin, operation, destination, demand, symbolic| {
            let before = symbolic.usage().work;
            UnaryPairContinuationRequest::check(
                pin,
                operation,
                destination,
                demand,
                ExecutionLimits::default(),
                symbolic,
            )
            .map_err(|(error, _)| format!("continuation check: {error}"))?;
            Ok(symbolic.usage().work - before)
        })?;
    assert_eq!(spent, 12_071);
    for (allowance, success) in [(spent, true), (spent - 1, false)] {
        let (_, _, used) =
            continuation_setup_using(false, |pin, operation, destination, demand, _| {
                let mut symbolic = Budget::new(Limits {
                    work: 7 + allowance,
                    ..Limits::default()
                })?;
                symbolic.work(7, crate::loan::AT)?;
                let result = UnaryPairContinuationRequest::check(
                    pin,
                    operation,
                    destination,
                    demand,
                    ExecutionLimits::default(),
                    &mut symbolic,
                );
                if success {
                    assert!(result.is_ok(), "{result:?}");
                } else {
                    assert!(matches!(
                        result,
                        Err((UnaryPairError::Loan(crate::LoanError::Budget(_)), _))
                    ));
                }
                Ok(symbolic.usage().work)
            })?;
        if success {
            assert_eq!(used, 7 + allowance);
        } else {
            // The grouped final append charge leaves 12,038 from this call plus seven prior.
            assert_eq!(used, 12_045);
        }
    }
    Ok(())
}

/// Square after Square encloses 4s³ and keeps error at the original s₀=1/2.
/// For S=[-1,2], s⁴ has extrema 0,16 and 4s³ has extrema -4,32.
/// On the original nominal box [1/4,3/4], the true value s⁴ has image
/// [1/256,81/256], while 4s³ has image [1/16,27/16]. Their greatest
/// displacements from y=1/16 and d=1/2 are 65/256 and 19/16 respectively.
/// ´test:unit:square-derivative-unary-original-nominal-continuation´
#[test]
fn square_derivative_unary_original_nominal_continuation() -> TestResult {
    let (mut heap, mut account, request) = continuation_setup(false)?;
    let owner = match heap.request_unary_pair_continuation(request, &mut account) {
        UnaryPairContinuationAdmission::Ready(owner) => owner,
        other @ UnaryPairContinuationAdmission::Refused(..) => {
            return Err(format!("continuation admission: {other:?}").into());
        }
    };
    let owner = match owner.evaluate(&mut account) {
        UnaryPairContinuationEvaluation::Evaluated(owner) => owner,
        other @ UnaryPairContinuationEvaluation::Rejected(..) => {
            return Err(format!("continuation evaluation: {other:?}").into());
        }
    };
    let published = match heap.publish_unary_pair_continuation(owner, &mut account) {
        UnaryPairContinuationPublication::Published(published) => published,
        other @ UnaryPairContinuationPublication::Repair(..) => {
            return Err(format!("continuation publication: {other:?}").into());
        }
    };
    assert!(matches!(
        published.first_failure(),
        Some((2, UnaryPairCellOutcome::MissingInput))
    ));
    assert_eq!(published.proof().depth(), 1);
    assert_eq!(
        published.proof().descriptor(),
        &Descriptor::ratio().coherent()
    );
    let reader = published.reader(&heap, &mut account)?;
    let broad = readings(&reader, 0, &mut account)?;
    assert_eq!(broad[0], 1.0 / 16.0);
    assert!(broad[0] - broad[1] <= 0.0 && broad[0] + broad[1] >= 16.0);
    assert!(broad[2] >= 65.0 / 256.0 && broad[2] <= broad[1]);
    assert_eq!(broad[3], 0.5);
    assert!(broad[3] - broad[4] <= -4.0 && broad[3] + broad[4] >= 32.0);
    assert!(broad[5] >= 19.0 / 16.0 && broad[5] <= broad[4]);
    assert!(!reader.contains(0, 2, &mut account)?);
    assert!(reader.contains(0, 3, &mut account)?);
    Ok(())
}

/// A fixed coordinate retains seed zero across the published unary boundary.
/// ´test:unit:square-derivative-unary-fixed-parameter-zero´
#[test]
fn square_derivative_unary_fixed_parameter_zero() -> TestResult {
    let (mut heap, mut account, request) = continuation_setup(true)?;
    let owner = match heap.request_unary_pair_continuation(request, &mut account) {
        UnaryPairContinuationAdmission::Ready(owner) => owner,
        other @ UnaryPairContinuationAdmission::Refused(..) => {
            return Err(format!("fixed continuation admission: {other:?}").into());
        }
    };
    let owner = match owner.evaluate(&mut account) {
        UnaryPairContinuationEvaluation::Evaluated(owner) => owner,
        other @ UnaryPairContinuationEvaluation::Rejected(..) => {
            return Err(format!("fixed continuation evaluation: {other:?}").into());
        }
    };
    let published = match heap.publish_unary_pair_continuation(owner, &mut account) {
        UnaryPairContinuationPublication::Published(published) => published,
        other @ UnaryPairContinuationPublication::Repair(..) => {
            return Err(format!("fixed continuation publication: {other:?}").into());
        }
    };
    let reader = published.reader(&heap, &mut account)?;
    assert_eq!(readings(&reader, 0, &mut account)?[3..], [0.0, 0.0, 0.0]);
    Ok(())
}

/// A checked pair remains unusable for composition in another heap's lineage.
/// ´test:unit:square-derivative-unary-foreign-lineage-refusal´
#[test]
fn square_derivative_unary_foreign_lineage_refusal() -> TestResult {
    let (_source_heap, mut account, request) = continuation_setup(false)?;
    let mut foreign_heap = Heap::new(HeapLimits::default())?;
    let returned = match foreign_heap.request_unary_pair_continuation(request, &mut account) {
        UnaryPairContinuationAdmission::Refused(
            UnaryPairError::Loan(crate::LoanError::ForeignOwner),
            returned,
        ) => returned,
        UnaryPairContinuationAdmission::Ready(_) => {
            return Err("foreign Square lineage admitted".into());
        }
        UnaryPairContinuationAdmission::Refused(error, _) => {
            return Err(format!("wrong foreign-lineage refusal: {error}").into());
        }
    };
    assert!(returned.inventory().is_some());
    assert!(returned.input().historical_reader(&mut account).is_ok());
    Ok(())
}

/// The two ancestor visits, chain authentication, structure, roles and root visits cost 78 Work.
/// The request stages six root flags per cell, one external selection per cell, six geometries and one retained chain slot.
/// ´test:unit:square-derivative-unary-work-and-byte-boundaries´
#[test]
fn square_derivative_unary_work_and_byte_boundaries() -> TestResult {
    let expected_work = 1 + 1 + 4 + (3 + 8 + 4 + 3 + 3) + 2 * 5 + 6 + 7 * 5;
    let expected_bytes = 6 * 5 * size_of::<bool>()
        + 5 * size_of::<crate::loan::ExternalPinSelection>()
        + 6 * size_of::<crate::loan::GeneralChannelGeometry>()
        + size_of::<std::rc::Rc<nrz_bindings::CheckedLocalChain>>();
    assert_eq!(expected_work, 78);
    assert_eq!(expected_bytes, 734);
    for dropped_request in [false, true] {
        for (work_short, bytes_short) in [(false, false), (true, false), (false, true)] {
            let (heap, mut account, request) = continuation_setup(false)?;
            let request = if dropped_request {
                let mut symbolic = Budget::new(Limits::default())?;
                request
                    .rebuild_after_dropped_request_for_test(&mut symbolic)
                    .map_err(|error| format!("rebuild after drop: {error}"))?
            } else {
                request
            };
            let prior = account.usage().work;
            account.ledger = Budget::new(Limits {
                work: prior + expected_work - u64::from(work_short),
                staged_payload_bytes: u64::try_from(expected_bytes)? - u64::from(bytes_short),
                ..Limits::default()
            })?;
            account.ledger.work(prior, crate::loan::AT)?;
            let result = heap.prepare_unary_pair_continuation(&request, &mut account);
            match (work_short, bytes_short) {
                (false, false) => {
                    assert!(result.is_ok(), "{result:?}");
                    assert_eq!(account.usage().work, prior + expected_work);
                }
                (true, false) | (false, true) => {
                    assert!(matches!(
                        result,
                        Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
                    ));
                    assert_eq!(account.usage().work, prior + expected_work - 7 * 5);
                }
                _ => return Err("unplanned boundary case".into()),
            }
        }
    }
    Ok(())
}

/// A continued pair preserves the Work refusal inside the checked handoff.
/// ´test:unit:unary-pair-continuation-handoff-work-refusal´
#[test]
fn unary_pair_continuation_handoff_work_refusal() -> TestResult {
    let (heap, mut account, request) = continuation_setup(false)?;
    let prior = account.usage().work;
    // The handoff entry unit precedes the cell checks.
    let allowed = 1;
    account.ledger = Budget::new(Limits {
        work: prior + allowed,
        ..Limits::default()
    })?;
    account.ledger.work(prior, crate::loan::AT)?;
    assert!(matches!(
        heap.prepare_unary_pair_continuation(&request, &mut account),
        Err(UnaryPairError::Loan(crate::LoanError::Budget(_)))
    ));
    assert_eq!(account.usage().work, prior + allowed);
    Ok(())
}

/// A checked continuation for another original coordinate cannot be published here.
/// ´test:unit:unary-pair-continuation-coordinate-refusal´
#[test]
fn unary_pair_continuation_coordinate_refusal() -> TestResult {
    let (heap, mut account, mut request) = continuation_setup(false)?;
    let (_, _, other) = continuation_setup(true)?;
    request.replace_header_for_test(other);
    let prior = account.usage().work;
    assert!(matches!(
        heap.prepare_unary_pair_continuation(&request, &mut account),
        Err(UnaryPairError::Authority)
    ));
    // The handoff entry locates the coordinate refusal.
    assert_eq!(account.usage().work, prior + 1);
    Ok(())
}

/// A late request-local allocation failure preserves spent Work and destroys its prefix.
/// ´test:unit:square-derivative-unary-late-allocation-prefix´
#[test]
fn square_derivative_unary_late_allocation_prefix() -> TestResult {
    let (mut heap, mut account, request) = continuation_setup(false)?;
    let injection = crate::loan::fault::Injection::after(usize::MAX);
    let owner = match heap.request_unary_pair_continuation(request, &mut account) {
        UnaryPairContinuationAdmission::Ready(owner) => owner,
        other @ UnaryPairContinuationAdmission::Refused(..) => {
            return Err(format!("calibration continuation admission: {other:?}").into());
        }
    };
    let final_allocation = crate::loan::fault::Injection::attempts() - 1;
    drop(injection);
    assert!(matches!(
        heap.cancel_unary_pair_continuation(owner, &mut account),
        crate::UnaryPairContinuationCancellation::Cancelled(_)
    ));

    let (mut heap, mut account, request) = continuation_setup(false)?;
    let prior = account.usage().work;
    let injection = crate::loan::fault::Injection::after(final_allocation);
    let outcome = heap.request_unary_pair_continuation(request, &mut account);
    let attempts = crate::loan::fault::Injection::attempts();
    let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
    drop(injection);
    let returned = match outcome {
        UnaryPairContinuationAdmission::Refused(
            UnaryPairError::Loan(crate::LoanError::AllocationRefused),
            returned,
        ) => returned,
        other => return Err(format!("late continuation admission: {other:?}").into()),
    };
    assert!(returned.inventory().is_some());
    assert_eq!(attempts, final_allocation + 1);
    assert!(account.usage().work > prior);
    assert!(acquired > 0);
    assert_eq!(acquired, retained + destroyed);
    assert!(returned.input().historical_reader(&mut account).is_ok());
    Ok(())
}

/// Source and fixed-coordinate pin owners refuse after membership while returning original uses.
/// ´test:unit:square-derivative-pin-retention-refusals-return-original-uses´
#[test]
fn square_derivative_pin_retention_refusals_return_original_uses() -> TestResult {
    square_retention_refusal(false, 4, false)?;
    square_retention_refusal(true, 6, false)
}

/// The general native owner refuses after membership and input pin retention.
/// ´test:unit:square-derivative-native-route-refusal-returns-original-uses´
#[test]
fn square_derivative_native_route_refusal_returns_original_uses() -> TestResult {
    square_retention_refusal(true, 8, true)
}

fn square_retention_refusal(fixed: bool, ordinal: usize, native: bool) -> TestResult {
    let Setup {
        mut heap,
        mut account,
        request,
    } = setup(fixed)?;
    let prior = account.usage().work;
    let before = heap.loans.elements()?;
    let source = request.value.input.ticket()?;
    let coordinate = request
        .coordinate
        .as_ref()
        .map(crate::BundlePin::ticket)
        .transpose()?;
    let expected_inventory = request
        .inventory()
        .ok_or("missing Square target inventory")?
        .backing_bytes();
    let injection = crate::loan::fault::Injection::after(ordinal);
    let result = heap.request_unary_pair(request, &mut account);
    let attempts = crate::loan::fault::Injection::attempts();
    let prefix = crate::loan::fault::Injection::prefix();
    drop(injection);
    let UnaryPairAdmission::Refused(
        UnaryPairError::Loan(crate::LoanError::AllocationRefused),
        returned,
    ) = result
    else {
        return Err(format!("expected allocation refusal at {ordinal}").into());
    };
    assert!(attempts > 0);
    assert!(account.usage().work > prior);
    assert_eq!(prefix[0] > 0, native);
    assert_eq!(heap.loans.elements()?, before);
    assert_eq!(
        returned
            .inventory()
            .ok_or("lost Square targets")?
            .backing_bytes(),
        expected_inventory
    );
    assert_eq!(returned.value.input.ticket()?, source);
    assert!(
        returned
            .value
            .input
            .historical_reader(&mut account)?
            .read_component(HostChannel::Center, 0, 0, &mut account)?
            .is_finite()
    );
    if let Some(expected) = coordinate {
        let pin = returned
            .coordinate
            .as_ref()
            .ok_or("fixed coordinate lost")?;
        assert_eq!(pin.ticket()?, expected);
        assert!(
            pin.historical_reader(&mut account)?
                .read_component(HostChannel::Center, 0, 0, &mut account)?
                .is_finite()
        );
    }
    let UnaryPairAdmission::Ready(owner) = heap.request_unary_pair(returned, &mut account) else {
        return Err("retention retry refused".into());
    };
    assert!(matches!(
        heap.cancel_unary_pair(owner, &mut account),
        UnaryPairCancellation::Cancelled(_)
    ));
    assert_eq!(heap.loans.elements()?, before);
    Ok(())
}
