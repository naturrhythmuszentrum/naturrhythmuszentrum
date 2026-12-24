// SPDX-License-Identifier: AGPL-3.0-only
//! # Test index
//!
//! | Test | Area | Claim |
//! |------|------|-------|
//! | [`retained_sincos_owner_and_use`] | matrix | Both formats retain their original graph and separately fund each use. |
//! | [`retained_sincos_general_payload`] | matrix | Both formats reserve native sidecars through the general owner. |
//! | [`retained_sincos_pair_inventory`] | matrix | Distinct pair factors determine every native sidecar byte and element. |
//! | [`retained_sincos_stage_allowance`] | matrix | The point and cell tariff pins the bounded native stage in both formats. |
//! | [`retained_sincos_opposite_extrema`] | matrix | Both formats include interior positive and negative extrema in a closed image. |
//! | [`published::entry_preflight_tests::distinct_cell_sources`] | matrix | Distinct cell rows retain local coverage and reject mixed source publications. |

use super::{
    Attachment, Binding, NativeGuards, NativeLaw, PreparedSincosOperation, SincosPreparationSpec,
    critical_image::{Faces, Selection},
};
use crate::loan::{
    GeneralLoanRequest, GeneralNativeRequest, GeneralTileDeclaration, ManagedMembershipOutcome,
    ManagedMembershipRequest,
    declaration::{GeneralChannelGeometry, GeneralScalarFormat},
    lifecycle::publication::closure::ExternalPinSelection,
    registry::GeneralTargetChannel,
    retained_sincos::SincosPublishedDependency,
    retained_sincos::payload::MemberRequest,
};
use crate::{ExecutionAccount, Heap, HeapLimits, TrigNativeDomain, TrigSourceRow};
use crate::{Extent, Layout};
use nrz_bindings::readings::algebra::syntax::{
    AtomicSort, Declaration as AlgebraDeclaration, Environment, Field, Sort,
};
use nrz_bindings::readings::algebra::{
    CriticalIndexRange, FaultKind, Location, SupportInterval, WaveformSupport, limits::BudgetKind,
    pi_bounds::PiBoundCertificate,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedDeclarations, CheckedExpression, Context, Declaration,
    Descriptor, Evidence, ExponentPolicy, Kind, Limits, ManagedChannel, ManagedInventory,
    ManagedRole, ManagedSymbol, Measure, Rational, Registry, Role,
};
use nrz_scalar::{ArithmeticContext, Enclosure, PiBudget, PiLimits, SincosCriticalStatus};
use std::{mem::size_of, rc::Rc};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

mod published;

use crate::published_source_testing::limits;

fn exact(value: i64, denominator: u64) -> TestResult<Rational> {
    Ok(Rational::from_ratio(
        value,
        denominator,
        &mut Budget::new(limits())?,
    )?)
}

fn original() -> TestResult<(
    Rc<CheckedDeclarations>,
    Rc<CheckedExpression>,
    WaveformSupport,
)> {
    original_expression("angle")
}

fn original_expression(
    source: &str,
) -> TestResult<(
    Rc<CheckedDeclarations>,
    Rc<CheckedExpression>,
    WaveformSupport,
)> {
    let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let mut context = Context::with_cas_limits(
        Registry::new(ExponentPolicy::Rational),
        limits(),
        Environment {
            declarations: vec![AlgebraDeclaration {
                key: "angle".into(),
                display_name: "angle".into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            }],
            ..Environment::default()
        },
        limits(),
    )?;
    context.declare(
        "angle".into(),
        Declaration::Input {
            descriptor: radian,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let expression = Rc::new(context.check(&context.parse("trig:retained:angle", source)?)?);
    let owner = Rc::new(context.freeze()?);
    let support = support_for(&owner, &expression)?;
    Ok((owner, expression, support))
}

fn support_for(
    owner: &Rc<CheckedDeclarations>,
    expression: &Rc<CheckedExpression>,
) -> TestResult<WaveformSupport> {
    let coordinate = nrz_bindings::CheckedTrigLowering::new(
        owner,
        nrz_bindings::TrigApplication::builtin(nrz_bindings::TrigBuiltin::Sine, expression),
        &mut Budget::new(limits())?,
    )?
    .coordinate()
    .clone();
    let mut pi_terms = Budget::new(limits())?;
    let support = WaveformSupport {
        argument: coordinate.clone(),
        domain: coordinate,
        intervals: vec![SupportInterval {
            lower: exact(0, 1)?,
            upper: exact(1, 1)?,
            lower_closed: true,
            upper_closed: true,
        }],
        sine: vec![CriticalIndexRange {
            first: exact(0, 1)?,
            last: exact(0, 1)?,
        }],
        cosine: vec![CriticalIndexRange {
            first: exact(0, 1)?,
            last: exact(0, 1)?,
        }],
        pi: PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::parse("74/375", &mut pi_terms)?,
                Rational::parse("1/239", &mut pi_terms)?,
            ],
            lower: Rational::parse("640/205", &mut pi_terms)?,
            upper: Rational::parse("640/203", &mut pi_terms)?,
        },
    };
    Ok(support)
}

/// General admission owns the member arrays under its original Core and Bundle locators.
/// ´test:unit:retained-sincos-general-payload´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the two formats share one admission and cleanup fixture"
)]
fn retained_sincos_general_payload() -> TestResult {
    macro_rules! run {
        ($variant:ident, $float:ty, $goal:expr, $format:ident, $records:ident) => {{
            let (owner, original, support) = original()?;
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let arithmetic = ArithmeticContext::new()?;
            let domains = [TrigSourceRow::Represented(TrigNativeDomain {
                lower: 0.0 as $float,
                upper: 1.0 as $float,
            })];
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 2_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let law = heap.prepare_retained_sincos(
                &owner,
                &original,
                support,
                SincosPreparationSpec::$variant {
                    pi_goals: &[$goal],
                    domains: &domains,
                    max_degree: 12,
                    sine_target: Some(1.0 as $float),
                    cosine_target: None,
                },
                &mut pi_budget,
                &arithmetic,
                &mut account,
            )?;
            assert!(matches!(
                PreparedSincosOperation::new(
                    &law,
                    Rc::new((*original).clone()),
                    &mut account.ledger,
                ),
                Err(super::RetainedSincosError::Ownership(
                    crate::LoanError::TargetMismatch
                ))
            ));
            let (_, foreign_original, _) = self::original()?;
            assert!(matches!(
                PreparedSincosOperation::new(&law, foreign_original, &mut account.ledger,),
                Err(super::RetainedSincosError::Ownership(
                    crate::LoanError::TargetMismatch
                ))
            ));
            let operation =
                PreparedSincosOperation::new(&law, Rc::clone(&original), &mut account.ledger)?;
            let exchanged = heap.retain_retained_sincos(&law, &mut account)?;
            assert!(matches!(
                operation.authenticate(&exchanged, &mut account.ledger),
                Err(crate::LoanError::TargetMismatch)
            ));
            heap.release_retained_sincos(exchanged, &mut account)
                .map_err(|(error, _)| error)?;
            let member = MemberRequest::new(law, operation, 1, 1, 1, 1, 0, Vec::new())?;
            let member_bytes = member.inventory()?.bundle_bytes;
            let mut semantic_budget = Budget::new(limits())?;
            let mut selected = Vec::new();
            let mut channels = Vec::new();
            for _ in 0..5 {
                let symbols = BindingSymbols::declare(
                    &Descriptor::ratio(),
                    [1, 1],
                    [false, false],
                    &mut semantic_budget,
                )?;
                let symbol = ManagedSymbol::Quantity(symbols.value().clone());
                channels.push(ManagedChannel::new(
                    symbol.clone(),
                    ManagedRole::Value,
                    vec![vec![]],
                ));
                selected.push(symbol);
            }
            let inventory = ManagedInventory::check(channels, &mut semantic_budget)?;
            let mut foreign_account = ExecutionAccount::new(Budget::new(limits())?)?;
            let foreign_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected.clone(), inventory.clone()),
                &mut foreign_account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected.clone(), inventory),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let axis = heap.create_cell_axis(1, &mut semantic_budget)?;
            let geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, crate::LoanError>>()?;
            let request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(foreign_membership),
                selected,
                geometry,
                vec![true; 5],
                Vec::new(),
                Vec::new(),
            )
            .with_sincos(member);
            let GeneralLoanRequest::Refused(crate::LoanError::ForeignAccount, mut request) =
                heap.request_general_loan(request, &mut foreign_account)
            else {
                return Err("foreign account admitted or request lost".into());
            };
            request.declaration = GeneralTileDeclaration::from_membership(membership);
            request
                .sincos
                .as_mut()
                .ok_or("member request")?
                .dependencies
                .push(SincosPublishedDependency {
                    value: ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    error: ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                });
            let GeneralLoanRequest::Refused(crate::LoanError::UnsupportedContract, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("direct-row law admitted unchecked dependencies".into());
            };
            request
                .sincos
                .as_mut()
                .ok_or("member request")?
                .dependencies = Vec::new();
            let exchanged = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let original_use = std::mem::replace(
                &mut request.sincos.as_mut().ok_or("member request")?.law,
                exchanged,
            );
            let GeneralLoanRequest::Refused(crate::LoanError::TargetMismatch, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("exchanged member use admitted or request lost".into());
            };
            let exchanged = std::mem::replace(
                &mut request.sincos.as_mut().ok_or("member request")?.law,
                original_use,
            );
            heap.release_retained_sincos(exchanged, &mut account)
                .map_err(|(error, _)| error)?;
            let original_format = request.geometry[0].format;
            request.geometry[0].format = match original_format {
                crate::storage::Format::Binary32 => crate::storage::Format::Binary64,
                crate::storage::Format::Binary64 => crate::storage::Format::Binary32,
            };
            let GeneralLoanRequest::Refused(crate::LoanError::LayoutMismatch, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("foreign member format admitted or request lost".into());
            };
            request.geometry[0].format = original_format;
            let member = request.sincos.take().ok_or("member request")?;
            let selected_four = request.selected[..4].to_vec();
            let channels_four = selected_four
                .iter()
                .cloned()
                .map(|symbol| ManagedChannel::new(symbol, ManagedRole::Value, vec![vec![]]))
                .collect();
            let inventory_four = ManagedInventory::check(channels_four, &mut semantic_budget)?;
            let membership_four = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected_four.clone(), inventory_four),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let geometry_four = (0..4)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, crate::LoanError>>()?;
            let four_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership_four),
                selected_four,
                geometry_four,
                vec![true; 4],
                Vec::new(),
                Vec::new(),
            )
            .with_sincos(member);
            let GeneralLoanRequest::Refused(crate::LoanError::LayoutMismatch, mut four_request) =
                heap.request_general_loan(four_request, &mut account)
            else {
                return Err("four-channel member admitted or request lost".into());
            };
            request.sincos = four_request.sincos.take();
            let member = request.sincos.take().ok_or("member request")?;
            let mut selected_rows = Vec::new();
            let mut channels_rows = Vec::new();
            for _ in 0..5 {
                let symbols = BindingSymbols::declare(
                    &Descriptor::ratio(),
                    [2, 1],
                    [false, false],
                    &mut semantic_budget,
                )?;
                let symbol = ManagedSymbol::Quantity(symbols.value().clone());
                channels_rows.push(ManagedChannel::new(
                    symbol.clone(),
                    ManagedRole::Value,
                    vec![vec![], vec![]],
                ));
                selected_rows.push(symbol);
            }
            let inventory_rows = ManagedInventory::check(channels_rows, &mut semantic_budget)?;
            let membership_rows = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected_rows.clone(), inventory_rows),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let axis_rows = heap.create_cell_axis(2, &mut semantic_budget)?;
            let geometry_rows = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis_rows,
                        Layout::contiguous(Extent::new(2, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, crate::LoanError>>()?;
            let rows_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership_rows),
                selected_rows,
                geometry_rows,
                vec![true; 10],
                Vec::new(),
                Vec::new(),
            )
            .with_sincos(member);
            let GeneralLoanRequest::Refused(crate::LoanError::LayoutMismatch, mut rows_request) =
                heap.request_general_loan(rows_request, &mut account)
            else {
                return Err("two-row member admitted or request lost".into());
            };
            request.sincos = rows_request.sincos.take();
            let member = request.sincos.take().ok_or("member request")?;
            let mut selected_two = Vec::new();
            let mut channels_two = Vec::new();
            for _ in 0..5 {
                let symbols = BindingSymbols::declare(
                    &Descriptor::ratio(),
                    [1, 2],
                    [false, false],
                    &mut semantic_budget,
                )?;
                let symbol = ManagedSymbol::Quantity(symbols.value().clone());
                channels_two.push(ManagedChannel::new(
                    symbol.clone(),
                    ManagedRole::Value,
                    vec![vec![], vec![]],
                ));
                selected_two.push(symbol);
            }
            let inventory_two = ManagedInventory::check(channels_two, &mut semantic_budget)?;
            let membership_two = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(selected_two.clone(), inventory_two),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let geometry_two = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 2)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, crate::LoanError>>()?;
            let two_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership_two),
                selected_two,
                geometry_two,
                vec![true; 5],
                Vec::new(),
                Vec::new(),
            )
            .with_sincos(member);
            let GeneralLoanRequest::Refused(crate::LoanError::LayoutMismatch, mut two_request) =
                heap.request_general_loan(two_request, &mut account)
            else {
                return Err("two-component member admitted or request lost".into());
            };
            request.sincos = two_request.sincos.take();
            let loan = match heap.request_general_loan(request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
            };
            let (detached, retained) = loan.sincos_payload().ok_or("member payload")?;
            let (debits, format, elements, bytes) = loan.sincos_debit(&heap)?;
            assert_eq!(debits, 47);
            assert_eq!(format, Some(crate::storage::Format::$format));
            assert_eq!(elements, 36);
            assert_eq!(
                bytes,
                crate::loan::rc_bytes::<crate::loan::registry::GeneralBundleOwner>() + member_bytes
            );
            assert_eq!(detached.demand.len(), 1);
            assert_eq!(detached.ready.len(), 1);
            assert!(retained.law.sincos()?.validate_current(&heap).is_ok());
            assert!(Rc::ptr_eq(
                retained.operation.as_ref().ok_or("operation")?.original(),
                &original,
            ));
            let borrowed_records = retained.records.borrow();
            let super::payload::NativeRecords::$records(records) = &*borrowed_records else {
                return Err("wrong member format".into());
            };
            assert_eq!(records.outcomes.len(), 1);
            assert_eq!(records.points.len(), 3);
            assert_eq!(records.alternatives.len(), 6);
            assert_eq!(records.critical.len(), 2);
            drop(borrowed_records);
            let crate::loan::GeneralHandbackOutcome::Repair(
                crate::LoanError::UnsupportedContract,
                loan,
            ) = heap.handback_general_loan(loan, &mut account)
            else {
                return Err("member publication bypass".into());
            };
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_)
            ));
        }};
    }
    run!(Binary32, f32, 0.000_000_3_f32, Binary32, Binary32);
    run!(Binary64, f64, 5e-16_f64, Binary64, Binary64);
    Ok(())
}

#[derive(Clone, Copy)]
enum PairLimit {
    Exact,
    Work,
    Elements,
    Output(bool),
    Staged(bool),
    Prefix(usize),
}

/// Distinct cell, component and support factors keep the pair inventory independent.
/// ´test:unit:retained-sincos-pair-inventory´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the two formats share one pair inventory and admission fixture"
)]
fn retained_sincos_pair_inventory() -> TestResult {
    macro_rules! run {
        ($variant:ident, $float:ty, $goal:expr, $case:expr) => {{
            (|| -> Result<usize, Box<dyn std::error::Error>> {
                let case = $case;
                let cells = if matches!(case, PairLimit::Output(_) | PairLimit::Staged(_)) {
                    64
                } else {
                    2
                };
                let output_pin = if size_of::<$float>() == 4 {
                    240_792
                } else {
                    309_912
                };
                let staged_pin = if size_of::<$float>() == 4 {
                    278_432
                } else {
                    347_552
                };
                let mut account_limits = limits();
                if let PairLimit::Output(short) = case {
                    account_limits.output_bytes = output_pin - u64::from(short);
                }
                if let PairLimit::Staged(short) = case {
                    account_limits.staged_payload_bytes = staged_pin + 128 - u64::from(short);
                }
                let element_limit = cells * 210 - usize::from(matches!(case, PairLimit::Elements));
                let (owner, original, support) = self::original()?;
                let mut heap = Heap::new(HeapLimits::new(4096, element_limit, 4096))?;
                let mut account = ExecutionAccount::new(Budget::new(account_limits)?)?;
                let arithmetic = ArithmeticContext::new()?;
                let domains = [TrigSourceRow::Represented(TrigNativeDomain {
                    lower: 0.0 as $float,
                    upper: 1.0 as $float,
                })];
                let mut pi_budget = PiBudget::new(PiLimits {
                    work: 2_000_000,
                    steps: 100,
                    staged_bytes: 4096,
                    output_bytes: 8192,
                });
                let law = heap.prepare_retained_sincos(
                    &owner,
                    &original,
                    support,
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        domains: &domains,
                        max_degree: 12,
                        sine_target: Some(1.0 as $float),
                        cosine_target: Some(1.0 as $float),
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )?;
                let operation =
                    PreparedSincosOperation::new(&law, Rc::clone(&original), &mut account.ledger)?;
                if matches!(case, PairLimit::Staged(_)) {
                    let short = u64::from(matches!(case, PairLimit::Staged(true)));
                    assert_eq!(account.ledger.staged_payload_headroom(), staged_pin - short);
                }
                let member = MemberRequest::new(law, operation, cells, 3, 2, cells, 0, Vec::new())?;
                assert_eq!(member.plan.points, cells * 15);
                assert_eq!(member.plan.alternatives, cells * 30);
                assert_eq!(member.plan.critical, cells * 12);
                let inventory = member.inventory()?;
                assert_eq!(inventory.core_bytes, 2 * size_of::<u64>());
                assert_eq!(inventory.elements, cells * 180);
                assert_eq!(inventory.allocations, 8);
                assert_eq!(
                    inventory.initialization,
                    2 + cells + cells * 15 + cells * 30 + cells * 12
                );
                let expected_bundle = size_of::<super::payload::RetainedPayload>()
                    + size_of::<crate::loan::retained_law::RetainedLawAttachment>()
                    + cells * size_of::<super::payload::CellOutcome>()
                    + cells * 15 * size_of::<super::payload::PointRecord>()
                    + cells * 30 * size_of::<Option<nrz_scalar::SincosAlternative<$float>>>()
                    + cells * 12 * size_of::<super::payload::CriticalRecord>();
                assert_eq!(inventory.bundle_bytes, expected_bundle);
                let mut semantic_budget = Budget::new(limits())?;
                let mut selected = Vec::new();
                let mut channels = Vec::new();
                for _ in 0..10 {
                    let symbols = BindingSymbols::declare(
                        &Descriptor::ratio(),
                        [u32::try_from(cells)?, 3],
                        [false, false],
                        &mut semantic_budget,
                    )?;
                    let symbol = ManagedSymbol::Quantity(symbols.value().clone());
                    channels.push(ManagedChannel::new(
                        symbol.clone(),
                        ManagedRole::Value,
                        vec![vec![]; cells * 3],
                    ));
                    selected.push(symbol);
                }
                let semantic = ManagedInventory::check(channels, &mut semantic_budget)?;
                let membership = match heap.prepare_managed_membership(
                    ManagedMembershipRequest::new(selected.clone(), semantic),
                    &mut account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
                };
                let axis = heap.create_cell_axis(cells, &mut semantic_budget)?;
                let geometry = (0..10)
                    .map(|_| {
                        Ok(GeneralChannelGeometry::new(
                            axis,
                            Layout::contiguous(Extent::new(cells, 3)?)?,
                            match member.format {
                                crate::storage::Format::Binary32 => GeneralScalarFormat::Binary32,
                                crate::storage::Format::Binary64 => GeneralScalarFormat::Binary64,
                            },
                        ))
                    })
                    .collect::<Result<Vec<_>, crate::LoanError>>()?;
                let request = GeneralNativeRequest::new(
                    GeneralTileDeclaration::from_membership(membership),
                    selected,
                    geometry,
                    vec![true; cells * 10],
                    Vec::new(),
                    Vec::new(),
                )
                .with_sincos(member);
                if matches!(case, PairLimit::Work) {
                    let remaining = account.ledger.limits().work - account.ledger.usage().work;
                    account
                        .ledger
                        .work(remaining - 275, Location::new("pair admission one below"))?;
                }
                let before = account.ledger.usage().work;
                let injection = match case {
                    PairLimit::Prefix(after) => Some(crate::loan::fault::Injection::after(after)),
                    _ => None,
                };
                let observer = crate::loan::declaration::GeneralNativeObserver::default();
                let outcome = if matches!(case, PairLimit::Exact) {
                    crate::observer_dispatch::with_observer(observer.clone(), || {
                        heap.request_general_loan(request, &mut account)
                    })
                } else {
                    heap.request_general_loan(request, &mut account)
                };
                let attempts = if injection.is_some() {
                    crate::loan::fault::Injection::attempts()
                } else {
                    0
                };
                let [acquired, retained, destroyed] = crate::loan::fault::Injection::prefix();
                drop(injection);
                let loan = match outcome {
                    GeneralLoanRequest::Granted(loan) => loan,
                    GeneralLoanRequest::Refused(_, returned)
                        if matches!(case, PairLimit::Prefix(_)) =>
                    {
                        assert!(returned.sincos.is_some());
                        assert_eq!(acquired, retained + destroyed);
                        assert!(heap.loans.groups.is_empty());
                        return Ok(attempts);
                    }
                    GeneralLoanRequest::Refused(crate::LoanError::Budget(fault), returned)
                        if matches!(case, PairLimit::Work)
                            && matches!(
                                fault.kind,
                                FaultKind::Exhausted {
                                    budget: BudgetKind::Work,
                                    ..
                                }
                            ) =>
                    {
                        assert!(returned.sincos.is_some());
                        assert_eq!(account.ledger.usage().work - before, 158);
                        return Ok(attempts);
                    }
                    GeneralLoanRequest::Refused(
                        crate::LoanError::Heap(crate::HeapError::Capacity),
                        returned,
                    ) if matches!(case, PairLimit::Elements) => {
                        assert!(returned.sincos.is_some());
                        return Ok(attempts);
                    }
                    GeneralLoanRequest::Refused(
                        crate::LoanError::Heap(crate::HeapError::ResourceBytes {
                            staged,
                            used,
                            limit,
                        }),
                        returned,
                    ) if matches!(case, PairLimit::Output(true) | PairLimit::Staged(true)) => {
                        assert!(returned.sincos.is_some());
                        let pin = if staged { staged_pin } else { output_pin };
                        assert_eq!((used, limit), (pin, pin - 1));
                        assert_eq!(staged, matches!(case, PairLimit::Staged(true)));
                        return Ok(attempts);
                    }
                    GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
                };
                assert!(matches!(
                    case,
                    PairLimit::Exact
                        | PairLimit::Prefix(_)
                        | PairLimit::Output(false)
                        | PairLimit::Staged(false)
                ));
                if matches!(case, PairLimit::Exact) {
                    let events = observer.events.lock().map_err(|_| "native observer lock")?;
                    assert!(events.iter().any(|(name, fields)| {
                        name == "nrz.memory"
                            && fields.iter().any(|(key, value)| {
                                key == "phase" && value == "\"member initialization\""
                            })
                            && fields
                                .iter()
                                .any(|(key, value)| key == "outcome" && value == "\"completed\"")
                            && fields
                                .iter()
                                .any(|(key, value)| key == "unit" && value == "\"bytes\"")
                    }));
                    drop(events);
                }
                let (debits, format, elements, bytes) = loan.sincos_debit(&heap)?;
                assert_eq!(debits, 77);
                assert!(format.is_some());
                assert_eq!(elements, cells * 180);
                assert_eq!(
                    bytes,
                    crate::loan::rc_bytes::<crate::loan::registry::GeneralBundleOwner>()
                        + expected_bundle
                );
                if cells == 2 {
                    assert_eq!(account.ledger.usage().work - before, 276);
                }
                assert!(matches!(
                    heap.cancel_general_loan(loan, &mut account),
                    crate::loan::GeneralCancelOutcome::Cancelled(_)
                ));
                let mut scanner = ExecutionAccount::new(Budget::new(limits())?)?;
                assert!(matches!(
                    heap.reconcile_detached(&mut scanner, 1000, None),
                    crate::ScanOutcome::Complete
                ));
                let residence = heap.residence(&mut scanner, 1000)?;
                assert!(
                    matches!(residence, crate::Residence::Empty { .. }),
                    "{residence:?}"
                );
                Ok(attempts)
            })()
        }};
    }
    for case in [
        PairLimit::Exact,
        PairLimit::Work,
        PairLimit::Elements,
        PairLimit::Output(false),
        PairLimit::Output(true),
        PairLimit::Staged(false),
        PairLimit::Staged(true),
    ] {
        run!(Binary32, f32, 0.000_000_3_f32, case)?;
        run!(Binary64, f64, 5e-16_f64, case)?;
    }
    let f32_prefixes = run!(
        Binary32,
        f32,
        0.000_000_3_f32,
        PairLimit::Prefix(usize::MAX)
    )?;
    for after in 0..f32_prefixes {
        assert_eq!(
            run!(Binary32, f32, 0.000_000_3_f32, PairLimit::Prefix(after))?,
            after + 1
        );
    }
    let f64_prefixes = run!(Binary64, f64, 5e-16_f64, PairLimit::Prefix(usize::MAX))?;
    for after in 0..f64_prefixes {
        assert_eq!(
            run!(Binary64, f64, 5e-16_f64, PairLimit::Prefix(after))?,
            after + 1
        );
    }
    Ok(())
}

/// Both selected formats retain the identical producing graph and prepay each added use.
/// # Panics
/// Panics if one original graph is replaced or if the fixed further-use Work pin moves.
/// ´test:unit:retained-sincos-owner-and-use´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the two formats share one authority and resource fixture"
)]
fn retained_sincos_owner_and_use() -> TestResult {
    macro_rules! run {
        ($format:ident, $evaluate:ident, $guards:ident, $float:ty, $goal:expr, $bits:expr) => {{
            let (owner, original, support) = original()?;
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let arithmetic = ArithmeticContext::new()?;
            let domains = [TrigSourceRow::Represented(TrigNativeDomain {
                lower: 0.0 as $float,
                upper: 1.0 as $float,
            })];
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 2_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let law = heap.prepare_retained_sincos(
                &owner,
                &original,
                support,
                SincosPreparationSpec::$format {
                    pi_goals: &[$goal],
                    domains: &domains,
                    max_degree: 12,
                    sine_target: Some(1.0 as $float),
                    cosine_target: Some(1.0 as $float),
                },
                &mut pi_budget,
                &arithmetic,
                &mut account,
            )?;
            assert_eq!(law.format()?, $bits);
            assert!(Rc::ptr_eq(law.frozen()?.native.graph(), &owner));
            assert_eq!(law.frozen()?.critical.rows().len(), 2);
            assert_eq!(law.critical_support()?.1.rows().len(), 2);
            assert_eq!(law.$guards()?[0].ok_or("zero guard")?.quadrant(), 0);
            let operation = super::PreparedSincosOperation::new(
                &law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            assert!(Rc::ptr_eq(operation.original(), &original));
            assert!(matches!(
                super::PreparedSincosOperation::new(
                    &law,
                    Rc::new((*original).clone()),
                    &mut account.ledger,
                ),
                Err(super::RetainedSincosError::Ownership(
                    crate::LoanError::TargetMismatch
                ))
            ));
            let exchanged = heap.retain_retained_sincos(&law, &mut account)?;
            assert!(matches!(
                operation.authenticate(&exchanged, &mut account.ledger),
                Err(crate::LoanError::TargetMismatch)
            ));
            heap.release_retained_sincos(exchanged, &mut account)
                .map_err(|(error, _)| error)?;
            match &law.frozen()?.guards {
                NativeGuards::Binary32(rows) if $bits == 32 => {
                    assert_eq!(rows[0].ok_or("zero guard")?.quadrant(), 0);
                    assert_eq!(rows[1].ok_or("quarter turn guard")?.quadrant(), 1);
                    assert!(rows[1].ok_or("quarter turn guard")?.unrepresentable());
                }
                NativeGuards::Binary64(rows) if $bits == 64 => {
                    assert_eq!(rows[0].ok_or("zero guard")?.quadrant(), 0);
                    assert_eq!(rows[1].ok_or("quarter turn guard")?.quadrant(), 1);
                    assert!(rows[1].ok_or("quarter turn guard")?.unrepresentable());
                }
                _ => panic!("foreign critical guard format"),
            }
            let zero = Enclosure::new(0.0 as $float, 0.0 as $float)?;
            let one = Enclosure::new(1.0 as $float, 1.0 as $float)?;
            let NativeGuards::$format(rows) = &law.frozen()?.guards else {
                panic!("foreign critical guard format");
            };
            let ambiguous = rows[1].ok_or("quarter turn guard")?.argument();
            assert!(matches!(
                super::critical_image::classify(
                    &law.frozen()?.critical,
                    rows,
                    ambiguous,
                    ambiguous,
                    Faces {
                        lower_closed: true,
                        upper_closed: true,
                    },
                    Selection {
                        sine: true,
                        cosine: false,
                    },
                ),
                Err(super::critical_image::CriticalImageFailure::UnresolvedMembership { row: 1 })
            ));
            assert!(
                super::critical_image::classify(
                    &law.frozen()?.critical,
                    rows,
                    ambiguous,
                    ambiguous,
                    Faces {
                        lower_closed: true,
                        upper_closed: true,
                    },
                    Selection {
                        sine: false,
                        cosine: true,
                    },
                )
                .is_ok()
            );
            let decisions = super::critical_image::classify(
                &law.frozen()?.critical,
                rows,
                zero,
                one,
                Faces {
                    lower_closed: true,
                    upper_closed: true,
                },
                Selection {
                    sine: true,
                    cosine: true,
                },
            )?;
            assert_eq!(
                decisions.active(),
                &[
                    Some(SincosCriticalStatus::Included),
                    Some(SincosCriticalStatus::Excluded),
                ]
            );
            let image = super::critical_image::image(
                &law.frozen()?.critical,
                &decisions,
                law.$evaluate(0, 0.0 as $float, &arithmetic)?,
                law.$evaluate(0, 1.0 as $float, &arithmetic)?,
                Selection {
                    sine: true,
                    cosine: true,
                },
            )?;
            assert!(image.sine.ok_or("sine image")?.upper().get() >= 0.8 as $float);
            assert_eq!(
                image.cosine.ok_or("cosine image")?.upper().get(),
                1.0 as $float
            );
            // This pure native-stage check uses a wider synthetic interval; the
            // masked admission will separately authenticate its source endpoints.
            let three = Enclosure::new(3.0 as $float, 3.0 as $float)?;
            let wide_decisions = super::critical_image::classify(
                &law.frozen()?.critical,
                rows,
                zero,
                three,
                Faces {
                    lower_closed: true,
                    upper_closed: true,
                },
                Selection {
                    sine: true,
                    cosine: false,
                },
            )?;
            let mut wide_lower = law.$evaluate(0, 0.0 as $float, &arithmetic)?;
            let mut wide_upper = law.$evaluate(0, 1.0 as $float, &arithmetic)?;
            wide_lower.sine = zero;
            wide_upper.sine = Enclosure::new(0.1 as $float, 0.2 as $float)?;
            assert!(wide_lower.sine.upper().get() < 1.0 as $float);
            assert!(wide_upper.sine.upper().get() < 1.0 as $float);
            let wide_image = super::critical_image::image(
                &law.frozen()?.critical,
                &wide_decisions,
                wide_lower,
                wide_upper,
                Selection {
                    sine: true,
                    cosine: false,
                },
            )?;
            assert_eq!(
                wide_image.sine.ok_or("interior sine image")?.upper().get(),
                1.0 as $float
            );
            assert!(wide_image.cosine.is_none());
            let owner_slot = law.owner()?.token.slot;
            let owner_key = heap.loans.debits[owner_slot]
                .as_ref()
                .ok_or("owner debit")?
                .key;
            heap.loans.debits[owner_slot]
                .as_mut()
                .ok_or("owner debit")?
                .key = owner_key ^ 1;
            assert!(matches!(
                super::retention::authenticate(&heap, &law),
                Err(crate::LoanError::WrongLoan)
            ));
            heap.loans.debits[owner_slot]
                .as_mut()
                .ok_or("owner debit")?
                .key = owner_key;
            let use_slot = law.record.token.slot;
            let use_key = heap.loans.debits[use_slot].as_ref().ok_or("use debit")?.key;
            heap.loans.debits[use_slot].as_mut().ok_or("use debit")?.key = use_key ^ 1;
            assert!(matches!(
                super::retention::authenticate(&heap, &law),
                Err(crate::LoanError::WrongLoan)
            ));
            heap.loans.debits[use_slot].as_mut().ok_or("use debit")?.key = use_key;
            let evidence = law.owner()?.evidence;
            let staged = crate::loan::rc_bytes::<super::PreparedSincosOwner>()
                + evidence
                + crate::loan::rc_bytes::<super::PreparedSincosUseRecord>()
                + 2 * std::mem::size_of::<Option<crate::loan::registry::Debit>>();
            assert_eq!(staged, if $bits == 32 { 56_952 } else { 100_720 });
            for short in [false, true] {
                let candidate = Heap::new(HeapLimits::default())?;
                let mut bounded = limits();
                bounded.staged_payload_bytes = u64::try_from(staged - usize::from(short))?;
                let mut bounded_budget = Budget::new(bounded)?;
                let attempt = super::admission::Plan::new(
                    &candidate,
                    1,
                    Some(evidence),
                    1,
                    &mut bounded_budget,
                );
                if short {
                    let crate::LoanError::Budget(fault) =
                        attempt.err().ok_or("one below staged owner bytes")?
                    else {
                        return Err("typed staged-byte refusal".into());
                    };
                    assert!(matches!(
                        fault.kind,
                        FaultKind::Exhausted {
                            budget: BudgetKind::StagedPayloadBytes,
                            ..
                        }
                    ));
                } else {
                    assert!(attempt.is_ok(), "exact private owner staged bytes");
                }
            }
            match &law.frozen()?.native {
                NativeLaw::Binary32(_) if $bits == 32 => {}
                NativeLaw::Binary64(_) if $bits == 64 => {}
                _ => panic!("foreign binary format"),
            }
            let mut foreign_account = ExecutionAccount::new(Budget::new(limits())?)?;
            assert!(matches!(
                heap.retain_retained_sincos(&law, &mut foreign_account),
                Err(crate::LoanError::ForeignAccount)
            ));
            let mut foreign_heap = Heap::new(HeapLimits::default())?;
            assert!(matches!(
                foreign_heap.retain_retained_sincos(&law, &mut account),
                Err(crate::LoanError::ForeignOwner)
            ));
            let (foreign_release, law) = foreign_heap
                .release_retained_sincos(law, &mut account)
                .expect_err("foreign heap must return the funded use");
            assert!(matches!(foreign_release, crate::LoanError::ForeignOwner));
            let before = account.usage().work;
            let extra = heap.retain_retained_sincos(&law, &mut account)?;
            assert_eq!(account.usage().work - before, 13);
            let binding = Binding::of(&extra)?;
            Attachment::prepare_validation(&extra, binding, &heap, &mut account.ledger)?;
            let mut exact_validation = Budget::new(Limits {
                work: 6,
                ..limits()
            })?;
            Attachment::prepare_validation(&extra, binding, &heap, &mut exact_validation)?;
            assert_eq!(exact_validation.usage().work, 6);
            let mut short_validation = Budget::new(Limits {
                work: 5,
                ..limits()
            })?;
            let crate::LoanError::Budget(fault) =
                Attachment::prepare_validation(&extra, binding, &heap, &mut short_validation)
                    .expect_err("one below mapped use authentication Work")
            else {
                return Err("typed mapped use Work refusal".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(short_validation.usage().work, 0);
            heap.release_retained_sincos(extra, &mut account)
                .map_err(|(error, _)| error)?;
            let remaining = account.limits().work - account.usage().work;
            account
                .ledger
                .work(remaining - 12, Location::new("sincos use pin"))?;
            let before_refusal = account.usage().work;
            let error = heap
                .retain_retained_sincos(&law, &mut account)
                .expect_err("one below use Work");
            let crate::LoanError::Budget(fault) = error else {
                return Err("typed Work refusal".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(account.usage().work - before_refusal, 9);
            let mut attached = crate::loan::retained_law::RetainedLawAttachment::empty();
            attached.install_sincos(law);
            assert!(attached.validate_current(&heap).is_ok());
            assert!(attached.expm1().is_err());
            assert!(attached.dyadic_power().is_err());
            assert!(attached.sincos().is_ok());
            assert!(attached.validate_sincos_binding(binding).is_err());
            drop(attached);
            let mut scanner = ExecutionAccount::new(Budget::new(limits())?)?;
            assert!(matches!(
                heap.reconcile_detached(&mut scanner, 1000, None),
                crate::ScanOutcome::Complete
            ));
            assert!(matches!(
                heap.residence(&mut scanner, 1000)?,
                crate::Residence::Empty { .. }
            ));
        }};
    }
    run!(Binary32, evaluate_f32, guards_f32, f32, 0.000_000_3_f32, 32);
    run!(Binary64, evaluate_f64, guards_f64, f64, 5e-16_f64, 64);
    let (_, _, dyadic) = crate::loan::retained_dyadic_power::tests::fixture::prepare()?;
    let mut foreign = crate::loan::retained_law::RetainedLawAttachment::empty();
    foreign.install_dyadic_power(dyadic);
    assert!(foreign.sincos().is_err());
    Ok(())
}

/// A broad closed support includes opposite interior extrema in both formats.
/// ´test:unit:retained-sincos-opposite-extrema´
#[test]
fn retained_sincos_opposite_extrema() -> TestResult {
    macro_rules! run {
        ($variant:ident, $format:ident, $evaluate:ident, $float:ty, $goal:expr) => {{
            let (owner, original, mut support) = original()?;
            support.intervals = vec![SupportInterval {
                lower: exact(-4, 1)?,
                upper: exact(4, 1)?,
                lower_closed: true,
                upper_closed: true,
            }];
            support.sine = vec![CriticalIndexRange {
                first: exact(-1, 1)?,
                last: exact(0, 1)?,
            }];
            support.cosine = vec![CriticalIndexRange {
                first: exact(-1, 1)?,
                last: exact(1, 1)?,
            }];
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let arithmetic = ArithmeticContext::new()?;
            let domains = [TrigSourceRow::Represented(TrigNativeDomain {
                lower: -4.0 as $float,
                upper: 4.0 as $float,
            })];
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 10_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let law = heap.prepare_retained_sincos(
                &owner,
                &original,
                support,
                SincosPreparationSpec::$variant {
                    pi_goals: &[$goal],
                    domains: &domains,
                    max_degree: 12,
                    sine_target: Some(1.0 as $float),
                    cosine_target: Some(1.0 as $float),
                },
                &mut pi_budget,
                &arithmetic,
                &mut account,
            )?;
            let lower = Enclosure::new(-4.0 as $float, -4.0 as $float)?;
            let upper = Enclosure::new(4.0 as $float, 4.0 as $float)?;
            let NativeGuards::$format(guards) = &law.frozen()?.guards else {
                return Err("critical guard format".into());
            };
            let decisions = super::critical_image::classify(
                &law.frozen()?.critical,
                guards,
                lower,
                upper,
                Faces {
                    lower_closed: true,
                    upper_closed: true,
                },
                Selection {
                    sine: true,
                    cosine: true,
                },
            )?;
            let image = super::critical_image::image(
                &law.frozen()?.critical,
                &decisions,
                law.$evaluate(0, -4.0 as $float, &arithmetic)?,
                law.$evaluate(0, 4.0 as $float, &arithmetic)?,
                Selection {
                    sine: true,
                    cosine: true,
                },
            )?;
            for component in [image.sine, image.cosine] {
                let enclosure = component.ok_or("missing selected image")?;
                assert_eq!(enclosure.lower().get(), -1.0 as $float);
                assert_eq!(enclosure.upper().get(), 1.0 as $float);
            }
        }};
    }
    run!(Binary32, Binary32, evaluate_f32, f32, 1e-6_f32);
    run!(Binary64, Binary64, evaluate_f64, f64, 5e-16_f64);
    Ok(())
}

/// ´test:unit:retained-sincos-stage-allowance´
#[test]
fn retained_sincos_stage_allowance() -> TestResult {
    use super::stages::{plan, prepay_evaluation};

    for width in [4, 8] {
        let tariff = plan(2, 1, 2, 1, 2, 25, 1, 10, 1, width)?;
        assert_eq!(tariff.j_point, 1800);
        assert_eq!(tariff.j_component, 10_056);
        assert_eq!(tariff.invocation, 10_056);
        assert_eq!(tariff.evaluation, 10_144);
        let invocation = usize::try_from(tariff.invocation)?;
        let exact = crate::ExecutionLimits::new(1, invocation, invocation);
        assert!(exact.check(1, invocation).is_ok());
        let short = crate::ExecutionLimits::new(1, invocation - 1, invocation - 1);
        assert!(short.check(1, invocation).is_err());
        assert_eq!(tariff.points, 10);
        assert_eq!(tariff.alternatives, 20);
        assert_eq!(tariff.critical, 100);
        let mut exact = Budget::new(Limits {
            work: tariff.evaluation,
            ..Limits::default()
        })?;
        prepay_evaluation(tariff, &mut exact)?;
        assert_eq!(exact.usage().work, tariff.evaluation);
        let mut short = Budget::new(Limits {
            work: tariff.evaluation - 1,
            ..Limits::default()
        })?;
        let crate::LoanError::Budget(fault) =
            prepay_evaluation(tariff, &mut short).expect_err("one below evaluation allowance")
        else {
            return Err("typed Work refusal".into());
        };
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(short.usage().work, 0);
    }
    let empty = plan(0, 1, 1, 1, 2, 25, 0, 6, 1, 4)?;
    assert_eq!(empty.points, 0);
    assert_eq!(empty.evaluation, 0);
    assert!(empty.invocation > 0);
    assert!(plan(2, 1, 2, 1, 2, 25, 1, 11, 1, 4).is_err());
    Ok(())
}
