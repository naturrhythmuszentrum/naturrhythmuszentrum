// SPDX-License-Identifier: AGPL-3.0-only
//! Published source admissions keep the original member and pins together.

use super::{TestResult, limits, original};
use crate::loan::{
    GeneralBundlePin, GeneralHandbackOutcome, GeneralInputUse, GeneralLoanRequest,
    GeneralNativeRequest, GeneralTileDeclaration, LoanError, ManagedMembershipOutcome,
    ManagedMembershipRequest,
    declaration::{GeneralChannelGeometry, GeneralScalarFormat},
    lifecycle::publication::closure::ExternalPinSelection,
    registry::GeneralTargetChannel,
    retained_sincos::{PreparedSincosOperation, SincosPreparationSpec, payload::MemberRequest},
};
use crate::reading_testing::{Fixture, matrix, real};
use crate::{
    DependencyPolicy, EntryTicket, ExecutionAccount, Extent, Heap, HeapLimits, Layout,
    NumericalInputEnvelope, PublishedNumericalLeaf, ReadingAdapter, ReadingCoverage, ReadingRegion,
};
use nrz_bindings::readings::algebra::Cas;
use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_bindings::readings::algebra::{FaultKind, Location, limits::BudgetKind};
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
    Representation, RepresentationDefinition,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedDeclarations, CheckedExpression, CheckedNumericalInput,
    CheckedNumericalInputSources, CheckedSincosNamedPoint, CheckedTrigLowering, CompanionKind,
    Descriptor, LcQuantity, LcRelation, LcWaveformBinding, LcWaveformDeclaration,
    LcWaveformDeclarationToken, LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition,
    LcWaveformRole, ManagedChannel, ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget,
    NamedPointError, NamedPointRole, NumericalInputNode, NumericalInputRequest, ParameterEntry,
    ParameterSymbol, ParameterTarget, ReferenceDefinition, TrigApplication, TrigBuiltin,
};
use nrz_scalar::{ArithmeticContext, Enclosure, PiBudget, PiLimits, Scalar};
use std::rc::Rc;

type SourceFixture = (
    LcWaveformBinding,
    Rc<CheckedNumericalInputSources>,
    Rc<Cas>,
    ReadingCoverage<usize>,
);

#[expect(
    clippy::too_many_lines,
    reason = "the reading and companion fixture builds one checked source graph"
)]
fn source(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
) -> TestResult<SourceFixture> {
    let mut budget = Budget::new(limits())?;
    let quantity = LcQuantity::InitialPhase.descriptor()?;
    let mut source = Fixture::with_limits(
        &[
            ("z", matrix(1, 1)),
            ("angle", real()),
            ("p", matrix(1, 1)),
            ("r", matrix(1, 1)),
            ("e", matrix(1, 1)),
            ("q", matrix(1, 1)),
        ],
        limits(),
    )?;
    let entry = EntryMeaning::new(
        quantity.clone(),
        ReferenceDefinition::unit("angle", &quantity)?,
        None,
        &mut budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        &mut budget,
    )?;
    let reading = source.define(
        &family,
        "angle",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![entry],
    )?;
    let represented = source.symbol("angle")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: represented,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )?;
    let adapter = ReadingAdapter::new(
        representation,
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        &mut budget,
    )?;
    let coverage = ReadingCoverage::new(
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        vec![adapter],
        Vec::new(),
        &mut budget,
    )?;
    let mut companions = Vec::new();
    for (input, output, kind) in [
        ("p", "r", CompanionKind::DeterministicBound),
        ("e", "q", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &source.cas,
            &source.context,
            &source.symbol(input)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        let output_symbol = source.symbol(output)?;
        companions.push(CompanionReading::define(
            &mut source.cas,
            &output_symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )?);
    }
    let graph = Rc::new(source.cas);
    let symbols = BindingSymbols::from_reading(Rc::clone(&graph), &reading, &mut budget)?;
    let symbols = if companions_required {
        symbols.with_reading_companions(&[&companions[0], &companions[1]], &mut budget)?
    } else {
        symbols
    };
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        LcWaveformPosition::new(
            LcWaveformRole::Inductance,
            0,
            None,
            None,
            None,
            LcQuantity::Inductance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::Capacitance,
            0,
            None,
            None,
            None,
            LcQuantity::Capacitance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::InitialAngle,
            0,
            None,
            None,
            Some(0),
            quantity.clone(),
        )?,
    ];
    let occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 0,
        support: nrz_bindings::LcInterval::unbounded(),
    }];
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 2,
            quantity: LcQuantity::InitialPhase,
            root_input: None,
        },
    ];
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: Some(owner.id().clone()),
        original_key: Some("angle".into()),
        conversion: quantity.conversion_to(&quantity.coherent())?,
    };
    let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&binding),
        std::slice::from_ref(original),
        &mut budget,
    )?);
    let token = LcWaveformDeclarationToken::admit(
        &declaration,
        std::slice::from_ref(&binding),
        &mut budget,
    )?;
    let nodes = [NumericalInputNode::Leaf(0)];
    let semantic = Rc::new(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(owner),
                original: Rc::clone(original),
                requested: 0,
                declaration,
                token: &token,
                leaves: std::slice::from_ref(&binding),
                nodes: &nodes,
            },
            &mut budget,
        )?
        .authenticate_reading_sources(&mut budget)?,
    );
    Ok((binding, semantic, graph, coverage))
}

fn pin<P: Scalar + From<f32> + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    symbols: &BindingSymbols,
    companion: bool,
) -> TestResult<GeneralBundlePin> {
    let mut semantic = Budget::new(limits())?;
    let value = symbols.value().clone();
    let bound = symbols.bound().ok_or("source bound")?.clone();
    let error = symbols.error().ok_or("source error")?.clone();
    let mut selected = Vec::new();
    let mut channels = Vec::new();
    for (symbol, role, targets) in [
        (value, ManagedRole::Value, vec![]),
        (
            bound,
            ManagedRole::DeterministicBound,
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
        ),
        (
            error,
            ManagedRole::NumericalError,
            vec![ManagedTarget::Local {
                channel: 0,
                entry: 0,
            }],
        ),
    ] {
        let selected_symbol = ManagedSymbol::Quantity(symbol);
        channels.push(ManagedChannel::new(
            selected_symbol.clone(),
            role,
            vec![targets],
        ));
        selected.push(selected_symbol);
    }
    let inventory = ManagedInventory::check(channels, &mut semantic)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
    };
    let axis = heap.create_cell_axis(1, &mut semantic)?;
    let format = if std::mem::size_of::<P>() == 4 {
        GeneralScalarFormat::Binary32
    } else {
        GeneralScalarFormat::Binary64
    };
    let geometry = (0..3)
        .map(|_| {
            Ok(GeneralChannelGeometry::new(
                axis,
                Layout::contiguous(Extent::new(1, 1)?)?,
                format,
            ))
        })
        .collect::<Result<Vec<_>, LoanError>>()?;
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        vec![true; 3],
        Vec::new(),
        Vec::new(),
    );
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
    };
    if std::mem::size_of::<P>() == 4 {
        loan.write_f32(0, 0, 0, 0.125, account)?;
        loan.write_f32(1, 0, 0, 0.0, account)?;
        if companion {
            loan.write_f32(2, 0, 0, 0.0, account)?;
        }
    } else {
        loan.write_f64(0, 0, 0, 0.125, account)?;
        loan.write_f64(1, 0, 0, 0.0, account)?;
        if companion {
            loan.write_f64(2, 0, 0, 0.0, account)?;
        }
    }
    match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => Ok(tile.into_pin()),
        other @ GeneralHandbackOutcome::Repair(..) => {
            Err(format!("source publication: {other:?}").into())
        }
    }
}

/// The request owns incidence ordinals and pins together through common admission.
/// ´test:unit:retained-sincos-published-admission´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "both formats share one original pin fixture"
)]
fn retained_sincos_published_admission() -> TestResult {
    macro_rules! run {
        ($float:ty, $variant:ident, $live_variant:ident, $format:ident, $goal:expr) => {{
            let (owner, original, support) = original()?;
            let (binding, semantic, _, _) = source(&owner, &original, true)
                .map_err(|error| format!("published source: {error}"))?;
            let (live_binding, live_semantic, graph, coverage) =
                source(&owner, &original, false)
                    .map_err(|error| format!("live source: {error}"))?;
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let mut foreign_account = ExecutionAccount::new(Budget::new(limits())?)?;
            let mut import_budget = Budget::new(limits())?;
            let imported = heap.import_readings(
                graph,
                coverage,
                Vec::new(),
                &[ReadingRegion {
                    extent: Extent::new(1, 1)?,
                    values: vec![0.125 as $float],
                }],
                DependencyPolicy::Entries,
                &mut import_budget,
            )?;
            let live_selection =
                [heap.select_reading(&imported.bindings()[0], &mut import_budget)?];
            let source_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let foreign_pin =
                pin::<$float>(&mut heap, &mut foreign_account, &binding.symbols, true)?;
            // A second checked realization has fresh original symbol nodes even
            // when its numerical cell and physical descriptor are the same.
            let (replacement, _, _, _) = source(&owner, &original, true)?;
            let other_pin = pin::<$float>(&mut heap, &mut account, &replacement.symbols, true)?;
            let missing_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, false)?;
            let short_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let reordered_pin = pin::<$float>(&mut heap, &mut account, &binding.symbols, true)?;
            let missing_use = GeneralInputUse::General(missing_pin);
            assert!(!missing_use.qualified_external(
                GeneralTargetChannel::General(2),
                &ManagedSymbol::Quantity(binding.symbols.error().ok_or("error")?.clone()),
                0,
            )?);
            let arithmetic = ArithmeticContext::new()?;
            let envelopes = [NumericalInputEnvelope {
                domain: Enclosure::new(0.0 as $float, 1.0 as $float)?,
                diameter: 0.01 as $float,
            }];
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 10_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let law = heap
                .prepare_retained_sincos(
                    &owner,
                    &original,
                    support.clone(),
                    SincosPreparationSpec::$variant {
                        pi_goals: &[$goal],
                        semantic: Rc::clone(&semantic),
                        bindings: std::slice::from_ref(&binding),
                        envelopes: &envelopes,
                        max_degree: 12,
                        sine_target: Some(1.0 as $float),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )
                .map_err(|error| format!("published law: {error:?}"))?;
            let live_law = heap
                .prepare_retained_sincos(
                    &owner,
                    &original,
                    support,
                    SincosPreparationSpec::$live_variant {
                        pi_goals: &[$goal],
                        semantic: live_semantic,
                        bindings: std::slice::from_ref(&live_binding),
                        selections: &live_selection,
                        max_degree: 12,
                        sine_target: Some(1.0 as $float),
                        cosine_target: None,
                    },
                    &mut pi_budget,
                    &arithmetic,
                    &mut account,
                )
                .map_err(|error| format!("live law: {error:?}"))?;
            let live_operation =
                PreparedSincosOperation::new(&live_law, Rc::clone(&original), &mut account.ledger)?;
            let operation =
                PreparedSincosOperation::new(&law, Rc::clone(&original), &mut account.ledger)?;
            let member = MemberRequest::new(
                law,
                operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 1,
                }],
            )?;
            let mut semantic_budget = Budget::new(limits())?;
            let mut selected = Vec::new();
            let mut channels = Vec::new();
            for symbol in [
                binding.symbols.value(),
                binding.symbols.error().ok_or("error")?,
            ] {
                let parameter = ParameterSymbol::declare(
                    [1, 1],
                    vec![ParameterEntry::value(ParameterTarget::new(
                        symbol.clone(),
                        0,
                    )?)],
                    &mut semantic_budget,
                )?;
                let selected_symbol = ManagedSymbol::Parameter(parameter);
                channels.push(ManagedChannel::new(
                    selected_symbol.clone(),
                    ManagedRole::Parameter,
                    vec![vec![ManagedTarget::External {
                        symbol: ManagedSymbol::Quantity(symbol.clone()),
                        entry: 0,
                    }]],
                ));
                selected.push(selected_symbol);
            }
            for _ in 0..3 {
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
                .collect::<Result<Vec<_>, LoanError>>()?;
            let request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(membership),
                selected,
                geometry,
                vec![true; 5],
                vec![GeneralInputUse::General(source_pin)],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                ],
            )
            .with_sincos(member);
            let mut request = request;
            let groups_before = heap
                .loans
                .groups
                .iter()
                .filter(|group| group.is_some())
                .count();
            let prior = std::mem::replace(
                &mut request.external[0],
                GeneralInputUse::General(foreign_pin),
            );
            let GeneralLoanRequest::Refused(LoanError::ForeignAccount, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("foreign pin was admitted".into());
            };
            assert!(request.sincos.is_some());
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before
            );
            let foreign = std::mem::replace(&mut request.external[0], prior);
            drop(foreign);
            let prior = std::mem::replace(
                &mut request.external[0],
                GeneralInputUse::General(other_pin),
            );
            let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("substituted pin was admitted".into());
            };
            assert!(request.sincos.is_some());
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before
            );
            let other = std::mem::replace(&mut request.external[0], prior);
            drop(other);
            let member = request.sincos.as_mut().ok_or("member request")?;
            let published_law = std::mem::replace(&mut member.law, live_law);
            let published_operation = std::mem::replace(&mut member.operation, live_operation);
            let GeneralLoanRequest::Refused(LoanError::UnsupportedContract, mut request) =
                heap.request_general_loan(request, &mut account)
            else {
                return Err("live map was admitted".into());
            };
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before
            );
            let member = request.sincos.as_mut().ok_or("member request")?;
            let live_law = std::mem::replace(&mut member.law, published_law);
            let _live_operation = std::mem::replace(&mut member.operation, published_operation);
            heap.release_retained_sincos(live_law, &mut account)
                .map_err(|(error, _)| error)?;
            let missing_law = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let missing_operation = PreparedSincosOperation::new(
                &missing_law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            let missing_member = MemberRequest::new(
                missing_law,
                missing_operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 1,
                }],
            )?;
            let missing_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(
                    request.selected.clone(),
                    request.declaration.inventory().clone(),
                ),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let missing_geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let missing_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(missing_membership),
                request.selected.clone(),
                missing_geometry,
                vec![true; 5],
                vec![missing_use],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                ],
            )
            .with_sincos(missing_member);
            let before_missing = account.ledger.usage().work;
            let missing_loan = match heap.request_general_loan(missing_request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => {
                    return Err(format!("missing companion admission: {cause:?}").into());
                }
            };
            let missing_delta = account.ledger.usage().work - before_missing;
            assert!(matches!(
                heap.cancel_general_loan(missing_loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_),
            ));
            let reordered_law = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let reordered_operation = PreparedSincosOperation::new(
                &reordered_law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            let reordered_member = MemberRequest::new(
                reordered_law,
                reordered_operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 1,
                    error_incidence: 0,
                }],
            )?;
            let mut reordered_channels = request.declaration.inventory().channels().to_vec();
            reordered_channels.swap(0, 1);
            let reordered_inventory =
                ManagedInventory::check(reordered_channels, &mut semantic_budget)?;
            let mut reordered_selected = request.selected.clone();
            reordered_selected.swap(0, 1);
            let reordered_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(reordered_selected.clone(), reordered_inventory),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let reordered_geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let reordered_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(reordered_membership),
                reordered_selected,
                reordered_geometry,
                vec![true; 5],
                vec![GeneralInputUse::General(reordered_pin)],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                ],
            )
            .with_sincos(reordered_member);
            let reordered_loan = match heap.request_general_loan(reordered_request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => {
                    return Err(format!("reordered incidence: {cause:?}").into());
                }
            };
            assert!(matches!(
                heap.cancel_general_loan(reordered_loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_),
            ));
            let (unrelated, _, _, _) = source(&owner, &original, true)?;
            let _unrelated_pin = pin::<$float>(&mut heap, &mut account, &unrelated.symbols, true)?;
            let short_law = heap.retain_retained_sincos(
                &request.sincos.as_ref().ok_or("member request")?.law,
                &mut account,
            )?;
            let short_operation = PreparedSincosOperation::new(
                &short_law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            let short_member = MemberRequest::new(
                short_law,
                short_operation,
                1,
                1,
                1,
                1,
                0,
                vec![PublishedNumericalLeaf {
                    value_incidence: 0,
                    error_incidence: 1,
                }],
            )?;
            let short_membership = match heap.prepare_managed_membership(
                ManagedMembershipRequest::new(
                    request.selected.clone(),
                    request.declaration.inventory().clone(),
                ),
                &mut account,
            ) {
                ManagedMembershipOutcome::Prepared(membership) => membership,
                ManagedMembershipOutcome::Refused(cause, _) => return Err(cause.into()),
            };
            let short_geometry = (0..5)
                .map(|_| {
                    Ok(GeneralChannelGeometry::new(
                        axis,
                        Layout::contiguous(Extent::new(1, 1)?)?,
                        GeneralScalarFormat::$format,
                    ))
                })
                .collect::<Result<Vec<_>, LoanError>>()?;
            let short_request = GeneralNativeRequest::new(
                GeneralTileDeclaration::from_membership(short_membership),
                request.selected.clone(),
                short_geometry,
                vec![true; 5],
                vec![GeneralInputUse::General(short_pin)],
                vec![
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(0)),
                    ExternalPinSelection::new(0, GeneralTargetChannel::General(2)),
                ],
            )
            .with_sincos(short_member);
            let before = account.ledger.usage().work;
            let loan = match heap.request_general_loan(request, &mut account) {
                GeneralLoanRequest::Granted(loan) => loan,
                GeneralLoanRequest::Refused(cause, _) => return Err(cause.into()),
            };
            let delta = account.ledger.usage().work - before;
            assert_eq!(delta, 419);
            assert_eq!(delta, missing_delta);
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_),
            ));
            let groups_before_short = heap
                .loans
                .groups
                .iter()
                .filter(|group| group.is_some())
                .count();
            let remaining = account.ledger.limits().work - account.ledger.usage().work;
            account.ledger.work(
                remaining - 418,
                Location::new("published admission one below"),
            )?;
            let prior_work = account.ledger.usage().work;
            let GeneralLoanRequest::Refused(LoanError::Budget(fault), returned) =
                heap.request_general_loan(short_request, &mut account)
            else {
                return Err("one-below published admission succeeded".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert!(returned.sincos.is_some());
            assert_eq!(returned.external.len(), 1);
            assert_eq!(
                heap.loans
                    .groups
                    .iter()
                    .filter(|group| group.is_some())
                    .count(),
                groups_before_short
            );
            assert_eq!(account.ledger.usage().work - prior_work, 405);
        }};
    }
    run!(f32, Published32, Composite32, Binary32, 0.000_000_3_f32);
    run!(f64, Published64, Composite64, Binary64, 5e-16_f64);
    Ok(())
}
/// Fresh roles share one receiver and retain the exact original target.
/// ´test:unit:sincos-named-point-receiver´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the receiver control checks construction and all resource boundaries together"
)]
fn sincos_named_point_receiver() -> TestResult {
    let (owner, original, _) = original()?;
    let (binding, source, _, _) = source(&owner, &original, true)?;
    let sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut Budget::new(limits())?,
    )?);
    let bindings = [binding];
    let functions = [Rc::clone(&sine)];
    let mut budget = Budget::new(limits())?;
    let point = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut budget,
    )?;
    assert_eq!(budget.usage().work, 15_804);
    assert_eq!(point.retained_bytes(), 8_428);
    assert_eq!(point.outputs().len(), 5);
    for (symbol, role) in point.outputs().iter().zip([
        NamedPointRole::Center,
        NamedPointRole::Total,
        NamedPointRole::Error,
        NamedPointRole::Lower,
        NamedPointRole::Upper,
    ]) {
        let target = symbol
            .named_point_target()
            .ok_or("missing named-point target")?;
        assert_eq!(target.role(), role);
        assert_eq!(target.function(), 0);
        assert_eq!(target.entries(), &[(0, 0)]);
        assert_eq!(target.source_leaves(), &[0]);
        assert!(target.same_origin(&point));
        assert!(symbol.shares_graph(&point.outputs()[0]));
    }
    assert_eq!(point.outputs()[1].target(), Some(point.outputs()[0].node()));
    assert_eq!(point.outputs()[2].target(), Some(point.outputs()[0].node()));
    for (index, left) in point.outputs().iter().enumerate() {
        for right in &point.outputs()[..index] {
            assert_ne!(left.node(), right.node());
        }
    }
    let cosine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Cosine, &original),
        &mut Budget::new(limits())?,
    )?);
    let pair = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(point.source()),
        &original,
        &bindings,
        &[Rc::clone(&sine), Rc::clone(&cosine)],
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(limits())?,
    )?;
    assert_eq!(pair.outputs().len(), 10);
    for (index, left) in pair.outputs().iter().enumerate() {
        for right in &pair.outputs()[..index] {
            assert_ne!(left.node(), right.node());
        }
    }
    assert!(matches!(
        CheckedSincosNamedPoint::new(
            &owner,
            Rc::clone(point.source()),
            &original,
            &bindings,
            &[Rc::clone(&cosine), Rc::clone(&sine)],
            [1, 1],
            &[(0, 0)],
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    // This fixture's angle input cannot form a checked arctangent lowering.
    assert!(matches!(
        CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Arctangent, &original),
            &mut Budget::new(limits())?,
        ),
        Err(nrz_bindings::TrigLoweringError::KindMismatch)
    ));
    for (shape, entries) in [
        ([0, 1], vec![(0, 0)]),
        ([1, 2], vec![(0, 0)]),
        ([2, 1], vec![(0, 0)]),
        ([1, 1], vec![(0, 1)]),
        ([1, 1], vec![(0, 0), (0, 0)]),
    ] {
        assert!(matches!(
            CheckedSincosNamedPoint::new(
                &owner,
                Rc::clone(&source),
                &original,
                &bindings,
                &functions,
                shape,
                &entries,
                &mut Budget::new(limits())?,
            ),
            Err(NamedPointError::Correspondence)
        ));
    }
    let mut short_work = limits();
    short_work.work = 15_803;
    let error = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(&source),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(short_work)?,
    )
    .err()
    .ok_or("one-below Work accepted")?;
    assert!(
        matches!(&error, NamedPointError::Admission(nrz_bindings::AdmissionError::Algebra(fault))
        if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, limit: 15_803, needed: 15_804, .. })),
        "{error:?}"
    );
    let mut short_bytes = limits();
    short_bytes.output_bytes = 8_427;
    let error = CheckedSincosNamedPoint::new(
        &owner,
        source,
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(short_bytes)?,
    )
    .err()
    .ok_or("one-below output bytes accepted")?;
    assert!(
        matches!(error, NamedPointError::Algebra(fault) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::OutputBytes, .. }))
    );
    let another = CheckedSincosNamedPoint::new(
        &owner,
        Rc::clone(point.source()),
        &original,
        &bindings,
        &functions,
        [1, 1],
        &[(0, 0)],
        &mut Budget::new(limits())?,
    )?;
    assert!(!point.outputs()[0].shares_graph(&another.outputs()[0]));
    assert!(
        !point.outputs()[0]
            .named_point_target()
            .ok_or("missing target")?
            .same_origin(&another)
    );
    assert!(matches!(
        point.check_expected(&owner, &original, point.source(), &functions, &[(0, 1)]),
        Err(NamedPointError::Correspondence)
    ));
    let (foreign, foreign_original, _) = super::original()?;
    assert!(matches!(
        CheckedSincosNamedPoint::new(
            &foreign,
            Rc::clone(point.source()),
            &foreign_original,
            &bindings,
            &functions,
            [1, 1],
            &[(0, 0)],
            &mut Budget::new(limits())?,
        ),
        Err(NamedPointError::Correspondence)
    ));
    Ok(())
}
