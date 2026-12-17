// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed published uses supply original external target identity and immutable coverage.

use super::{TestResult, fixture, granted};
use crate::Coverage;
use crate::loan::{
    BundlePin, GeneralInputUse, GeneralLoanRequest, GeneralNativeRequest, GeneralTileDeclaration,
    HandbackOutcome, HostChannel, HostTileDeclaration, LoanError, ManagedMembershipOutcome,
    ManagedMembershipRequest,
    lifecycle::publication::closure::{
        ExternalPinSelection, ForwardIncidence, authenticated_external_coverage,
    },
    reader::RecordPin,
    registry::{GeneralExternalUse, GeneralTargetChannel},
};
use nrz_bindings::{
    BindingSymbols, Budget, Descriptor, LcWaveformBinding, Limits, ManagedChannel,
    ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget, ParameterEntry, ParameterSymbol,
    ParameterTarget,
};
use nrz_scalar::Scalar;

fn qualified_fixed_target<P: Scalar + From<f32> + 'static>() -> TestResult {
    let (mut heap, mut account, declaration) =
        fixture::<P>(2, 1, [false, false], Limits::default())?;
    let original = declaration.symbols.value().clone();
    let mut loan = granted(heap.request_loan(declaration, &mut account))?;
    loan.write_cell(HostChannel::Center, 0, &[P::from(1.0_f32)], &mut account)?;
    let published = match heap.handback(loan, &mut account) {
        HandbackOutcome::Published(published, _) => published,
        other => return Err(format!("fixed source handback: {other:?}").into()),
    };
    let pin = RecordPin::from_typed(published.into_pin());
    drop(heap);
    let target = ManagedSymbol::Quantity(original.clone());
    assert!(pin.qualified_external(HostChannel::Center, &target, 0)?);
    assert!(!pin.qualified_external(HostChannel::Center, &target, 1)?);
    assert!(matches!(
        pin.qualified_external(HostChannel::Total, &target, 0),
        Err(LoanError::TargetMismatch)
    ));
    let foreign = BindingSymbols::declare(
        &Descriptor::ratio(),
        [2, 1],
        [false, false],
        &mut Budget::new(Limits::default())?,
    )?;
    assert!(matches!(
        pin.qualified_external(
            HostChannel::Center,
            &ManagedSymbol::Quantity(foreign.value().clone()),
            0
        ),
        Err(LoanError::TargetMismatch)
    ));
    assert!(matches!(
        pin.qualified_external(HostChannel::Center, &target, 2),
        Err(LoanError::TargetMismatch)
    ));
    let parameter = ParameterSymbol::declare(
        [1, 1],
        vec![ParameterEntry::value(ParameterTarget::new(original, 0)?)],
        &mut Budget::new(Limits::default())?,
    )?;
    let inventory = ManagedInventory::check(
        vec![ManagedChannel::new(
            ManagedSymbol::Parameter(parameter),
            ManagedRole::Parameter,
            vec![vec![ManagedTarget::External {
                symbol: target,
                entry: 0,
            }]],
        )],
        &mut Budget::new(Limits::default())?,
    )?;
    let (_, sources) =
        ForwardIncidence::from_inventory(&inventory, &mut Budget::new(Limits::default())?)?;
    let selection = [ExternalPinSelection {
        use_ordinal: 0,
        channel: GeneralTargetChannel::Fixed(HostChannel::Center),
    }];
    let uses = [GeneralExternalUse::Fixed(pin)];
    let mut coverage = [false];
    authenticated_external_coverage(&inventory, &sources, &uses, &selection, &mut coverage)?;
    assert_eq!(coverage, [true]);
    assert!(matches!(
        authenticated_external_coverage(&inventory, &sources, &uses, &selection, &mut []),
        Err(LoanError::LayoutMismatch)
    ));
    assert!(matches!(
        authenticated_external_coverage(
            &inventory,
            &sources,
            &uses,
            &[ExternalPinSelection {
                use_ordinal: 1,
                channel: GeneralTargetChannel::Fixed(HostChannel::Center),
            }],
            &mut coverage,
        ),
        Err(LoanError::TargetMismatch)
    ));
    Ok(())
}

/// A fixed external target binds its exact symbol, selected cell and historical use.
/// ´test:unit:loan-general-external-fixed-qualified-coverage´
#[test]
fn general_external_fixed_qualified_coverage() -> TestResult {
    qualified_fixed_target::<f32>()?;
    qualified_fixed_target::<f64>()
}

fn returned_external_use<P: Scalar + From<f32> + 'static>(
    wrap: fn(BundlePin<P>) -> GeneralInputUse,
) -> TestResult {
    let (mut heap, mut account, declaration) =
        fixture::<P>(1, 1, [false, false], Limits::default())?;
    let mut loan = granted(heap.request_loan(declaration, &mut account))?;
    loan.write_cell(HostChannel::Center, 0, &[P::from(1.0_f32)], &mut account)?;
    let pin = match heap.handback(loan, &mut account) {
        HandbackOutcome::Published(tile, _) => tile.into_pin(),
        other => return Err(format!("fixed source handback: {other:?}").into()),
    };
    let inventory = ManagedInventory::check(Vec::new(), &mut Budget::new(Limits::default())?)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(Vec::new(), inventory),
        &mut account,
    ) {
        ManagedMembershipOutcome::Prepared(membership) => membership,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let request = GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        Vec::new(),
        Vec::new(),
        vec![true],
        vec![wrap(pin)],
        Vec::new(),
    );
    let returned = match heap.request_general_loan(request, &mut account) {
        GeneralLoanRequest::Refused(LoanError::LayoutMismatch, returned) => returned,
        other => return Err(format!("request refusal: {other:?}").into()),
    };
    assert_eq!(returned.external.len(), 1);
    let mut returned = returned;
    returned.roots.clear();
    let admitted = match heap.request_general_loan(returned, &mut account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    assert!(matches!(
        heap.cancel_general_loan(admitted, &mut account),
        crate::loan::GeneralCancelOutcome::Cancelled(_)
    ));
    Ok(())
}

/// A refused request returns its original fixed pin in both scalar formats.
/// ´test:unit:loan-general-refused-external-use´
#[test]
fn general_refused_external_use() -> TestResult {
    returned_external_use::<f32>(GeneralInputUse::Fixed32)?;
    returned_external_use::<f64>(GeneralInputUse::Fixed64)
}

#[expect(
    clippy::too_many_lines,
    reason = "one published fixture checks each selection substitution"
)]
fn published_numerical_selection<P: Scalar + From<f32> + 'static>(
    wrap: fn(BundlePin<P>) -> GeneralInputUse,
) -> TestResult {
    use crate::{PreparedPublishedNumericalInput, PublishedNumericalLeaf};
    let (mut heap, mut account, declaration) = fixture::<P>(1, 1, [true, true], Limits::default())?;
    let symbols = declaration.symbols().clone();
    let mut loan = granted(heap.request_loan(declaration, &mut account))?;
    for (channel, value) in [
        (HostChannel::Center, P::ONE),
        (HostChannel::Total, P::ONE),
        (HostChannel::Error, P::ZERO),
    ] {
        loan.write_cell(channel, 0, &[value], &mut account)?;
    }
    let pin = match heap.handback(loan, &mut account) {
        HandbackOutcome::Published(tile, _) => tile.into_pin(),
        other => return Err(format!("source handback: {other:?}").into()),
    };
    let mut semantic = Budget::new(Limits::default())?;
    let other_symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], &mut semantic)?;
    let other_symbol_copy = other_symbols.clone();
    let other_axis = heap.create_cell_axis(1, &mut semantic)?;
    let other_declaration = HostTileDeclaration::<P>::check(
        other_symbols,
        other_axis,
        Coverage::RepresentedInputs,
        &mut account,
    )?;
    let mut other_loan = granted(heap.request_loan(other_declaration, &mut account))?;
    for (channel, value) in [
        (HostChannel::Center, P::ONE),
        (HostChannel::Total, P::ONE),
        (HostChannel::Error, P::ZERO),
    ] {
        other_loan.write_cell(channel, 0, &[value], &mut account)?;
    }
    let other_pin = match heap.handback(other_loan, &mut account) {
        HandbackOutcome::Published(tile, _) => tile.into_pin(),
        other => return Err(format!("other source handback: {other:?}").into()),
    };
    let mut foreign_account = crate::ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let foreign_axis = heap.create_cell_axis(1, &mut semantic)?;
    let foreign_declaration = HostTileDeclaration::<P>::check(
        symbols.clone(),
        foreign_axis,
        Coverage::RepresentedInputs,
        &mut foreign_account,
    )?;
    let mut foreign_loan = granted(heap.request_loan(foreign_declaration, &mut foreign_account))?;
    for (channel, value) in [
        (HostChannel::Center, P::ONE),
        (HostChannel::Total, P::ONE),
        (HostChannel::Error, P::ZERO),
    ] {
        foreign_loan.write_cell(channel, 0, &[value], &mut foreign_account)?;
    }
    let foreign_pin = match heap.handback(foreign_loan, &mut foreign_account) {
        HandbackOutcome::Published(tile, _) => tile.into_pin(),
        other => return Err(format!("foreign source handback: {other:?}").into()),
    };
    let value = symbols.value().clone();
    let error = symbols.error().ok_or("source error")?.clone();
    let mut channels = Vec::new();
    for symbol in [value, error] {
        let parameter = ParameterSymbol::declare(
            [1, 1],
            vec![ParameterEntry::value(ParameterTarget::new(
                symbol.clone(),
                0,
            )?)],
            &mut semantic,
        )?;
        channels.push(ManagedChannel::new(
            ManagedSymbol::Parameter(parameter),
            ManagedRole::Parameter,
            vec![vec![ManagedTarget::External {
                symbol: ManagedSymbol::Quantity(symbol),
                entry: 0,
            }]],
        ));
    }
    let inventory = ManagedInventory::check(channels, &mut semantic)?;
    let (_, sources) = ForwardIncidence::from_inventory(&inventory, &mut semantic)?;
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: None,
        original_key: Some("x".into()),
        conversion: Descriptor::ratio().conversion_to(&Descriptor::ratio())?,
    };
    let mapped = [PublishedNumericalLeaf {
        value_incidence: 0,
        error_incidence: 1,
    }];
    let uses = [wrap(pin), wrap(foreign_pin)];
    let selected_uses = &uses[..1];
    let other_uses = [wrap(other_pin)];
    let correct = [
        ExternalPinSelection::new(0, GeneralTargetChannel::Fixed(HostChannel::Center)),
        ExternalPinSelection::new(0, GeneralTargetChannel::Fixed(HostChannel::Error)),
    ];
    let mut exact = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    })?;
    PreparedPublishedNumericalInput::<P>::authenticate_selections(
        std::slice::from_ref(&binding),
        &mapped,
        &inventory,
        &sources,
        selected_uses,
        &correct,
        account.identity,
        &mut exact,
    )?;
    assert_eq!(exact.usage().work, 3);
    let repeated_bindings = [binding.clone(), binding.clone()];
    let repeated_map = [mapped[0], mapped[0]];
    let mut repeated = Budget::new(Limits {
        work: 5,
        ..Limits::default()
    })?;
    PreparedPublishedNumericalInput::<P>::authenticate_selections(
        &repeated_bindings,
        &repeated_map,
        &inventory,
        &sources,
        selected_uses,
        &correct,
        account.identity,
        &mut repeated,
    )?;
    assert_eq!(repeated.usage().work, 5);
    let mut repeated_short = Budget::new(Limits {
        work: 4,
        ..Limits::default()
    })?;
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            &repeated_bindings,
            &repeated_map,
            &inventory,
            &sources,
            selected_uses,
            &correct,
            account.identity,
            &mut repeated_short,
        ),
        Err(LoanError::Budget(_))
    ));
    assert_eq!(repeated_short.usage().work, 0);
    let mut short = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &correct,
            account.identity,
            &mut short,
        ),
        Err(LoanError::Budget(_))
    ));
    assert_eq!(short.usage().work, 0);
    let wrong = [
        correct[0],
        ExternalPinSelection::new(0, GeneralTargetChannel::Fixed(HostChannel::Center)),
    ];
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &wrong,
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::TargetMismatch)
    ));
    let wrong = [
        ExternalPinSelection::new(1, GeneralTargetChannel::Fixed(HostChannel::Center)),
        correct[1],
    ];
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &wrong,
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::TargetMismatch)
    ));
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            &other_uses,
            &correct,
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::TargetMismatch)
    ));
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            &uses,
            &correct,
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::ForeignAccount)
    ));
    let mut wrong_binding = binding.clone();
    wrong_binding.selection = 1;
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&wrong_binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &correct,
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::TargetMismatch)
    ));
    let mut wrong_binding = binding.clone();
    wrong_binding.symbols = other_symbol_copy.clone();
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&wrong_binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &correct,
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::TargetMismatch)
    ));
    let wrong_format = if std::mem::size_of::<P>() == 4 {
        PreparedPublishedNumericalInput::<f64>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &correct,
            account.identity,
            &mut semantic,
        )
    } else {
        PreparedPublishedNumericalInput::<f32>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            selected_uses,
            &correct,
            account.identity,
            &mut semantic,
        )
    };
    assert!(matches!(wrong_format, Err(LoanError::LayoutMismatch)));
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &mapped,
            &inventory,
            &sources,
            &uses,
            &correct,
            account.identity + 1,
            &mut semantic,
        ),
        Err(LoanError::ForeignAccount)
    ));
    let unrelated_error = other_symbol_copy.error().ok_or("other error")?.clone();
    let mut unrelated_channels = Vec::new();
    for symbol in [
        binding.symbols.value().clone(),
        binding.symbols.error().ok_or("source error")?.clone(),
        unrelated_error,
    ] {
        let parameter = ParameterSymbol::declare(
            [1, 1],
            vec![ParameterEntry::value(ParameterTarget::new(
                symbol.clone(),
                0,
            )?)],
            &mut semantic,
        )?;
        unrelated_channels.push(ManagedChannel::new(
            ManagedSymbol::Parameter(parameter),
            ManagedRole::Parameter,
            vec![vec![ManagedTarget::External {
                symbol: ManagedSymbol::Quantity(symbol),
                entry: 0,
            }]],
        ));
    }
    let unrelated_inventory = ManagedInventory::check(unrelated_channels, &mut semantic)?;
    let (_, unrelated_sources) =
        ForwardIncidence::from_inventory(&unrelated_inventory, &mut semantic)?;
    let [source_use, _foreign_use] = uses;
    let [other_use] = other_uses;
    assert!(matches!(
        PreparedPublishedNumericalInput::<P>::authenticate_selections(
            std::slice::from_ref(&binding),
            &[PublishedNumericalLeaf {
                value_incidence: 0,
                error_incidence: 2,
            }],
            &unrelated_inventory,
            &unrelated_sources,
            &[source_use, other_use],
            &[
                correct[0],
                correct[1],
                ExternalPinSelection::new(1, GeneralTargetChannel::Fixed(HostChannel::Error)),
            ],
            account.identity,
            &mut semantic,
        ),
        Err(LoanError::TargetMismatch)
    ));
    Ok(())
}

/// Published value and error incidences bind one historical version in both formats.
/// ´test:unit:loan-published-numerical-selections´
#[test]
fn loan_published_numerical_selections() -> TestResult {
    published_numerical_selection::<f32>(GeneralInputUse::Fixed32)?;
    published_numerical_selection::<f64>(GeneralInputUse::Fixed64)
}
