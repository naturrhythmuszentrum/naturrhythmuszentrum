// SPDX-License-Identifier: AGPL-3.0-only
//! Fixed published uses supply original external target identity and immutable coverage.

use super::{TestResult, fixture, granted};
use crate::loan::{
    BundlePin, GeneralInputUse, GeneralLoanRequest, GeneralNativeRequest, GeneralTileDeclaration,
    HandbackOutcome, HostChannel, LoanError, ManagedMembershipOutcome, ManagedMembershipRequest,
    lifecycle::publication::closure::{
        ExternalPinSelection, ForwardIncidence, authenticated_external_coverage,
    },
    reader::RecordPin,
    registry::{GeneralExternalUse, GeneralTargetChannel},
};
use nrz_bindings::{
    BindingSymbols, Budget, Descriptor, Limits, ManagedChannel, ManagedInventory, ManagedRole,
    ManagedSymbol, ManagedTarget, ParameterEntry, ParameterSymbol, ParameterTarget,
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
