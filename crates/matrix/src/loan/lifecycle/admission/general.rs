// SPDX-License-Identifier: AGPL-3.0-only
//! General admission authenticates original membership and external coverage before reservation.

use super::super::publication::closure::{
    ExternalPinSelection, ExternalSource, ForwardIncidence, authenticated_external_coverage,
    inventory_counts,
};
use crate::{
    Heap,
    loan::{
        ExecutionAccount, GeneralTileDeclaration, LoanError, declaration::GeneralChannelGeometry,
        registry::GeneralExternalUse,
    },
};
use nrz_bindings::{ManagedSymbol, readings::algebra::Location};

const AT: Location = Location::new("general loan native preflight");

/// Authenticated incidence has no native occupation and can be discarded on refusal.
#[derive(Debug)]
pub(in crate::loan) struct Checked {
    /// Contiguous channel-cell rows and reserved closure scratch.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "native admission retains these rows")
    )]
    pub(in crate::loan) rows: ForwardIncidence,
    /// Ordered coordinates used to derive pinned coverage exactly once.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "native admission retains these targets")
    )]
    pub(in crate::loan) sources: Vec<ExternalSource>,
}

/// Pay request-sized metadata before comparing membership, then authenticate pinned targets.
/// The supplied private coverage slice must have one position per external occurrence.
/// # Errors
/// Refuses foreign or changed membership, geometry, target, Work or staged bytes before slots.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "native general admission calls this preflight")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the native request keeps symbols, geometry and pinned coverage distinct"
)]
pub(in crate::loan) fn check(
    heap: &Heap,
    declaration: &GeneralTileDeclaration,
    selected: &[ManagedSymbol],
    geometry: &[GeneralChannelGeometry],
    uses: &[GeneralExternalUse],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
    account: &mut ExecutionAccount,
) -> Result<Checked, LoanError> {
    let counts = account.ledger.with_work_phase(
        crate::loan::FAMILY,
        "general native metadata",
        |budget| {
            budget.work(1, AT)?;
            let counts = inventory_counts(declaration.inventory())?;
            let [vertices, entries, incidences, external] = counts;
            let visits = declaration
                .inventory()
                .channels()
                .len()
                .checked_add(entries)
                .and_then(|total| total.checked_add(vertices))
                .and_then(|total| total.checked_add(incidences))
                .and_then(|total| total.checked_add(external))
                .ok_or(LoanError::CountOverflow)?;
            budget.work(
                u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
                AT,
            )?;
            Ok::<[usize; 4], LoanError>(counts)
        },
    )?;
    declaration.authenticate_geometry(heap, account, selected, geometry)?;
    let (rows, sources) =
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general native rows", |budget| {
                ForwardIncidence::from_inventory_prepaid(declaration.inventory(), counts, budget)
            })?;
    authenticated_external_coverage(
        declaration.inventory(),
        &sources,
        uses,
        selections,
        coverage,
    )?;
    Ok(Checked { rows, sources })
}
