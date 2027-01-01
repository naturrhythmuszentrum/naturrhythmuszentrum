// SPDX-License-Identifier: AGPL-3.0-only
//! One immutable checked sine/cosine graph is held by separately funded uses.

mod admission;
pub(in crate::loan) mod critical_image;
mod operation;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "masked traversal follows the admitted payload")
)]
pub(in crate::loan) mod payload;
mod retention;
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "masked admission will prepay these bounded stages"
    )
)]
pub(in crate::loan) mod stages;
#[cfg(test)]
mod tests;

use super::{
    LoanError,
    registry::{CleanupReceipt, Token},
};
use crate::{
    NumericalInputEnvelope, PreparedTrigAllocation, PreparedTrigFailure, PublishedNumericalLeaf,
    TrigSourceRow, ValueBinding,
};
use nrz_bindings::readings::algebra::{CriticalRows, WaveformSupport};
use nrz_bindings::{CheckedDeclarations, CheckedNumericalInputSources, LcWaveformBinding};
use nrz_scalar::{
    ArithmeticContext, Enclosure, Scalar, SincosCriticalGuard, SincosFailure, SincosInputStratum,
    SincosOutput,
};
use std::rc::Rc;

pub use operation::{PreparedSincosOperation, SincosEndpointPair};
pub(crate) use payload::SincosPublishedDependency;

/// Authenticate the sealed singleton member before general publication moves it.
/// # Errors
/// Refuses any other member form, changed historical source, incomplete role or
/// uncoupled result while returning the original loan to its caller.
#[expect(
    clippy::too_many_arguments,
    reason = "the validator borrows the existing general owner without copying it"
)]
pub(in crate::loan) fn validate_named_point_publication(
    payload: &payload::RetainedPayload,
    external: &[super::GeneralExternalUse],
    inventory: &nrz_bindings::ManagedInventory,
    selected: &[nrz_bindings::ManagedSymbol],
    account: u64,
    demanded: bool,
    ready: bool,
    components_complete: bool,
    budget: &mut nrz_bindings::Budget,
) -> Result<(), LoanError> {
    let records = payload
        .records
        .try_borrow()
        .map_err(|_| LoanError::WrongLoan)?;
    match &*records {
        payload::NativeRecords::Isolation32(_) | payload::NativeRecords::Isolation64(_) => {
            return payload.law.require_empty();
        }
        payload::NativeRecords::Entry32(tile) => {
            return validate_entry_publication(
                tile, external, inventory, selected, account, budget,
            );
        }
        payload::NativeRecords::Entry64(tile) => {
            return validate_entry_publication(
                tile, external, inventory, selected, account, budget,
            );
        }
        payload::NativeRecords::Binary32(_) | payload::NativeRecords::Binary64(_) => {}
        payload::NativeRecords::Phase32(_) | payload::NativeRecords::Phase64(_) => {
            return Err(LoanError::WrongLoan);
        }
    }
    drop(records);
    let operation = payload.operation.as_ref().ok_or(LoanError::WrongLoan)?;
    if operation.named_point().is_none() && operation.interval().is_none() {
        return Err(LoanError::UnsupportedContract);
    }
    if !demanded || !ready || !components_complete {
        return Err(LoanError::CoverageMismatch);
    }
    let attachment = payload.law.sincos()?;
    attachment.validate()?;
    let law = attachment.law();
    operation.authenticate(law, budget)?;
    operation.authenticate_named_point(inventory, selected, budget)?;
    if !law.recheck_dependencies(&payload.dependencies, external, account, budget)? {
        return Err(LoanError::CoverageMismatch);
    }
    let records = payload
        .records
        .try_borrow()
        .map_err(|_| LoanError::WrongLoan)?;
    let expected_points = if operation.interval().is_some() {
        payload::PointRecord::interval(payload.dependencies.len())
    } else {
        payload::PointRecord::named(payload.dependencies.len())
    };
    let completed = match &*records {
        payload::NativeRecords::Binary32(records) => {
            records.outcomes.first() == Some(&payload::CellOutcome::Completed)
                && records
                    .points
                    .iter()
                    .zip(expected_points)
                    .all(|(point, expected)| point.matches_selection(&expected))
        }
        payload::NativeRecords::Binary64(records) => {
            records.outcomes.first() == Some(&payload::CellOutcome::Completed)
                && records
                    .points
                    .iter()
                    .zip(expected_points)
                    .all(|(point, expected)| point.matches_selection(&expected))
        }
        payload::NativeRecords::Entry32(_)
        | payload::NativeRecords::Entry64(_)
        | payload::NativeRecords::Phase32(_)
        | payload::NativeRecords::Isolation32(_)
        | payload::NativeRecords::Isolation64(_)
        | payload::NativeRecords::Phase64(_) => false,
    };
    if !completed {
        return Err(LoanError::CoverageMismatch);
    }
    Ok(())
}

/// Recheck every sealed tile association and terminal cell before publication.
/// # Errors
/// Refuses a substituted declaration, source, funded law or incomplete cell.
#[expect(
    clippy::too_many_lines,
    reason = "one publication pass authenticates the sealed declaration and all retained rows"
)]
fn validate_entry_publication<P: Scalar + 'static>(
    tile: &payload::EntryTileRetained<P>,
    external: &[super::GeneralExternalUse],
    inventory: &nrz_bindings::ManagedInventory,
    selected: &[nrz_bindings::ManagedSymbol],
    account: u64,
    budget: &mut nrz_bindings::Budget,
) -> Result<(), LoanError> {
    use nrz_bindings::{ManagedRole, ManagedSymbol, NamedPointRole};
    let entries = &tile.records.entries;
    let [cells, components] = entries.shape();
    let cells = usize::try_from(cells).map_err(|_| LoanError::CountOverflow)?;
    let components = usize::try_from(components).map_err(|_| LoanError::CountOverflow)?;
    let logical = cells
        .checked_mul(components)
        .ok_or(LoanError::CountOverflow)?;
    if !Rc::ptr_eq(tile.point.input(), entries)
        || tile.records.rows.len() != logical.checked_add(1).ok_or(LoanError::CountOverflow)?
        || tile.native.outcomes.len() != cells
        || tile.operations.len() != tile.laws.len()
        || selected.len() != tile.point.outputs().len()
        || inventory.channels().len() != selected.len()
    {
        return Err(LoanError::LayoutMismatch);
    }
    let visits = external
        .len()
        .checked_add(
            tile.records
                .dependencies
                .len()
                .checked_mul(2)
                .ok_or(LoanError::CountOverflow)?,
        )
        .and_then(|n| n.checked_add(logical))
        .and_then(|n| n.checked_add(selected.len()))
        .ok_or(LoanError::CountOverflow)?;
    budget.work(
        u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
        nrz_bindings::readings::algebra::Location::new("sincos tile publication recheck"),
    )?;
    for (index, ((expected, actual), channel)) in tile
        .point
        .outputs()
        .iter()
        .zip(selected)
        .zip(inventory.channels())
        .enumerate()
    {
        let ManagedSymbol::Quantity(actual) = actual else {
            return Err(LoanError::TargetMismatch);
        };
        let target = actual
            .named_point_target()
            .ok_or(LoanError::TargetMismatch)?;
        let role = match index % 5 {
            0 => (NamedPointRole::Center, ManagedRole::Value),
            1 => (NamedPointRole::Total, ManagedRole::DeterministicBound),
            2 => (NamedPointRole::Error, ManagedRole::NumericalError),
            3 => (NamedPointRole::Lower, ManagedRole::Value),
            _ => (NamedPointRole::Upper, ManagedRole::Value),
        };
        if expected.node() != actual.node()
            || !expected.shares_graph(actual)
            || target.role() != role.0
            || target.function() != index / 5
            || channel.role() != role.1
        {
            return Err(LoanError::TargetMismatch);
        }
    }
    for (law, operation) in tile.laws.iter().zip(&tile.operations) {
        let attachment = law.sincos()?;
        attachment.validate()?;
        operation.authenticate(attachment.law(), budget)?;
    }
    for index in 0..logical {
        let component = index / cells;
        let cell = index % cells;
        let ordinal = entries
            .row_ordinal(cell, component)
            .ok_or(LoanError::TargetMismatch)?;
        let row = tile
            .prepared
            .get(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        let record = &tile.records.rows[index];
        let operation = tile
            .operations
            .get(record.law_ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        if !std::ptr::eq(row.original(), operation.original().as_ref()) {
            return Err(LoanError::TargetMismatch);
        }
    }
    let dependency_at = |index: usize| {
        let start = tile.records.rows.get(index)?.dependency_offset;
        let end = tile.records.rows.get(index + 1)?.dependency_offset;
        tile.records.dependencies.get(start..end)
    };
    let covered = crate::prepared_numerical_input::preflight_entry_dependencies_indexed(
        entries,
        &tile.prepared,
        logical,
        dependency_at,
        external,
        account,
    )?;
    for (cell, outcome) in tile.native.outcomes.iter().enumerate() {
        if matches!(outcome, payload::CellOutcome::Pending)
            || (matches!(outcome, payload::CellOutcome::Completed) && !covered[cell])
        {
            return Err(LoanError::CoverageMismatch);
        }
    }
    Ok(())
}

/// The first allocated schedule covers 2*12+1 quarter-turn quadrants.
const CRITICAL_ROWS: usize = 25;

/// A finite caller request selects one binary format without supplying a program or proof.
#[derive(Debug)]
pub enum SincosPreparationSpec<'a> {
    /// Binary32 source rows and independently requested component widths.
    Binary32 {
        /// Ordered goals for the finite Pi search.
        pi_goals: &'a [f32],
        /// Source rows in their original order.
        domains: &'a [TrigSourceRow<f32>],
        /// Caller degree ceiling, at most twelve.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f32>,
        /// Optional cosine width target.
        cosine_target: Option<f32>,
    },
    /// Binary64 source rows and independently requested component widths.
    Binary64 {
        /// Ordered goals for the finite Pi search.
        pi_goals: &'a [f64],
        /// Source rows in their original order.
        domains: &'a [TrigSourceRow<f64>],
        /// Caller degree ceiling, at most twelve.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f64>,
        /// Optional cosine width target.
        cosine_target: Option<f64>,
    },
    /// One checked live composite point in binary32.
    Composite32 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f32],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Selected live leaves in the same order.
        selections: &'a [ValueBinding<f32>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f32>,
        /// Optional cosine width target.
        cosine_target: Option<f32>,
    },
    /// One checked live composite point in binary64.
    Composite64 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f64],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Selected live leaves in the same order.
        selections: &'a [ValueBinding<f64>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f64>,
        /// Optional cosine width target.
        cosine_target: Option<f64>,
    },
    /// One checked published-source tile envelope in binary32.
    Published32 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f32],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Uniform physical and pointwise leaf envelopes supplied by the request.
        envelopes: &'a [NumericalInputEnvelope<f32>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f32>,
        /// Optional cosine width target.
        cosine_target: Option<f32>,
    },
    /// One checked published-source tile envelope in binary64.
    Published64 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f64],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Uniform physical and pointwise leaf envelopes supplied by the request.
        envelopes: &'a [NumericalInputEnvelope<f64>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f64>,
        /// Optional cosine width target.
        cosine_target: Option<f64>,
    },
}

/// Preparation and managed ownership refusals retain their typed causes.
#[derive(Debug, thiserror::Error)]
pub enum RetainedSincosError {
    /// Original or kind correspondence refused.
    #[error(transparent)]
    Lowering(#[from] nrz_bindings::TrigLoweringError),
    /// Native selection or its finite Pi ledger refused.
    #[error(transparent)]
    Native(#[from] SincosFailure),
    /// Checked original, support or exact width replay refused.
    #[error(transparent)]
    Prepared(#[from] PreparedTrigFailure),
    /// Managed owner or funded-use admission refused.
    #[error(transparent)]
    Ownership(#[from] LoanError),
    /// Exact guard import or its caller ledger refused.
    #[error("retained sine and cosine exact resources: {0}")]
    Exact(#[from] nrz_bindings::readings::algebra::Fault),
    /// The shared native input importer refused a critical bound.
    #[error(transparent)]
    Input(#[from] crate::NumericalInputFailure),
}

/// One fixed-format native program with its original and exact width evidence.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "both fixed native records are similarly sized; boxing would allocate before managed preflight"
)]
enum NativeLaw {
    /// Binary32 selected native schedule.
    Binary32(PreparedTrigAllocation<f32>),
    /// Binary64 selected native schedule.
    Binary64(PreparedTrigAllocation<f64>),
}

impl NativeLaw {
    /// The exact graph held by both original lowerings.
    const fn graph(&self) -> &Rc<CheckedDeclarations> {
        match self {
            Self::Binary32(law) => law.retained_graph(),
            Self::Binary64(law) => law.retained_graph(),
        }
    }

    /// Direct checked-width heap allowance, without inline headers.
    fn evidence_bytes(&self) -> u64 {
        match self {
            Self::Binary32(law) => law
                .retained_evidence_bytes()
                .saturating_add(law.retained_map_backing_bytes()),
            Self::Binary64(law) => law
                .retained_evidence_bytes()
                .saturating_add(law.retained_map_backing_bytes()),
        }
    }

    /// Original argument, schedule and requested component bits remain immutable.
    const fn seal(&self) -> Seal {
        match self {
            Self::Binary32(law) => Seal::of(law, 32),
            Self::Binary64(law) => Seal::of(law, 64),
        }
    }

    /// Authenticate this member's closed published-source form before reservation.
    #[expect(
        clippy::too_many_arguments,
        reason = "the preflight borrows the common admission inventory and its owned selections"
    )]
    fn preflight_published(
        &self,
        inventory: &nrz_bindings::ManagedInventory,
        sources: &[super::lifecycle::publication::closure::ExternalSource],
        uses: &[super::GeneralInputUse],
        selections: &[super::lifecycle::publication::closure::ExternalPinSelection],
        mapped: &[PublishedNumericalLeaf],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        match self {
            Self::Binary32(law) => law.preflight_published(
                inventory, sources, uses, selections, mapped, account, budget,
            ),
            Self::Binary64(law) => law.preflight_published(
                inventory, sources, uses, selections, mapped, account, budget,
            ),
        }
    }

    /// Authenticate direct dependencies against the retained published map.
    /// # Errors
    /// Refuses a foreign account, format or selected source.
    fn preflight_dependencies(
        &self,
        capacity: usize,
        components: usize,
        dependencies: &[SincosPublishedDependency],
        uses: &[super::GeneralInputUse],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<bool, LoanError> {
        match self {
            Self::Binary32(law) => law.preflight_dependencies(
                capacity,
                components,
                dependencies,
                uses,
                account,
                budget,
            ),
            Self::Binary64(law) => law.preflight_dependencies(
                capacity,
                components,
                dependencies,
                uses,
                account,
                budget,
            ),
        }
    }

    /// Repeat direct dependency authentication against retained historical uses.
    fn recheck_dependencies(
        &self,
        capacity: usize,
        components: usize,
        dependencies: &[SincosPublishedDependency],
        uses: &[super::GeneralExternalUse],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<bool, LoanError> {
        match self {
            Self::Binary32(law) => {
                law.recheck_dependencies(capacity, components, dependencies, uses, account, budget)
            }
            Self::Binary64(law) => {
                law.recheck_dependencies(capacity, components, dependencies, uses, account, budget)
            }
        }
    }

    /// Only a published map needs its incidence inventory before the native plan.
    const fn has_published_map(&self) -> bool {
        match self {
            Self::Binary32(law) => law.has_published_map(),
            Self::Binary64(law) => law.has_published_map(),
        }
    }

    /// Simultaneous leaf and node scratch of the retained published point map.
    fn published_point_scratch_slots(&self) -> Result<usize, LoanError> {
        match self {
            Self::Binary32(law) => law.published_point_scratch_slots(),
            Self::Binary64(law) => law.published_point_scratch_slots(),
        }
        .map_err(|_| LoanError::UnsupportedContract)
    }

    /// One frozen map pass excluding separately prepaid scalar loads.
    fn published_point_work(&self) -> Result<u64, LoanError> {
        match self {
            Self::Binary32(law) => law.published_point_work(),
            Self::Binary64(law) => law.published_point_work(),
        }
        .map_err(|_| LoanError::UnsupportedContract)
    }
}

/// Fixed native guard capacity paired with the checked critical-row order.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "the bounded inline arrays share one owner preflight without another allocation"
)]
enum NativeGuards {
    /// Binary32 outward imports.
    Binary32([Option<SincosCriticalGuard<f32>>; CRITICAL_ROWS]),
    /// Binary64 outward imports.
    Binary64([Option<SincosCriticalGuard<f64>>; CRITICAL_ROWS]),
}

/// The checked graph and conditional rows have the same lifetime as the native program.
#[derive(Debug)]
struct FrozenLaw {
    /// Original correspondence and the identical native candidate.
    native: NativeLaw,
    /// Exact conditional support checked against the original graph.
    support: WaveformSupport,
    /// Complete bounded critical-row inventory for that support.
    critical: CriticalRows,
    /// Guard bounds imported outward through the shared native input importer.
    guards: NativeGuards,
    /// Immutable original and program metadata compared at each use.
    seal: Seal,
}

/// One shared owner header; a use never gains mutable access to the graph.
#[derive(Debug)]
pub(in crate::loan) struct PreparedSincosOwner {
    /// Filled only after complete managed admission.
    payload: Option<FrozenLaw>,
    /// Original heap, account and nonwrapping owner identity.
    identity: super::retained_expm1::LawIdentity,
    /// Direct retained support and checker heap allowance.
    evidence: usize,
    /// Unique owner debit and expiration identity.
    token: Token,
    /// Prepaid destruction entitlement.
    cleanup: CleanupReceipt,
}

/// Each use has one separately charged header and one strong owner edge.
#[derive(Debug)]
pub(in crate::loan) struct PreparedSincosUseRecord {
    /// Filled after both headers are allocated.
    owner: Option<Rc<PreparedSincosOwner>>,
    /// Exact owner, use and numerical seal.
    binding: Binding,
    /// Unique use debit and expiration identity.
    token: Token,
    /// Prepaid header and edge release entitlement.
    cleanup: CleanupReceipt,
}

/// Noncloneable funded use of one frozen original sine/cosine program.
#[derive(Debug)]
pub struct RetainedSincos {
    /// No owner pointer or weak upgrade escapes this module.
    record: Rc<PreparedSincosUseRecord>,
}

impl RetainedSincos {
    /// Authenticate the funded use against the admitting account.
    /// # Errors
    /// Refuses a stale use or a foreign account.
    pub(in crate::loan) fn authenticate_account(
        &self,
        account: &crate::ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.owner()?.identity.account)
    }

    /// Degree, selected function count and complete checked critical-row count.
    pub(in crate::loan) fn stage_shape(&self) -> Result<(usize, usize, usize), LoanError> {
        let frozen = self.frozen()?;
        let (degree, functions) = match &frozen.native {
            NativeLaw::Binary32(law) => {
                let (sine, cosine) = law
                    .program()
                    .component_targets()
                    .ok_or(LoanError::WrongLoan)?;
                (
                    law.program().degree(),
                    usize::from(sine.is_some()) + usize::from(cosine.is_some()),
                )
            }
            NativeLaw::Binary64(law) => {
                let (sine, cosine) = law
                    .program()
                    .component_targets()
                    .ok_or(LoanError::WrongLoan)?;
                (
                    law.program().degree(),
                    usize::from(sine.is_some()) + usize::from(cosine.is_some()),
                )
            }
        };
        Ok((degree, functions, frozen.critical.rows().len()))
    }

    /// Scalar and arithmetic revisions sealed by the funded law.
    #[allow(
        dead_code,
        reason = "the tile request constructor uses this internal law check"
    )]
    pub(in crate::loan) fn stage_revisions(&self) -> Result<[u32; 2], LoanError> {
        Ok(self.frozen()?.seal.revisions)
    }

    /// Check one sealed row against this law's original and frozen stratum.
    #[allow(
        dead_code,
        reason = "the tile request constructor checks each distinct row"
    )]
    pub(in crate::loan) fn admits_entry_row_f32(
        &self,
        row: &crate::PreparedPublishedEntryRow<f32>,
        stratum: usize,
        context: &ArithmeticContext,
    ) -> Result<bool, LoanError> {
        let NativeLaw::Binary32(law) = &self.frozen()?.native else {
            return Err(LoanError::LayoutMismatch);
        };
        Ok(law.admits_entry_row(row, stratum, context))
    }

    /// Check one binary64 row against this law's frozen stratum.
    #[allow(
        dead_code,
        reason = "the tile request constructor checks each distinct row"
    )]
    pub(in crate::loan) fn admits_entry_row_f64(
        &self,
        row: &crate::PreparedPublishedEntryRow<f64>,
        stratum: usize,
        context: &ArithmeticContext,
    ) -> Result<bool, LoanError> {
        let NativeLaw::Binary64(law) = &self.frozen()?.native else {
            return Err(LoanError::LayoutMismatch);
        };
        Ok(law.admits_entry_row(row, stratum, context))
    }

    /// Certify an exact closed interval on a selected binary32 row.
    #[expect(
        clippy::too_many_arguments,
        reason = "the row, exact support and endpoint imports are separate evidence"
    )]
    pub(in crate::loan) fn certify_entry_interval_f32(
        &self,
        row: &crate::PreparedPublishedEntryRow<f32>,
        stratum: usize,
        lower: &nrz_bindings::Rational,
        upper: &nrz_bindings::Rational,
        endpoints: [Enclosure<f32>; 2],
        context: &ArithmeticContext,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), RetainedSincosError> {
        let frozen = self.frozen()?;
        let NativeLaw::Binary32(law) = &frozen.native else {
            return Err(LoanError::LayoutMismatch.into());
        };
        law.certify_entry_interval(
            row,
            stratum,
            &frozen.support,
            lower,
            upper,
            endpoints,
            context,
            budget,
        )?;
        Ok(())
    }

    /// Certify an exact closed interval on a selected binary64 row.
    #[expect(
        clippy::too_many_arguments,
        reason = "the row, exact support and endpoint imports are separate evidence"
    )]
    pub(in crate::loan) fn certify_entry_interval_f64(
        &self,
        row: &crate::PreparedPublishedEntryRow<f64>,
        stratum: usize,
        lower: &nrz_bindings::Rational,
        upper: &nrz_bindings::Rational,
        endpoints: [Enclosure<f64>; 2],
        context: &ArithmeticContext,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), RetainedSincosError> {
        let frozen = self.frozen()?;
        let NativeLaw::Binary64(law) = &frozen.native else {
            return Err(LoanError::LayoutMismatch.into());
        };
        law.certify_entry_interval(
            row,
            stratum,
            &frozen.support,
            lower,
            upper,
            endpoints,
            context,
            budget,
        )?;
        Ok(())
    }

    /// Authenticate the exact published numerical input bound to this funded law use.
    /// # Errors
    /// Refuses a live or absent map, changed source, companion or account.
    #[expect(
        clippy::too_many_arguments,
        reason = "the preflight borrows the common admission inventory and its owned selections"
    )]
    pub(in crate::loan) fn preflight_published(
        &self,
        inventory: &nrz_bindings::ManagedInventory,
        sources: &[super::lifecycle::publication::closure::ExternalSource],
        uses: &[super::GeneralInputUse],
        selections: &[super::lifecycle::publication::closure::ExternalPinSelection],
        mapped: &[PublishedNumericalLeaf],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        self.frozen()?.native.preflight_published(
            inventory, sources, uses, selections, mapped, account, budget,
        )
    }

    /// Authenticate one named point's direct published dependencies.
    /// # Errors
    /// Refuses an incomplete use, wrong map or foreign source.
    pub(in crate::loan) fn preflight_dependencies(
        &self,
        capacity: usize,
        components: usize,
        dependencies: &[SincosPublishedDependency],
        uses: &[super::GeneralInputUse],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<bool, LoanError> {
        self.frozen()?.native.preflight_dependencies(
            capacity,
            components,
            dependencies,
            uses,
            account,
            budget,
        )
    }

    /// Recheck the retained published version before a completed result escapes.
    pub(in crate::loan) fn recheck_dependencies(
        &self,
        dependencies: &[SincosPublishedDependency],
        uses: &[super::GeneralExternalUse],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<bool, LoanError> {
        self.frozen()?
            .native
            .recheck_dependencies(1, 1, dependencies, uses, account, budget)
    }

    /// Whether this funded law seals a published source map.
    pub(in crate::loan) fn has_published_map(&self) -> Result<bool, LoanError> {
        Ok(self.frozen()?.native.has_published_map())
    }

    /// Point scratch is a property of the frozen numerical source schedule.
    pub(in crate::loan) fn published_point_scratch_slots(&self) -> Result<usize, LoanError> {
        self.frozen()?.native.published_point_scratch_slots()
    }

    /// One frozen map pass on the caller ledger.
    pub(in crate::loan) fn published_point_work(&self) -> Result<u64, LoanError> {
        self.frozen()?.native.published_point_work()
    }

    /// Borrow the two checked operations used by this frozen native candidate.
    ///
    /// The named-point declaration must retain these same shared lowerings so
    /// its role attachments cite the candidate's producing graph by identity.
    /// # Errors
    /// Refuses a moved or invalid retained owner.
    pub fn checked_functions(
        &self,
    ) -> Result<
        (
            &Rc<nrz_bindings::CheckedTrigLowering>,
            &Rc<nrz_bindings::CheckedTrigLowering>,
        ),
        LoanError,
    > {
        match &self.frozen()?.native {
            NativeLaw::Binary32(law) => Ok(law.originals()),
            NativeLaw::Binary64(law) => Ok(law.originals()),
        }
    }

    /// Evaluate one already authenticated published binary32 named point.
    /// # Errors
    /// Refuses a foreign format, frozen point guard or native schedule.
    pub(in crate::loan) fn evaluate_published_f32<F>(
        &self,
        context: &ArithmeticContext,
        scratch: &mut Vec<Enclosure<f32>>,
        load: F,
    ) -> Result<(Enclosure<f32>, SincosOutput<f32>), PreparedTrigFailure>
    where
        F: FnMut(usize, usize) -> Result<(f32, f32), crate::NumericalInputFailure>,
    {
        let NativeLaw::Binary32(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_published_point(context, scratch, load)
    }

    /// Evaluate one already authenticated published binary64 named point.
    /// # Errors
    /// Refuses a foreign format, frozen point guard or native schedule.
    pub(in crate::loan) fn evaluate_published_f64<F>(
        &self,
        context: &ArithmeticContext,
        scratch: &mut Vec<Enclosure<f64>>,
        load: F,
    ) -> Result<(Enclosure<f64>, SincosOutput<f64>), PreparedTrigFailure>
    where
        F: FnMut(usize, usize) -> Result<(f64, f64), crate::NumericalInputFailure>,
    {
        let NativeLaw::Binary64(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_published_point(context, scratch, load)
    }

    /// Apply one authenticated preparation-imported binary32 endpoint.
    /// # Errors
    /// Refuses a foreign format or frozen native guard.
    pub(in crate::loan) fn evaluate_endpoint_f32(
        &self,
        endpoint: Enclosure<f32>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f32>, PreparedTrigFailure> {
        let NativeLaw::Binary32(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_endpoint(endpoint, context)
    }

    /// Apply a tile endpoint using its authenticated stratum.
    pub(in crate::loan) fn evaluate_entry_endpoint_f32(
        &self,
        stratum: usize,
        endpoint: Enclosure<f32>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f32>, PreparedTrigFailure> {
        let NativeLaw::Binary32(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_entry_endpoint(stratum, endpoint, context)
    }

    /// Apply one authenticated preparation-imported binary64 endpoint.
    /// # Errors
    /// Refuses a foreign format or frozen native guard.
    pub(in crate::loan) fn evaluate_endpoint_f64(
        &self,
        endpoint: Enclosure<f64>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f64>, PreparedTrigFailure> {
        let NativeLaw::Binary64(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_endpoint(endpoint, context)
    }

    /// Apply a tile endpoint using its authenticated stratum.
    pub(in crate::loan) fn evaluate_entry_endpoint_f64(
        &self,
        stratum: usize,
        endpoint: Enclosure<f64>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f64>, PreparedTrigFailure> {
        let NativeLaw::Binary64(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_entry_endpoint(stratum, endpoint, context)
    }

    /// The exact owner associated with this funded use.
    fn owner(&self) -> Result<&PreparedSincosOwner, LoanError> {
        self.record.owner.as_deref().ok_or(LoanError::WrongLoan)
    }

    /// The fully paired immutable checked evidence.
    fn frozen(&self) -> Result<&FrozenLaw, LoanError> {
        self.owner()?.payload.as_ref().ok_or(LoanError::WrongLoan)
    }

    /// Borrow the exact support and complete critical inventory of this use.
    pub(in crate::loan) fn critical_support(
        &self,
    ) -> Result<(&WaveformSupport, &CriticalRows), LoanError> {
        let frozen = self.frozen()?;
        Ok((&frozen.support, &frozen.critical))
    }

    /// Borrow only the matching fixed-format native comparison guards.
    pub(in crate::loan) fn guards_f32(
        &self,
    ) -> Result<&[Option<SincosCriticalGuard<f32>>; CRITICAL_ROWS], LoanError> {
        let NativeGuards::Binary32(guards) = &self.frozen()?.guards else {
            return Err(LoanError::TargetMismatch);
        };
        Ok(guards)
    }

    /// Borrow only the matching fixed-format native comparison guards.
    pub(in crate::loan) fn guards_f64(
        &self,
    ) -> Result<&[Option<SincosCriticalGuard<f64>>; CRITICAL_ROWS], LoanError> {
        let NativeGuards::Binary64(guards) = &self.frozen()?.guards else {
            return Err(LoanError::TargetMismatch);
        };
        Ok(guards)
    }

    /// Evaluate one retained binary32 source row through this funded use.
    /// # Errors
    /// Refuses a foreign format, row, source value or native environment.
    pub fn evaluate_f32(
        &self,
        row: usize,
        value: f32,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f32>, PreparedTrigFailure> {
        let frozen = self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?;
        let NativeLaw::Binary32(law) = &frozen.native else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply(
            law.retained_graph(),
            law.original_argument(),
            row,
            value,
            context,
        )
    }

    /// Evaluate one retained binary64 source row through this funded use.
    /// # Errors
    /// Refuses a foreign format, row, source value or native environment.
    pub fn evaluate_f64(
        &self,
        row: usize,
        value: f64,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f64>, PreparedTrigFailure> {
        let frozen = self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?;
        let NativeLaw::Binary64(law) = &frozen.native else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply(
            law.retained_graph(),
            law.original_argument(),
            row,
            value,
            context,
        )
    }

    /// Evaluate the retained binary32 composite after checking every live source.
    /// # Errors
    /// Refuses a foreign format, changed reading, failed guard or exhausted caller ledger.
    pub fn evaluate_composite_f32(
        &self,
        heap: &crate::Heap,
        context: &ArithmeticContext,
        account: &mut super::ExecutionAccount,
    ) -> Result<SincosOutput<f32>, PreparedTrigFailure> {
        account.authenticate(self.owner()?.identity.account)?;
        Attachment::prepare_validation(self, Binding::of(self)?, heap, &mut account.ledger)?;
        let NativeLaw::Binary32(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_mapped(heap, context, &mut account.ledger)
    }

    /// Evaluate the retained binary64 composite after checking every live source.
    /// # Errors
    /// Refuses a foreign format, changed reading, failed guard or exhausted caller ledger.
    pub fn evaluate_composite_f64(
        &self,
        heap: &crate::Heap,
        context: &ArithmeticContext,
        account: &mut super::ExecutionAccount,
    ) -> Result<SincosOutput<f64>, PreparedTrigFailure> {
        account.authenticate(self.owner()?.identity.account)?;
        Attachment::prepare_validation(self, Binding::of(self)?, heap, &mut account.ledger)?;
        let NativeLaw::Binary64(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_mapped(heap, context, &mut account.ledger)
    }

    /// The original format without graph or program access.
    /// # Errors
    /// Refuses an incomplete private shell.
    pub fn format(&self) -> Result<u8, LoanError> {
        Ok(self.frozen()?.seal.format)
    }
}

/// Private numerical and original specialization bound to an exact funded use.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Seal {
    /// First schedule's format identity.
    format: u8,
    /// Frozen degree.
    degree: usize,
    /// Scalar schedule and arithmetic revisions.
    revisions: [u32; 2],
    /// Number of original source rows.
    rows: usize,
}

impl Seal {
    /// Capture only immutable metadata from the actual checked candidate.
    const fn of<P: Scalar + 'static>(law: &PreparedTrigAllocation<P>, format: u8) -> Self {
        Self {
            format,
            degree: law.program().degree(),
            revisions: [
                law.program().schedule_revision(),
                law.program().arithmetic_revision(),
            ],
            rows: law.program().stratum_count(),
        }
    }
}

/// Original owner and unique use identity, never inferred from equal values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct Binding {
    /// Heap/account/owner identity.
    identity: super::retained_expm1::LawIdentity,
    /// Unique funded use identity.
    use_identity: u64,
    /// Frozen numerical specialization.
    seal: Seal,
}

impl Binding {
    /// Authenticate one use's current private pairing.
    pub(in crate::loan) fn of(law: &RetainedSincos) -> Result<Self, LoanError> {
        Ok(Self {
            identity: law.owner()?.identity,
            use_identity: law.record.token.key,
            seal: law.frozen()?.seal,
        })
    }
}

/// Private application attachment owns exactly one already funded use.
#[derive(Debug)]
pub(in crate::loan) struct Attachment {
    /// The original use and its owner edge survive a later application.
    law: RetainedSincos,
}

impl Attachment {
    /// Borrow the already funded immutable law for the admitted traversal.
    pub(in crate::loan) const fn law(&self) -> &RetainedSincos {
        &self.law
    }

    /// Prepay and authenticate the use before any application allocation.
    pub(in crate::loan) fn prepare_validation(
        law: &RetainedSincos,
        binding: Binding,
        heap: &crate::Heap,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        super::charge(budget, 2 * Self::WORK)?;
        if Binding::of(law)? != binding {
            return Err(LoanError::WrongLoan);
        }
        retention::authenticate(heap, law)
    }

    /// Transfer the separately funded use without adding another owner edge.
    pub(in crate::loan) const fn prepared(law: RetainedSincos) -> Self {
        Self { law }
    }

    /// Match the exact original owner and use seal.
    pub(in crate::loan) fn validate_binding(&self, binding: Binding) -> Result<(), LoanError> {
        if Binding::of(&self.law)? != binding {
            return Err(LoanError::WrongLoan);
        }
        Ok(())
    }

    /// Validate the immutable use without a new funded edge.
    pub(in crate::loan) fn validate(&self) -> Result<(), LoanError> {
        self.validate_binding(self.law.record.binding)
    }

    /// Check both current debit witnesses.
    pub(in crate::loan) fn validate_current(&self, heap: &crate::Heap) -> Result<(), LoanError> {
        retention::authenticate(heap, &self.law)
    }

    /// Diagnostic owner identity without a mutable owner or graph accessor.
    pub(in crate::loan) fn owner_identity(&self) -> u64 {
        self.law.record.binding.identity.owner
    }

    /// One owner validation and two debit/index inspections.
    pub(in crate::loan) const WORK: usize = 3;
}

/// Derive the admitted scalar search strata from checked source rows, never a caller program.
fn strata<P: Scalar>(
    domains: &[TrigSourceRow<P>],
) -> Result<([SincosInputStratum<P>; 16], usize), SincosFailure> {
    if domains.is_empty() || domains.len() > 16 {
        return Err(SincosFailure::ScheduleLimit);
    }
    let mut result = [SincosInputStratum {
        magnitude: P::ZERO,
        diameter: P::ZERO,
    }; 16];
    for (index, domain) in domains.iter().enumerate() {
        let stratum = match domain {
            TrigSourceRow::Represented(interval) => {
                let lower = interval.lower.abs();
                let upper = interval.upper.abs();
                SincosInputStratum {
                    magnitude: if lower > upper { lower } else { upper },
                    diameter: P::ZERO,
                }
            }
            TrigSourceRow::ImportedPoint { enclosure, .. } => SincosInputStratum {
                magnitude: enclosure.abs().upper().get(),
                diameter: (enclosure.upper().get() - enclosure.lower().get()).next_up(),
            },
        };
        result[index] = stratum;
    }
    Ok((result, domains.len()))
}

/// Reuse the heap's nonwrapping identity allocator.
fn identity() -> Result<u64, LoanError> {
    Ok(crate::heap::identity::identity()?)
}
