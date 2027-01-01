// SPDX-License-Identifier: AGPL-3.0-only
//! Detached general channels keep one writable owner and independently typed native slabs.

use super::publication::closure::{ExternalPinSelection, ForwardIncidence};
use crate::loan::retained_sincos::payload::Detached;
use crate::loan::sinusoid_isolation::{IsolationKind, IsolationRetained};
use crate::{
    CellAxis, Extent, Heap,
    loan::{
        ExecutionAccount, GeneralTileDeclaration, LoanError, charge,
        payload::{LoanChannel, bit, set},
        registry::{
            CleanupReceipt, GeneralBundleOwner, GeneralChannelOccupation, GeneralExternalUse,
            GeneralIdentity, GeneralLiveness, GeneralLoanTicket, GeneralPublishedChannel,
            GeneralQualifiedMaskVersion, GeneralUseRecord, Token,
        },
    },
    mask::storage::{LayoutRecord, MaskRecord},
    storage::Format,
};
use nrz_bindings::TrigBuiltin;
use nrz_scalar::{ArithmeticContext, Enclosure, Finite, Scalar, SincosCriticalStatus};
use std::rc::Rc;

mod contraction;
pub use contraction::{
    AffineLowering, ContractionAttempt, ContractionInputs, ContractionPublication,
};

/// General admission returns the sole writable owner or the intact request with a typed refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "refusal returns the original request without a new allocation or debit"
)]
pub enum GeneralLoanRequest {
    /// All native occupations and cleanup have been prepaid.
    Granted(OwnedGeneralLoan),
    /// No native channel became observable; the caller can repair and retry this request.
    Refused(LoanError, crate::loan::GeneralNativeRequest),
}
/// General handback either publishes the original bundle or returns its repairable owner.
#[derive(Debug)]
pub enum GeneralHandbackOutcome {
    /// One immutable bundle and its already funded initial qualified use.
    Published(crate::loan::GeneralPublishedTile),
    /// The caller retains the same writable owner for repair or cancellation.
    Repair(LoanError, OwnedGeneralLoan),
}
/// General cancellation consumes the original writable owner or returns it unchanged.
#[derive(Debug)]
pub enum GeneralCancelOutcome {
    /// The exact request reached its terminal cancelled state.
    Cancelled(GeneralLoanTicket),
    /// Authentication failed and the same owner remains repairable.
    Rejected(LoanError, OwnedGeneralLoan),
}
/// One detached general bundle; copyable tickets cannot reconstruct this owner.
#[derive(Debug)]
pub struct OwnedGeneralLoan {
    /// Detached demand and readiness words of a masked sine/cosine member.
    pub(super) sincos: Option<crate::loan::retained_sincos::payload::Detached>,
    /// Every consuming lifecycle operation moves this core unchanged.
    pub(in crate::loan) core: Box<GeneralCore>,
}
/// One original channel's separate mutable slab, flags, layout and prospective mask.
#[derive(Debug)]
pub(in crate::loan) struct GeneralLoanChannel {
    /// Exact descriptor, layout and mask occupations.
    pub(super) occupation: GeneralChannelOccupation,
    /// Original heap-scoped cell identity.
    pub(super) axis: CellAxis,
    /// Its own logical rows and components.
    pub(super) extent: Extent,
    /// Exact scalar partition of this slab.
    pub(super) format: Format,
    /// Immutable component addressing retained across table movement.
    pub(super) layout: Rc<LayoutRecord>,
    /// Private word owner becomes filled only after checked publication.
    pub(super) mask: Rc<MaskRecord>,
    /// Sole writable numerical and initialization owners.
    pub(in crate::loan) payload: LoanChannel,
}
/// Destruction drops numerical and external use owners before the final liveness witness.
#[derive(Debug)]
pub(in crate::loan) struct GeneralCore {
    /// Exact compact request and adopted declaration identity.
    pub(in crate::loan) identity: GeneralIdentity,
    /// Original semantic membership moves into publication unchanged.
    pub(super) declaration: GeneralTileDeclaration,
    /// Binding-store covers prepared against the exact channel occupations before lending.
    pub(super) covers: Vec<crate::binding::symbols::RegionCover>,
    /// Independently shaped and formatted channels in declaration order.
    pub(super) channels: Box<[GeneralLoanChannel]>,
    /// Contiguous local and external dependency rows with reusable closure scratch.
    pub(super) incidence: ForwardIncidence,
    /// Original requested local roots in channel-cell prefix order.
    pub(super) roots: Vec<bool>,
    /// Exact pinned external target coverage, computed once during admission.
    pub(super) external_coverage: Vec<bool>,
    /// Ordered published ancestors retained until publication or cancellation.
    pub(in crate::loan) external: Vec<GeneralExternalUse>,
    /// Ordered exact target-use/channel correspondence retained through publication.
    pub(super) selections: Vec<ExternalPinSelection>,
    /// Fully reserved publication destination for moved channel owners.
    pub(super) published: Vec<GeneralPublishedChannel>,
    /// Fully reserved one-per-channel qualified attachment destination.
    pub(super) qualified: Vec<Option<GeneralQualifiedMaskVersion>>,
    /// Private immutable bundle destination.
    pub(super) bundle: Rc<GeneralBundleOwner>,
    /// Private initial use, prepared before the owner escapes.
    pub(super) initial: Rc<GeneralUseRecord>,
    /// Original prepaid destruction entitlement.
    pub(super) cleanup: CleanupReceipt,
    /// Detached core and witness debit identities.
    pub(super) headers: [Token; 2],
    /// Backings destroyed by publication after its no-fail ownership move.
    pub(super) discarded: [Token; 4],
    /// Sole liveness witness is destroyed last.
    pub(super) witness: Rc<GeneralLiveness>,
}
impl OwnedGeneralLoan {
    /// Recheck live sources and every detached covering row before the general move.
    fn validate_isolation(
        &self,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use crate::loan::retained_sincos::payload::NativeRecords;
        let Some(detached) = &self.sincos else {
            return Ok(());
        };
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let records = payload
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        match &*records {
            NativeRecords::Isolation32(rows) => rows.validate_publication(
                &self.core.external,
                &self.core.channels,
                detached,
                heap,
                account,
            )?,
            NativeRecords::Isolation64(rows) => rows.validate_publication(
                &self.core.external,
                &self.core.channels,
                detached,
                heap,
                account,
            )?,
            _ => return Ok(()),
        }

        Ok(())
    }

    /// Export the complete admitted covering forest in its admitted precision.
    /// # Errors
    /// Resource failures keep the checked attachment and spent prefix for retry.
    pub fn export_isolation(
        &mut self,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use crate::loan::retained_sincos::payload::NativeRecords;
        account.authenticate(self.core.identity.account)?;
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let mut records = payload
            .records
            .try_borrow_mut()
            .map_err(|_| LoanError::WrongLoan)?;
        let detached = self.sincos.as_mut().ok_or(LoanError::WrongLoan)?;
        account
            .ledger
            .with_work_phase(
                crate::loan::FAMILY,
                "cover export",
                |budget| match &mut *records {
                    NativeRecords::Isolation32(rows) => {
                        rows.render(&mut self.core.channels, detached, context, budget)
                    }
                    NativeRecords::Isolation64(rows) => {
                        rows.render(&mut self.core.channels, detached, context, budget)
                    }
                    _ => Err(LoanError::WrongLoan),
                },
            )
    }

    /// Evaluate the checked singleton published sine/cosine member in place.
    ///
    /// A refused numerical point records its cell outcome and leaves the owner
    /// available for inspection, repair or cancellation. Admission owns all
    /// point scratch and sidecar capacity before this entry is reached.
    /// # Errors
    /// Refuses a foreign account, absent named declaration, malformed retained
    /// source or exhausted traversal Work before any selected load or output write.
    #[expect(
        clippy::too_many_lines,
        reason = "the two formats share one atomic named-point traversal"
    )]
    pub fn evaluate_named_point_sincos(
        &mut self,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use crate::loan::retained_sincos::{
            SincosEndpointPair,
            critical_image::{self, CriticalImageFailure, Faces, Selection},
            payload::{CellOutcome, NativeRecords, NativeScratch, PointRecord, RefusalStage},
            stages,
        };
        use nrz_bindings::readings::algebra::Location;

        account.authenticate(self.core.identity.account)?;
        let is_entry = {
            let records = self
                .core
                .bundle
                .sincos
                .get()
                .ok_or(LoanError::WrongLoan)?
                .records
                .try_borrow()
                .map_err(|_| LoanError::WrongLoan)?;
            matches!(
                &*records,
                NativeRecords::Entry32(_) | NativeRecords::Entry64(_)
            )
        };
        if is_entry {
            return self.evaluate_entry_tile_sincos(context, account);
        }
        let detached = self.sincos.as_mut().ok_or(LoanError::UnsupportedContract)?;
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let attachment = payload.law.sincos()?;
        attachment.validate()?;
        let law = attachment.law();
        let operation = payload.operation.as_ref().ok_or(LoanError::WrongLoan)?;
        let named = operation
            .named_point()
            .map(AsRef::as_ref)
            .or_else(|| operation.interval().map(|interval| interval.point()))
            .ok_or(LoanError::UnsupportedContract)?;
        if detached.demand.len() != 1
            || detached.ready.len() != 1
            || payload.dependencies.is_empty()
            || named.entries() != [(0, 0)]
        {
            return Err(LoanError::UnsupportedContract);
        }
        let ready = bit(&detached.ready, 0);
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "named sine cosine traversal",
            |budget| {
                operation.authenticate(law, budget)?;
                if ready {
                    stages::prepay_evaluation(payload.plan, budget)?;
                    let map_work = law
                        .published_point_work()?
                        .checked_mul(if operation.interval().is_some() { 1 } else { 3 })
                        .ok_or(LoanError::CountOverflow)?;
                    budget.work(map_work, Location::new("named sine cosine point map"))?;
                } else {
                    budget.work(
                        u64::try_from(self.core.channels.len() + 1)
                            .map_err(|_| LoanError::CountOverflow)?,
                        Location::new("named sine cosine ready scan"),
                    )?;
                }
                Ok::<(), LoanError>(())
            },
        )?;
        if !bit(&detached.demand, 0) {
            return Ok(());
        }
        let mut record_set = payload
            .records
            .try_borrow_mut()
            .map_err(|_| LoanError::WrongLoan)?;
        if !ready {
            let records = match &mut *record_set {
                NativeRecords::Binary32(records) => &mut records.outcomes,
                NativeRecords::Binary64(records) => &mut records.outcomes,
                NativeRecords::Entry32(_) | NativeRecords::Entry64(_) => {
                    return Err(LoanError::UnsupportedContract);
                }
                NativeRecords::Isolation32(_)
                | NativeRecords::Isolation64(_)
                | NativeRecords::Phase32(_)
                | NativeRecords::Phase64(_) => {
                    return Err(LoanError::WrongLoan);
                }
            };
            records[0] = CellOutcome::MissingInput;
            return Ok(());
        }
        let expected_points = if operation.interval().is_some() {
            PointRecord::interval(payload.dependencies.len())
        } else {
            PointRecord::named(payload.dependencies.len())
        };
        macro_rules! evaluate {
            ($float:ty, $scratch:ident, $records:ident, $guards:ident, $method:ident, $endpoint:ident, $endpoint_method:ident) => {{
                let NativeScratch::$scratch(scratch) = &mut detached.scratch else {
                    return Err(LoanError::WrongLoan);
                };
                let NativeRecords::$records(records) = &mut *record_set else {
                    return Err(LoanError::WrongLoan);
                };
                if !records
                    .points
                    .iter()
                    .zip(expected_points)
                    .all(|(point, expected)| point.matches_selection(&expected))
                {
                    return Err(LoanError::TargetMismatch);
                }
                records.outcomes[0] = CellOutcome::Pending;
                let mut results = [None; 3];
                let mut argument = None;
                for (point_index, slot) in results.iter_mut().enumerate() {
                    let literal = match (operation.endpoints(), point_index) {
                        (Some(SincosEndpointPair::$endpoint(values)), 0 | 1) => {
                            Some(values[point_index])
                        }
                        (Some(SincosEndpointPair::$endpoint(_)) | None, _) => None,
                        _ => return Err(LoanError::WrongLoan),
                    };
                    let result = if let Some(endpoint) = literal {
                        law.$endpoint_method(endpoint, context)
                            .map(|output| (endpoint, output))
                    } else {
                        law.$method(context, scratch, |leaf, entry| {
                            let dependency = payload
                                .dependencies
                                .get(leaf)
                                .ok_or(crate::NumericalInputFailure::Original)?;
                            let load = |selection: crate::loan::ExternalPinSelection| {
                                if entry != 0 {
                                    return Err(LoanError::LayoutMismatch);
                                }
                                self.core
                                    .external
                                    .get(selection.use_ordinal())
                                    .ok_or(LoanError::TargetMismatch)?
                                    .read_named_point::<$float>(selection.channel(), entry)
                            };
                            let value = load(dependency.value)
                                .map_err(|_| crate::NumericalInputFailure::Original)?;
                            let error = load(dependency.error)
                                .map_err(|_| crate::NumericalInputFailure::Original)?;
                            Ok((value, error))
                        })
                    };
                    let (input, output) = match result {
                        Ok(result) => result,
                        Err(error) => {
                            let cause = match error {
                                crate::PreparedTrigFailure::Native(cause) => Some(cause),
                                _ => None,
                            };
                            records.outcomes[0] = CellOutcome::Refused {
                                component: 0,
                                stage: RefusalStage::Point,
                                cause,
                                critical_row: None,
                            };
                            return Ok(());
                        }
                    };
                    argument = Some(input);
                    records.points[point_index].active =
                        u8::try_from(output.alternatives.iter().flatten().count())
                            .map_err(|_| LoanError::CountOverflow)?;
                    for (alternative, value) in output.alternatives.iter().enumerate() {
                        records.alternatives[2 * point_index + alternative] = *value;
                    }
                    *slot = Some(output);
                }
                let input = argument.ok_or(LoanError::WrongLoan)?;
                let guards = law.$guards()?;
                let (_, rows) = law.critical_support()?;
                let lower = results[0].ok_or(LoanError::WrongLoan)?;
                let upper = results[1].ok_or(LoanError::WrongLoan)?;
                let nominal = results[2].ok_or(LoanError::WrongLoan)?;
                let interval_image = if let Some(pair) = operation.endpoints() {
                    let SincosEndpointPair::$endpoint([lower_bound, upper_bound]) = pair else {
                        return Err(LoanError::WrongLoan);
                    };
                    if input.lower().get() < lower_bound.upper().get()
                        || input.upper().get() > upper_bound.lower().get()
                    {
                        records.outcomes[0] = CellOutcome::Refused {
                            component: 0,
                            stage: RefusalStage::Point,
                            cause: None,
                            critical_row: None,
                        };
                        return Ok(());
                    }
                    let selection = Selection {
                        sine: named
                            .functions()
                            .iter()
                            .any(|function| function.builtin() == TrigBuiltin::Sine),
                        cosine: named
                            .functions()
                            .iter()
                            .any(|function| function.builtin() == TrigBuiltin::Cosine),
                    };
                    let decisions = match critical_image::classify(
                        rows,
                        guards,
                        lower_bound,
                        upper_bound,
                        Faces {
                            lower_closed: true,
                            upper_closed: true,
                        },
                        selection,
                    ) {
                        Ok(decisions) => decisions,
                        Err(CriticalImageFailure::UnresolvedMembership { row }) => {
                            records.outcomes[0] = CellOutcome::Refused {
                                component: 0,
                                stage: RefusalStage::Critical,
                                cause: None,
                                critical_row: Some(row),
                            };
                            return Ok(());
                        }
                        Err(_) => return Err(LoanError::WrongLoan),
                    };
                    for (row, status) in decisions.active().iter().enumerate() {
                        if let Some(status) = status {
                            records.critical[row].row = row;
                            records.critical[row].active = true;
                            records.critical[row].status = *status;
                        }
                    }
                    Some(
                        critical_image::image(rows, &decisions, lower, upper, selection)
                            .map_err(|_| LoanError::WrongLoan)?,
                    )
                } else {
                    for (row, guard) in guards.iter().take(rows.rows().len()).enumerate() {
                        let component = rows.rows()[row].component();
                        let requested = named.functions().iter().any(|lowering| {
                            match lowering.builtin() {
                                TrigBuiltin::Sine => {
                                    component
                                        == nrz_bindings::readings::algebra::CriticalComponent::Sine
                                }
                                TrigBuiltin::Cosine => component
                                    == nrz_bindings::readings::algebra::CriticalComponent::Cosine,
                                TrigBuiltin::Arctangent => false,
                            }
                        });
                        if !requested {
                            continue;
                        }
                        let status = guard
                            .as_ref()
                            .ok_or(LoanError::WrongLoan)?
                            .classify(input, input, true, true);
                        records.critical[row].row = row;
                        records.critical[row].active = true;
                        records.critical[row].status = status;
                        if status == SincosCriticalStatus::Unresolved {
                            records.outcomes[0] = CellOutcome::Refused {
                                component: 0,
                                stage: RefusalStage::Critical,
                                cause: None,
                                critical_row: Some(row),
                            };
                            return Ok(());
                        }
                    }
                    None
                };
                for (function, lowering) in named.functions().iter().enumerate() {
                    let select = |output: nrz_scalar::SincosOutput<$float>| match lowering.builtin()
                    {
                        TrigBuiltin::Sine => Ok(output.sine),
                        TrigBuiltin::Cosine => Ok(output.cosine),
                        TrigBuiltin::Arctangent => Err(LoanError::UnsupportedContract),
                    };
                    let (lower, upper) = if let Some(image) = interval_image {
                        let enclosure = match lowering.builtin() {
                            TrigBuiltin::Sine => image.sine,
                            TrigBuiltin::Cosine => image.cosine,
                            TrigBuiltin::Arctangent => None,
                        }
                        .ok_or(LoanError::WrongLoan)?;
                        (enclosure.lower(), enclosure.upper())
                    } else {
                        (select(lower)?.lower(), select(upper)?.upper())
                    };
                    let nominal = select(nominal)?;
                    let a = nominal.lower().get();
                    let b = nominal.upper().get();
                    let midpoint = if (b - a).is_finite() {
                        (b - a).mul_add(0.5 as $float, a)
                    } else {
                        b.mul_add(0.5 as $float, a * (0.5 as $float))
                    };
                    let center =
                        Finite::new(midpoint).map_err(|_| LoanError::UnsupportedContract)?;
                    let Ok(image) = Enclosure::new(lower.get(), upper.get()) else {
                        records.outcomes[0] = CellOutcome::Refused {
                            component: 0,
                            stage: RefusalStage::Reading,
                            cause: None,
                            critical_row: None,
                        };
                        return Ok(());
                    };
                    let Ok(total) = image.displacement_from(center, context) else {
                        records.outcomes[0] = CellOutcome::Refused {
                            component: 0,
                            stage: RefusalStage::Reading,
                            cause: None,
                            critical_row: None,
                        };
                        return Ok(());
                    };
                    let Ok(error) = nominal.displacement_from(center, context) else {
                        records.outcomes[0] = CellOutcome::Refused {
                            component: 0,
                            stage: RefusalStage::Reading,
                            cause: None,
                            critical_row: None,
                        };
                        return Ok(());
                    };
                    let total = if total < error { error } else { total };
                    let values = [
                        center.get(),
                        total.get(),
                        error.get(),
                        lower.get(),
                        upper.get(),
                    ];
                    for (role, value) in values.into_iter().enumerate() {
                        store_named_point(&mut self.core.channels[5 * function + role], value)?;
                    }
                }
                records.outcomes[0] = CellOutcome::Completed;
                Ok(())
            }};
        }
        let format = match (&detached.scratch, &*record_set) {
            (NativeScratch::Binary32(_), NativeRecords::Binary32(_)) => Format::Binary32,
            (NativeScratch::Binary64(_), NativeRecords::Binary64(_)) => Format::Binary64,
            _ => return Err(LoanError::WrongLoan),
        };
        match format {
            Format::Binary32 => {
                evaluate!(
                    f32,
                    Binary32,
                    Binary32,
                    guards_f32,
                    evaluate_published_f32,
                    Binary32,
                    evaluate_endpoint_f32
                )
            }
            Format::Binary64 => {
                evaluate!(
                    f64,
                    Binary64,
                    Binary64,
                    guards_f64,
                    evaluate_published_f64,
                    Binary64,
                    evaluate_endpoint_f64
                )
            }
        }
    }

    /// Traverse the sealed entry table with one reusable map scratch allocation.
    /// # Errors
    /// Refuses a substituted declaration or exhausted Work before any source load.
    #[expect(
        clippy::too_many_lines,
        reason = "both scalar formats share one cell-atomic traversal"
    )]
    fn evaluate_entry_tile_sincos(
        &mut self,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        use crate::loan::retained_sincos::{
            SincosEndpointPair,
            critical_image::{self, CriticalImageFailure, Faces, Selection},
            payload::{CellOutcome, NativeRecords, NativeScratch, PointRecord, RefusalStage},
            stages,
        };
        account.authenticate(self.core.identity.account)?;
        let detached = self.sincos.as_mut().ok_or(LoanError::WrongLoan)?;
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let mut record_set = payload
            .records
            .try_borrow_mut()
            .map_err(|_| LoanError::WrongLoan)?;
        if matches!(
            detached.scratch,
            crate::loan::retained_sincos::payload::NativeScratch::None
        ) && match &*record_set {
            crate::loan::retained_sincos::payload::NativeRecords::Entry32(tile) => {
                tile.records.entries.shape()[0] == 0
            }
            crate::loan::retained_sincos::payload::NativeRecords::Entry64(tile) => {
                tile.records.entries.shape()[0] == 0
            }
            _ => false,
        } {
            crate::loan::retained_sincos::stages::prepay_evaluation(
                payload.plan,
                &mut account.ledger,
            )?;
            return Ok(());
        }
        macro_rules! traverse {
            ($float:ty, $scratch:ident, $entry:ident, $endpoint:ident, $evaluate:ident, $guards:ident) => {{
                let NativeScratch::$scratch(scratch) = &mut detached.scratch else {
                    return Err(LoanError::WrongLoan);
                };
                let NativeRecords::$entry(tile) = &mut *record_set else {
                    return Err(LoanError::WrongLoan);
                };
                let entries = &tile.records.entries;
                let [cells, components] = entries.shape();
                let cells = usize::try_from(cells).map_err(|_| LoanError::CountOverflow)?;
                let components =
                    usize::try_from(components).map_err(|_| LoanError::CountOverflow)?;
                let logical = cells
                    .checked_mul(components)
                    .ok_or(LoanError::CountOverflow)?;
                if !Rc::ptr_eq(tile.point.input(), entries)
                    || tile.records.rows.len()
                        != logical.checked_add(1).ok_or(LoanError::CountOverflow)?
                    || tile.native.outcomes.len() != cells
                    || tile.native.points.len()
                        != logical.checked_mul(3).ok_or(LoanError::CountOverflow)?
                    || tile.operations.len() != tile.laws.len()
                    || self.core.channels.len() != tile.point.outputs().len()
                    || self.core.declaration.original().len() != tile.point.outputs().len()
                {
                    return Err(LoanError::LayoutMismatch);
                }
                for (ordinal, (symbol, channel)) in tile
                    .point
                    .outputs()
                    .iter()
                    .zip(&self.core.channels)
                    .enumerate()
                {
                    let nrz_bindings::ManagedSymbol::Quantity(selected) =
                        &self.core.declaration.original()[ordinal]
                    else {
                        return Err(LoanError::TargetMismatch);
                    };
                    if symbol.node() != selected.node()
                        || !symbol.shares_graph(selected)
                        || channel.extent.rows() != cells
                        || channel.extent.columns() != components
                        || channel.format != Format::of::<$float>()
                    {
                        return Err(LoanError::TargetMismatch);
                    }
                }
                for (law, operation) in tile.laws.iter().zip(&tile.operations) {
                    let attachment = law.sincos()?;
                    attachment.validate()?;
                    account.ledger.with_work_phase(
                        crate::loan::FAMILY,
                        "sincos tile law authentication",
                        |budget| operation.authenticate(attachment.law(), budget),
                    )?;
                }
                for index in 0..logical {
                    let cell = index % cells;
                    let component = index / cells;
                    let cell_id = u32::try_from(cell).map_err(|_| LoanError::CountOverflow)?;
                    let component_id =
                        u32::try_from(component).map_err(|_| LoanError::CountOverflow)?;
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
                    let end = tile.records.rows[index + 1].dependency_offset;
                    let count = end
                        .checked_sub(record.dependency_offset)
                        .ok_or(LoanError::TargetMismatch)?;
                    let roles = if record.endpoints.is_some() {
                        PointRecord::interval(count)
                    } else {
                        PointRecord::named(count)
                    };
                    let target = tile
                        .point
                        .outputs()
                        .first()
                        .and_then(|symbol| symbol.named_point_target())
                        .ok_or(LoanError::TargetMismatch)?;
                    let support = target
                        .support_at(cell_id, component_id)
                        .ok_or(LoanError::TargetMismatch)?;
                    let interval = matches!(
                        support,
                        nrz_bindings::NamedPointSupport::DeclaredInterval {
                            lower_closed: true,
                            upper_closed: true,
                            ..
                        }
                    );
                    if !Rc::ptr_eq(row.entries(), entries)
                        || row.row_ordinal() != ordinal
                        || !std::ptr::eq(row.original(), operation.original().as_ref())
                        || target.witness_row(cell_id, component_id) != Some(ordinal)
                        || interval != record.endpoints.is_some()
                        || !tile.native.points[index * 3..][..3].iter().zip(roles).all(
                            |(point, mut role)| {
                                role.dependency_start = record.dependency_offset;
                                role.stratum = tile.native.points[index * 3].stratum;
                                point.matches_selection(&role)
                            },
                        )
                    {
                        return Err(LoanError::TargetMismatch);
                    }
                }
                stages::prepay_evaluation(payload.plan, &mut account.ledger)?;
                let critical_stride = if logical == 0 {
                    0
                } else {
                    tile.native.critical.len() / logical
                };
                for cell in 0..cells {
                    if !bit(&detached.demand, cell) {
                        continue;
                    }
                    if !bit(&detached.ready, cell) {
                        tile.native.outcomes[cell] = CellOutcome::MissingInput;
                        continue;
                    }
                    tile.native.outcomes[cell] = CellOutcome::Pending;
                    let mut failure = None;
                    for component in 0..components {
                        let index = component * cells + cell;
                        let ordinal = entries
                            .row_ordinal(cell, component)
                            .ok_or(LoanError::TargetMismatch)?;
                        let row = &tile.prepared[ordinal];
                        let record = &tile.records.rows[index];
                        let law = tile.laws[record.law_ordinal].sincos()?.law();
                        let lowerings = tile
                            .point
                            .component_lowerings(component)
                            .ok_or(LoanError::TargetMismatch)?;
                        let selection = Selection {
                            sine: lowerings
                                .iter()
                                .any(|lowering| lowering.builtin() == TrigBuiltin::Sine),
                            cosine: lowerings
                                .iter()
                                .any(|lowering| lowering.builtin() == TrigBuiltin::Cosine),
                        };
                        let start = record.dependency_offset;
                        let mut results = [None; 3];
                        let mut nominal_input = None;
                        for (point_index, slot) in results.iter_mut().enumerate() {
                            let literal = match (record.endpoints, point_index) {
                                (Some(SincosEndpointPair::$endpoint(values)), 0 | 1) => {
                                    Some(values[point_index])
                                }
                                (Some(SincosEndpointPair::$endpoint(_)) | None, _) => None,
                                _ => return Err(LoanError::WrongLoan),
                            };
                            let input = if let Some(value) = literal {
                                Ok(value)
                            } else {
                                row.evaluate_point(context, scratch, |leaf, entry| {
                                    let dependency = tile
                                        .records
                                        .dependencies
                                        .get(start + leaf)
                                        .ok_or(crate::NumericalInputFailure::Original)?;
                                    let load = |selection: crate::loan::ExternalPinSelection| {
                                        self.core
                                            .external
                                            .get(selection.use_ordinal())
                                            .ok_or(LoanError::TargetMismatch)?
                                            .read_named_point::<$float>(selection.channel(), entry)
                                    };
                                    let value = load(dependency.value)
                                        .map_err(|_| crate::NumericalInputFailure::Original)?;
                                    let error = load(dependency.error)
                                        .map_err(|_| crate::NumericalInputFailure::Original)?;
                                    Ok((value, error))
                                })
                                .map_err(crate::PreparedTrigFailure::from)
                            };
                            let output = input.and_then(|input| {
                                law.$evaluate(tile.native.points[index * 3].stratum, input, context)
                                    .map(|output| (input, output))
                            });
                            let (input, output) = match output {
                                Ok(value) => value,
                                Err(error) => {
                                    let cause = match error {
                                        crate::PreparedTrigFailure::Native(cause) => Some(cause),
                                        _ => None,
                                    };
                                    failure = Some(CellOutcome::Refused {
                                        component,
                                        stage: RefusalStage::Point,
                                        cause,
                                        critical_row: None,
                                    });
                                    break;
                                }
                            };
                            if point_index == 2 {
                                nominal_input = Some(input);
                            }
                            let point = 3 * index + point_index;
                            tile.native.points[point].active =
                                u8::try_from(output.alternatives.iter().flatten().count())
                                    .map_err(|_| LoanError::CountOverflow)?;
                            for (alternative, value) in output.alternatives.iter().enumerate() {
                                tile.native.alternatives[2 * point + alternative] = *value;
                            }
                            *slot = Some(output);
                        }
                        if failure.is_some() {
                            break;
                        }
                        let input = nominal_input.ok_or(LoanError::WrongLoan)?;
                        let guards = law.$guards()?;
                        let (_, rows) = law.critical_support()?;
                        let lower = results[0].ok_or(LoanError::WrongLoan)?;
                        let upper = results[1].ok_or(LoanError::WrongLoan)?;
                        let nominal = results[2].ok_or(LoanError::WrongLoan)?;
                        let interval_image = if let Some(pair) = record.endpoints {
                            let SincosEndpointPair::$endpoint([lower_bound, upper_bound]) = pair
                            else {
                                return Err(LoanError::WrongLoan);
                            };
                            if input.lower().get() < lower_bound.upper().get()
                                || input.upper().get() > upper_bound.lower().get()
                            {
                                failure = Some(CellOutcome::Refused {
                                    component,
                                    stage: RefusalStage::Point,
                                    cause: None,
                                    critical_row: None,
                                });
                                break;
                            }
                            let decisions = match critical_image::classify(
                                rows,
                                guards,
                                lower_bound,
                                upper_bound,
                                Faces {
                                    lower_closed: true,
                                    upper_closed: true,
                                },
                                selection,
                            ) {
                                Ok(decisions) => decisions,
                                Err(CriticalImageFailure::UnresolvedMembership { row }) => {
                                    failure = Some(CellOutcome::Refused {
                                        component,
                                        stage: RefusalStage::Critical,
                                        cause: None,
                                        critical_row: Some(row),
                                    });
                                    break;
                                }
                                Err(_) => return Err(LoanError::WrongLoan),
                            };
                            for (row, status) in decisions.active().iter().enumerate() {
                                if let Some(status) = status {
                                    let critical =
                                        &mut tile.native.critical[index * critical_stride + row];
                                    critical.row = row;
                                    critical.active = true;
                                    critical.status = *status;
                                }
                            }
                            Some(
                                critical_image::image(rows, &decisions, lower, upper, selection)
                                    .map_err(|_| LoanError::WrongLoan)?,
                            )
                        } else {
                            for (row, guard) in guards.iter().take(rows.rows().len()).enumerate() {
                                let requested = match rows.rows()[row].component() {
                                    nrz_bindings::readings::algebra::CriticalComponent::Sine => {
                                        selection.sine
                                    }
                                    nrz_bindings::readings::algebra::CriticalComponent::Cosine => {
                                        selection.cosine
                                    }
                                };
                                if !requested {
                                    continue;
                                }
                                let status = guard
                                    .as_ref()
                                    .ok_or(LoanError::WrongLoan)?
                                    .classify(input, input, true, true);
                                let critical =
                                    &mut tile.native.critical[index * critical_stride + row];
                                critical.row = row;
                                critical.active = true;
                                critical.status = status;
                                if status == SincosCriticalStatus::Unresolved {
                                    failure = Some(CellOutcome::Refused {
                                        component,
                                        stage: RefusalStage::Critical,
                                        cause: None,
                                        critical_row: Some(row),
                                    });
                                    break;
                                }
                            }
                            None
                        };
                        if failure.is_some() {
                            break;
                        }
                        for (function, lowering) in lowerings.iter().enumerate() {
                            let select = |output: nrz_scalar::SincosOutput<$float>| match lowering
                                .builtin()
                            {
                                TrigBuiltin::Sine => Ok(output.sine),
                                TrigBuiltin::Cosine => Ok(output.cosine),
                                TrigBuiltin::Arctangent => Err(LoanError::UnsupportedContract),
                            };
                            let (lower, upper) = if let Some(image) = interval_image {
                                let enclosure = match lowering.builtin() {
                                    TrigBuiltin::Sine => image.sine,
                                    TrigBuiltin::Cosine => image.cosine,
                                    TrigBuiltin::Arctangent => None,
                                }
                                .ok_or(LoanError::WrongLoan)?;
                                (enclosure.lower(), enclosure.upper())
                            } else {
                                (select(lower)?.lower(), select(upper)?.upper())
                            };
                            let nominal = select(nominal)?;
                            let a = nominal.lower().get();
                            let b = nominal.upper().get();
                            let midpoint = if (b - a).is_finite() {
                                (b - a).mul_add(0.5 as $float, a)
                            } else {
                                b.mul_add(0.5 as $float, a * (0.5 as $float))
                            };
                            let values = (|| -> Result<[$float; 5], LoanError> {
                                let center = Finite::new(midpoint)
                                    .map_err(|_| LoanError::UnsupportedContract)?;
                                let image = Enclosure::new(lower.get(), upper.get())
                                    .map_err(|_| LoanError::UnsupportedContract)?;
                                let total = image
                                    .displacement_from(center, context)
                                    .map_err(|_| LoanError::UnsupportedContract)?;
                                let error = nominal
                                    .displacement_from(center, context)
                                    .map_err(|_| LoanError::UnsupportedContract)?;
                                let total = if total < error { error } else { total };
                                Ok([
                                    center.get(),
                                    total.get(),
                                    error.get(),
                                    lower.get(),
                                    upper.get(),
                                ])
                            })();
                            let Ok(values) = values else {
                                failure = Some(CellOutcome::Refused {
                                    component,
                                    stage: RefusalStage::Reading,
                                    cause: None,
                                    critical_row: None,
                                });
                                break;
                            };
                            for (role, value) in values.into_iter().enumerate() {
                                store_entry_named_point(
                                    &mut self.core.channels[5 * function + role],
                                    cell,
                                    component,
                                    value,
                                )?;
                            }
                        }
                        if failure.is_some() {
                            break;
                        }
                    }
                    if let Some(outcome) = failure {
                        clear_entry_cell(&mut self.core.channels, cell, components);
                        tile.native.outcomes[cell] = outcome;
                    } else {
                        tile.native.outcomes[cell] = CellOutcome::Completed;
                    }
                }
                Ok(())
            }};
        }
        let format = match (&detached.scratch, &*record_set) {
            (NativeScratch::Binary32(_), NativeRecords::Entry32(_)) => Format::Binary32,
            (NativeScratch::Binary64(_), NativeRecords::Entry64(_)) => Format::Binary64,
            _ => return Err(LoanError::WrongLoan),
        };
        match format {
            Format::Binary32 => traverse!(
                f32,
                Binary32,
                Entry32,
                Binary32,
                evaluate_entry_endpoint_f32,
                guards_f32
            ),
            Format::Binary64 => traverse!(
                f64,
                Binary64,
                Entry64,
                Binary64,
                evaluate_entry_endpoint_f64,
                guards_f64
            ),
        }
    }

    /// Validate every tile cell's terminal state and joint channel flags.
    fn validate_entry_cells(&self, account: &mut ExecutionAccount) -> Result<(), LoanError> {
        use crate::loan::retained_sincos::payload::{CellOutcome, NativeRecords};
        let Some(detached) = &self.sincos else {
            return Ok(());
        };
        let payload = self.core.bundle.sincos.get().ok_or(LoanError::WrongLoan)?;
        let records = payload
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        let outcomes = match &*records {
            NativeRecords::Entry32(tile) => &tile.native.outcomes,
            NativeRecords::Entry64(tile) => &tile.native.outcomes,
            NativeRecords::Isolation32(_)
            | NativeRecords::Isolation64(_)
            | NativeRecords::Binary32(_)
            | NativeRecords::Binary64(_)
            | NativeRecords::Phase32(_)
            | NativeRecords::Phase64(_) => return Ok(()),
        };
        account.authenticate(self.core.identity.account)?;
        let cells = outcomes.len();
        let channels = self.core.channels.len();
        let components = self
            .core
            .channels
            .first()
            .map_or(0, |channel| channel.extent.columns());
        let visits = cells
            .checked_add(
                channels
                    .checked_mul(cells)
                    .and_then(|n| n.checked_mul(components))
                    .ok_or(LoanError::CountOverflow)?,
            )
            .ok_or(LoanError::CountOverflow)?;
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "sincos tile terminal validation",
            |budget| {
                charge(budget, visits)?;
                if self.core.channels.iter().any(|channel| {
                    channel.extent.rows() != cells || channel.extent.columns() != components
                }) {
                    return Err(LoanError::LayoutMismatch);
                }
                for (cell, outcome) in outcomes.iter().enumerate() {
                    let demand = bit(&detached.demand, cell);
                    let ready = bit(&detached.ready, cell);
                    let mut filled = true;
                    let mut empty = true;
                    for channel in &self.core.channels {
                        for component in 0..components {
                            let present =
                                bit(&channel.payload.components, cell + cells * component);
                            filled &= present;
                            empty &= !present;
                        }
                    }
                    let valid = match outcome {
                        CellOutcome::Completed => demand && ready && filled,
                        CellOutcome::NotRequested => !demand && empty,
                        CellOutcome::MissingInput => demand && !ready && empty,
                        CellOutcome::Refused { .. } => demand && ready && empty,
                        CellOutcome::Pending => false,
                    };
                    if !valid {
                        return Err(LoanError::CoverageMismatch);
                    }
                }
                Ok(())
            },
        )
    }

    /// Inspect the common Bundle debit rather than maintaining a member inventory.
    #[cfg(test)]
    pub(in crate::loan) fn sincos_debit(
        &self,
        heap: &Heap,
    ) -> Result<(usize, Option<Format>, usize, usize), LoanError> {
        self.member_debit(heap, crate::loan::registry::GeneralHeaderDebit::Bundle)
    }

    /// Read either real side of the admitted cleanup inventory.
    #[cfg(test)]
    pub(in crate::loan) fn member_debit(
        &self,
        heap: &Heap,
        header: crate::loan::registry::GeneralHeaderDebit,
    ) -> Result<(usize, Option<Format>, usize, usize), LoanError> {
        use crate::loan::registry::DebitOwner;
        let group = heap.loans.general_group(self.core.identity)?;
        let index = header.index(self.core.channels.len())?;
        let (slot, key) = *group.debits.get(index).ok_or(LoanError::WrongLoan)?;
        let debit = heap
            .loans
            .debits
            .get(slot)
            .and_then(Option::as_ref)
            .filter(|debit| debit.key == key)
            .ok_or(LoanError::WrongLoan)?;
        let DebitOwner::General { format, .. } = debit.owner else {
            return Err(LoanError::WrongLoan);
        };
        Ok((group.debits.len(), format, debit.elements, debit.bytes))
    }

    /// Borrow the detached words and immutable retained member without exposing mutation.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "masked traversal follows this admitted owner")
    )]
    pub(in crate::loan) fn sincos_payload(
        &self,
    ) -> Option<(
        &crate::loan::retained_sincos::payload::Detached,
        &crate::loan::retained_sincos::payload::RetainedPayload,
    )> {
        Some((
            self.sincos.as_ref()?,
            self.core.bundle.sincos.get()?.as_ref(),
        ))
    }

    /// Diagnostic locator cannot publish, cancel or regain writable ownership.
    #[must_use]
    pub const fn ticket(&self) -> GeneralLoanTicket {
        GeneralLoanTicket {
            identity: self.core.identity,
        }
    }

    /// Number of independently typed channels in this admitted bundle.
    #[must_use]
    pub const fn channels(&self) -> usize {
        self.core.channels.len()
    }

    /// Read one requested first-channel root from this owner's reserved root backing.
    /// # Errors
    /// Refuses a cell outside the first channel's original extent.
    pub(crate) fn root_selected(&self, cell: usize) -> Result<bool, LoanError> {
        let rows = self
            .core
            .channels
            .first()
            .ok_or(LoanError::LayoutMismatch)?
            .extent
            .rows();
        if cell >= rows {
            return Err(LoanError::LayoutMismatch);
        }
        self.core
            .roots
            .get(cell)
            .copied()
            .ok_or(LoanError::LayoutMismatch)
    }

    /// Store one binary32 component after its exact channel, bounds and Work checks.
    /// # Errors
    /// Refuses a foreign account, wrong format, out-of-range component or exhausted Work.
    pub fn write_f32(
        &mut self,
        ordinal: usize,
        cell: usize,
        component: usize,
        value: f32,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        self.write(ordinal, cell, component, value, account)
    }

    /// Store one binary64 component after its exact channel, bounds and Work checks.
    /// # Errors
    /// Refuses a foreign account, wrong format, out-of-range component or exhausted Work.
    pub fn write_f64(
        &mut self,
        ordinal: usize,
        cell: usize,
        component: usize,
        value: f64,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        self.write(ordinal, cell, component, value, account)
    }

    /// Share one checked selected-component setter across the two native formats.
    pub(in crate::loan) fn write<P: Scalar + 'static>(
        &mut self,
        ordinal: usize,
        cell: usize,
        component: usize,
        value: P,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        if self.sincos.is_some() {
            return Err(LoanError::UnsupportedContract);
        }
        account.authenticate(self.core.identity.account)?;
        let channel = self
            .core
            .channels
            .get_mut(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        if channel.format != Format::of::<P>()
            || cell >= channel.extent.rows()
            || component >= channel.extent.columns()
        {
            return Err(LoanError::LayoutMismatch);
        }
        let address = channel.layout.components.index(cell, component)?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general write component", |budget| {
                charge(budget, 1)?;
                channel.payload.matrix.write(address, value)?;
                set(
                    &mut channel.payload.components,
                    cell + channel.extent.rows() * component,
                    true,
                );
                Ok(())
            })
    }

    /// Omit a cell without loading or erasing its numerical bytes.
    /// # Errors
    /// Refuses a foreign account, out-of-range cell or exhausted Work before changing flags.
    pub fn clear_cell(
        &mut self,
        ordinal: usize,
        cell: usize,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        if self.sincos.is_some() {
            return Err(LoanError::UnsupportedContract);
        }
        account.authenticate(self.core.identity.account)?;
        let channel = self
            .core
            .channels
            .get_mut(ordinal)
            .ok_or(LoanError::TargetMismatch)?;
        if cell >= channel.extent.rows() {
            return Err(LoanError::LayoutMismatch);
        }
        let rows = channel.extent.rows();
        let components = channel.extent.columns();
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general clear cell", |budget| {
                charge(
                    budget,
                    components.checked_add(1).ok_or(LoanError::CountOverflow)?,
                )?;
                for component in 0..components {
                    set(
                        &mut channel.payload.components,
                        cell + rows * component,
                        false,
                    );
                }
                set(&mut channel.payload.complete, cell, false);
                Ok(())
            })
    }
}

impl Heap {
    /// Reserve a general managed loan with independent channels and original pinned targets.
    /// A refusal returns the original request, including its funded external uses.
    pub fn request_general_loan(
        &mut self,
        request: crate::loan::GeneralNativeRequest,
        account: &mut ExecutionAccount,
    ) -> GeneralLoanRequest {
        match super::admission::general::request(self, request, account) {
            Ok(loan) => GeneralLoanRequest::Granted(loan),
            Err((error, request)) => GeneralLoanRequest::Refused(error, request),
        }
    }

    /// Check the selected general subset and publish all channels in one transaction.
    pub fn handback_general_loan(
        &mut self,
        loan: OwnedGeneralLoan,
        account: &mut ExecutionAccount,
    ) -> GeneralHandbackOutcome {
        if let Err(error) = account.authenticate(loan.core.identity.account) {
            return GeneralHandbackOutcome::Repair(error, loan);
        }
        if let Err(error) = loan
            .validate_isolation(self, account)
            .and_then(|()| loan.validate_entry_cells(account))
        {
            return GeneralHandbackOutcome::Repair(error, loan);
        }
        super::publication::general::handback(self, loan, account)
    }

    /// Cancel one authenticated general loan using its prepaid cleanup receipt.
    pub fn cancel_general_loan(
        &mut self,
        loan: OwnedGeneralLoan,
        account: &mut ExecutionAccount,
    ) -> GeneralCancelOutcome {
        let identity = loan.core.identity;
        let authentication = account
            .authenticate(identity.account)
            .and_then(|()| self.loans.general_group(identity).map(|_| ()))
            .and_then(|()| self.authenticate_general_reservations(identity))
            .and_then(|()| self.authenticate_general_debits(identity, false));
        if let Err(error) = authentication {
            return GeneralCancelOutcome::Rejected(error, loan);
        }
        let revision = match self.loans.terminal_revision() {
            Ok(revision) => revision,
            Err(error) => return GeneralCancelOutcome::Rejected(error, loan),
        };
        let current = self.loans.general_group(identity).is_ok_and(|group| {
            matches!(&group.state, crate::loan::registry::GeneralState::Out(witness)
                if witness.ptr_eq(&Rc::downgrade(&loan.core.witness)))
        });
        if !current {
            return GeneralCancelOutcome::Rejected(LoanError::WrongLoan, loan);
        }
        let ticket = loan.ticket();
        drop(loan);
        self.finish_general_retirement(
            identity,
            revision,
            crate::loan::AbsenceReason::Cancelled,
            true,
        );
        GeneralCancelOutcome::Cancelled(ticket)
    }
}

/// Store one already prepaid singleton role after full admission authentication.
fn store_named_point<P: Scalar + 'static>(
    channel: &mut GeneralLoanChannel,
    value: P,
) -> Result<(), LoanError> {
    if channel.format != Format::of::<P>()
        || channel.extent.rows() != 1
        || channel.extent.columns() != 1
    {
        return Err(LoanError::LayoutMismatch);
    }
    let address = channel.layout.components.index(0, 0)?;
    channel.payload.matrix.write(address, value)?;
    set(&mut channel.payload.components, 0, true);
    Ok(())
}

/// Store one already prepaid tile role at its checked cell and component.
pub(in crate::loan) fn store_entry_named_point<P: Scalar + 'static>(
    channel: &mut GeneralLoanChannel,
    cell: usize,
    component: usize,
    value: P,
) -> Result<(), LoanError> {
    if channel.format != Format::of::<P>()
        || cell >= channel.extent.rows()
        || component >= channel.extent.columns()
    {
        return Err(LoanError::LayoutMismatch);
    }
    let address = channel.layout.components.index(cell, component)?;
    channel.payload.matrix.write(address, value)?;
    set(
        &mut channel.payload.components,
        cell + channel.extent.rows() * component,
        true,
    );
    Ok(())
}

/// Clear one failed tile cell's prospective mask across every output role.
pub(in crate::loan) fn clear_entry_cell(
    channels: &mut [GeneralLoanChannel],
    cell: usize,
    components: usize,
) {
    for channel in channels {
        for component in 0..components {
            set(
                &mut channel.payload.components,
                cell + channel.extent.rows() * component,
                false,
            );
        }
    }
}

/// Private core width is counted in the native owner reservation.
/// ´test:unit:loan-general-core-layout´
#[test]
fn loan_general_core_layout() {
    assert_eq!(size_of::<GeneralCore>(), 616);
}
impl<P: Scalar + 'static> IsolationRetained<P> {
    /// Only the checked export path has write access to the four slabs.
    fn render(
        &mut self,
        channels: &mut [GeneralLoanChannel],
        detached: &mut Detached,
        context: &ArithmeticContext,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        charge(budget, self.outcomes.len() + self.rows.len())?;
        for (index, row) in self.rows.iter_mut().enumerate() {
            if row.kind == IsolationKind::Inactive || row.numerical {
                continue;
            }
            clear_entry_cell(channels, index, 1);
            let question = &self.request.queries[row.query];
            if let Some(values) =
                crate::loan::sinusoid_isolation::export::faces::<P>(question, row, context, budget)?
            {
                charge(budget, 4)?;
                for (channel, value) in channels.iter_mut().zip(values) {
                    store_entry_named_point(channel, index, 0, value)?;
                }
                row.numerical = true;
            }
        }
        detached.ready.copy_from_slice(&detached.demand);
        Ok(())
    }

    /// Check the entire association and all completion bits before ownership moves.
    fn validate_publication(
        &self,
        external: &[GeneralExternalUse],
        channels: &[GeneralLoanChannel],
        detached: &Detached,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        let n = self.rows.len();
        let c = self.outcomes.len();
        let visits = n
            .checked_add(n.div_ceil(64))
            .and_then(|v| v.checked_mul(4))
            .and_then(|v| v.checked_add(c))
            .and_then(|v| v.checked_add(n))
            .ok_or(LoanError::CountOverflow)?;
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "cover handback validation",
            |ledger| charge(ledger, visits),
        )?;
        self.request.authenticate(
            heap,
            external.iter().map(|source| match source {
                GeneralExternalUse::General(pin) => Ok(pin.as_ref()),
                GeneralExternalUse::Fixed(_) => Err(LoanError::WrongLoan),
            }),
            account,
        )?;
        if c != self.request.queries.len()
            || n != self.request.capacity
            || channels.len() != 4
            || detached.demand != detached.ready
        {
            return Err(LoanError::CoverageMismatch);
        }
        let mut start = 0;
        for (query, (item, outcome)) in self.request.queries.iter().zip(&self.outcomes).enumerate()
        {
            let forest = item.certificate();
            if !bit(&detached.ready, query)
                || outcome.start != start
                || outcome.complete != forest.complete
                || outcome.count != forest.nodes.len()
            {
                return Err(LoanError::CoverageMismatch);
            }
            for (node, original) in forest.nodes.iter().enumerate() {
                let row = self.rows[start + node];
                let parameter = original
                    .parent
                    .map_or(node, |p| self.rows[start + p].parameter);
                if row.query != query
                    || row.node != node
                    || row.parameter != parameter
                    || row.kind != crate::loan::sinusoid_isolation::classify(original)
                {
                    return Err(LoanError::CoverageMismatch);
                }
            }
            start += outcome.count;
        }
        for (cell, row) in self.rows.iter().enumerate() {
            if (cell >= start && row.kind != IsolationKind::Inactive)
                || (row.kind == IsolationKind::Inactive && row.numerical)
                || channels
                    .iter()
                    .any(|channel| bit(&channel.payload.components, cell) != row.numerical)
            {
                return Err(LoanError::CoverageMismatch);
            }
        }
        Ok(())
    }
}
