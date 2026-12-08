// SPDX-License-Identifier: AGPL-3.0-only
//! A published paired Square supplies both value and derivative to the next Square.

use super::{
    SquarePairCellOutcome, SquarePairError, SquarePairNumericalError, SquarePairPin,
    SquarePairPublished,
};
use crate::loan::{
    ExternalPinSelection, GeneralCancelOutcome, GeneralChannelGeometry, GeneralHandbackOutcome,
    GeneralInputUse, GeneralLoanRequest, GeneralLoanTicket, GeneralNativeRequest,
    GeneralScalarFormat, GeneralTargetChannel, GeneralTileDeclaration, LoanError,
    ManagedMembershipOutcome, ManagedMembershipRequest, OwnedGeneralLoan,
};
use crate::{
    CheckedOperation, Coverage, ExecutionAccount, ExecutionLimits, Heap, HostTileDeclaration,
    MaskVersion,
};
use nrz_bindings::readings::algebra::{Location, limits::BudgetKind};
use nrz_bindings::{
    Budget, CheckedSensitivity, ManagedInventory, ManagedSymbol, SquarePairHeader,
    SquarePairSymbols,
};
use nrz_scalar::{ArithmeticContext, Enclosure, Finite};
use std::{mem::size_of, rc::Rc};

/// A checked next Square carries the original derivative target and one general source use.
#[derive(Debug)]
pub struct SquarePairContinuationRequest {
    /// Funded original published pair, returned on refusal.
    input: SquarePairPin,
    /// Checked immediate unary Square.
    operation: CheckedOperation,
    /// Fresh value output and its original companion targets.
    destination: HostTileDeclaration<f64>,
    /// Exact selected original cells.
    demand: MaskVersion,
    /// Per-request invocation and schedule envelope.
    limits: ExecutionLimits,
    /// Complete original-coordinate derivative graph proof.
    proof: Rc<CheckedSensitivity>,
    /// Source and original coordinate identities.
    symbols: SquarePairHeader,
    /// Checked six-channel inventory, moved to membership during admission.
    inventory: Option<(Vec<ManagedSymbol>, ManagedInventory)>,
    /// Exact original host power represented by this continuation.
    power: i64,
}

impl SquarePairContinuationRequest {
    /// Check the exact original power and output targets before numerical admission.
    /// The error returns the unchanged source use for retry or release.
    /// # Errors
    /// Refuses a substituted member, source, coordinate, target or symbolic budget.
    #[expect(
        clippy::result_large_err,
        reason = "boxing the returned funded pin would add an uncharged allocation"
    )]
    pub fn check(
        input: SquarePairPin,
        operation: CheckedOperation,
        destination: HostTileDeclaration<f64>,
        demand: MaskVersion,
        limits: ExecutionLimits,
        symbolic: &mut Budget,
    ) -> Result<Self, (SquarePairError, SquarePairPin)> {
        let checked = (|| {
            let bundle = input
                .pin
                .record
                .bundle
                .payload
                .get()
                .ok_or(LoanError::WrongLoan)?;
            let channels = bundle.declaration.inventory().channels();
            let ManagedSymbol::Parameter(previous) =
                channels.get(3).ok_or(LoanError::WrongLoan)?.symbol()
            else {
                return Err(SquarePairError::Authority);
            };
            if channels.len() != 6
                || !matches!(channels[0].symbol(),
                ManagedSymbol::Quantity(value) if value == input.result.value())
            {
                return Err(SquarePairError::Authority);
            }
            let power = input
                .power
                .checked_mul(2)
                .ok_or(SquarePairError::Resource)?;
            let symbols = SquarePairSymbols::check_continuation(
                &input.symbols,
                &input.result,
                previous,
                &destination.symbols,
                symbolic,
            )
            .map_err(|_| SquarePairError::Authority)?;
            let proof = crate::statistics::check_square_power(
                &operation,
                &input.original,
                input.symbols.coordinate(),
                power,
            )
            .map_err(super::ApplicationError::from)?;
            let (symbols, selected, inventory) = symbols.into_parts();
            Ok((proof, symbols, selected, inventory, power))
        })();
        match checked {
            Ok((proof, symbols, selected, inventory, power)) => Ok(Self {
                input,
                operation,
                destination,
                demand,
                limits,
                proof,
                symbols,
                inventory: Some((selected, inventory)),
                power,
            }),
            Err(error) => Err((error, input)),
        }
    }

    /// Original checked membership is returned after any admission refusal.
    #[must_use]
    pub fn inventory(&self) -> Option<&ManagedInventory> {
        self.inventory.as_ref().map(|(_, inventory)| inventory)
    }

    /// The original use remains available until this request is admitted.
    #[must_use]
    pub const fn input(&self) -> &SquarePairPin {
        &self.input
    }
}

/// A continuation refusal returns its original pair and all checked targets.
#[derive(Debug)]
pub enum SquarePairContinuationAdmission {
    /// One general owner holds the complete requested pair.
    Ready(OwnedSquarePairContinuation),
    /// No numerical prefix was published.
    Refused(SquarePairError, SquarePairContinuationRequest),
}

/// One writable general owner before joint publication.
#[derive(Debug)]
pub struct OwnedSquarePairContinuation {
    /// One common writable general owner.
    loan: OwnedGeneralLoan,
    /// Retained source, proof, demand and destination.
    request: SquarePairContinuationRequest,
    /// First unavailable selected cell and its original cause.
    first_failure: Option<(usize, SquarePairCellOutcome)>,
    /// Joint completion gate.
    evaluated: bool,
}

/// A storage or account refusal retains the owner for cancellation.
#[derive(Debug)]
pub enum SquarePairContinuationEvaluation {
    /// Every selected cell has a terminal joint outcome.
    Evaluated(OwnedSquarePairContinuation),
    /// The same owner remains repairable or cancellable.
    Rejected(SquarePairError, OwnedSquarePairContinuation),
}

/// General handback either installs all six channels or returns its repair owner.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a repair owner adds uncharged allocation"
)]
pub enum SquarePairContinuationPublication {
    /// Paired result with the original-coordinate proof.
    Published(SquarePairPublished),
    /// No partial result escaped.
    Repair(SquarePairError, OwnedSquarePairContinuation),
}

/// General cancellation keeps the owner on a refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a refused owner adds uncharged allocation"
)]
pub enum SquarePairContinuationCancellation {
    /// The common general owner reached its terminal state.
    Cancelled(GeneralLoanTicket),
    /// The caller still owns the complete writable request.
    Rejected(LoanError, OwnedSquarePairContinuation),
}

impl Heap {
    /// Admit a published paired source through the existing general owner.
    pub fn request_square_pair_continuation(
        &mut self,
        mut request: SquarePairContinuationRequest,
        account: &mut ExecutionAccount,
    ) -> SquarePairContinuationAdmission {
        let prepared = self.prepare_square_pair_continuation(&request, account);
        let (roots, geometry, selections) = match prepared {
            Ok(prepared) => prepared,
            Err(error) => return SquarePairContinuationAdmission::Refused(error, request),
        };
        let Some((selected, inventory)) = request.inventory.take() else {
            return SquarePairContinuationAdmission::Refused(SquarePairError::Phase, request);
        };
        let membership = match self
            .prepare_managed_membership(ManagedMembershipRequest::new(selected, inventory), account)
        {
            ManagedMembershipOutcome::Prepared(membership) => membership,
            ManagedMembershipOutcome::Refused(error, returned) => {
                request.inventory = Some(returned.into_parts());
                return SquarePairContinuationAdmission::Refused(error.into(), request);
            }
        };
        let selected = membership.original().to_vec();
        let retained = match self.retain_general_pin(&request.input.pin, account) {
            Ok(pin) => pin,
            Err(error) => {
                request.inventory = Some((*membership).into_parts());
                return SquarePairContinuationAdmission::Refused(error.into(), request);
            }
        };
        let native = GeneralNativeRequest::new(
            GeneralTileDeclaration::from_membership(membership),
            selected,
            geometry,
            roots,
            vec![GeneralInputUse::General(retained)],
            selections,
        );
        match self.request_general_loan(native, account) {
            GeneralLoanRequest::Granted(loan) => {
                SquarePairContinuationAdmission::Ready(OwnedSquarePairContinuation {
                    loan,
                    request,
                    first_failure: None,
                    evaluated: false,
                })
            }
            GeneralLoanRequest::Refused(error, returned) => {
                request.inventory = Some(returned.declaration.into_membership_parts());
                SquarePairContinuationAdmission::Refused(error.into(), request)
            }
        }
    }

    /// Authenticate original lineage and per-cell resource scope before any reservation.
    #[expect(
        clippy::type_complexity,
        reason = "the private tuple is one native request plan"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "one request plan checks all six original readings before allocating"
    )]
    pub(in crate::loan::application) fn prepare_square_pair_continuation(
        &self,
        request: &SquarePairContinuationRequest,
        account: &mut ExecutionAccount,
    ) -> Result<
        (
            Vec<bool>,
            Vec<GeneralChannelGeometry>,
            Vec<ExternalPinSelection>,
        ),
        SquarePairError,
    > {
        account.authenticate(request.input.pin.record.account)?;
        if request.destination.account != account.identity {
            return Err(LoanError::ForeignAccount.into());
        }
        let source = account.ledger.with_work_phase(
            super::super::FAMILY,
            "Square pair continuation admission",
            |budget| super::super::chain::authenticate_general(self, &request.input.pin, budget),
        )?;
        let channels = &source.channels;
        if channels.len() != 6
            || source.qualified.len() != 6
            || request.inventory().is_none()
            || request.symbols.source() != request.input.result.value()
            || request.symbols.coordinate() != request.input.symbols.coordinate()
            || !request.symbols.continued()
        {
            return Err(SquarePairError::Authority);
        }
        let extent = channels[0].extent;
        let axis = channels[0].axis;
        let input = request
            .operation
            .inputs()
            .first()
            .ok_or(SquarePairError::Authority)?;
        let output = request
            .operation
            .outputs()
            .first()
            .ok_or(SquarePairError::Authority)?;
        let crate::binding::NativeRecipe::Kernel(law) = &request.operation.recipe else {
            return Err(LoanError::UnsupportedContract.into());
        };
        if !matches!(
            law.recipe,
            crate::kernels::contract::Recipe::Elementwise(crate::Elementwise::Square)
        ) || law.inputs.as_ref() != [extent]
            || law.output != extent
            || input.shape().extent() != extent
            || output.shape().extent() != extent
            || input.descriptor() != request.input.result.value().descriptor()
            || output.descriptor() != request.destination.symbols.value().descriptor()
            || request.destination.extent != extent
            || request.destination.axis != axis
            || request.destination.coverage != Coverage::RepresentedInputs
            || extent.columns() != 1
        {
            return Err(LoanError::UnsupportedContract.into());
        }
        for region in [input, output] {
            for entry in region.shape().entries() {
                account
                    .ledger
                    .work(1, Location::new("Square continuation structure"))
                    .map_err(LoanError::from)?;
                if entry.is_zero() {
                    return Err(LoanError::UnsupportedContract.into());
                }
            }
        }
        for (ordinal, channel) in channels.iter().enumerate() {
            account
                .ledger
                .work(1, Location::new("Square continuation channel"))
                .map_err(LoanError::from)?;
            if channel.axis != axis
                || channel.extent != extent
                || channel.format != crate::storage::Format::Binary64
                || source.qualified[ordinal].is_none()
                || channel.layout.gather.is_some()
                || !channel
                    .layout
                    .components
                    .writable_affine()
                    .map_err(LoanError::from)?
            {
                return Err(LoanError::UnsupportedContract.into());
            }
        }
        let version = source.qualified[0]
            .ok_or(LoanError::CoverageMismatch)?
            .layout;
        let mask = self
            .mask(request.demand, version)
            .map_err(LoanError::Mask)?;
        let cells = extent.rows();
        let vertices = cells.checked_mul(6).ok_or(SquarePairError::Resource)?;
        let scratch = vertices
            .checked_mul(size_of::<bool>())
            .and_then(|bytes| {
                bytes.checked_add(cells.checked_mul(size_of::<ExternalPinSelection>())?)
            })
            .and_then(|bytes| {
                bytes.checked_add(6usize.checked_mul(size_of::<GeneralChannelGeometry>())?)
            })
            .ok_or(SquarePairError::Resource)?;
        let at = Location::new("Square continuation request inventory");
        account
            .ledger
            .check(
                BudgetKind::StagedPayloadBytes,
                u64::try_from(scratch).map_err(|_| SquarePairError::Resource)?,
                at,
            )
            .map_err(LoanError::from)?;
        account
            .ledger
            .work(
                u64::try_from(
                    vertices
                        .checked_add(cells)
                        .ok_or(SquarePairError::Resource)?,
                )
                .map_err(|_| SquarePairError::Resource)?,
                at,
            )
            .map_err(LoanError::from)?;
        request
            .limits
            .check(1, law.work.max(vertices))
            .map_err(super::super::ApplicationError::from)?;
        let mut roots = crate::loan::vector(vertices)?;
        for _ in 0..6 {
            for cell in 0..cells {
                roots.push(mask.contains(cell).map_err(LoanError::Mask)?);
            }
        }
        let mut selections = crate::loan::vector(cells)?;
        for _ in 0..cells {
            selections.push(ExternalPinSelection::new(
                0,
                GeneralTargetChannel::General(3),
            ));
        }
        let mut geometry = crate::loan::vector(6)?;
        for _ in 0..6 {
            geometry.push(GeneralChannelGeometry::new(
                axis,
                crate::Layout::contiguous(extent).map_err(|_| SquarePairError::Resource)?,
                GeneralScalarFormat::Binary64,
            ));
        }
        Ok((roots, geometry, selections))
    }

    /// Publish all six continued readings through one common handback.
    pub fn publish_square_pair_continuation(
        &mut self,
        owner: OwnedSquarePairContinuation,
        account: &mut ExecutionAccount,
    ) -> SquarePairContinuationPublication {
        if !owner.evaluated {
            return SquarePairContinuationPublication::Repair(SquarePairError::Phase, owner);
        }
        let OwnedSquarePairContinuation {
            loan,
            request,
            first_failure,
            evaluated,
        } = owner;
        match self.handback_general_loan(loan, account) {
            GeneralHandbackOutcome::Published(tile) => {
                SquarePairContinuationPublication::Published(SquarePairPublished {
                    tile,
                    proof: request.proof,
                    symbols: request.symbols,
                    result: request.destination.symbols.clone(),
                    original: request.input.original,
                    power: request.power,
                    first_failure,
                })
            }
            GeneralHandbackOutcome::Repair(error, loan) => {
                SquarePairContinuationPublication::Repair(
                    error.into(),
                    OwnedSquarePairContinuation {
                        loan,
                        request,
                        first_failure,
                        evaluated,
                    },
                )
            }
        }
    }

    /// Dispose of an admitted continuation through the general owner's prepaid cleanup.
    pub fn cancel_square_pair_continuation(
        &mut self,
        owner: OwnedSquarePairContinuation,
        account: &mut ExecutionAccount,
    ) -> SquarePairContinuationCancellation {
        let OwnedSquarePairContinuation {
            loan,
            request,
            first_failure,
            evaluated,
        } = owner;
        match self.cancel_general_loan(loan, account) {
            GeneralCancelOutcome::Cancelled(ticket) => {
                SquarePairContinuationCancellation::Cancelled(ticket)
            }
            GeneralCancelOutcome::Rejected(error, loan) => {
                SquarePairContinuationCancellation::Rejected(
                    error,
                    OwnedSquarePairContinuation {
                        loan,
                        request,
                        first_failure,
                        evaluated,
                    },
                )
            }
        }
    }
}

impl OwnedSquarePairContinuation {
    /// Evaluate each selected cell from the authenticated predecessor's six readings.
    pub fn evaluate(mut self, account: &mut ExecutionAccount) -> SquarePairContinuationEvaluation {
        if self.evaluated {
            return SquarePairContinuationEvaluation::Rejected(SquarePairError::Phase, self);
        }
        let context = match ArithmeticContext::new() {
            Ok(context) => context,
            Err(error) => return SquarePairContinuationEvaluation::Rejected(error.into(), self),
        };
        match self.evaluate_cells(account, &context) {
            Ok(()) => {
                self.evaluated = true;
                SquarePairContinuationEvaluation::Evaluated(self)
            }
            Err(error) => SquarePairContinuationEvaluation::Rejected(error, self),
        }
    }

    /// Load only qualified original readings before writing a complete output cell.
    fn evaluate_cells(
        &mut self,
        account: &mut ExecutionAccount,
        context: &ArithmeticContext,
    ) -> Result<(), SquarePairError> {
        let source = self.request.input.pin.historical_reader(account)?;
        for cell in 0..self.request.destination.extent.rows() {
            if !self.loan.root_selected(cell)? {
                continue;
            }
            let mut ready = true;
            for ordinal in 0..6 {
                ready &= source.contains(ordinal, cell, account)?;
            }
            if !ready {
                self.first_failure
                    .get_or_insert((cell, SquarePairCellOutcome::MissingInput));
                continue;
            }
            let mut previous = [0.0; 6];
            for (ordinal, value) in previous.iter_mut().enumerate() {
                *value = source.read_f64(ordinal, cell, 0, account)?;
            }
            match continued_readings(previous, cell, context) {
                Ok(values) => {
                    for (ordinal, value) in values.into_iter().enumerate() {
                        self.loan.write_f64(ordinal, cell, 0, value, account)?;
                    }
                }
                Err(reason) => {
                    self.first_failure
                        .get_or_insert((cell, SquarePairCellOutcome::Refused(reason)));
                }
            }
        }
        Ok(())
    }
}

/// Both nominal boxes retain the original nominal tuple's propagated error.
/// Inconsistent predecessor companions are unreachable for an authenticated pair.
fn continued_readings(
    previous: [f64; 6],
    cell: usize,
    context: &ArithmeticContext,
) -> Result<[f64; 6], SquarePairNumericalError> {
    let [
        center,
        total,
        error,
        derivative,
        derivative_total,
        derivative_error,
    ] = previous;
    if [
        center,
        total,
        error,
        derivative,
        derivative_total,
        derivative_error,
    ]
    .iter()
    .any(|value| !value.is_finite())
        || [total, error, derivative_total, derivative_error]
            .iter()
            .any(|value| *value < 0.0)
        || error > total
        || derivative_error > derivative_total
    {
        return Err(SquarePairNumericalError::PredecessorReading);
    }
    let whole = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(total)
            .map_err(|_| SquarePairNumericalError::PredecessorReading)?,
        crate::Elementwise::Square,
        cell,
        context,
    )
    .map_err(SquarePairNumericalError::Value)?;
    let nominal = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(error)
            .map_err(|_| SquarePairNumericalError::PredecessorReading)?,
        crate::Elementwise::Square,
        cell,
        context,
    )
    .map_err(SquarePairNumericalError::Value)?;
    let box_for = |value: f64, radius: f64| -> Result<Enclosure<f64>, SquarePairNumericalError> {
        let point = Enclosure::new(value, value).map_err(SquarePairNumericalError::Derivative)?;
        let bound = Enclosure::new(radius, radius).map_err(SquarePairNumericalError::Derivative)?;
        let lower = point
            .sub(bound, context)
            .map_err(SquarePairNumericalError::Derivative)?
            .lower()
            .get();
        let upper = point
            .add(bound, context)
            .map_err(SquarePairNumericalError::Derivative)?
            .upper()
            .get();
        Enclosure::new(lower, upper).map_err(SquarePairNumericalError::Derivative)
    };
    let twice = Enclosure::new(2.0, 2.0).map_err(SquarePairNumericalError::Derivative)?;
    let derivative_box = twice
        .mul(box_for(center, total)?, context)
        .map_err(SquarePairNumericalError::Derivative)?
        .mul(box_for(derivative, derivative_total)?, context)
        .map_err(SquarePairNumericalError::Derivative)?;
    let nominal_box = twice
        .mul(box_for(center, error)?, context)
        .map_err(SquarePairNumericalError::Derivative)?
        .mul(box_for(derivative, derivative_error)?, context)
        .map_err(SquarePairNumericalError::Derivative)?;
    let candidate =
        Finite::new((2.0 * center) * derivative).map_err(SquarePairNumericalError::Derivative)?;
    let next_error = nominal_box
        .displacement_from(candidate, context)
        .map_err(SquarePairNumericalError::Derivative)?
        .get();
    let next_total = derivative_box
        .displacement_from(candidate, context)
        .map_err(SquarePairNumericalError::Derivative)?
        .get()
        .max(next_error);
    let value_error = nominal.total;
    Ok([
        whole.center,
        whole.total.max(value_error),
        value_error,
        candidate.get(),
        next_total,
        next_error,
    ])
}
