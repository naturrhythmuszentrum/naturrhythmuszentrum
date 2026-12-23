// SPDX-License-Identifier: AGPL-3.0-only
//! A published unary pair supplies checked value and derivative evidence to the next member.

use super::{
    NativeUnaryLaw, UnaryPairCellOutcome, UnaryPairError, UnaryPairNumericalError, UnaryPairPin,
    UnaryPairPublished,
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
    Budget, CheckedLocalChain, ManagedInventory, ManagedSymbol, UnaryPairHeader, UnaryPairSymbols,
};
use nrz_scalar::{ArithmeticContext, Enclosure, Finite};
use std::{mem::size_of, rc::Rc};

impl NativeUnaryLaw {
    /// Evaluate the next six channels through this member's native continuation law.
    fn continued_readings(
        self,
        previous: [f64; 6],
        cell: usize,
        context: &ArithmeticContext,
    ) -> Result<[f64; 6], UnaryPairNumericalError> {
        unary_continued_readings(self, previous, cell, context)
    }
}

/// A checked next member carries the original derivative target and one general source use.
#[derive(Debug)]
pub struct UnaryPairContinuationRequest {
    /// Funded original published pair, returned on refusal.
    input: UnaryPairPin,
    /// Checked immediate unary member.
    operation: CheckedOperation,
    /// Fresh value output and its original companion targets.
    destination: HostTileDeclaration<f64>,
    /// Exact selected original cells.
    demand: MaskVersion,
    /// Per-request invocation and schedule envelope.
    limits: ExecutionLimits,
    /// Complete original-coordinate derivative graph proof.
    chain: Rc<CheckedLocalChain>,
    /// Source and original coordinate identities.
    symbols: UnaryPairHeader,
    /// Checked six-channel inventory, moved to membership during admission.
    inventory: Option<(Vec<ManagedSymbol>, ManagedInventory)>,
}

impl UnaryPairContinuationRequest {
    /// Check the exact original member and output targets before numerical admission.
    /// The error returns the unchanged source use for retry or release.
    /// # Errors
    /// Refuses a substituted member, source, coordinate, target or symbolic budget.
    #[expect(
        clippy::result_large_err,
        reason = "boxing the returned funded pin would add an uncharged allocation"
    )]
    pub fn check(
        input: UnaryPairPin,
        operation: CheckedOperation,
        destination: HostTileDeclaration<f64>,
        demand: MaskVersion,
        limits: ExecutionLimits,
        symbolic: &mut Budget,
    ) -> Result<Self, (UnaryPairError, UnaryPairPin)> {
        let checked = (|| {
            symbolic
                .work(1, Location::new("unary pair continuation entry"))
                .map_err(UnaryPairError::from)?;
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
                return Err(UnaryPairError::Authority);
            };
            if channels.len() != 6
                || !matches!(channels[0].symbol(),
                ManagedSymbol::Quantity(value) if value == input.result.value())
            {
                return Err(UnaryPairError::Authority);
            }
            let law = NativeUnaryLaw::for_operation(&operation)?;
            let member = law.member();
            let symbols = UnaryPairSymbols::check_member_continuation(
                member,
                &input.symbols,
                &input.result,
                previous,
                &destination.symbols,
                symbolic,
            )
            .map_err(super::association_error)?;
            let chain = input
                .chain
                .append(member, &nrz_bindings::LimitsOverride::default(), symbolic)
                .map_err(super::symbolic_error)?;
            let (symbols, selected, inventory) = symbols.into_parts();
            Ok((chain, symbols, selected, inventory))
        })();
        match checked {
            Ok((chain, symbols, selected, inventory)) => Ok(Self {
                input,
                operation,
                destination,
                demand,
                limits,
                chain,
                symbols,
                inventory: Some((selected, inventory)),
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
    pub const fn input(&self) -> &UnaryPairPin {
        &self.input
    }

    #[cfg(test)]
    pub(crate) fn replace_header_for_test(&mut self, other: Self) {
        self.symbols = other.symbols;
    }

    /// Drop one checked continuation request, then rebuild it on the same retained source.
    /// # Errors
    /// Returns the ordinary checked continuation refusal; this test drops its source use.
    #[cfg(test)]
    pub(crate) fn rebuild_after_dropped_request_for_test(
        self,
        symbolic: &mut Budget,
    ) -> Result<Self, UnaryPairError> {
        let Self {
            input,
            operation,
            destination,
            demand,
            limits,
            chain,
            inventory,
            symbols: _,
        } = self;
        drop(chain);
        drop(inventory);
        Self::check(input, operation, destination, demand, limits, symbolic)
            .map_err(|(error, _)| error)
    }
}

/// A continuation refusal returns its original pair and all checked targets.
#[derive(Debug)]
pub enum UnaryPairContinuationAdmission {
    /// One general owner holds the complete requested pair.
    Ready(OwnedUnaryPairContinuation),
    /// No numerical prefix was published.
    Refused(UnaryPairError, UnaryPairContinuationRequest),
}

/// One writable general owner before joint publication.
#[derive(Debug)]
pub struct OwnedUnaryPairContinuation {
    /// One common writable general owner.
    loan: OwnedGeneralLoan,
    /// Retained source, proof, demand and destination.
    request: UnaryPairContinuationRequest,
    /// First unavailable selected cell and its original cause.
    first_failure: Option<(usize, UnaryPairCellOutcome)>,
    /// Joint completion gate.
    evaluated: bool,
}

/// A storage or account refusal retains the owner for cancellation.
#[derive(Debug)]
pub enum UnaryPairContinuationEvaluation {
    /// Every selected cell has a terminal joint outcome.
    Evaluated(OwnedUnaryPairContinuation),
    /// The same owner remains repairable or cancellable.
    Rejected(UnaryPairError, OwnedUnaryPairContinuation),
}

/// General handback either installs all six channels or returns its repair owner.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a repair owner adds uncharged allocation"
)]
pub enum UnaryPairContinuationPublication {
    /// Paired result with the original-coordinate proof.
    Published(UnaryPairPublished),
    /// No partial result escaped.
    Repair(UnaryPairError, OwnedUnaryPairContinuation),
}

/// General cancellation keeps the owner on a refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a refused owner adds uncharged allocation"
)]
pub enum UnaryPairContinuationCancellation {
    /// The common general owner reached its terminal state.
    Cancelled(GeneralLoanTicket),
    /// The caller still owns the complete writable request.
    Rejected(LoanError, OwnedUnaryPairContinuation),
}

impl Heap {
    /// Admit a published paired source through the existing general owner.
    pub fn request_unary_pair_continuation(
        &mut self,
        mut request: UnaryPairContinuationRequest,
        account: &mut ExecutionAccount,
    ) -> UnaryPairContinuationAdmission {
        let prepared = self.prepare_unary_pair_continuation(&request, account);
        let (roots, geometry, selections) = match prepared {
            Ok(prepared) => prepared,
            Err(error) => return UnaryPairContinuationAdmission::Refused(error, request),
        };
        let Some((selected, inventory)) = request.inventory.take() else {
            return UnaryPairContinuationAdmission::Refused(UnaryPairError::Phase, request);
        };
        let membership = match self
            .prepare_managed_membership(ManagedMembershipRequest::new(selected, inventory), account)
        {
            ManagedMembershipOutcome::Prepared(membership) => membership,
            ManagedMembershipOutcome::Refused(error, returned) => {
                request.inventory = Some(returned.into_parts());
                return UnaryPairContinuationAdmission::Refused(error.into(), request);
            }
        };
        let selected = membership.original().to_vec();
        let retained = match self.retain_general_pin(&request.input.pin, account) {
            Ok(pin) => pin,
            Err(error) => {
                request.inventory = Some((*membership).into_parts());
                return UnaryPairContinuationAdmission::Refused(error.into(), request);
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
                UnaryPairContinuationAdmission::Ready(OwnedUnaryPairContinuation {
                    loan,
                    request,
                    first_failure: None,
                    evaluated: false,
                })
            }
            GeneralLoanRequest::Refused(error, returned) => {
                request.inventory = Some(returned.declaration.into_membership_parts());
                UnaryPairContinuationAdmission::Refused(error.into(), request)
            }
        }
    }

    /// Authenticate original lineage and check request scope before reservation.
    #[expect(
        clippy::type_complexity,
        clippy::too_many_lines,
        reason = "one request plan checks all six original readings before allocating"
    )]
    pub(in crate::loan::application) fn prepare_unary_pair_continuation(
        &self,
        request: &UnaryPairContinuationRequest,
        account: &mut ExecutionAccount,
    ) -> Result<
        (
            Vec<bool>,
            Vec<GeneralChannelGeometry>,
            Vec<ExternalPinSelection>,
        ),
        UnaryPairError,
    > {
        account.authenticate(request.input.pin.record.account)?;
        let identity = account.identity;
        let budget = &mut account.ledger;
        if request.input.pin.record.account != identity || request.destination.account != identity {
            return Err(LoanError::ForeignAccount.into());
        }
        let law = NativeUnaryLaw::for_member(request.symbols.member());
        if !law.matches(&request.operation) {
            return Err(UnaryPairError::Authority);
        }
        let expected_key =
            super::coordinate_key(&request.input.original, request.symbols.coordinate());
        let expected_pairing = nrz_bindings::PairingWitness::sensitivity(
            request.destination.symbols.value().descriptor(),
            request.symbols.coordinate().descriptor(),
        )
        .map_err(|_| UnaryPairError::Authority)?;
        if request.chain.pairing() != &expected_pairing {
            return Err(UnaryPairError::Authority);
        }
        let source = budget.with_work_phase(
            super::super::FAMILY,
            "unary pair continuation admission",
            |budget| {
                request
                    .chain
                    .authenticate_native_pair(
                        Some(&request.input.chain),
                        Some(request.symbols.member()),
                        expected_key,
                        budget,
                    )
                    .map_err(super::handoff_error)?;
                super::super::chain::authenticate_general(self, &request.input.pin, budget)
                    .map_err(UnaryPairError::from)
            },
        )?;
        let channels = &source.channels;
        if channels.len() != 6
            || source.qualified.len() != 6
            || request.inventory().is_none()
            || request.symbols.source() != request.input.result.value()
            || request.symbols.coordinate() != request.input.symbols.coordinate()
            || request.chain.descriptor() != request.destination.symbols.value().descriptor()
            || !request.symbols.continued()
        {
            return Err(UnaryPairError::Authority);
        }
        let extent = channels[0].extent;
        let axis = channels[0].axis;
        let input = request
            .operation
            .inputs()
            .first()
            .ok_or(UnaryPairError::Authority)?;
        let output = request
            .operation
            .outputs()
            .first()
            .ok_or(UnaryPairError::Authority)?;
        let crate::binding::NativeRecipe::Kernel(law) = &request.operation.recipe else {
            return Err(LoanError::UnsupportedContract.into());
        };
        if law.inputs.as_ref() != [extent]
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
                budget
                    .work(1, Location::new("unary continuation structure"))
                    .map_err(LoanError::from)?;
                if entry.is_zero() {
                    return Err(LoanError::UnsupportedContract.into());
                }
            }
        }
        for (ordinal, channel) in channels.iter().enumerate() {
            budget
                .work(1, Location::new("unary continuation channel"))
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
        let vertices = cells.checked_mul(6).ok_or(UnaryPairError::Resource)?;
        let scratch = vertices
            .checked_mul(size_of::<bool>())
            .and_then(|bytes| {
                bytes.checked_add(cells.checked_mul(size_of::<ExternalPinSelection>())?)
            })
            .and_then(|bytes| {
                bytes.checked_add(6usize.checked_mul(size_of::<GeneralChannelGeometry>())?)
            })
            .and_then(|bytes| bytes.checked_add(size_of::<Rc<CheckedLocalChain>>()))
            .ok_or(UnaryPairError::Resource)?;
        let at = Location::new("unary continuation request inventory");
        budget
            .check(
                BudgetKind::StagedPayloadBytes,
                u64::try_from(scratch).map_err(|_| UnaryPairError::Resource)?,
                at,
            )
            .map_err(LoanError::from)?;
        budget
            .work(
                u64::try_from(
                    vertices
                        .checked_add(cells)
                        .ok_or(UnaryPairError::Resource)?,
                )
                .map_err(|_| UnaryPairError::Resource)?,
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
                crate::Layout::contiguous(extent).map_err(|_| UnaryPairError::Resource)?,
                GeneralScalarFormat::Binary64,
            ));
        }
        Ok((roots, geometry, selections))
    }

    /// Publish all six continued readings through one common handback.
    pub fn publish_unary_pair_continuation(
        &mut self,
        owner: OwnedUnaryPairContinuation,
        account: &mut ExecutionAccount,
    ) -> UnaryPairContinuationPublication {
        if !owner.evaluated {
            return UnaryPairContinuationPublication::Repair(UnaryPairError::Phase, owner);
        }
        let OwnedUnaryPairContinuation {
            loan,
            request,
            first_failure,
            evaluated,
        } = owner;
        match self.handback_general_loan(loan, account) {
            GeneralHandbackOutcome::Published(tile) => {
                UnaryPairContinuationPublication::Published(UnaryPairPublished {
                    tile,
                    chain: request.chain,
                    symbols: request.symbols,
                    result: request.destination.symbols.clone(),
                    original: request.input.original,
                    first_failure,
                })
            }
            GeneralHandbackOutcome::Repair(error, loan) => {
                UnaryPairContinuationPublication::Repair(
                    error.into(),
                    OwnedUnaryPairContinuation {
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
    pub fn cancel_unary_pair_continuation(
        &mut self,
        owner: OwnedUnaryPairContinuation,
        account: &mut ExecutionAccount,
    ) -> UnaryPairContinuationCancellation {
        let OwnedUnaryPairContinuation {
            loan,
            request,
            first_failure,
            evaluated,
        } = owner;
        match self.cancel_general_loan(loan, account) {
            GeneralCancelOutcome::Cancelled(ticket) => {
                UnaryPairContinuationCancellation::Cancelled(ticket)
            }
            GeneralCancelOutcome::Rejected(error, loan) => {
                UnaryPairContinuationCancellation::Rejected(
                    error,
                    OwnedUnaryPairContinuation {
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

impl OwnedUnaryPairContinuation {
    /// Evaluate each selected cell from the authenticated predecessor's six readings.
    pub fn evaluate(mut self, account: &mut ExecutionAccount) -> UnaryPairContinuationEvaluation {
        if self.evaluated {
            return UnaryPairContinuationEvaluation::Rejected(UnaryPairError::Phase, self);
        }
        let context = match ArithmeticContext::new() {
            Ok(context) => context,
            Err(error) => return UnaryPairContinuationEvaluation::Rejected(error.into(), self),
        };
        match self.evaluate_cells(account, &context) {
            Ok(()) => {
                self.evaluated = true;
                UnaryPairContinuationEvaluation::Evaluated(self)
            }
            Err(error) => UnaryPairContinuationEvaluation::Rejected(error, self),
        }
    }

    /// Load only qualified original readings before writing a complete output cell.
    fn evaluate_cells(
        &mut self,
        account: &mut ExecutionAccount,
        context: &ArithmeticContext,
    ) -> Result<(), UnaryPairError> {
        let source = self.request.input.pin.historical_reader(account)?;
        let law = NativeUnaryLaw::for_member(self.request.symbols.member());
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
                    .get_or_insert((cell, UnaryPairCellOutcome::MissingInput));
                continue;
            }
            let mut previous = [0.0; 6];
            for (ordinal, value) in previous.iter_mut().enumerate() {
                *value = source.read_f64(ordinal, cell, 0, account)?;
            }
            match law.continued_readings(previous, cell, context) {
                Ok(values) => {
                    for (ordinal, value) in values.into_iter().enumerate() {
                        self.loan.write_f64(ordinal, cell, 0, value, account)?;
                    }
                }
                Err(reason) => {
                    self.first_failure
                        .get_or_insert((cell, UnaryPairCellOutcome::Refused(reason)));
                }
            }
        }
        Ok(())
    }
}

/// Both nominal boxes retain the original nominal tuple's propagated error.
/// Inconsistent predecessor companions are unreachable for an authenticated pair.
#[expect(
    clippy::too_many_lines,
    reason = "the shared continuation schedule stays in one ordered path"
)]
fn unary_continued_readings(
    law: NativeUnaryLaw,
    previous: [f64; 6],
    cell: usize,
    context: &ArithmeticContext,
) -> Result<[f64; 6], UnaryPairNumericalError> {
    let [
        center,
        total,
        error,
        derivative,
        derivative_total,
        derivative_error,
    ] = previous;
    if previous.iter().any(|value| !value.is_finite())
        || [total, error, derivative_total, derivative_error]
            .iter()
            .any(|value| *value < 0.0)
        || error > total
        || derivative_error > derivative_total
    {
        return Err(UnaryPairNumericalError::PredecessorReading);
    }
    let whole = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(total)
            .map_err(|_| UnaryPairNumericalError::PredecessorReading)?,
        law.function(),
        cell,
        context,
    )
    .map_err(UnaryPairNumericalError::Value)?;
    let nominal = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(error)
            .map_err(|_| UnaryPairNumericalError::PredecessorReading)?,
        law.function(),
        cell,
        context,
    )
    .map_err(UnaryPairNumericalError::Value)?;
    let reciprocal_boxes = if law == NativeUnaryLaw::Reciprocal {
        Some((
            super::reciprocal_box(center, total, cell, context)?,
            super::reciprocal_box(center, error, cell, context)?,
        ))
    } else {
        None
    };
    let (derivative_box, nominal_box, candidate) = match law {
        NativeUnaryLaw::Square => {
            let box_for =
                |value: f64, radius: f64| -> Result<Enclosure<f64>, UnaryPairNumericalError> {
                    let point = Enclosure::new(value, value)
                        .map_err(UnaryPairNumericalError::Derivative)?;
                    let bound = Enclosure::new(radius, radius)
                        .map_err(UnaryPairNumericalError::Derivative)?;
                    let lower = point
                        .sub(bound, context)
                        .map_err(UnaryPairNumericalError::Derivative)?
                        .lower()
                        .get();
                    let upper = point
                        .add(bound, context)
                        .map_err(UnaryPairNumericalError::Derivative)?
                        .upper()
                        .get();
                    Enclosure::new(lower, upper).map_err(UnaryPairNumericalError::Derivative)
                };
            let twice = Enclosure::new(2.0, 2.0).map_err(UnaryPairNumericalError::Derivative)?;
            let derivative_box = twice
                .mul(box_for(center, total)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?
                .mul(box_for(derivative, derivative_total)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?;
            let nominal_box = twice
                .mul(box_for(center, error)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?
                .mul(box_for(derivative, derivative_error)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?;
            let candidate = Finite::new((2.0 * center) * derivative)
                .map_err(UnaryPairNumericalError::Derivative)?;
            (derivative_box, nominal_box, candidate)
        }
        NativeUnaryLaw::Reciprocal => {
            let (whole_box, nominal_box) =
                reciprocal_boxes.ok_or(UnaryPairNumericalError::PredecessorReading)?;
            let box_for = |radius| -> Result<Enclosure<f64>, UnaryPairNumericalError> {
                let point = Enclosure::new(derivative, derivative)
                    .map_err(UnaryPairNumericalError::Derivative)?;
                let bound =
                    Enclosure::new(radius, radius).map_err(UnaryPairNumericalError::Derivative)?;
                let lower = point
                    .sub(bound, context)
                    .map_err(UnaryPairNumericalError::Derivative)?
                    .lower()
                    .get();
                let upper = point
                    .add(bound, context)
                    .map_err(UnaryPairNumericalError::Derivative)?
                    .upper()
                    .get();
                Enclosure::new(lower, upper).map_err(UnaryPairNumericalError::Derivative)
            };
            let partial = super::reciprocal_partial(whole_box, context)?;
            let nominal_partial = super::reciprocal_partial(nominal_box, context)?;
            let derivative_box = partial
                .mul(box_for(derivative_total)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?;
            let nominal_box = nominal_partial
                .mul(box_for(derivative_error)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?;
            let q = 1.0 / center;
            let candidate =
                Finite::new(-(q * q) * derivative).map_err(UnaryPairNumericalError::Derivative)?;
            (derivative_box, nominal_box, candidate)
        }
    };
    let next_error = nominal_box
        .displacement_from(candidate, context)
        .map_err(UnaryPairNumericalError::Derivative)?
        .get();
    let next_total = derivative_box
        .displacement_from(candidate, context)
        .map_err(UnaryPairNumericalError::Derivative)?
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

#[cfg(test)]
mod tests {
    use super::*;

    /// An overflowing reciprocal predecessor reports the member's value cause.
    /// ´test:unit:unary-continued-reciprocal-unbounded-image´
    #[test]
    fn unary_continued_reciprocal_unbounded_image() -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        let result = unary_continued_readings(
            NativeUnaryLaw::Reciprocal,
            [f64::MAX, 0.0, 0.0, 0.0, 0.0, 0.0],
            0,
            &context,
        );
        assert!(matches!(
            result,
            Err(UnaryPairNumericalError::Value(crate::KernelError::Domain {
                reason: crate::DomainReason::UnboundedImage,
                ..
            }))
        ));
        Ok(())
    }
}
