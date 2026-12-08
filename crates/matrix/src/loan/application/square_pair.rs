// SPDX-License-Identifier: AGPL-3.0-only
//! Checked host Square and its derivative share one general native publication.

use super::{ApplicationError, PointwiseRequest, contract, prepared};
use crate::Heap;
use crate::loan::{
    BundlePin, ExecutionAccount, ExternalPinSelection, GeneralBundlePin, GeneralCancelOutcome,
    GeneralChannelGeometry, GeneralHandbackOutcome, GeneralInputUse, GeneralLoanRequest,
    GeneralLoanTicket, GeneralNativeRequest, GeneralPublishedTile, GeneralScalarFormat,
    GeneralTargetChannel, GeneralTileDeclaration, GeneralTileReader, HostChannel, LoanError,
    ManagedMembershipOutcome, ManagedMembershipRequest, OwnedGeneralLoan,
};
use nrz_bindings::readings::algebra::{Location, limits::BudgetKind};
use nrz_bindings::{
    BindingSymbols, CheckedSensitivity, ManagedInventory, ManagedSymbol, QuantitySymbol,
    SensitivityKernel, SensitivityRecipe, SquarePairHeader, SquarePairSymbols,
};
use nrz_scalar::{ArithmeticContext, ArithmeticFailure, Enclosure, Finite};
use std::rc::Rc;

mod continuation;
pub use continuation::{
    OwnedSquarePairContinuation, SquarePairContinuationAdmission,
    SquarePairContinuationCancellation, SquarePairContinuationEvaluation,
    SquarePairContinuationPublication, SquarePairContinuationRequest,
};

/// A checked value request, original coordinate use and sealed derivative association.
#[derive(Debug)]
pub struct SquarePairRequest {
    /// The ordinary closed Square contract and original source use.
    pub value: PointwiseRequest<f64>,
    /// A separately declared host coordinate when the Square source is fixed for it.
    pub coordinate: Option<BundlePin<f64>>,
    /// Symbolic proof constructed from the checked operation within matrix.
    proof: Rc<CheckedSensitivity>,
    /// Only the source and seed identities, without per-cell backing.
    symbols: SquarePairHeader,
    /// Checked per-cell inventory, absent only while the general owner holds it.
    inventory: Option<(Vec<ManagedSymbol>, ManagedInventory)>,
}

impl SquarePairRequest {
    /// Build the checked Square proof from the original operation and classified host seed.
    /// # Errors
    /// Refuses a non-Square operation or a failed checked derivative proof.
    pub fn check(
        value: PointwiseRequest<f64>,
        coordinate: Option<BundlePin<f64>>,
        symbols: SquarePairSymbols,
    ) -> Result<Self, SquarePairError> {
        let proof = crate::statistics::check_square_pair(
            &value.operation,
            symbols.coordinate().descriptor(),
            symbols.identity_seed(),
        )
        .map_err(ApplicationError::from)?;
        let (symbols, selected, inventory) = symbols.into_parts();
        Ok(Self {
            value,
            coordinate,
            proof,
            symbols,
            inventory: Some((selected, inventory)),
        })
    }

    /// Checked source, coordinate and seed retained beside the general owner.
    #[must_use]
    pub const fn symbols(&self) -> &SquarePairHeader {
        &self.symbols
    }

    /// Original per-cell inventory before admission or after a refusal.
    #[must_use]
    pub fn inventory(&self) -> Option<&ManagedInventory> {
        self.inventory.as_ref().map(|(_, inventory)| inventory)
    }
}

/// A paired request refusal returns every original use and symbolic authority.
#[derive(Debug)]
pub enum SquarePairAdmission {
    /// One writable general owner with its original Square evidence.
    Ready(OwnedSquarePair),
    /// No paired native result was admitted.
    Refused(SquarePairError, SquarePairRequest),
}

/// The first selected cell that did not produce a paired result.
#[derive(Clone, Debug)]
pub enum SquarePairCellOutcome {
    /// At least one required original host input was absent.
    MissingInput,
    /// A value or derivative operation refused before any of the six readings was written.
    Refused(SquarePairNumericalError),
}

/// Preserve which original numerical operation refused one selected cell.
#[derive(Clone, Debug, thiserror::Error)]
pub enum SquarePairNumericalError {
    /// The ordinary outward Square value law refused.
    #[error("Square value: {0}")]
    Value(crate::KernelError),
    /// The outward derivative or displacement refused.
    #[error("Square derivative: {0}")]
    Derivative(ArithmeticFailure),
    /// The host reading did not satisfy its original total/error relation.
    #[error("host numerical error exceeds its total bound")]
    HostReading,
    /// An authenticated published predecessor had inconsistent numerical companions.
    #[error("published Square predecessor has inconsistent numerical companions")]
    PredecessorReading,
}

/// Preserve the original structural or resource cause without publishing a prefix.
#[derive(Debug, thiserror::Error)]
pub enum SquarePairError {
    /// Existing Square application admission refused.
    #[error(transparent)]
    Application(#[from] ApplicationError),
    /// General native ownership, coverage or resource refusal.
    #[error(transparent)]
    Loan(#[from] LoanError),
    /// The supplied symbolic evidence does not describe this exact source and coordinate.
    #[error("Square derivative authority does not match the original request")]
    Authority,
    /// A prepared or evaluated phase was called in the wrong order.
    #[error("Square derivative phase is unavailable")]
    Phase,
    /// Request-local count or allocation allowance refused.
    #[error("Square derivative request exceeds its finite inventory")]
    Resource,
    /// The finite arithmetic environment could not be established.
    #[error(transparent)]
    Arithmetic(#[from] ArithmeticFailure),
}

/// One private writable general owner and the still retained original input uses.
#[derive(Debug)]
pub struct OwnedSquarePair {
    /// The one general group owning all six writable channels.
    loan: OwnedGeneralLoan,
    /// Original source, coordinate, demand, proof and output authority.
    request: SquarePairRequest,
    /// First typed failure; the general owner's reserved roots and flags hold cell state.
    first_failure: Option<(usize, SquarePairCellOutcome)>,
    /// Whether the original host declaration carries total and error readings.
    source_channels: [bool; 2],
    /// Completion gate for joint handback.
    evaluated: bool,
}

/// Evaluation keeps the same owner on an account or storage refusal.
#[derive(Debug)]
pub enum SquarePairEvaluation {
    /// Every selected cell has a terminal paired outcome.
    Evaluated(OwnedSquarePair),
    /// No incomplete owner may be published as a result.
    Rejected(SquarePairError, OwnedSquarePair),
}

/// Publication moves one complete general bundle or retains its repairable owner.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a repair owner would add an uncharged allocation"
)]
pub enum SquarePairPublication {
    /// Jointly filled value and derivative channels and the original proof.
    Published(SquarePairPublished),
    /// The same general owner may be retried or cancelled.
    Repair(SquarePairError, OwnedSquarePair),
}

/// Cancellation preserves the same writable paired owner on authentication refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a refused owner would add an uncharged allocation"
)]
pub enum SquarePairCancellation {
    /// The original general group reached its terminal cancelled state.
    Cancelled(GeneralLoanTicket),
    /// No occupation changed; the caller retains the complete owner.
    Rejected(LoanError, OwnedSquarePair),
}

/// One immutable general result keeps its original derivative graph evidence.
#[derive(Debug)]
pub struct SquarePairPublished {
    /// The published six-channel general bundle.
    tile: GeneralPublishedTile,
    /// Original checked symbolic Square partial.
    proof: Rc<CheckedSensitivity>,
    /// Original seed and immediate checked Square source.
    symbols: SquarePairHeader,
    /// Exact six-channel value declaration retained for a checked continuation.
    result: BindingSymbols,
    /// Original host operand, retained across every checked unary continuation.
    original: QuantitySymbol,
    /// Exponent of the original host operand after repeated Squares.
    power: i64,
    /// First typed failure, separate from the general owner's qualified completion flags.
    first_failure: Option<(usize, SquarePairCellOutcome)>,
}

/// Historical paired use retains both native channels and their checked graph.
#[derive(Debug)]
pub struct SquarePairPin {
    /// Historical general bundle retaining all native occupations.
    pin: GeneralBundlePin,
    /// Original checked symbolic Square partial.
    proof: Rc<CheckedSensitivity>,
    /// Original seed and immediate checked Square source.
    symbols: SquarePairHeader,
    /// Exact six-channel value declaration.
    result: BindingSymbols,
    /// Original host operand across all continuations.
    original: QuantitySymbol,
    /// Exact exponent of that original operand.
    power: i64,
    /// First typed failure, separate from the retained qualified completion flags.
    first_failure: Option<(usize, SquarePairCellOutcome)>,
}

impl SquarePairPublished {
    /// Read one selected paired bundle under its original account.
    /// # Errors
    /// Refuses a foreign account, stale current occupation or missing attachment.
    pub fn reader<'a>(
        &'a self,
        heap: &'a Heap,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralTileReader<'a>, LoanError> {
        self.tile.reader(heap, account)
    }

    /// Original graph proof retained beside the complete six-channel result.
    #[must_use]
    pub fn proof(&self) -> &CheckedSensitivity {
        &self.proof
    }

    /// First unavailable selected cell and its original typed cause, if any.
    #[must_use]
    pub const fn first_failure(&self) -> Option<&(usize, SquarePairCellOutcome)> {
        self.first_failure.as_ref()
    }

    /// Move the initial funded use into historical paired ownership.
    #[must_use]
    pub fn into_pin(self) -> SquarePairPin {
        SquarePairPin {
            pin: self.tile.into_pin(),
            proof: self.proof,
            symbols: self.symbols,
            result: self.result,
            original: self.original,
            power: self.power,
            first_failure: self.first_failure,
        }
    }
}

impl SquarePairPin {
    /// Original shared cell axis of the complete paired publication.
    /// # Errors
    /// Refuses an incomplete immutable bundle.
    pub fn axis(&self) -> Result<crate::CellAxis, LoanError> {
        self.pin
            .record
            .bundle
            .payload
            .get()
            .and_then(|bundle| bundle.channels.first().map(|channel| channel.axis))
            .ok_or(LoanError::WrongLoan)
    }

    /// Original source layout for a further equal-axis demand.
    /// # Errors
    /// Refuses an incomplete or unqualified immutable bundle.
    pub fn layout(&self) -> Result<crate::CellLayoutVersion, LoanError> {
        self.pin
            .record
            .bundle
            .payload
            .get()
            .and_then(|bundle| bundle.qualified.first().copied().flatten())
            .map(|qualified| qualified.layout)
            .ok_or(LoanError::WrongLoan)
    }

    /// Historical selected reads survive destruction of the admitting heap.
    /// # Errors
    /// Refuses a foreign account or incomplete retained owner.
    pub fn historical_reader(
        &self,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralTileReader<'_>, LoanError> {
        self.pin.historical_reader(account)
    }

    /// Original checked relation retained with this numerical use.
    #[must_use]
    pub fn proof(&self) -> &CheckedSensitivity {
        &self.proof
    }

    /// First unavailable selected cell and its original typed cause, if any.
    #[must_use]
    pub const fn first_failure(&self) -> Option<&(usize, SquarePairCellOutcome)> {
        self.first_failure.as_ref()
    }
}

/// A checked Square proof must describe the same original coordinate and output descriptors.
fn authenticate_proof(request: &SquarePairRequest) -> Result<(), SquarePairError> {
    let proof = &request.proof;
    let coordinate = request.symbols.coordinate().descriptor();
    let output = request.value.destination.symbols.value().descriptor();
    let kernel = if request.symbols.identity_seed() {
        SensitivityKernel::Square { coordinate: 0 }
    } else {
        SensitivityKernel::Zero
    };
    let expected = nrz_bindings::PairingWitness::sensitivity(output, coordinate)
        .map_err(|_| SquarePairError::Authority)?;
    let paired = proof.entries();
    if proof.recipe() != SensitivityRecipe::Square
        || proof.originals().len() != 1
        || proof.coordinates().len() != 1
        || proof.inputs() != std::slice::from_ref(coordinate)
        || proof.outputs() != std::slice::from_ref(&output.coherent())
        || !proof.obligations().is_empty()
        || paired.len() != 1
        || paired[0].kernel() != kernel
        || paired[0].pairing() != &expected
    {
        return Err(SquarePairError::Authority);
    }
    Ok(())
}

/// Borrow the exact original fixed host declaration from its funded pin.
fn source_bundle(pin: &BundlePin<f64>) -> Result<&crate::loan::registry::Bundle, LoanError> {
    pin.record
        .payload
        .as_ref()
        .and_then(|record| record.bundle.payload.as_ref())
        .ok_or(LoanError::WrongLoan)
}

impl Heap {
    /// Admit one paired Square through the general native owner after original checks.
    pub fn request_square_pair(
        &mut self,
        mut request: SquarePairRequest,
        account: &mut ExecutionAccount,
    ) -> SquarePairAdmission {
        match self.prepare_square_pair(&request, account) {
            Ok((roots, source_channels, geometry, selections)) => {
                let Some((selected, inventory)) = request.inventory.take() else {
                    return SquarePairAdmission::Refused(SquarePairError::Phase, request);
                };
                let membership = match self.prepare_managed_membership(
                    ManagedMembershipRequest::new(selected, inventory),
                    account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(error, returned) => {
                        request.inventory = Some(returned.into_parts());
                        return SquarePairAdmission::Refused(error.into(), request);
                    }
                };
                let symbols = membership.original().to_vec();
                let source = match self.retain_pin(&request.value.input, account) {
                    Ok(pin) => pin,
                    Err(error) => {
                        request.inventory = Some((*membership).into_parts());
                        return SquarePairAdmission::Refused(error.into(), request);
                    }
                };
                let mut external = vec![GeneralInputUse::Fixed64(source)];
                if let Some(coordinate) = &request.coordinate {
                    let retained = match self.retain_pin(coordinate, account) {
                        Ok(pin) => pin,
                        Err(error) => {
                            request.inventory = Some((*membership).into_parts());
                            return SquarePairAdmission::Refused(error.into(), request);
                        }
                    };
                    external.push(GeneralInputUse::Fixed64(retained));
                }
                let native = GeneralNativeRequest::new(
                    GeneralTileDeclaration::from_membership(membership),
                    symbols,
                    geometry,
                    roots,
                    external,
                    selections,
                );
                match self.request_general_loan(native, account) {
                    GeneralLoanRequest::Granted(loan) => {
                        SquarePairAdmission::Ready(OwnedSquarePair {
                            loan,
                            request,
                            first_failure: None,
                            source_channels,
                            evaluated: false,
                        })
                    }
                    GeneralLoanRequest::Refused(error, returned) => {
                        request.inventory = Some(returned.declaration.into_membership_parts());
                        SquarePairAdmission::Refused(error.into(), request)
                    }
                }
            }
            Err(error) => SquarePairAdmission::Refused(error, request),
        }
    }

    /// Check the exact source, seed, demand and request-local metadata before native reservation.
    #[expect(
        clippy::type_complexity,
        clippy::too_many_lines,
        reason = "the private tuple and admission checks form one checked general request plan"
    )]
    pub(super) fn prepare_square_pair(
        &self,
        request: &SquarePairRequest,
        account: &mut ExecutionAccount,
    ) -> Result<
        (
            Vec<bool>,
            [bool; 2],
            Vec<GeneralChannelGeometry>,
            Vec<ExternalPinSelection>,
        ),
        SquarePairError,
    > {
        account
            .ledger
            .with_work_phase(super::FAMILY, "Square pair admission", |budget| {
                let borrowed = prepared::Request::from(&request.value);
                contract::check(
                    self,
                    &borrowed,
                    account.identity,
                    super::chain::Input::Host,
                    budget,
                )
            })?;
        authenticate_proof(request)?;
        let source = source_bundle(&request.value.input)?;
        let inventory = request.inventory().ok_or(SquarePairError::Phase)?;
        if source.declaration.symbols.value() != request.symbols.source()
            || request.value.destination.symbols.value()
                != match inventory.channels()[0].symbol() {
                    ManagedSymbol::Quantity(value) => value,
                    ManagedSymbol::Parameter(_) => return Err(SquarePairError::Authority),
                }
        {
            return Err(SquarePairError::Authority);
        }
        let coordinate = match (&request.coordinate, request.symbols.identity_seed()) {
            (None, true) => source,
            (Some(pin), false) => {
                self.current_bundle(pin, &mut account.ledger)?;
                source_bundle(pin)?
            }
            _ => return Err(SquarePairError::Authority),
        };
        if coordinate.origin.evidence.is_some()
            || coordinate.declaration.symbols.value() != request.symbols.coordinate()
            || coordinate.declaration.axis != source.declaration.axis
            || coordinate.declaration.extent != source.declaration.extent
            || coordinate.declaration.coverage != source.declaration.coverage
        {
            return Err(SquarePairError::Authority);
        }
        let cells = source.declaration.extent.rows();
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
        let at = Location::new("Square pair request inventory");
        account
            .ledger
            .check(
                BudgetKind::StagedPayloadBytes,
                u64::try_from(scratch).map_err(|_| SquarePairError::Resource)?,
                at,
            )
            .map_err(LoanError::from)?;
        // Six root visits and one evaluation traversal per cell; the general owner
        // reserves the roots and terminal flags before any retained publication.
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
        let mask = self
            .mask(request.value.demand, source.identity.layout)
            .map_err(LoanError::Mask)?;
        let mut roots = crate::loan::vector(vertices)?;
        for _ in 0..6 {
            for cell in 0..cells {
                roots.push(mask.contains(cell).map_err(LoanError::Mask)?);
            }
        }
        let mut selections = crate::loan::vector(cells)?;
        let use_ordinal = usize::from(!request.symbols.identity_seed());
        for _ in 0..cells {
            selections.push(ExternalPinSelection::new(
                use_ordinal,
                GeneralTargetChannel::Fixed(HostChannel::Center),
            ));
        }
        let extent = source.declaration.extent;
        let mut geometry = crate::loan::vector(6)?;
        for _ in 0..6 {
            geometry.push(GeneralChannelGeometry::new(
                request.value.destination.axis,
                crate::Layout::contiguous(extent).map_err(|_| SquarePairError::Resource)?,
                GeneralScalarFormat::Binary64,
            ));
        }
        Ok((
            roots,
            [
                source.declaration.symbols.bound().is_some(),
                source.declaration.symbols.error().is_some(),
            ],
            geometry,
            selections,
        ))
    }
}

/// A successful selected cell holds six separate numerical readings in declaration order.
fn square_readings(
    center: f64,
    total: f64,
    error: f64,
    identity_seed: bool,
    cell: usize,
    context: &ArithmeticContext,
) -> Result<[f64; 6], SquarePairNumericalError> {
    if !center.is_finite()
        || !total.is_finite()
        || !error.is_finite()
        || total < 0.0
        || error < 0.0
        || error > total
    {
        return Err(SquarePairNumericalError::HostReading);
    }
    let whole = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(total).map_err(|_| SquarePairNumericalError::HostReading)?,
        crate::Elementwise::Square,
        cell,
        context,
    )
    .map_err(SquarePairNumericalError::Value)?;
    let nominal = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(error).map_err(|_| SquarePairNumericalError::HostReading)?,
        crate::Elementwise::Square,
        cell,
        context,
    )
    .map_err(SquarePairNumericalError::Value)?;
    let value_error = nominal.total;
    let value_total = whole.total.max(value_error);
    if !identity_seed {
        return Ok([whole.center, value_total, value_error, 0.0, 0.0, 0.0]);
    }
    let singleton = Enclosure::new(center, center).map_err(SquarePairNumericalError::Derivative)?;
    let twice = Enclosure::new(2.0, 2.0).map_err(SquarePairNumericalError::Derivative)?;
    let box_for = |radius| -> Result<Enclosure<f64>, SquarePairNumericalError> {
        let bound = Enclosure::new(radius, radius).map_err(SquarePairNumericalError::Derivative)?;
        let lower = singleton
            .sub(bound, context)
            .map_err(SquarePairNumericalError::Derivative)?
            .lower()
            .get();
        let upper = singleton
            .add(bound, context)
            .map_err(SquarePairNumericalError::Derivative)?
            .upper()
            .get();
        Enclosure::new(lower, upper).map_err(SquarePairNumericalError::Derivative)
    };
    let derivative = twice
        .mul(box_for(total)?, context)
        .map_err(SquarePairNumericalError::Derivative)?;
    let derivative_nominal = twice
        .mul(box_for(error)?, context)
        .map_err(SquarePairNumericalError::Derivative)?;
    let candidate = Finite::new(2.0 * center).map_err(SquarePairNumericalError::Derivative)?;
    let derivative_error = derivative_nominal
        .displacement_from(candidate, context)
        .map_err(SquarePairNumericalError::Derivative)?
        .get();
    let derivative_total = derivative
        .displacement_from(candidate, context)
        .map_err(SquarePairNumericalError::Derivative)?
        .get()
        .max(derivative_error);
    Ok([
        whole.center,
        value_total,
        value_error,
        candidate.get(),
        derivative_total,
        derivative_error,
    ])
}

impl OwnedSquarePair {
    /// Evaluate every selected original cell, including cells after a numerical refusal.
    ///
    /// All six values are computed before any cell component is written. A storage or account
    /// refusal retains this owner for cancellation and cannot publish an incomplete result.
    pub fn evaluate(mut self, account: &mut ExecutionAccount) -> SquarePairEvaluation {
        if self.evaluated {
            return SquarePairEvaluation::Rejected(SquarePairError::Phase, self);
        }
        let context = match ArithmeticContext::new() {
            Ok(context) => context,
            Err(error) => return SquarePairEvaluation::Rejected(error.into(), self),
        };
        let result = self.evaluate_cells(account, &context);
        match result {
            Ok(()) => {
                self.evaluated = true;
                SquarePairEvaluation::Evaluated(self)
            }
            Err(error) => SquarePairEvaluation::Rejected(error, self),
        }
    }

    /// Populate selected cells only after their value and derivative readings both succeed.
    fn evaluate_cells(
        &mut self,
        account: &mut ExecutionAccount,
        context: &ArithmeticContext,
    ) -> Result<(), SquarePairError> {
        let source = self.request.value.input.historical_reader(account)?;
        let coordinate = self
            .request
            .coordinate
            .as_ref()
            .map(|pin| pin.historical_reader(account))
            .transpose()?;
        for cell in 0..self.request.value.destination.extent.rows() {
            if !self.loan.root_selected(cell)? {
                continue;
            }
            let coordinate_ready = coordinate
                .as_ref()
                .map(|reader| reader.contains(cell, account))
                .transpose()?
                .unwrap_or(true);
            if !source.contains(cell, account)? || !coordinate_ready {
                self.first_failure
                    .get_or_insert((cell, SquarePairCellOutcome::MissingInput));
                continue;
            }
            let center = source.read_component(HostChannel::Center, cell, 0, account)?;
            let total = if self.source_channels[0] {
                source.read_component(HostChannel::Total, cell, 0, account)?
            } else {
                0.0
            };
            let error = if self.source_channels[1] {
                source.read_component(HostChannel::Error, cell, 0, account)?
            } else {
                0.0
            };
            match square_readings(
                center,
                total,
                error,
                self.request.symbols.identity_seed(),
                cell,
                context,
            ) {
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

impl Heap {
    /// Publish the complete paired result through the existing general handback.
    pub fn publish_square_pair(
        &mut self,
        owner: OwnedSquarePair,
        account: &mut ExecutionAccount,
    ) -> SquarePairPublication {
        if !owner.evaluated {
            return SquarePairPublication::Repair(SquarePairError::Phase, owner);
        }
        let OwnedSquarePair {
            loan,
            request,
            first_failure,
            source_channels,
            evaluated,
        } = owner;
        match self.handback_general_loan(loan, account) {
            GeneralHandbackOutcome::Published(tile) => {
                SquarePairPublication::Published(SquarePairPublished {
                    tile,
                    proof: request.proof,
                    result: request.value.destination.symbols.clone(),
                    original: request.symbols.source().clone(),
                    symbols: request.symbols,
                    power: 2,
                    first_failure,
                })
            }
            GeneralHandbackOutcome::Repair(error, loan) => SquarePairPublication::Repair(
                error.into(),
                OwnedSquarePair {
                    loan,
                    request,
                    first_failure,
                    source_channels,
                    evaluated,
                },
            ),
        }
    }

    /// Cancel an admitted paired request with the general owner's prepaid cleanup.
    pub fn cancel_square_pair(
        &mut self,
        owner: OwnedSquarePair,
        account: &mut ExecutionAccount,
    ) -> SquarePairCancellation {
        let OwnedSquarePair {
            loan,
            request,
            first_failure,
            source_channels,
            evaluated,
        } = owner;
        match self.cancel_general_loan(loan, account) {
            GeneralCancelOutcome::Cancelled(ticket) => SquarePairCancellation::Cancelled(ticket),
            GeneralCancelOutcome::Rejected(error, loan) => SquarePairCancellation::Rejected(
                error,
                OwnedSquarePair {
                    loan,
                    request,
                    first_failure,
                    source_channels,
                    evaluated,
                },
            ),
        }
    }
}
