// SPDX-License-Identifier: AGPL-3.0-only
//! Checked host unary members publish value and derivative through one general native owner.

use super::{ApplicationError, PointwiseRequest, contract, prepared};
use crate::loan::{
    BundlePin, ExecutionAccount, ExternalPinSelection, GeneralBundlePin, GeneralCancelOutcome,
    GeneralChannelGeometry, GeneralHandbackOutcome, GeneralInputUse, GeneralLoanRequest,
    GeneralLoanTicket, GeneralNativeRequest, GeneralPublishedTile, GeneralScalarFormat,
    GeneralTargetChannel, GeneralTileDeclaration, GeneralTileReader, HostChannel, LoanError,
    ManagedMembershipOutcome, ManagedMembershipRequest, OwnedGeneralLoan,
};
use crate::{CheckedOperation, Heap};
use nrz_bindings::readings::algebra::{Fault, FaultKind, Location, limits::BudgetKind};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedLocalChain, CheckedSensitivity, LocalUnaryMember,
    ManagedInventory, ManagedSymbol, NonzeroOperand, QuantitySymbol, SensitivityKernel,
    SensitivityObligation, SensitivityRecipe, UnaryPairHeader, UnaryPairSymbols,
};
use nrz_scalar::{ArithmeticContext, ArithmeticFailure, Enclosure, Finite};
use std::rc::Rc;

mod continuation;
pub use continuation::{
    OwnedUnaryPairContinuation, UnaryPairContinuationAdmission, UnaryPairContinuationCancellation,
    UnaryPairContinuationEvaluation, UnaryPairContinuationPublication,
    UnaryPairContinuationRequest,
};

/// Native schedules admitted for the closed symbolic unary-member set.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum NativeUnaryLaw {
    /// Existing binary64 outward Square and derivative schedules.
    Square,
    /// Binary64 outward Reciprocal and shared-q derivative schedules.
    Reciprocal,
}

impl NativeUnaryLaw {
    /// Resolve each admitted member arm to its native schedule.
    const fn for_member(member: LocalUnaryMember) -> Self {
        match member {
            LocalUnaryMember::Square => Self::Square,
            LocalUnaryMember::Reciprocal => Self::Reciprocal,
        }
    }

    /// Select the executable law from the checked operation itself.
    fn for_operation(operation: &CheckedOperation) -> Result<Self, UnaryPairError> {
        match &operation.recipe {
            crate::binding::NativeRecipe::Kernel(contract)
                if matches!(
                    contract.recipe,
                    crate::kernels::contract::Recipe::Elementwise(crate::Elementwise::Square)
                ) =>
            {
                Ok(Self::Square)
            }
            crate::binding::NativeRecipe::Kernel(contract)
                if matches!(
                    contract.recipe,
                    crate::kernels::contract::Recipe::Elementwise(crate::Elementwise::Reciprocal)
                ) =>
            {
                Ok(Self::Reciprocal)
            }
            _ => Err(UnaryPairError::Loan(LoanError::UnsupportedContract)),
        }
    }

    /// Member identity carried into the bindings association.
    const fn member(self) -> LocalUnaryMember {
        match self {
            Self::Square => LocalUnaryMember::Square,
            Self::Reciprocal => LocalUnaryMember::Reciprocal,
        }
    }

    /// Bind the native law to the checked original operation, not a symbol name.
    fn matches(self, operation: &CheckedOperation) -> bool {
        Self::for_operation(operation).is_ok_and(|law| law == self)
    }

    /// Existing application admission sees the selected native member, not a Square default.
    const fn function(self) -> crate::Elementwise {
        match self {
            Self::Square => crate::Elementwise::Square,
            Self::Reciprocal => crate::Elementwise::Reciprocal,
        }
    }

    /// Evaluate all six readings through the selected outward member law.
    fn readings(
        self,
        center: f64,
        total: f64,
        error: f64,
        identity_seed: bool,
        cell: usize,
        context: &ArithmeticContext,
    ) -> Result<[f64; 6], UnaryPairNumericalError> {
        unary_readings(self, center, total, error, identity_seed, cell, context)
    }
}

/// A root uses its checked source; a continuation uses its published predecessor.
fn coordinate_key(source: &QuantitySymbol, coordinate: &QuantitySymbol) -> &'static str {
    if source == coordinate { "x" } else { "s" }
}

/// A checked value request, original coordinate use and sealed derivative association.
#[derive(Debug)]
pub struct UnaryPairRequest {
    /// The ordinary closed member contract and original source use.
    pub value: PointwiseRequest<f64>,
    /// A separately declared host coordinate when the member source is fixed for it.
    pub coordinate: Option<BundlePin<f64>>,
    /// Symbolic proof constructed from the checked operation within matrix.
    chain: Rc<CheckedLocalChain>,
    /// Only the source and seed identities, without per-cell backing.
    symbols: UnaryPairHeader,
    /// Checked per-cell inventory, absent only while the general owner holds it.
    inventory: Option<(Vec<ManagedSymbol>, ManagedInventory)>,
}

impl UnaryPairRequest {
    /// Build this member's checked proof from its original and classified host seed.
    /// # Errors
    /// Refuses an unsupported operation or a failed checked derivative proof.
    pub fn check(
        value: PointwiseRequest<f64>,
        coordinate: Option<BundlePin<f64>>,
        symbols: UnaryPairSymbols,
        symbolic: &mut Budget,
    ) -> Result<Self, UnaryPairError> {
        symbolic
            .work(1, Location::new("unary pair request entry"))
            .map_err(UnaryPairError::from)?;
        let law = NativeUnaryLaw::for_member(symbols.member());
        if !law.matches(&value.operation) {
            return Err(UnaryPairError::Authority);
        }
        let proof = crate::statistics::check_unary_pair(
            &value.operation,
            symbols.coordinate().descriptor(),
            symbols.identity_seed(),
            law.member(),
            coordinate_key(symbols.source(), symbols.coordinate()),
        )
        .map_err(ApplicationError::from)?;
        let context = crate::statistics::unary_pair_context(
            &value.operation,
            symbols.coordinate().descriptor(),
            symbols.identity_seed(),
        )
        .map_err(ApplicationError::from)?;
        let chain = context
            .start_local_derivative_chain(
                proof,
                coordinate_key(symbols.source(), symbols.coordinate()),
                &nrz_bindings::LimitsOverride::default(),
                symbolic,
            )
            .map_err(symbolic_error)?;
        let (symbols, selected, inventory) = symbols.into_parts();
        Ok(Self {
            value,
            coordinate,
            chain,
            symbols,
            inventory: Some((selected, inventory)),
        })
    }

    /// Checked source, coordinate and seed retained beside the general owner.
    #[must_use]
    pub const fn symbols(&self) -> &UnaryPairHeader {
        &self.symbols
    }

    /// Original per-cell inventory before admission or after a refusal.
    #[must_use]
    pub fn inventory(&self) -> Option<&ManagedInventory> {
        self.inventory.as_ref().map(|(_, inventory)| inventory)
    }

    #[cfg(test)]
    pub(crate) fn chain_for_test(&self) -> Rc<CheckedLocalChain> {
        self.chain.clone()
    }

    #[cfg(test)]
    pub(crate) fn replace_chain_for_test(&mut self, chain: Rc<CheckedLocalChain>) {
        self.chain = chain;
    }
}

/// A paired request refusal returns every original use and symbolic authority.
#[derive(Debug)]
pub enum UnaryPairAdmission {
    /// One writable general owner with its original member evidence.
    Ready(OwnedUnaryPair),
    /// No paired native result was admitted.
    Refused(UnaryPairError, UnaryPairRequest),
}

/// The first selected cell that did not produce a paired result.
#[derive(Clone, Debug)]
pub enum UnaryPairCellOutcome {
    /// At least one required original host input was absent.
    MissingInput,
    /// A value or derivative operation refused before any of the six readings was written.
    Refused(UnaryPairNumericalError),
}

/// Preserve which original numerical operation refused one selected cell.
#[derive(Clone, Debug, thiserror::Error)]
pub enum UnaryPairNumericalError {
    /// The selected outward value law refused.
    #[error("unary member value: {0}")]
    Value(crate::KernelError),
    /// The outward derivative or displacement refused.
    #[error("unary member derivative: {0}")]
    Derivative(ArithmeticFailure),
    /// The host reading did not satisfy its original total/error relation.
    #[error("host numerical error exceeds its total bound")]
    HostReading,
    /// An authenticated published predecessor had inconsistent numerical companions.
    #[error("published unary predecessor has inconsistent numerical companions")]
    PredecessorReading,
}

/// Preserve the original structural or resource cause without publishing a prefix.
#[derive(Debug, thiserror::Error)]
pub enum UnaryPairError {
    /// Existing member application admission refused.
    #[error(transparent)]
    Application(#[from] ApplicationError),
    /// Checked symbolic chain creation or extension refused.
    #[error(transparent)]
    Symbolic(#[from] nrz_bindings::SensitivityError),
    /// General native ownership, coverage or resource refusal.
    #[error(transparent)]
    Loan(#[from] LoanError),
    /// The supplied symbolic evidence does not describe this exact source and coordinate.
    #[error("unary derivative authority does not match the original request")]
    Authority,
    /// A prepared or evaluated phase was called in the wrong order.
    #[error("unary derivative phase is unavailable")]
    Phase,
    /// Request-local count or allocation allowance refused.
    #[error("unary derivative request exceeds its finite inventory")]
    Resource,
    /// The finite arithmetic environment could not be established.
    #[error(transparent)]
    Arithmetic(#[from] ArithmeticFailure),
}

impl From<Fault> for UnaryPairError {
    fn from(fault: Fault) -> Self {
        Self::Loan(LoanError::from(fault))
    }
}

/// Preserve resource refusal while classifying a failed symbolic handoff.
fn handoff_error(error: nrz_bindings::SensitivityError) -> UnaryPairError {
    match error {
        nrz_bindings::SensitivityError::Algebra(fault)
        | nrz_bindings::SensitivityError::Exhausted { fault, .. }
            if matches!(fault.kind, FaultKind::Exhausted { .. }) =>
        {
            UnaryPairError::Loan(LoanError::from(fault))
        }
        _ => UnaryPairError::Authority,
    }
}

/// Keep exhausted symbolic builder Work as the request's budget refusal.
fn symbolic_error(error: nrz_bindings::SensitivityError) -> UnaryPairError {
    match error {
        nrz_bindings::SensitivityError::Algebra(fault)
        | nrz_bindings::SensitivityError::Exhausted { fault, .. }
            if matches!(fault.kind, FaultKind::Exhausted { .. }) =>
        {
            UnaryPairError::Loan(LoanError::from(fault))
        }
        nrz_bindings::SensitivityError::Original(diagnostic) => match &diagnostic.failure {
            nrz_bindings::Failure::Algebra(fault) | nrz_bindings::Failure::Coordinates(fault)
                if matches!(fault.kind, FaultKind::Exhausted { .. }) =>
            {
                UnaryPairError::Loan(LoanError::from(fault.clone()))
            }
            _ => UnaryPairError::Symbolic(nrz_bindings::SensitivityError::Original(diagnostic)),
        },
        other => UnaryPairError::Symbolic(other),
    }
}

/// Preserve resource refusal while classifying a failed member association.
fn association_error(error: nrz_bindings::AdmissionError) -> UnaryPairError {
    match error {
        nrz_bindings::AdmissionError::Algebra(fault)
            if matches!(fault.kind, FaultKind::Exhausted { .. }) =>
        {
            UnaryPairError::Loan(LoanError::from(fault))
        }
        _ => UnaryPairError::Authority,
    }
}

/// One private writable general owner and the still retained original input uses.
#[derive(Debug)]
pub struct OwnedUnaryPair {
    /// The one general group owning all six writable channels.
    loan: OwnedGeneralLoan,
    /// Original source, coordinate, demand, proof and output authority.
    request: UnaryPairRequest,
    /// First typed failure; the general owner's reserved roots and flags hold cell state.
    first_failure: Option<(usize, UnaryPairCellOutcome)>,
    /// Whether the original host declaration carries total and error readings.
    source_channels: [bool; 2],
    /// Completion gate for joint handback.
    evaluated: bool,
}

/// Evaluation keeps the same owner on an account or storage refusal.
#[derive(Debug)]
pub enum UnaryPairEvaluation {
    /// Every selected cell has a terminal paired outcome.
    Evaluated(OwnedUnaryPair),
    /// No incomplete owner may be published as a result.
    Rejected(UnaryPairError, OwnedUnaryPair),
}

/// Publication moves one complete general bundle or retains its repairable owner.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a repair owner would add an uncharged allocation"
)]
pub enum UnaryPairPublication {
    /// Jointly filled value and derivative channels and the original proof.
    Published(UnaryPairPublished),
    /// The same general owner may be retried or cancelled.
    Repair(UnaryPairError, OwnedUnaryPair),
}

/// Cancellation preserves the same writable paired owner on authentication refusal.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "boxing a refused owner would add an uncharged allocation"
)]
pub enum UnaryPairCancellation {
    /// The original general group reached its terminal cancelled state.
    Cancelled(GeneralLoanTicket),
    /// No occupation changed; the caller retains the complete owner.
    Rejected(LoanError, OwnedUnaryPair),
}

/// One immutable general result keeps its original derivative graph evidence.
#[derive(Debug)]
pub struct UnaryPairPublished {
    /// The published six-channel general bundle.
    tile: GeneralPublishedTile,
    /// Checked symbolic chain retained with this native member.
    chain: Rc<CheckedLocalChain>,
    /// Original seed and immediate checked member source.
    symbols: UnaryPairHeader,
    /// Exact six-channel value declaration retained for a checked continuation.
    result: BindingSymbols,
    /// Original host operand, retained across every checked unary continuation.
    original: QuantitySymbol,
    /// First typed failure, separate from the general owner's qualified completion flags.
    first_failure: Option<(usize, UnaryPairCellOutcome)>,
}

/// Historical paired use retains both native channels and their checked graph.
#[derive(Debug)]
pub struct UnaryPairPin {
    /// Historical general bundle retaining all native occupations.
    pin: GeneralBundlePin,
    /// Checked symbolic chain retained with this native member.
    chain: Rc<CheckedLocalChain>,
    /// Original seed and immediate checked member source.
    symbols: UnaryPairHeader,
    /// Exact six-channel value declaration.
    result: BindingSymbols,
    /// Original host operand across all continuations.
    original: QuantitySymbol,
    /// First typed failure, separate from the retained qualified completion flags.
    first_failure: Option<(usize, UnaryPairCellOutcome)>,
}

impl UnaryPairPublished {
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
    pub fn root_proof(&self) -> &CheckedSensitivity {
        self.chain.original_source()
    }

    /// Checked symbolic proof of this published member and its full ancestry.
    #[must_use]
    pub fn proof(&self) -> &CheckedLocalChain {
        &self.chain
    }

    /// First unavailable selected cell and its original typed cause, if any.
    #[must_use]
    pub const fn first_failure(&self) -> Option<&(usize, UnaryPairCellOutcome)> {
        self.first_failure.as_ref()
    }

    /// Move the initial funded use into historical paired ownership.
    #[must_use]
    pub fn into_pin(self) -> UnaryPairPin {
        UnaryPairPin {
            pin: self.tile.into_pin(),
            chain: self.chain,
            symbols: self.symbols,
            result: self.result,
            original: self.original,
            first_failure: self.first_failure,
        }
    }
}

impl UnaryPairPin {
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
    pub fn root_proof(&self) -> &CheckedSensitivity {
        self.chain.original_source()
    }

    /// Checked symbolic proof of this historical member and its full ancestry.
    #[must_use]
    pub fn proof(&self) -> &CheckedLocalChain {
        &self.chain
    }

    /// First unavailable selected cell and its original typed cause, if any.
    #[must_use]
    pub const fn first_failure(&self) -> Option<&(usize, UnaryPairCellOutcome)> {
        self.first_failure.as_ref()
    }
}

/// A checked member proof must describe the original coordinate and output descriptors.
fn authenticate_proof(
    request: &UnaryPairRequest,
    law: NativeUnaryLaw,
) -> Result<(), UnaryPairError> {
    let proof = request.chain.original_source();
    let coordinate = request.symbols.coordinate().descriptor();
    let output = request.value.destination.symbols.value().descriptor();
    let kernel = match law {
        NativeUnaryLaw::Square if request.symbols.identity_seed() => {
            SensitivityKernel::Square { coordinate: 0 }
        }
        NativeUnaryLaw::Reciprocal if request.symbols.identity_seed() => {
            SensitivityKernel::PairedReciprocal { coordinate: 0 }
        }
        NativeUnaryLaw::Square | NativeUnaryLaw::Reciprocal => SensitivityKernel::Zero,
    };
    let expected = nrz_bindings::PairingWitness::sensitivity(output, coordinate)
        .map_err(|_| UnaryPairError::Authority)?;
    let paired = proof.entries();
    let recipe = match law {
        NativeUnaryLaw::Square => SensitivityRecipe::Square,
        NativeUnaryLaw::Reciprocal => SensitivityRecipe::Reciprocal,
    };
    let obligations_match = match law {
        NativeUnaryLaw::Square => proof.obligations().is_empty(),
        NativeUnaryLaw::Reciprocal => {
            let expected_operand = if request.symbols.identity_seed() {
                NonzeroOperand::Coordinate(0)
            } else {
                NonzeroOperand::FixedInput(String::from("x"))
            };
            proof.obligations()
                == [SensitivityObligation::Nonzero {
                    operand: expected_operand,
                }]
        }
    };
    // The proof's inputs name only the differentiated coordinate, so a fixed
    // operand's own declaration is matched with the checked operation here.
    let fixed_operand_matches = request.symbols.identity_seed()
        || proof.declarations().checked("x").is_ok_and(|operand| {
            operand.descriptor() == request.value.operation.inputs()[0].descriptor()
        });
    if proof.recipe() != recipe
        || !fixed_operand_matches
        || request.chain.descriptor() != &output.coherent()
        || request.chain.pairing() != &expected
        || proof.originals().len() != 1
        || proof.coordinates().len() != 1
        || proof.inputs() != std::slice::from_ref(coordinate)
        || proof.outputs() != std::slice::from_ref(&output.coherent())
        || !obligations_match
        || paired.len() != 1
        || paired[0].kernel() != kernel
        || paired[0].pairing() != &expected
    {
        return Err(UnaryPairError::Authority);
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
    /// Admit one paired member through the general native owner after original checks.
    pub fn request_unary_pair(
        &mut self,
        mut request: UnaryPairRequest,
        account: &mut ExecutionAccount,
    ) -> UnaryPairAdmission {
        match self.prepare_unary_pair(&request, account) {
            Ok((roots, source_channels, geometry, selections)) => {
                let Some((selected, inventory)) = request.inventory.take() else {
                    return UnaryPairAdmission::Refused(UnaryPairError::Phase, request);
                };
                let membership = match self.prepare_managed_membership(
                    ManagedMembershipRequest::new(selected, inventory),
                    account,
                ) {
                    ManagedMembershipOutcome::Prepared(membership) => membership,
                    ManagedMembershipOutcome::Refused(error, returned) => {
                        request.inventory = Some(returned.into_parts());
                        return UnaryPairAdmission::Refused(error.into(), request);
                    }
                };
                let symbols = membership.original().to_vec();
                let source = match self.retain_pin(&request.value.input, account) {
                    Ok(pin) => pin,
                    Err(error) => {
                        request.inventory = Some((*membership).into_parts());
                        return UnaryPairAdmission::Refused(error.into(), request);
                    }
                };
                let mut external = vec![GeneralInputUse::Fixed64(source)];
                if let Some(coordinate) = &request.coordinate {
                    let retained = match self.retain_pin(coordinate, account) {
                        Ok(pin) => pin,
                        Err(error) => {
                            request.inventory = Some((*membership).into_parts());
                            return UnaryPairAdmission::Refused(error.into(), request);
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
                        UnaryPairAdmission::Ready(OwnedUnaryPair {
                            loan,
                            request,
                            first_failure: None,
                            source_channels,
                            evaluated: false,
                        })
                    }
                    GeneralLoanRequest::Refused(error, returned) => {
                        request.inventory = Some(returned.declaration.into_membership_parts());
                        UnaryPairAdmission::Refused(error.into(), request)
                    }
                }
            }
            Err(error) => UnaryPairAdmission::Refused(error, request),
        }
    }

    /// Check the request against sealed handles and the caller's budget before reservation.
    #[expect(
        clippy::type_complexity,
        clippy::too_many_lines,
        reason = "the private tuple and admission checks form one checked general request plan"
    )]
    pub(super) fn prepare_unary_pair(
        &self,
        request: &UnaryPairRequest,
        account: &mut ExecutionAccount,
    ) -> Result<
        (
            Vec<bool>,
            [bool; 2],
            Vec<GeneralChannelGeometry>,
            Vec<ExternalPinSelection>,
        ),
        UnaryPairError,
    > {
        let identity = account.identity;
        let budget = &mut account.ledger;
        budget.with_work_phase(super::FAMILY, "unary pair admission", |budget| {
            let law = NativeUnaryLaw::for_member(request.symbols.member());
            let mut borrowed = prepared::Request::from(&request.value);
            borrowed.expected = crate::KernelKind::Elementwise(law.function());
            contract::check(self, &borrowed, identity, super::chain::Input::Host, budget)?;
            if !law.matches(&request.value.operation) {
                return Err(UnaryPairError::Authority);
            }
            authenticate_proof(request, law)?;
            request
                .chain
                .authenticate_native_pair(
                    None,
                    None,
                    coordinate_key(request.symbols.source(), request.symbols.coordinate()),
                    budget,
                )
                .map_err(handoff_error)?;
            Ok::<(), UnaryPairError>(())
        })?;
        let source = source_bundle(&request.value.input)?;
        let inventory = request.inventory().ok_or(UnaryPairError::Phase)?;
        if source.declaration.symbols.value() != request.symbols.source()
            || request.value.destination.symbols.value()
                != match inventory.channels()[0].symbol() {
                    ManagedSymbol::Quantity(value) => value,
                    ManagedSymbol::Parameter(_) => return Err(UnaryPairError::Authority),
                }
        {
            return Err(UnaryPairError::Authority);
        }
        let coordinate = match (&request.coordinate, request.symbols.identity_seed()) {
            (None, true) => source,
            (Some(pin), false) => {
                self.current_bundle(pin, budget)?;
                source_bundle(pin)?
            }
            _ => return Err(UnaryPairError::Authority),
        };
        if coordinate.origin.evidence.is_some()
            || coordinate.declaration.symbols.value() != request.symbols.coordinate()
            || coordinate.declaration.axis != source.declaration.axis
            || coordinate.declaration.extent != source.declaration.extent
            || coordinate.declaration.coverage != source.declaration.coverage
        {
            return Err(UnaryPairError::Authority);
        }
        let cells = source.declaration.extent.rows();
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
        let at = Location::new("unary pair request inventory");
        budget
            .check(
                BudgetKind::StagedPayloadBytes,
                u64::try_from(scratch).map_err(|_| UnaryPairError::Resource)?,
                at,
            )
            .map_err(LoanError::from)?;
        // Six root visits and one evaluation traversal per cell; the general owner
        // reserves the roots and terminal flags before any retained publication.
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
                crate::Layout::contiguous(extent).map_err(|_| UnaryPairError::Resource)?,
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

/// A selected member returns six readings after one value and partial schedule.
#[expect(
    clippy::too_many_lines,
    reason = "the shared six-channel schedule stays in one ordered path"
)]
fn unary_readings(
    law: NativeUnaryLaw,
    center: f64,
    total: f64,
    error: f64,
    identity_seed: bool,
    cell: usize,
    context: &ArithmeticContext,
) -> Result<[f64; 6], UnaryPairNumericalError> {
    if !center.is_finite()
        || !total.is_finite()
        || !error.is_finite()
        || total < 0.0
        || error < 0.0
        || error > total
    {
        return Err(UnaryPairNumericalError::HostReading);
    }
    let reciprocal_boxes = if law == NativeUnaryLaw::Reciprocal {
        Some((
            reciprocal_box(center, total, cell, context)?,
            reciprocal_box(center, error, cell, context)?,
        ))
    } else {
        None
    };
    let whole = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(total).map_err(|_| UnaryPairNumericalError::HostReading)?,
        law.function(),
        cell,
        context,
    )
    .map_err(UnaryPairNumericalError::Value)?;
    let nominal = crate::kernels::nonlinear::evaluate_selected(
        center,
        nrz_accuracy::Nonnegative::new(error).map_err(|_| UnaryPairNumericalError::HostReading)?,
        law.function(),
        cell,
        context,
    )
    .map_err(UnaryPairNumericalError::Value)?;
    let value_error = nominal.total;
    let value_total = whole.total.max(value_error);
    // Even a fixed seed checks the selected partial. A nonfinite q² is a
    // conservative derivative-channel refusal before its zero seed is published.
    let reciprocal_partials = reciprocal_boxes
        .map(|(whole_box, nominal_box)| {
            Ok::<_, UnaryPairNumericalError>((
                reciprocal_partial(whole_box, context)?,
                reciprocal_partial(nominal_box, context)?,
            ))
        })
        .transpose()?;
    if !identity_seed {
        return Ok([whole.center, value_total, value_error, 0.0, 0.0, 0.0]);
    }
    let (derivative, derivative_nominal, candidate) = match law {
        NativeUnaryLaw::Square => {
            let singleton =
                Enclosure::new(center, center).map_err(UnaryPairNumericalError::Derivative)?;
            let twice = Enclosure::new(2.0, 2.0).map_err(UnaryPairNumericalError::Derivative)?;
            let box_for = |radius| -> Result<Enclosure<f64>, UnaryPairNumericalError> {
                let bound =
                    Enclosure::new(radius, radius).map_err(UnaryPairNumericalError::Derivative)?;
                let lower = singleton
                    .sub(bound, context)
                    .map_err(UnaryPairNumericalError::Derivative)?
                    .lower()
                    .get();
                let upper = singleton
                    .add(bound, context)
                    .map_err(UnaryPairNumericalError::Derivative)?
                    .upper()
                    .get();
                Enclosure::new(lower, upper).map_err(UnaryPairNumericalError::Derivative)
            };
            let derivative = twice
                .mul(box_for(total)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?;
            let nominal = twice
                .mul(box_for(error)?, context)
                .map_err(UnaryPairNumericalError::Derivative)?;
            let candidate =
                Finite::new(2.0 * center).map_err(UnaryPairNumericalError::Derivative)?;
            (derivative, nominal, candidate)
        }
        NativeUnaryLaw::Reciprocal => {
            let (derivative, nominal) =
                reciprocal_partials.ok_or(UnaryPairNumericalError::HostReading)?;
            let q = 1.0 / center;
            let candidate = Finite::new(-(q * q)).map_err(UnaryPairNumericalError::Derivative)?;
            (derivative, nominal, candidate)
        }
    };
    let derivative_error = derivative_nominal
        .displacement_from(candidate, context)
        .map_err(UnaryPairNumericalError::Derivative)?
        .get();
    let derivative_total = derivative
        .displacement_from(candidate, context)
        .map_err(UnaryPairNumericalError::Derivative)?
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

/// Form the represented box outward and discharge the native zero-separation check.
fn reciprocal_box(
    center: f64,
    radius: f64,
    cell: usize,
    context: &ArithmeticContext,
) -> Result<Enclosure<f64>, UnaryPairNumericalError> {
    let domain = || {
        UnaryPairNumericalError::Value(crate::KernelError::Domain {
            function: crate::Elementwise::Reciprocal,
            entry: cell,
            reason: crate::DomainReason::ZeroInDivisor,
        })
    };
    if center.abs() <= radius {
        return Err(domain());
    }
    let point = Enclosure::new(center, center)
        .map_err(|cause| UnaryPairNumericalError::Value(cause.into()))?;
    let bound = Enclosure::new(radius, radius)
        .map_err(|cause| UnaryPairNumericalError::Value(cause.into()))?;
    let lower = point
        .sub(bound, context)
        .map_err(|cause| UnaryPairNumericalError::Value(cause.into()))?
        .lower()
        .get();
    let upper = point
        .add(bound, context)
        .map_err(|cause| UnaryPairNumericalError::Value(cause.into()))?
        .upper()
        .get();
    let working = Enclosure::new(lower, upper)
        .map_err(|cause| UnaryPairNumericalError::Value(cause.into()))?;
    if lower <= 0.0 && upper >= 0.0 {
        return Err(domain());
    }
    Ok(working)
}

/// Share q=1/u between the value law and its outward local partial −q².
fn reciprocal_partial(
    input: Enclosure<f64>,
    context: &ArithmeticContext,
) -> Result<Enclosure<f64>, UnaryPairNumericalError> {
    let one = Enclosure::new(1.0, 1.0).map_err(UnaryPairNumericalError::Derivative)?;
    let q = one
        .div(input, context)
        .map_err(UnaryPairNumericalError::Derivative)?;
    let q_squared = q
        .square(context)
        .map_err(UnaryPairNumericalError::Derivative)?;
    Enclosure::new(-q_squared.upper().get(), -q_squared.lower().get())
        .map_err(UnaryPairNumericalError::Derivative)
}

impl OwnedUnaryPair {
    /// Evaluate every selected original cell, including cells after a numerical refusal.
    ///
    /// All six values are computed before any cell component is written. A storage or account
    /// refusal retains this owner for cancellation and cannot publish an incomplete result.
    pub fn evaluate(mut self, account: &mut ExecutionAccount) -> UnaryPairEvaluation {
        if self.evaluated {
            return UnaryPairEvaluation::Rejected(UnaryPairError::Phase, self);
        }
        let context = match ArithmeticContext::new() {
            Ok(context) => context,
            Err(error) => return UnaryPairEvaluation::Rejected(error.into(), self),
        };
        let result = self.evaluate_cells(account, &context);
        match result {
            Ok(()) => {
                self.evaluated = true;
                UnaryPairEvaluation::Evaluated(self)
            }
            Err(error) => UnaryPairEvaluation::Rejected(error, self),
        }
    }

    /// Populate selected cells only after their value and derivative readings both succeed.
    fn evaluate_cells(
        &mut self,
        account: &mut ExecutionAccount,
        context: &ArithmeticContext,
    ) -> Result<(), UnaryPairError> {
        let source = self.request.value.input.historical_reader(account)?;
        let coordinate = self
            .request
            .coordinate
            .as_ref()
            .map(|pin| pin.historical_reader(account))
            .transpose()?;
        let law = NativeUnaryLaw::for_member(self.request.symbols.member());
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
                    .get_or_insert((cell, UnaryPairCellOutcome::MissingInput));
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
            match law.readings(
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
                        .get_or_insert((cell, UnaryPairCellOutcome::Refused(reason)));
                }
            }
        }
        Ok(())
    }
}

impl Heap {
    /// Publish the complete paired result through the existing general handback.
    pub fn publish_unary_pair(
        &mut self,
        owner: OwnedUnaryPair,
        account: &mut ExecutionAccount,
    ) -> UnaryPairPublication {
        if !owner.evaluated {
            return UnaryPairPublication::Repair(UnaryPairError::Phase, owner);
        }
        let OwnedUnaryPair {
            loan,
            request,
            first_failure,
            source_channels,
            evaluated,
        } = owner;
        match self.handback_general_loan(loan, account) {
            GeneralHandbackOutcome::Published(tile) => {
                UnaryPairPublication::Published(UnaryPairPublished {
                    tile,
                    chain: request.chain,
                    result: request.value.destination.symbols.clone(),
                    original: request.symbols.source().clone(),
                    symbols: request.symbols,
                    first_failure,
                })
            }
            GeneralHandbackOutcome::Repair(error, loan) => UnaryPairPublication::Repair(
                error.into(),
                OwnedUnaryPair {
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
    pub fn cancel_unary_pair(
        &mut self,
        owner: OwnedUnaryPair,
        account: &mut ExecutionAccount,
    ) -> UnaryPairCancellation {
        let OwnedUnaryPair {
            loan,
            request,
            first_failure,
            source_channels,
            evaluated,
        } = owner;
        match self.cancel_general_loan(loan, account) {
            GeneralCancelOutcome::Cancelled(ticket) => UnaryPairCancellation::Cancelled(ticket),
            GeneralCancelOutcome::Rejected(error, loan) => UnaryPairCancellation::Rejected(
                error,
                OwnedUnaryPair {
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
