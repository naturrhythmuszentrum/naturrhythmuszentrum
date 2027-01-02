// SPDX-License-Identifier: AGPL-3.0-only
//! Owned host input follows the matrix loans design without a heap-wide execution borrow.

#[cfg(test)]
mod abi;
mod account;
mod application;
mod declaration;
mod endpoint_view;
mod error;
#[cfg(test)]
pub(crate) mod fault;
pub(crate) mod graph;
mod sinusoid_isolation;
pub use sinusoid_isolation::{
    IsolationAncestryAllowance, IsolationKind, IsolationOutcome, IsolationReader,
    IsolationReplacement, IsolationStatus, SinusoidIsolationApplicationRequest,
};
mod horizon_union;
mod inventory;
pub use horizon_union::{
    HorizonAdmission, HorizonHandback, HorizonLoan, HorizonOutcome, HorizonPin, HorizonPublication,
    HorizonReader, HorizonStatus, LcHorizonUnionRequest,
};
mod lc_origin;
pub use lc_origin::pending::execution::{
    LcApplicationEvaluated, LcApplicationEvaluationFailure, LcApplicationFailed,
};
pub use lc_origin::pending::{LcApplicationAdmissionFailure, LcApplicationPending};
mod lc_shape;
pub use lc_shape::{
    LcFrequencyPrelude, LcFrequencyTarget, LcInputCell, LcInputCells, LcInputInventory,
    LcInputProduct, LcInputReaders, LcInputReading, LcInputShape, LcOmegaOutput,
    LcOmegaPrepareFailure, LcOmegaPrepared, LcOutputCellState, LcOutputDeclaration,
    LcOutputPending, LcOutputPublicationError, LcProductCell, LcProductError, LcQuantityDemand,
    LcRequestedCell, LcRequestedState, LcRequestedValues, LcShapeApplication, LcShapeAxes,
    LcShapeError, LcShapeRequest, LcShapeTile,
};
pub use lc_shape::{
    LcGraphOriginalExclusion, LcGraphOriginalInput, LcGraphOriginalMeasure,
    LcGraphOriginalObservation, LcGraphOriginalScope,
};
mod lifecycle;
mod mask_account;
mod masked_reader;
mod owned_selection;
mod payload;
pub(crate) mod preparation;
mod reader;
mod registry;
mod retained_dyadic_power;
mod retained_expm1;
mod retained_law;
mod retained_phase;
mod retained_sincos;
mod scans;

pub use graph::adapter::partial::PartialNumerical;
pub use graph::{
    LcGraphAdmissionFailure, LcGraphBorrowed, LcGraphCapacities, LcGraphCompletion,
    LcGraphDeliveryStatus, LcGraphError, LcGraphEvent, LcGraphEvidenceError, LcGraphEvidenceHandle,
    LcGraphEvidencePull, LcGraphExactChildren, LcGraphHandle, LcGraphInputRequest,
    LcGraphInputReturn, LcGraphInventoryRow, LcGraphMapping, LcGraphNativeFailure,
    LcGraphNativeResidence, LcGraphNode, LcGraphOwner, LcGraphOwnerSet, LcGraphScope,
    LcGraphScopeProgress, LcGraphSnapshot, LcGraphState, LcGraphWitness,
};

pub use crate::binding::symbols::{
    ManagedMembership, ManagedMembershipOutcome, ManagedMembershipRequest,
};
pub use account::ExecutionAccount;
pub use application::contraction::correspondence::ContractionReplay;
pub use application::{
    ApplicationCancellation, ApplicationError, ApplicationEvaluation, ApplicationPublication,
    ApplicationRequest, BinaryApplicationRequest, BinaryRegion, CellOutcome,
    DyadicPowerApplicationRequest, Expm1ApplicationRequest, NumericalErrorScope, OwnedApplication,
    OwnedUnaryPair, OwnedUnaryPairContinuation, PointwiseBinaryOperation, PointwiseBinaryRequest,
    PointwiseDyadicPowerRequest, PointwiseExpm1Request, PointwiseRequest,
    PreparedDyadicPowerOperation, PreparedExpm1Operation, UnaryPairAdmission,
    UnaryPairCancellation, UnaryPairCellOutcome, UnaryPairContinuationAdmission,
    UnaryPairContinuationCancellation, UnaryPairContinuationEvaluation,
    UnaryPairContinuationPublication, UnaryPairContinuationRequest, UnaryPairError,
    UnaryPairEvaluation, UnaryPairNumericalError, UnaryPairPin, UnaryPairPublication,
    UnaryPairPublished, UnaryPairRequest,
};
pub use declaration::{
    GeneralChannelGeometry, GeneralNativeRequest, GeneralScalarFormat, GeneralTileDeclaration,
    HostChannel, HostTileDeclaration,
};
pub use endpoint_view::{EndpointReadError, EndpointReading, EndpointTileReader};
pub use error::LoanError;
pub use inventory::LoanInventory;
pub use lifecycle::publication::closure::ExternalPinSelection;
pub(crate) use lifecycle::publication::closure::ExternalSource;
pub use lifecycle::{
    AffineLowering, ContractionAttempt, ContractionInputs, ContractionPublication,
};
pub use lifecycle::{
    CancelOutcome, GeneralCancelOutcome, GeneralHandbackOutcome, GeneralLoanRequest,
    HandbackOutcome, LoanRequest, OwnedGeneralLoan, OwnedLoan,
};
pub use masked_reader::MaskedTileReader;
pub use owned_selection::OwnedSelectedTile;
pub use reader::{
    BundlePin, GeneralBundlePin, GeneralInputUse, GeneralPublishedTile, GeneralTileReader,
    PublishedTile, TileReader,
};
pub use registry::GeneralTargetChannel;
pub use registry::{
    AbsenceReason, CancellationReceipt, GeneralLoanTicket, GeneralProducerOutcome, LoanTicket,
    ProducerOutcome, PublicationReceipt, QualifiedMaskVersion,
};
pub(crate) use registry::{
    GeneralChannelDescriptor, GeneralExternalUse, GeneralRootDescriptor, ManagedDescriptor,
    Registry,
};
pub use retained_dyadic_power::{
    RetainedDyadicPower, RetainedDyadicPowerError, RetainedDyadicPowerInventory,
};
pub use retained_expm1::{RetainedExpm1, RetainedExpm1Error, RetainedExpm1Inventory};
pub use retained_phase::operation::PhaseOperationSource;
pub use retained_phase::{PhaseAlternative, PhaseAlternativeReader};
pub use retained_phase::{
    PhaseApplicationRequest, PhasePreparationSpec, PhasePublishedDependency, PhaseSourceSpec,
    PreparedPhaseOperation, RetainedPhase, RetainedPhaseError,
};
pub(crate) use retained_sincos::SincosPublishedDependency;
pub use retained_sincos::{
    PreparedSincosOperation, RetainedSincos, RetainedSincosError, SincosEndpointPair,
    SincosPreparationSpec,
};
pub use scans::{Residence, ScanCursor, ScanOutcome};

use nrz_bindings::{Budget, readings::algebra::Location};
/// Native ownership phases share the original ledger's observation boundary.
pub(crate) const FAMILY: &str = "matrix.loan";
/// Stable accounting location independent of optional receipt observation.
const AT: Location = Location::new("native owned host input");
/// Debit exact checked native steps before mutation.
pub(crate) fn charge(budget: &mut Budget, steps: usize) -> Result<(), LoanError> {
    budget.work(
        u64::try_from(steps).map_err(|_| LoanError::CountOverflow)?,
        AT,
    )?;
    Ok(())
}
/// Aligned C-layout mirror of the standard shared-owner accounting boundary.
#[repr(C)]
struct RcLayout<T> {
    /// Strong references.
    strong: usize,
    /// Weak references.
    weak: usize,
    /// Immutable owned payload.
    value: T,
}
/// Count the complete shared allocation, separately from handles in containing records.
pub(crate) const fn rc_bytes<T>() -> usize {
    size_of::<RcLayout<T>>()
}
/// Fixed-capacity native allocation with no later unchecked growth.
fn vector<T>(capacity: usize) -> Result<Vec<T>, LoanError> {
    capacity
        .checked_mul(size_of::<T>())
        .ok_or(LoanError::ByteOverflow)?;
    #[cfg(test)]
    if capacity != 0 {
        fault::before()?;
    }
    let mut values = Vec::new();
    values
        .try_reserve_exact(capacity)
        .map_err(|_| LoanError::AllocationRefused)?;
    if values.capacity() != capacity {
        return Err(LoanError::AllocationRefused);
    }
    Ok(values)
}
/// A packed flag extent does not add unchecked padding.
const fn words(count: usize) -> usize {
    count.div_ceil(64)
}

#[cfg(test)]
mod tests;

pub use lc_origin::LcCertainty;
pub use lc_origin::pending::publication::{
    LcAssurance, LcCellOutcome, LcOutcomeKind, LcOutcomeView, LcPublicationFailure,
    LcPublishedResult, LcResultReader,
};
