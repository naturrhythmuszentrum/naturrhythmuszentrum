// SPDX-License-Identifier: AGPL-3.0-only
#![doc = include_str!("../README.md")]
#![expect(
    clippy::multiple_crate_versions,
    reason = "nrz-cas uses petgraph 0.8.3 with hashbrown 0.15 while indexmap uses hashbrown 0.17"
)]

#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies unreachable_pub"
)]
mod admission;
mod checked;
mod checker;
#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies \
        unreachable_pub"
)]
mod constants;
#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies \
        unreachable_pub"
)]
mod coordinates;
#[expect(
    clippy::redundant_pub_crate,
    reason = "private decision modules share bounded admission helpers"
)]
mod decision;
mod declaration;
mod descriptor;
mod diagnostic;
mod dimension;
mod dyadic_power;
mod engine;
mod error;
#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies \
        unreachable_pub"
)]
mod evidence;
#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies \
        unreachable_pub"
)]
mod exact;
mod kind;
mod lc_containment;
#[cfg(test)]
#[path = "testing/observer_dispatch.rs"]
mod observer_dispatch;
pub use lc_containment::{
    LcArithmeticMode, LcContainmentContract, LcContainmentError, LcFace, LcStratum,
    contains_binary32, contains_binary64, decode_binary32, decode_binary64, outward_total_binary32,
    outward_total_binary64, underflow_bound_binary32, underflow_bound_binary64,
};
mod lc_omega;
mod lc_relation;
mod numerical_input;
#[doc(hidden)]
pub use lc_omega::PrepaidCorrespondenceOverlap;
pub use lc_omega::{
    LcOmegaCorrespondence, LcOmegaDeclarationRequest, LcOmegaDeclarationToken, LcOmegaOriginals,
    LcOmegaOriginalsRequest,
};
mod measure;
#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies \
        unreachable_pub"
)]
mod original;
mod pairing;
mod phase_correspondence;
mod sinusoid_derivative;
mod sinusoid_isolation;
pub use nrz_cas::enclosure::sinusoid_derivative::Order as SinusoidOrder;
pub use sinusoid_derivative::{CheckedSinusoidDerivative, SinusoidRequest};
pub use sinusoid_isolation::{
    CheckedSinusoidIsolation, HistoricalQuestion, HistoricalSinusoidIsolation,
    OwnedSinusoidIsolation, PhysicalIsolationContinuation, SinusoidIsolationRequest,
    SinusoidIsolationSource,
};
pub mod readings;
mod registry;
#[expect(
    clippy::redundant_pub_crate,
    reason = "items shared across private modules stay crate-visible because the workspace denies \
        unreachable_pub"
)]
mod sensitivity;
mod trig_lowering;

pub use constants::{ExpressionEnclosure, ExpressionEnclosureError};
pub use dyadic_power::{DyadicPowerPreparation, DyadicPowerPreparationError};
pub use nrz_cas::{
    CheckedSincosWidth, SincosBinaryFormat, SincosWidthClaim, check_sincos_native_width,
};
pub use nrz_cas::{ExactConstant, PositiveConstant, Rational};

pub use nrz_cas::limits::{Budget, Limits, LimitsOverride};

pub use admission::{
    AdmissionError, BindingSymbols, CompanionKind, CopyWitness, HomogeneousRecipe, ManagedChannel,
    ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget, NamedPointEntryTable,
    NamedPointRole, NamedPointSupport, NamedPointTarget, ParameterEntry, ParameterSymbol,
    ParameterTarget, ProductContributionKind, QuantitySymbol, SymbolBinding, SymbolKind,
    SymbolSchema, UnaryPairHeader, UnaryPairSymbols,
};

pub use checked::{CheckedExpression, CompanionEvidence, NodeEvidence};
pub use constants::{
    CheckedMap, ConstantEnclosureExport, ConstantKind, DescriptorConstant, ExactEnclosureExport,
    MapCoordinates, MapError, MapIdentity, MapKind, OriginDefinition, PiFactor,
    ReferenceDefinition,
};
pub use decision::{
    AxisPhaseAttempt, AxisPhaseAttempts, AxisPhaseCase, AxisPhaseImpedance, AxisPhaseOutcome,
    AxisPhaseSpec, CountDescriptor, CountEvidence, DecisionAttachment, DecisionCoordinate,
    DecisionError, DecisionExpression, DecisionInputs, DecisionOperand, IntegerDecisionCase,
    IntegerDecisionSpec, LatticeAttachment, LatticeAxis, LatticeCoordinate, LatticeDecisionCase,
    LatticeDecisionSpec, LatticeIndexKind, LatticeInputs, LatticeMetric, LatticePreparationUsage,
    LatticeSite, LcDrivenImpedance, SelectedDecision, SelectedLattice,
};
pub use declaration::{Companion, Context, Declaration, Evidence, FunctionSignature, Observable};
pub use descriptor::{Descriptor, Role, uncertainty};
pub use diagnostic::{Diagnostic, Expectation, Failure, Location};
pub use dimension::{BaseDimension, Dimension, ExponentPolicy};
pub use error::UnitError;
pub use evidence::{CheckedDeclarations, SnapshotError, SnapshotId};
pub use kind::{CountDomain, Kind, UncertaintyMode};
pub use lc_relation::{
    ForwardArcEndpoint, ForwardCutDisposition, ForwardCutEnd, ForwardCutRelation,
    ForwardEndpointCut, LcAffineFutureRay, LcAliasCover, LcAliasLattice, LcAliasWitness,
    LcAmplitudeCover, LcAmplitudeParameters, LcAmplitudeSamples, LcAmplitudeWitness,
    LcBoxForwardCover, LcBranch, LcBranchObligation, LcCalibratedElements,
    LcCalibratedElementsCover, LcCalibratedElementsParameters, LcCalibratedElementsWitness,
    LcCalibratedForwardCover, LcCalibratedForwardWitness, LcCalibratedFuture, LcCapacitanceCover,
    LcCapacitanceParameters, LcCertainty, LcClockCover, LcClockParameters, LcClockPhaseCover,
    LcClockPhaseParameters, LcClockPhaseWitness, LcClockRefinement, LcClockRefinementInputs,
    LcClockRefinementState, LcClockRefinementSuccess, LcClockWitness, LcConsistency, LcDeterminacy,
    LcElementCover, LcElementParameters, LcElementSamples, LcElementWitness, LcEnergyCover,
    LcEnergyOnlyCalibrationCover, LcEnergyOnlyCover, LcEnergyOnlyParameters, LcEnergyOnlySamples,
    LcEnergyOnlyWitness, LcEnergySamples, LcEnergyWitness, LcForwardArc, LcForwardCover,
    LcFreeDirection, LcHorizon, LcHorizonCoordinate, LcHorizonValue, LcImpossible, LcInput,
    LcInputRefinement, LcInterval, LcJointBoundOriginal, LcJointBranchBridge,
    LcJointBranchBridgeRequest, LcJointBridgeDirection, LcJointElementsCover,
    LcJointElementsParameters, LcJointFiniteUnion, LcJointFiniteUnionBranch, LcJointFiniteUnionRay,
    LcJointFiniteUnionRequest, LcJointGrowthVerdict, LcJointOriginal, LcJointOriginalError,
    LcJointOriginalRequest, LcJointOriginalSource, LcJointOwnedVerdict, LcJointPortableAssurance,
    LcJointPortableConclusion, LcJointPortableDomain, LcJointPortableRoute, LcJointPortableVerdict,
    LcJointProvedBranchBridge, LcJointProvedUnionBranchBridge, LcJointRelativeClaim,
    LcJointRelativeOutcome, LcJointRelativeVerdict, LcJointRootCover, LcJointRootParameters,
    LcJointSourceBinding, LcJointUnionBranchBridge, LcJointUnionBranchRequest, LcJointUnionScope,
    LcJointVerdictRequest, LcJointWindowClaim, LcJointWindowVerdict, LcMeasurementImpossible,
    LcObservationValue, LcPairAttempt, LcPairParameters, LcPairRefinement, LcPairsCover,
    LcPhaseCover, LcPhaseEndpoint, LcPhaseGauge, LcPhaseParameters, LcPhaseWitness, LcQuantity,
    LcQuiescentCover, LcQuiescentOutcome, LcQuiescentQuery, LcRefinementState, LcRefinementSuccess,
    LcRelation, LcRelationError, LcRootRateEndpoint, LcSampleTimes, LcSharedClock,
    LcSharedClockPhase, LcSharedClockPhaseParameters, LcSharedMeasurementCover,
    LcSharedMeasurementParameters, LcSharedMeasurementWitness, LcSharedMeasurements, LcSharedPhase,
    LcSharedTiming, LcSharedTimingCover, LcSharedTimingWitness, LcTailOutcome, LcTailStatus,
    LcTimeBox, LcTimeTail, LcTimingCover, LcTimingOuterCover, LcUnresolvedBranches, LcValues,
    LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformEmbedding,
    LcWaveformOccurrence, LcWaveformPosition, LcWaveformRatioCheck, LcWaveformRole, LcWitness,
    LcZeroTimes, ReciprocalRootEndpoint,
};
pub use measure::{Conversion, Measure, Scale};
pub use numerical_input::{
    CheckedNumericalInput, CheckedNumericalInputEntries, CheckedNumericalInputSources,
    NumericalInputEntry, NumericalInputNode, NumericalInputRequest,
};
pub use pairing::{
    EvaluationDescriptor, EvaluationKind, NamedReference, PairingError, PairingKind, PairingSide,
    PairingWitness,
};
pub use phase_correspondence::{
    CheckedComplexPhaseComponents, CheckedPhaseCorrespondence, CheckedPhaseEndpointPair,
    CheckedPhaseInputCorrespondence, CheckedPhaseMeaning, CheckedPhaseNativeRow,
    CheckedPhasePreparation, CheckedPhasePreparationAuthority, CheckedPhaseSupport,
    ComplexPhaseComponent, PhaseAuthorityRequest, PhaseAuthorityStore, PhaseConsumer,
    PhaseCorrespondenceError, PhaseEndpointRequest, PhaseNativeRequest, PhaseOriginalMap,
    PhasePreparationRequest, PhasePreparationRow, PhaseSupportRequest,
};
pub use registry::{
    BinaryOp, FrequencyDirection, FrequencyRelation, Registry, RegistryLimit, RegistryLimits,
};
pub use sensitivity::{
    CheckedLocalChain, CheckedSensitivity, CheckedSymbolicChain, JacobianEntry, JacobianEvidence,
    LocalUnaryMember, SensitivityEntry, SensitivityError, SensitivityKernel, SensitivityObligation,
    SensitivityOperand, SensitivityRecipe, SensitivityWork, SolveSymbols,
};
pub use trig_lowering::{
    CheckedSincosInterval, CheckedSincosNamedPoint, CheckedSincosNamedPointEntries,
    CheckedTrigAllocation, CheckedTrigLowering, NamedPointError, SincosEntryRow,
    TrigAllocationError, TrigApplication, TrigBuiltin, TrigLoweringError,
};

#[cfg(test)]
mod tests;

/// Checked exact time faces and terminal event classifications.
pub use nrz_cas::enclosure::sinusoid_isolation::{
    Disposition as IsolationDisposition, Face as IsolationFace, IsolationContinuation,
    IsolationPlan, Leaf as IsolationLeaf, Node as IsolationNode, Status as IsolationNodeStatus,
};
