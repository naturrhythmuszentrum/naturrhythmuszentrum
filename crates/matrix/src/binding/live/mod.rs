// SPDX-License-Identifier: AGPL-3.0-only
//! Live entry coverage, immutable exact evidence and versioned numerical selections.

mod admission;
mod bounded;
pub(crate) mod companions;
pub(crate) mod coordinates;
mod expanded;
mod extent;
mod mapped;
pub use mapped::{MappedReading, ReadingSelection};
mod parameters;
mod phasor;
mod spectral;
pub use parameters::{
    CompanionEvaluation, CompanionExecution, CompanionExecutionError, CompanionExecutionUsage,
    PhasorStatistics,
};
pub use phasor::{
    PhasorAllocation, PhasorAllocationChannel, PhasorAllocationStage, PhasorError,
    PhasorEvaluation, PhasorInventory, PhasorOperand, PhasorProduct, PhasorPublication,
    PhasorSolve, PhasorSolveCertificate, PhasorSolveDeclaration, PhasorSolveEvaluation,
    PhasorSolvePublication, PhasorSolvePublicationDeclaration, PhasorTransferBounds,
    PhasorTransferredResidual, PublishedPhasor, PublishedPhasorSolve,
};
pub use spectral::{
    LcAngularFrequencyParameter, LcAngularFrequencyPublication, LcDrivenContinuations,
    LcDrivenError, LcDrivenInventory, LcDrivenLimits, LcDrivenPoint, LcDrivenStatistics,
    LcDrivenStatisticsAbsence, LcDrivenStatisticsDeclaration, LcDrivenStatus, LcDrivenStratum,
    LcFrequencyDeclaration, LcFrequencyPublication, LcImpedancePublication, LcSourceBinding,
    LcSourceStatistics, LcSpectralBatch, LcSpectralBatchInventory, LcSpectralBatchLimits,
    LcSpectralEvaluation, LcSpectralPublication, LcSpectralRequest, LcSpectralSchema,
    LcSpectralStatus, LcSpectrum, LcStatisticalDeclaration, PublishedLcAngularFrequency,
    PublishedLcFrequency, PublishedLcImpedance, PublishedLcSpectrum, SpectralError, SpectralValue,
};
mod derivatives;
pub use derivatives::{
    ReciprocalDerivativeContract, ReciprocalDerivativeError, ReciprocalDerivativeEvaluation,
};
mod copies;

pub use copies::CopyDiscrepancy;
pub(crate) mod dependencies;

pub use coordinates::{
    CoordinateContract, CoordinateError, CoordinateNorm, CoordinateReading,
    DeterministicReadingProjection, PiCoordinateContract, RestoredSelectionDeclaration,
};
pub(crate) mod import;
pub(crate) mod invalidation;
pub(crate) mod results;
pub(crate) mod selected;
mod write;

use crate::{Extent, HeapError, ReadingAdapter, ReadingAdapterError, ReadingCoverage, SymbolState};
use nrz_bindings::readings::{
    PhysicalReading,
    algebra::{Cas, Fault, readings::DependencyInventory},
};
use nrz_scalar::{Precision, Scalar};
use std::{cell::Cell, marker::PhantomData, rc::Rc};

/// Dependency evidence selected before a numerical allocation is admitted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DependencyPolicy {
    /// Cache exact reading and proof inventories and retain entry versions.
    Entries,
    /// Invalidate the whole family whenever any participating base changes.
    WholeBase,
}

/// A complete finite numerical region supplied to a checked reading import.
#[derive(Clone, Debug)]
pub struct ReadingRegion<P: Scalar> {
    /// Literal logical shape in column order.
    pub extent: Extent,
    /// Complete represented payload; all entries must be covered before allocation.
    pub values: Vec<P>,
}

/// A live admission or mutation refusal, before any partial numerical publication.
#[derive(Clone, Debug, thiserror::Error)]
pub enum LiveBindingError {
    /// Outward verification of stored-copy consistency could not be represented.
    #[error("stored copy arithmetic: {0}")]
    Arithmetic(#[from] nrz_scalar::ArithmeticFailure),
    /// Differing centers are not provably covered by the two selected numerical radii.
    #[error("stored copy discrepancy exceeds its declared numerical coverage")]
    UncoveredCopy,
    /// Numerical shape, version, precision, finiteness or allocation check failed.
    #[error("numerical reading: {0}")]
    Heap(#[from] HeapError),
    /// Total coverage or a particular overlap equation does not match.
    #[error("reading coverage: {0}")]
    Adapter(#[from] ReadingAdapterError),
    /// Exact dependency authentication or resource accounting failed.
    #[error("reading dependencies: {0}")]
    Exact(#[from] Fault),
}

/// An immutable selected interpretation; each access resolves its entry versions.
#[derive(Clone, Debug)]
pub struct ReadingBinding<P: Scalar> {
    /// Shared complete declaration, storage map and proof inventory.
    pub(crate) group: Rc<Group>,
    /// Exact selected reading, never chosen by an equal schema or display name.
    pub(crate) index: usize,
    /// Sealed scalar format.
    marker: PhantomData<P>,
}

impl<P: Scalar> ReadingBinding<P> {
    /// Whether both selections name the same original retained group and reading index.
    #[must_use]
    pub fn shares_allocation(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.group, &other.group) && self.index == other.index
    }

    /// Exact physical reading, retaining original selections, maps and family.
    #[must_use]
    pub fn reading(&self) -> &PhysicalReading {
        self.adapter().reading()
    }
    /// Complete representation, including a no-storage constancy witness for None.
    #[must_use]
    pub fn adapter(&self) -> &ReadingAdapter<usize> {
        &self.group.coverage.readings()[self.index]
    }
    /// Exact companion definitions with their complete ordered numerical target maps.
    #[must_use]
    pub fn companions(&self) -> &[crate::CompanionAdapter<usize>] {
        &self.group.companions
    }
    /// Differing rounded copies in this exact family, with their selected error parameters.
    pub fn copy_discrepancies(&self) -> impl Iterator<Item = &CopyDiscrepancy> {
        self.group
            .copies
            .iter()
            .filter(|copy| copy.family() == self.reading().family().node())
    }
    /// Actual checked product definition, when this reading was initialized by phasor publication.
    #[must_use]
    pub fn phasor_result(&self) -> Option<&nrz_bindings::readings::PhasorResultDefinition> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::Product(value) => Some(value),
            ResultDefinition::Solve(_)
            | ResultDefinition::Spectral(_)
            | ResultDefinition::LcImpedance(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::AngularFrequency(_)
            | ResultDefinition::Frequency(_)
            | ResultDefinition::Phase(_) => None,
        }
    }
    /// Original checked LC equation, when certified solve publication initialized this family.
    #[must_use]
    pub fn phasor_solve(&self) -> Option<&nrz_bindings::readings::PhasorSolveDefinition> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::Solve(value) => Some(value),
            ResultDefinition::Product(_)
            | ResultDefinition::Spectral(_)
            | ResultDefinition::LcImpedance(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::AngularFrequency(_)
            | ResultDefinition::Frequency(_)
            | ResultDefinition::Phase(_) => None,
        }
    }
    /// Original complete LC spectral law and all six output views that initialized this family.
    #[must_use]
    pub fn lc_spectral_result(
        &self,
    ) -> Option<&nrz_bindings::readings::LcSpectralResultDefinition> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::Spectral(value) => Some(value),
            ResultDefinition::Product(_)
            | ResultDefinition::Solve(_)
            | ResultDefinition::LcImpedance(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::AngularFrequency(_)
            | ResultDefinition::Frequency(_)
            | ResultDefinition::Phase(_) => None,
        }
    }
    /// Original sealed angular-frequency recipe that initialized this complete result family.
    #[must_use]
    pub fn lc_angular_frequency(
        &self,
    ) -> Option<&nrz_bindings::readings::LcAngularFrequencyDefinition> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::AngularFrequency(value) => Some(value.definition()),
            ResultDefinition::Product(_)
            | ResultDefinition::Solve(_)
            | ResultDefinition::Spectral(_)
            | ResultDefinition::LcImpedance(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::Frequency(_)
            | ResultDefinition::Phase(_) => None,
        }
    }
    /// Original sealed connected frequency recipe retained by this complete result group.
    #[must_use]
    pub fn lc_frequency(&self) -> Option<&nrz_bindings::readings::LcFrequencyDefinition> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::Frequency(value) => Some(value.definition()),
            ResultDefinition::AngularFrequency(_)
            | ResultDefinition::Product(_)
            | ResultDefinition::Solve(_)
            | ResultDefinition::Spectral(_)
            | ResultDefinition::LcImpedance(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::Phase(_) => None,
        }
    }
    /// Original deterministic L/C assignment and driven expression retained by an impedance producer.
    #[must_use]
    pub fn lc_driven_impedance(&self) -> Option<&nrz_bindings::LcDrivenImpedance> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::LcImpedance(value) => Some(value),
            ResultDefinition::AngularFrequency(_)
            | ResultDefinition::Product(_)
            | ResultDefinition::Solve(_)
            | ResultDefinition::Spectral(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::Frequency(_)
            | ResultDefinition::Phase(_) => None,
        }
    }
    /// Original exact sign question retained by a selected phase-value publication.
    #[must_use]
    pub fn axis_phase_case(&self) -> Option<&nrz_bindings::AxisPhaseCase> {
        match self.group.result_definition.as_ref()? {
            ResultDefinition::Phase(case) => Some(case),
            ResultDefinition::Product(_)
            | ResultDefinition::Solve(_)
            | ResultDefinition::Spectral(_)
            | ResultDefinition::LcImpedance(_)
            | ResultDefinition::Coordinate(_)
            | ResultDefinition::DeterministicProjection(_)
            | ResultDefinition::AngularFrequency(_)
            | ResultDefinition::Frequency(_) => None,
        }
    }
    /// Original operand assurance scopes retained by a published phasor result.
    #[must_use]
    pub fn phasor_input_coverage(&self) -> Option<[crate::Coverage; 2]> {
        self.group.phasor_inputs
    }
    /// Derived numerical totals cannot upgrade represented inputs into declared physical bounds.
    pub(crate) fn coverage(&self, declared: bool) -> crate::Coverage {
        let inherited = self
            .group
            .phasor_inputs
            .is_none_or(|inputs| inputs == [crate::Coverage::DeclaredBounds; 2]);
        if declared && inherited {
            crate::Coverage::DeclaredBounds
        } else {
            crate::Coverage::RepresentedInputs
        }
    }
    /// Transaction availability; published bindings still require live version checks.
    #[must_use]
    pub fn state(&self) -> SymbolState {
        self.group.states[self.index].get()
    }
}

/// Complete result of a single checked reading import.
#[derive(Clone, Debug)]
pub struct ReadingImport<P: Scalar> {
    /// All declared readings, including components sharing the same numerical entries.
    pub(crate) bindings: Vec<ReadingBinding<P>>,
}

impl<P: Scalar> ReadingImport<P> {
    /// Every admitted reading in its original declaration order.
    #[must_use]
    pub fn bindings(&self) -> &[ReadingBinding<P>] {
        &self.bindings
    }
}

/// One actual numerical occupation and the versions captured before publication.
#[derive(Clone, Debug)]
pub(crate) struct RegionTicket {
    /// Exact heap scope, occupation and precision.
    pub(crate) scope: u64,
    /// Exact descriptor occupation and generation.
    pub(crate) key: crate::heap::identity::Key,
    /// Sealed numerical format.
    pub(crate) precision: Precision,
    /// Full immutable numerical map; individual readers retain their own entry order.
    pub(crate) layout: crate::Layout,
    /// Original allocation identity, independent of later base-wide content revisions.
    pub(crate) identity: crate::ValueId,
    /// Sponsor revision; coarse replacements change this independently of entry versions.
    pub(crate) generation: crate::ValueVersion,
    /// Exact immutable numerical shape identity.
    pub(crate) schema: usize,
    /// Version of every originally covered entry.
    pub(crate) versions: Vec<u64>,
}

/// A proof and the exact readers whose availability depends on it.
#[derive(Debug)]
pub(crate) struct ProofDependency {
    /// Cached authenticated witness closure.
    pub(crate) inventory: DependencyInventory,
    /// All exact reading indices that use this proof.
    pub(crate) readers: Vec<usize>,
}

/// A closed producer retains the exact operation that initialized its output family.
#[derive(Clone, Debug)]
pub(crate) enum ResultDefinition {
    /// Selected original axis-phase case with both exact alternatives.
    Phase(nrz_bindings::AxisPhaseCase),
    /// Original deterministic L/C point and written driven impedance expression.
    LcImpedance(nrz_bindings::LcDrivenImpedance),
    /// Original restored snapshot, references, companions and numerical source closure.
    Coordinate(Rc<coordinates::selection::Origin>),
    /// Fresh deterministic copy with its original selected source closure.
    DeterministicProjection(Rc<coordinates::selection::ProjectionOrigin>),
    /// Complete multiplication correspondence and physical result slot.
    Product(nrz_bindings::readings::PhasorResultDefinition),
    /// Original LC equation and complete current result slot.
    Solve(nrz_bindings::readings::PhasorSolveDefinition),
    /// Angular frequency with its original radian relation and complete companion inventory.
    AngularFrequency(Rc<spectral::AngularFrequencyOrigin>),
    /// Connected angular and cyclic frequencies with their original proof and ordered cross block.
    Frequency(Rc<spectral::FrequencyOrigin>),
    /// Both conjugate roots and their checked physical components.
    Spectral(nrz_bindings::readings::LcSpectralResultDefinition),
}

/// One heap slot that carries the binding owner's shared-record byte count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OwnerSpot {
    /// Original numerical cover sponsor.
    Sponsor(crate::heap::identity::Key),
    /// Additional qualified reader attached to a cover.
    Reader(crate::heap::identity::Key, usize),
    /// Exact declaration without a numerical cover.
    Observer(usize),
    /// Selected alias retaining the original reading.
    Selection(crate::heap::identity::Key),
}

/// Shared immutable exact plan, plus one interior-mutable byte-owner position read and written only by the inventory whose scope matches.
#[derive(Debug)]
pub(crate) struct Group {
    /// Immutable heap policy used when this group was first sealed.
    pub(crate) extent_limit: u64,
    /// Checked extent of this owner's local validation only.
    pub(crate) local_extent: u64,
    /// Checked extent of this owner and each actual flattened source-validation call.
    pub(crate) complete_extent: u64,
    /// Owning heap identity, also checked for no-storage readings.
    pub(crate) scope: u64,
    /// One counting position while this heap still retains the shared allocation.
    pub(crate) owner_spot: Cell<Option<OwnerSpot>>,
    /// Sealed numerical format.
    pub(crate) precision: Precision,
    /// Exact graph retained for authenticated write-intersection queries.
    pub(crate) graph: Rc<Cas>,
    /// Complete resolved value-entry universe and every checked overlap.
    pub(crate) coverage: ReadingCoverage<usize>,
    /// Actual region occupations, maps and original entry versions.
    pub(crate) tickets: Vec<RegionTicket>,
    /// Transaction and structural validity of every selected reading.
    pub(crate) states: Vec<Cell<SymbolState>>,
    /// Exact admitted reading inventories, coarse fallback or actual solve operand closure.
    pub(crate) reads: dependencies::ReadDependencies,
    /// Cached closed-recipe restrictions for exactly identity-coordinate readings.
    pub(crate) homogeneous: Vec<Option<nrz_bindings::BindingSymbols>>,
    /// Complete reconstruction and overlap proof dependencies.
    pub(crate) proofs: Vec<ProofDependency>,
    /// Exact declared companion definitions and all ordered target maps.
    pub(crate) companions: Vec<crate::CompanionAdapter<usize>>,
    /// Cached dependency inventories of immutable companion definitions.
    pub(crate) companion_reads: Vec<DependencyInventory>,
    /// Verified per-copy discrepancies and their exact selected error dependencies.
    pub(crate) copies: Vec<CopyDiscrepancy>,
    /// Native result companion tickets retained before general map lowering.
    pub(crate) native: Vec<companions::NativeCompanion>,
    /// Flattened selected source closure of a checked published product.
    pub(crate) antecedents: Vec<selected::SelectedReading>,
    /// Actual checked operation that initialized a declared phasor result slot.
    pub(crate) result_definition: Option<ResultDefinition>,
    /// Original operand assurance scopes, never promoted by generated numerical radii.
    pub(crate) phasor_inputs: Option<[crate::Coverage; 2]>,
}

impl Group {
    /// Abandon every planned reader when its reservation is dropped.
    pub(crate) fn unavailable(&self) {
        for state in &self.states {
            state.set(SymbolState::Unavailable);
        }
    }
    /// Availability changes only after the complete numerical commit.
    pub(crate) fn publish(&self) {
        for state in &self.states {
            state.set(SymbolState::Published);
        }
    }
}

/// Create typed references only to indices present in the sealed checked plan.
pub(crate) fn bindings<P: Scalar>(group: &Rc<Group>) -> ReadingImport<P> {
    ReadingImport {
        bindings: (0..group.states.len())
            .map(|index| ReadingBinding {
                group: Rc::clone(group),
                index,
                marker: PhantomData,
            })
            .collect(),
    }
}

#[cfg(test)]
mod tests;
