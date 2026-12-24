// SPDX-License-Identifier: AGPL-3.0-only
//! A checked LC declaration and its first autonomous numerical stratum.

use nrz_bindings::readings::{
    LcFrequencyDefinition, ParameterErrorReading, PhasorResidualTransfer,
    algebra::{Cas, decision::RationalEnclosure},
};
use nrz_bindings::{
    Budget, LcDrivenImpedance, LimitsOverride,
    readings::algebra::{Fault, Location, limits::BudgetKind},
};
use nrz_matrix::{
    AxisPhasePlan, AxisPhaseValueDeclaration, CheckedOperation, CompanionAdapter, CompanionRef,
    ConversionContract, CoordinateContract, ExecutionLimits, ForwardChain, ForwardError,
    ForwardInput, ForwardOperation, ForwardRestore, ForwardStatus, Heap, LcDrivenContinuations,
    LcDrivenError, LcDrivenLimits, LcDrivenPoint, LcDrivenStatistics,
    LcDrivenStatisticsDeclaration, LcFrequencyDeclaration, LcImpedancePublication, LcSpectralBatch,
    LcSpectralBatchLimits, LcSpectralEvaluation, LcSpectralRequest, LcSpectralSchema,
    LcSpectralStatus, LcStatisticalDeclaration, Outcome, PhasorOperand, PhasorSolveDeclaration,
    PhasorSolvePublicationDeclaration, PiConstant, PublishedAxisPhaseValue, PublishedBundle,
    PublishedLcFrequency, PublishedLcImpedance, PublishedPhasorSolve, ReadingBinding,
    ReadingCoverage, ReciprocalDerivativeContract, SpectralError, ValueBinding,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;
use thiserror::Error;

/// Accounting location for the declaration and binding adapter.
const AT: Location = Location::new("LC physical plan");

/// One checked request-derived lookup tariff before any key traversal.
fn lookup_tariff(keys: usize) -> Result<u64, LcPlanError> {
    let keys = u64::try_from(keys).map_err(|_| LcPlanError::Capacity)?;
    1_u64.checked_add(keys).ok_or(LcPlanError::Capacity)
}

/// A predeclared spectrum slot with its stable original point key.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LcPlanSlot {
    /// Original point key, ordered before binding and execution.
    point: u64,
}

impl LcPlanSlot {
    /// Declare one stable original point key.
    #[must_use]
    pub const fn new(point: u64) -> Self {
        Self { point }
    }

    /// The original point key.
    #[must_use]
    pub const fn point(self) -> u64 {
        self.point
    }
}

/// Fresh source declarations and numerical inputs for one declared point.
///
/// The autonomous constructor carries only the original L/C readings. Later
/// strata can add source, frequency and right-hand-side inputs without changing
/// the plan's binding cardinality or identity.
#[derive(Clone, Debug)]
pub struct LcSlotBinding<P: Scalar> {
    /// Original L/C readings for the autonomous stratum.
    lc: [ReadingBinding<P>; 2],
    /// Original written impedance and fresh output declaration, when requested.
    impedance: Option<LcImpedanceSlot>,
    /// Original current and sign continuation, declared against the impedance output.
    current: Option<LcCurrentSlot<P>>,
    /// Connected frequency and native statistical request, when requested.
    frequency: Option<LcFrequencySlot<P>>,
    /// Checked restored-state operation chain, when requested.
    energy: Option<LcEnergySlot<P>>,
}

impl<P: Scalar> LcSlotBinding<P> {
    /// Bind one point without driven inputs.
    #[must_use]
    pub const fn autonomous(lc: [ReadingBinding<P>; 2]) -> Self {
        Self {
            lc,
            impedance: None,
            current: None,
            frequency: None,
            energy: None,
        }
    }

    /// Attach an original-expression impedance output to this point.
    #[must_use]
    pub fn with_impedance(mut self, impedance: LcImpedanceSlot) -> Self {
        self.impedance = Some(impedance);
        self
    }

    /// Attach the connected-frequency declaration and its original joint source.
    #[must_use]
    pub fn with_frequency(mut self, frequency: LcFrequencySlot<P>) -> Self {
        self.frequency = Some(frequency);
        self
    }

    /// Attach an original restored-state energy chain to this point.
    #[must_use]
    pub fn with_energy(mut self, energy: LcEnergySlot<P>) -> Self {
        self.energy = Some(energy);
        self
    }

    /// Attach the original current equation and one sign continuation to this point.
    #[must_use]
    pub fn with_current(mut self, current: LcCurrentSlot<P>) -> Self {
        self.current = Some(current);
        self
    }
}

/// A checked current equation, complete output family and exact sign continuation.
#[derive(Clone, Debug)]
pub struct LcCurrentSlot<P: Scalar> {
    /// Original current equation and residual transfer.
    transfer: PhasorResidualTransfer,
    /// Live RHS voltage, including every stored copy.
    voltage: PhasorOperand<P>,
    /// Complete whole current, vector and scalar copy symbols.
    coverage: ReadingCoverage<usize>,
    /// Total and numerical radii for each stored copy.
    companions: Vec<CompanionAdapter<usize>>,
    /// Both exact sign alternatives and common pi authority.
    phase: AxisPhasePlan<P>,
    /// One predeclared selected angle group shared by both exact alternatives.
    phase_value: Option<LcPhaseValueSlot>,
    /// One explicitly supplied rational sign enclosure.
    enclosure: RationalEnclosure,
    /// Finite exact literal conversion policy for the later solve.
    literals: LiteralLimits,
}

impl<P: Scalar> LcCurrentSlot<P> {
    /// Retain the original RHS, metrics, output copies and one declared sign attempt.
    #[must_use]
    pub const fn new(
        transfer: PhasorResidualTransfer,
        voltage: PhasorOperand<P>,
        coverage: ReadingCoverage<usize>,
        companions: Vec<CompanionAdapter<usize>>,
        phase: AxisPhasePlan<P>,
        enclosure: RationalEnclosure,
        literals: LiteralLimits,
    ) -> Self {
        Self {
            transfer,
            voltage,
            coverage,
            companions,
            phase,
            phase_value: None,
            enclosure,
            literals,
        }
    }

    /// Attach the selected angle group before the original sign attempt.
    #[must_use]
    pub fn with_phase_value(mut self, slot: LcPhaseValueSlot) -> Self {
        self.phase_value = Some(slot);
        self
    }
}

/// One shared-voltage covariance family over two declared current point keys.
#[derive(Clone, Debug)]
pub struct LcCurrentCovarianceSlot<P: Scalar> {
    /// Two distinct driven point keys in original left/right order.
    points: [u64; 2],
    /// Left variance, cross block and right variance original laws.
    exact: [Rc<ParameterErrorReading>; 3],
    /// Shared variance and parameter-error source bindings.
    sources: [ReadingBinding<P>; 2],
    /// Finite exact coefficient import policy.
    literals: LiteralLimits,
}

impl<P: Scalar> LcCurrentCovarianceSlot<P> {
    /// Retain the complete original law and source pair for bind-time authentication.
    #[must_use]
    pub const fn new(
        points: [u64; 2],
        exact: [Rc<ParameterErrorReading>; 3],
        sources: [ReadingBinding<P>; 2],
        literals: LiteralLimits,
    ) -> Self {
        Self {
            points,
            exact,
            sources,
            literals,
        }
    }
}

/// Original selected angle output symbols shared by both exact sign branches.
#[derive(Clone, Debug)]
pub struct LcPhaseValueSlot {
    /// Ordered exact positive and negative branch symbols.
    branches: [nrz_bindings::readings::algebra::Handle; 2],
    /// Graph that owns the common selected output symbols.
    graph: Rc<nrz_bindings::readings::algebra::Cas>,
    /// One angle reading with complete selected entry coverage.
    coverage: ReadingCoverage<usize>,
    /// Total and numerical radii of that angle.
    companions: [CompanionAdapter<usize>; 2],
}

impl LcPhaseValueSlot {
    /// Retain the complete common angle group for validation at plan bind.
    #[must_use]
    pub const fn new(
        branches: [nrz_bindings::readings::algebra::Handle; 2],
        graph: Rc<nrz_bindings::readings::algebra::Cas>,
        coverage: ReadingCoverage<usize>,
        companions: [CompanionAdapter<usize>; 2],
    ) -> Self {
        Self {
            branches,
            graph,
            coverage,
            companions,
        }
    }

    /// All symbols claimed by this selected group.
    fn output_symbols(&self) -> impl Iterator<Item = &nrz_bindings::readings::algebra::Handle> {
        self.coverage
            .readings()
            .iter()
            .map(|reading| reading.reading().symbol())
            .chain(
                self.companions
                    .iter()
                    .map(|companion| companion.companion().symbol()),
            )
    }

    /// Original output symbol owner.
    const fn graph(&self) -> &Rc<nrz_bindings::readings::algebra::Cas> {
        &self.graph
    }
}

/// Connected output meanings and original native statistical source for one point.
#[derive(Clone, Debug)]
pub struct LcFrequencySlot<P: Scalar> {
    /// Clones of one original declaration share a request owner within each bind.
    identity: Rc<()>,
    /// Original checked reciprocal derivative program.
    derivative: ReciprocalDerivativeContract,
    /// Native joint companion that owns the selected L/C source columns.
    companion: CompanionRef<P>,
    /// Complete connected output meanings and symbols.
    definition: LcFrequencyDefinition,
    /// Exact full-cycle conversion map and coefficient policy.
    conversion: ConversionContract,
    /// Declared source-free numerical pi owner.
    pi: PiConstant<P>,
}

impl<P: Scalar> LcFrequencySlot<P> {
    /// Retain the checked original derivative, joint companion and output roles.
    #[must_use]
    pub fn new(
        derivative: ReciprocalDerivativeContract,
        companion: CompanionRef<P>,
        definition: LcFrequencyDefinition,
        conversion: ConversionContract,
        pi: PiConstant<P>,
    ) -> Self {
        Self {
            identity: Rc::new(()),
            derivative,
            companion,
            definition,
            conversion,
            pi,
        }
    }

    /// Declare another connected output under this same original statistical request.
    #[must_use]
    pub fn with_output(
        &self,
        definition: LcFrequencyDefinition,
        conversion: ConversionContract,
    ) -> Self {
        Self {
            identity: Rc::clone(&self.identity),
            derivative: self.derivative.clone(),
            companion: self.companion,
            definition,
            conversion,
            pi: self.pi.clone(),
        }
    }
}

/// Original state selections and six checked native energy operations.
#[derive(Clone, Debug)]
pub struct LcEnergySlot<P: Scalar> {
    /// Original state reading.
    source: ReadingBinding<P>,
    /// Two named state projections.
    selected: [ReadingBinding<P>; 2],
    /// Checked coordinate map for restoration.
    contract: CoordinateContract,
    /// Original inductance and capacitance selections, in L/C reading order.
    elements: [ValueBinding<P>; 2],
    /// Six checked native recipes in dependency order.
    operations: [CheckedOperation; 6],
    /// Finite per-operation execution limits.
    limits: [ExecutionLimits; 6],
    /// Explicit request for unsupported energy moments.
    requested_moments: bool,
}

impl<P: Scalar> LcEnergySlot<P> {
    /// Retain the checked chain's state, projections and exact operation declarations.
    #[must_use]
    pub const fn new(
        source: ReadingBinding<P>,
        selected: [ReadingBinding<P>; 2],
        contract: CoordinateContract,
        elements: [ValueBinding<P>; 2],
        operations: [CheckedOperation; 6],
        limits: [ExecutionLimits; 6],
        requested_moments: bool,
    ) -> Self {
        Self {
            source,
            selected,
            contract,
            elements,
            operations,
            limits,
            requested_moments,
        }
    }
}

/// Bind the source-free L*i²/2+C*v²/2 topology to its original element readings.
fn energy_operations<P: Scalar>(
    slot: &LcEnergySlot<P>,
    lc: &[ReadingBinding<P>; 2],
) -> Vec<ForwardOperation<P>> {
    let roles = [
        vec![ForwardInput::Restored(0)],
        vec![ForwardInput::Restored(1)],
        vec![
            ForwardInput::DeterministicReading {
                binding: slot.elements[1].clone(),
                reading: lc[1].clone(),
            },
            ForwardInput::Produced { step: 0, output: 0 },
        ],
        vec![
            ForwardInput::DeterministicReading {
                binding: slot.elements[0].clone(),
                reading: lc[0].clone(),
            },
            ForwardInput::Produced { step: 1, output: 0 },
        ],
        vec![
            ForwardInput::Produced { step: 2, output: 0 },
            ForwardInput::Produced { step: 3, output: 0 },
        ],
        vec![ForwardInput::Produced { step: 4, output: 0 }],
    ];
    slot.operations
        .iter()
        .cloned()
        .zip(roles)
        .zip(slot.limits)
        .map(|((operation, inputs), limits)| ForwardOperation::new(operation, inputs, limits))
        .collect()
}

/// Frequency output ownership is checked against every declared peer before execution.
fn check_frequency_outputs<P: Scalar + 'static>(
    declaration: &LcFrequencyDeclaration<P>,
    earlier: &[Option<BoundFrequency<P>>],
    inputs: &[LcSlotBinding<P>],
    budget: &mut Budget,
) -> Result<(), LcPlanError> {
    for previous in earlier.iter().flatten().map(|bound| &bound.declaration) {
        if Rc::ptr_eq(declaration.graph(), previous.graph()) {
            for left in declaration.output_symbols() {
                for right in previous.output_symbols() {
                    budget.work(1, AT)?;
                    if left == right {
                        return Err(LcPlanError::OutputConflict);
                    }
                }
            }
        }
    }
    for impedance in inputs.iter().filter_map(|input| input.impedance.as_ref()) {
        if Rc::ptr_eq(declaration.graph(), &impedance.graph) {
            for left in declaration.output_symbols() {
                for right in impedance.coverage.readings() {
                    budget.work(1, AT)?;
                    if left == right.reading().symbol() {
                        return Err(LcPlanError::OutputConflict);
                    }
                }
                for right in &impedance.companions {
                    budget.work(1, AT)?;
                    if left == right.companion().symbol() {
                        return Err(LcPlanError::OutputConflict);
                    }
                }
            }
        }
    }
    Ok(())
}

/// Keep every declared current writer distinct from prior current, impedance and frequency roles.
fn check_current_outputs<P: Scalar + 'static>(
    inputs: &[LcSlotBinding<P>],
    frequency: &[Option<BoundFrequency<P>>],
    budget: &mut Budget,
) -> Result<(), LcPlanError> {
    for (index, input) in inputs.iter().enumerate() {
        let Some(current) = &input.current else {
            continue;
        };
        let graph = &input
            .impedance
            .as_ref()
            .ok_or(LcPlanError::NoImpedance)?
            .graph;
        let outputs = || {
            current
                .coverage
                .readings()
                .iter()
                .map(|adapter| adapter.reading().symbol())
                .chain(
                    current
                        .companions
                        .iter()
                        .map(|adapter| adapter.companion().symbol()),
                )
        };
        for other in inputs.iter().filter_map(|pair| pair.impedance.as_ref()) {
            if Rc::ptr_eq(graph, &other.graph) {
                for left in outputs() {
                    for right in other
                        .coverage
                        .readings()
                        .iter()
                        .map(|adapter| adapter.reading().symbol())
                        .chain(
                            other
                                .companions
                                .iter()
                                .map(|adapter| adapter.companion().symbol()),
                        )
                    {
                        budget.work(1, AT)?;
                        if left == right {
                            return Err(LcPlanError::OutputConflict);
                        }
                    }
                }
            }
        }
        for prior in &inputs[..index] {
            if let Some(other) = &prior.current
                && let Some(other_impedance) = &prior.impedance
                && Rc::ptr_eq(graph, &other_impedance.graph)
            {
                for left in outputs() {
                    for right in other
                        .coverage
                        .readings()
                        .iter()
                        .map(|adapter| adapter.reading().symbol())
                        .chain(
                            other
                                .companions
                                .iter()
                                .map(|adapter| adapter.companion().symbol()),
                        )
                    {
                        budget.work(1, AT)?;
                        if left == right {
                            return Err(LcPlanError::OutputConflict);
                        }
                    }
                }
            }
        }
        for bound in frequency.iter().flatten() {
            if Rc::ptr_eq(graph, bound.declaration.graph()) {
                for left in outputs() {
                    for right in bound.declaration.output_symbols() {
                        budget.work(1, AT)?;
                        if left == right {
                            return Err(LcPlanError::OutputConflict);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// A selected phase group has one writer and cannot reuse any peer output symbol.
fn check_phase_outputs<P: Scalar + 'static>(
    inputs: &[LcSlotBinding<P>],
    frequency: &[Option<BoundFrequency<P>>],
    budget: &mut Budget,
) -> Result<(), LcPlanError> {
    for (index, input) in inputs.iter().enumerate() {
        let Some(phase) = input
            .current
            .as_ref()
            .and_then(|current| current.phase_value.as_ref())
        else {
            continue;
        };
        if input.impedance.is_none() {
            return Err(LcPlanError::NoImpedance);
        }
        for peer in inputs {
            let Some(other_impedance) = &peer.impedance else {
                continue;
            };
            if !Rc::ptr_eq(phase.graph(), &other_impedance.graph) {
                continue;
            }
            for left in phase.output_symbols() {
                for right in other_impedance
                    .coverage
                    .readings()
                    .iter()
                    .map(|adapter| adapter.reading().symbol())
                    .chain(
                        other_impedance
                            .companions
                            .iter()
                            .map(|adapter| adapter.companion().symbol()),
                    )
                    .chain(peer.current.iter().flat_map(|current| {
                        current
                            .coverage
                            .readings()
                            .iter()
                            .map(|adapter| adapter.reading().symbol())
                            .chain(
                                current
                                    .companions
                                    .iter()
                                    .map(|adapter| adapter.companion().symbol()),
                            )
                    }))
                {
                    budget.work(1, AT)?;
                    if left == right {
                        return Err(LcPlanError::OutputConflict);
                    }
                }
            }
        }
        for earlier in &inputs[..index] {
            if let Some(other) = earlier
                .current
                .as_ref()
                .and_then(|current| current.phase_value.as_ref())
                && Rc::ptr_eq(phase.graph(), other.graph())
            {
                for left in phase.output_symbols() {
                    for right in other.output_symbols() {
                        budget.work(1, AT)?;
                        if left == right {
                            return Err(LcPlanError::OutputConflict);
                        }
                    }
                }
            }
        }
        for bound in frequency.iter().flatten() {
            if Rc::ptr_eq(phase.graph(), bound.declaration.graph()) {
                for left in phase.output_symbols() {
                    for right in bound.declaration.output_symbols() {
                        budget.work(1, AT)?;
                        if left == right {
                            return Err(LcPlanError::OutputConflict);
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

/// Original driven source and output symbols rebound to each fresh L/C pair.
#[derive(Clone, Debug)]
pub struct LcImpedanceSlot {
    /// Written original source and impedance expression.
    definition: LcDrivenImpedance,
    /// Exact graph with the output's fresh symbols.
    graph: Rc<Cas>,
    /// Whole impedance and component output inventory.
    coverage: ReadingCoverage<usize>,
    /// Total and numerical radii for each stored copy.
    companions: Vec<CompanionAdapter<usize>>,
    /// Finite original-rational conversion limits.
    literals: LiteralLimits,
}

impl LcImpedanceSlot {
    /// Retain the complete original expression and its fresh output declaration.
    #[must_use]
    pub const fn new(
        definition: LcDrivenImpedance,
        graph: Rc<Cas>,
        coverage: ReadingCoverage<usize>,
        companions: Vec<CompanionAdapter<usize>>,
        literals: LiteralLimits,
    ) -> Self {
        Self {
            definition,
            graph,
            coverage,
            companions,
            literals,
        }
    }
}

/// Refusals from the physical declaration or its existing numerical owner.
#[derive(Clone, Debug, Error)]
#[non_exhaustive]
pub enum LcPlanError {
    /// A finite plan or its supplied binding count does not fit.
    #[error("LC plan capacity or binding count refused")]
    Capacity,
    /// Point keys must be distinct and ordered by key.
    #[error("LC plan point keys are not strictly increasing")]
    PointOrder,
    /// The requested original point key was not declared by this plan.
    #[error("LC plan point key is not declared")]
    UnknownPoint,
    /// The point has no driven impedance declaration.
    #[error("LC plan point has no driven impedance declaration")]
    NoImpedance,
    /// The point has no declared current continuation.
    #[error("LC plan point has no driven current declaration")]
    NoCurrent,
    /// The point has no connected-frequency declaration.
    #[error("LC plan point has no connected-frequency declaration")]
    NoFrequency,
    /// Two requested publications claim the same original output symbol.
    #[error("LC plan output symbol is claimed by another point")]
    OutputConflict,
    /// The point has no restored-state energy declaration.
    #[error("LC plan point has no restored-state energy declaration")]
    NoEnergy,
    /// State identity or one of the six checked native energy laws differs.
    #[error("LC plan restored-state energy declaration differs from the original law")]
    EnergyDefinition,
    /// The selected state asks for statistical inputs that this deterministic chain cannot model.
    #[error("LC plan restored-state energy has statistical state inputs")]
    EnergyStatisticalState,
    /// Energy moments require a separately checked complete joint state model.
    #[error("LC plan restored-state energy moments are unavailable")]
    EnergyMomentsUnavailable,
    /// The caller's cumulative exact Work or storage allowance refused.
    #[error("LC plan allowance refused: {0:?}")]
    Exact(#[from] Fault),
    /// The checked schema or live numerical owner refused.
    #[error("LC plan numerical owner refused: {0:?}")]
    Spectral(#[from] SpectralError),
    /// The original-expression impedance declaration or producer refused.
    #[error("LC plan driven impedance refused: {0:?}")]
    Impedance(Rc<LcDrivenError>),
    /// A restored-state declaration or later attached native operation refused.
    #[error("LC plan native energy refused: {0:?}")]
    Energy(Rc<ForwardError>),
}

impl From<LcDrivenError> for LcPlanError {
    fn from(error: LcDrivenError) -> Self {
        Self::Impedance(Rc::new(error))
    }
}

impl From<ForwardError> for LcPlanError {
    fn from(error: ForwardError) -> Self {
        Self::Energy(Rc::new(error))
    }
}

/// One immutable checked schema and finite spectrum output inventory.
///
/// The numerical schedule is the existing autonomous `LcSpectralBatch`. This owner
/// predeclares its stable slots and binds fresh readings; it adds no second scheduler.
#[derive(Clone, Debug)]
pub struct LcPlan {
    /// Original immutable checked LC law and shared constant exports.
    schema: LcSpectralSchema,
    /// Finite ordered output inventory retained before numerical binding.
    slots: Vec<LcPlanSlot>,
    /// Explicit ceilings reused by the autonomous numerical batch.
    limits: LcSpectralBatchLimits,
    /// One plan-wide checked owner for every restored-state energy operand.
    energy_recipe: Option<Rc<[CheckedOperation; 6]>>,
    /// Explicit table ceiling for the optional driven continuation strata.
    driven_limits: Option<LcDrivenLimits>,
}

impl LcPlan {
    /// Check the finite ordered slot inventory before any numerical binding.
    ///
    /// The supplied schema already authenticates the original exact LC law. One
    /// entry and one inspected key are charged on the caller's cumulative ledger.
    /// # Errors
    /// Refuses unordered or duplicate keys, insufficient capacity or Work, and
    /// storage that cannot retain the declared slots.
    pub fn new(
        schema: LcSpectralSchema,
        slots: &[LcPlanSlot],
        limits: LcSpectralBatchLimits,
        budget: &mut Budget,
    ) -> Result<Self, LcPlanError> {
        budget.work(1, AT)?;
        if slots.len() > limits.points {
            return Err(LcPlanError::Capacity);
        }
        let bytes = slots
            .len()
            .checked_mul(size_of::<LcPlanSlot>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(LcPlanError::Capacity)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        let mut previous = None;
        for slot in slots {
            budget.work(1, AT)?;
            if previous.is_some_and(|point| point >= slot.point) {
                return Err(LcPlanError::PointOrder);
            }
            previous = Some(slot.point);
        }
        let mut retained = Vec::new();
        retained
            .try_reserve_exact(slots.len())
            .map_err(|_| LcPlanError::Capacity)?;
        retained.extend_from_slice(slots);
        Ok(Self {
            schema,
            slots: retained,
            limits,
            energy_recipe: None,
            driven_limits: None,
        })
    }

    /// Retain the checked energy operation owner before any instance is bound.
    ///
    /// The original state meanings authenticate the first two projected operands;
    /// every recipe input and output must use the same checked declarations owner.
    /// # Errors
    /// Refuses mixed or unrelated checked owners, wrong state meanings and exact limits.
    pub fn with_energy_recipe(
        mut self,
        recipe: Rc<[CheckedOperation; 6]>,
        budget: &mut Budget,
    ) -> Result<Self, LcPlanError> {
        budget.work(1, AT)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(size_of::<Rc<[CheckedOperation; 6]>>())
                .map_err(|_| LcPlanError::Capacity)?,
            AT,
        )?;
        let owner = recipe[0]
            .inputs()
            .first()
            .ok_or(LcPlanError::EnergyDefinition)?
            .shape()
            .declarations();
        for (index, operation) in recipe.iter().enumerate() {
            budget.work(1, AT)?;
            if operation
                .inputs()
                .iter()
                .chain(operation.outputs())
                .any(|contract| !std::ptr::eq(contract.shape().declarations(), owner))
            {
                return Err(LcPlanError::EnergyDefinition);
            }
            if index < 2
                && operation
                    .inputs()
                    .first()
                    .map(nrz_matrix::RegionContract::descriptor)
                    != self
                        .schema
                        .law()
                        .state()
                        .entries()
                        .get(index)
                        .map(nrz_bindings::readings::EntryMeaning::descriptor)
            {
                return Err(LcPlanError::EnergyDefinition);
            }
        }
        self.energy_recipe = Some(recipe);
        Ok(self)
    }

    /// Set the caller's finite table ceiling for original driven rows.
    /// # Errors
    /// Refuses a point limit smaller than the declared inventory or spent Work.
    pub fn with_driven_limits(
        mut self,
        limits: LcDrivenLimits,
        budget: &mut Budget,
    ) -> Result<Self, LcPlanError> {
        budget.work(1, AT)?;
        if limits.points < self.slots.len() {
            return Err(LcPlanError::Capacity);
        }
        self.driven_limits = Some(limits);
        Ok(self)
    }

    /// The complete declared spectrum slots in original point-key order.
    #[must_use]
    pub fn slots(&self) -> &[LcPlanSlot] {
        &self.slots
    }

    /// Bind one fresh original L/C pair per slot in this heap.
    ///
    /// Every supplied pair is authenticated against the retained exact schema.
    /// The existing batch owns key sharing and the one-attempt numerical schedule.
    /// # Errors
    /// Refuses missing or excess pairs, foreign/stale selections and cumulative
    /// exact or numerical resource exhaustion, retaining all spent caller Work.
    pub fn bind<P: Scalar + 'static>(
        &self,
        heap: &Heap,
        inputs: &[LcSlotBinding<P>],
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<LcBoundPlan<P>, LcPlanError> {
        self.bind_with_covariance(heap, inputs, None, context, budget)
    }

    /// Bind one optional shared-voltage covariance family before the driven attempt.
    /// # Errors
    /// Refuses wrong point producers, laws, sources, targets or cumulative resources.
    #[expect(
        clippy::too_many_lines,
        reason = "the ordered bind barrier validates every per-point declaration before preparing the common batch"
    )]
    pub fn bind_with_covariance<P: Scalar + 'static>(
        &self,
        heap: &Heap,
        inputs: &[LcSlotBinding<P>],
        covariance: Option<&LcCurrentCovarianceSlot<P>>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<LcBoundPlan<P>, LcPlanError> {
        budget.work(1, AT)?;
        if inputs.len() != self.slots.len() {
            return Err(LcPlanError::Capacity);
        }
        let bytes = inputs
            .len()
            .checked_mul(size_of::<Option<LcImpedancePublication<P>>>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(LcPlanError::Capacity)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        let mut points = Vec::new();
        let mut requests = Vec::new();
        let mut impedance = Vec::new();
        let mut frequency = Vec::new();
        let mut energy = Vec::new();
        let any_frequency = inputs.iter().any(|pair| pair.frequency.is_some());
        points
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        impedance
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        if any_frequency {
            let bytes = inputs
                .len()
                .checked_mul(size_of::<Option<BoundFrequency<P>>>())
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or(LcPlanError::Capacity)?;
            budget.check(BudgetKind::OutputBytes, bytes, AT)?;
            frequency
                .try_reserve_exact(inputs.len())
                .map_err(|_| LcPlanError::Capacity)?;
        }
        requests
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        for (index, (slot, pair)) in self.slots.iter().zip(inputs).enumerate() {
            budget.work(1, AT)?;
            if let Some(energy) = &pair.energy {
                if energy.requested_moments {
                    return Err(LcPlanError::EnergyMomentsUnavailable);
                }
                for companion in energy.source.companions() {
                    budget.work(1, AT)?;
                    if companion.companion().kind()
                        == nrz_bindings::readings::CompanionReadingKind::Covariance
                    {
                        return Err(LcPlanError::EnergyStatisticalState);
                    }
                }
                if self.energy_recipe.is_none() {
                    return Err(LcPlanError::EnergyDefinition);
                }
                budget.work(1, AT)?;
                if energy.source.reading().entries() != self.schema.law().state().entries() {
                    return Err(LcPlanError::EnergyDefinition);
                }
                for (index, operation) in energy.operations.iter().enumerate() {
                    budget.work(1, AT)?;
                    if !operation.is_lc_energy_step(index) {
                        return Err(LcPlanError::EnergyDefinition);
                    }
                }
            }
            let spectrum = self.schema.bind(heap, pair.lc.clone(), budget)?;
            if let Some(source) = &pair.frequency {
                if source.pi.arithmetic_revision() != context.revision() {
                    return Err(LcPlanError::Spectral(SpectralError::Identity));
                }
                let mut shared = None;
                for (earlier, (_, admitted)) in inputs[..index].iter().zip(&requests) {
                    budget.work(1, AT)?;
                    if let (Some(prior), LcSpectralRequest::Statistical(request)) =
                        (&earlier.frequency, admitted)
                        && Rc::ptr_eq(&prior.identity, &source.identity)
                        && earlier
                            .lc
                            .iter()
                            .zip(&pair.lc)
                            .all(|(left, right)| left.shares_allocation(right))
                    {
                        shared = Some(Rc::clone(request));
                        break;
                    }
                }
                let request = match shared {
                    Some(request) => request,
                    None => Rc::new(LcStatisticalDeclaration::new(
                        spectrum.clone(),
                        heap,
                        source.derivative.clone(),
                        source.companion,
                        context,
                        budget,
                    )?),
                };
                let declaration = LcFrequencyDeclaration::new(
                    Rc::clone(&request),
                    source.definition.clone(),
                    &source.conversion,
                    budget,
                )?;
                check_frequency_outputs(&declaration, &frequency, inputs, budget)?;
                frequency.push(Some(BoundFrequency {
                    declaration,
                    pi: source.pi.clone(),
                }));
                requests.push((slot.point, LcSpectralRequest::Statistical(request)));
            } else {
                if any_frequency {
                    frequency.push(None);
                }
                requests.push((
                    slot.point,
                    LcSpectralRequest::Deterministic(spectrum.clone()),
                ));
            }
            points.push((slot.point, spectrum));
        }
        let batch = if any_frequency {
            LcSpectralBatch::prepare_requests(
                &self.schema,
                heap,
                &requests,
                self.limits,
                context,
                budget,
            )?
        } else {
            LcSpectralBatch::prepare(&self.schema, heap, &points, self.limits, context, budget)?
        };
        for (row, pair) in inputs.iter().enumerate() {
            let publication = pair
                .impedance
                .as_ref()
                .map(|source| {
                    LcImpedancePublication::new(
                        batch.spectrum(row).ok_or(LcPlanError::Capacity)?.clone(),
                        source.definition.clone(),
                        Rc::clone(&source.graph),
                        source.coverage.clone(),
                        source.companions.clone(),
                        source.literals,
                        budget,
                    )
                    .map_err(LcPlanError::from)
                })
                .transpose()?;
            impedance.push(publication);
            if let Some(request) = &pair.energy {
                let recipe = self
                    .energy_recipe
                    .as_ref()
                    .ok_or(LcPlanError::EnergyDefinition)?;
                let count = energy.len().checked_add(1).ok_or(LcPlanError::Capacity)?;
                let bytes = count
                    .checked_mul(size_of::<(usize, ForwardChain<P>)>())
                    .and_then(|value| u64::try_from(value).ok())
                    .ok_or(LcPlanError::Capacity)?;
                budget.check(BudgetKind::OutputBytes, bytes, AT)?;
                energy
                    .try_reserve_exact(1)
                    .map_err(|_| LcPlanError::Capacity)?;
                let mut selections = Vec::new();
                selections
                    .try_reserve_exact(request.selected.len())
                    .map_err(|_| LcPlanError::Capacity)?;
                for (index, selected) in request.selected.iter().enumerate() {
                    selections.push(
                        heap.declare_restored_selection(
                            &request.source,
                            selected,
                            &request.contract,
                            recipe[index].inputs()[0].shape(),
                            budget,
                        )
                        .map_err(ForwardError::from)?,
                    );
                }
                let restore = ForwardRestore::new(selections, budget)?;
                let operations = energy_operations(request, &pair.lc);
                let chain = ForwardChain::declare(heap, restore, operations, budget)?;
                energy.push((row, chain));
            }
        }
        let any_current = inputs.iter().any(|pair| pair.current.is_some());
        let mut batch = Some(batch);
        let driven = if any_current {
            check_current_outputs(inputs, &frequency, budget)?;
            check_phase_outputs(inputs, &frequency, budget)?;
            let limits = self.driven_limits.ok_or(LcPlanError::Capacity)?;
            let mut rows = Vec::new();
            rows.try_reserve_exact(inputs.len())
                .map_err(|_| LcPlanError::Capacity)?;
            for (index, (slot, pair)) in self.slots.iter().zip(inputs).enumerate() {
                budget.work(1, AT)?;
                let point = if let Some(current) = &pair.current {
                    let publication = impedance[index].as_ref().ok_or(LcPlanError::NoImpedance)?;
                    let solve = PhasorSolveDeclaration::new(
                        publication.clone(),
                        current.transfer.clone(),
                        current.voltage.clone(),
                        current.literals,
                        budget,
                    )
                    .map_err(|cause| LcPlanError::from(LcDrivenError::from(cause)))?;
                    let declared = PhasorSolvePublicationDeclaration::new(
                        solve,
                        current.coverage.clone(),
                        current.companions.clone(),
                        budget,
                    )
                    .map_err(|cause| LcPlanError::from(LcDrivenError::from(cause)))?;
                    let phase_value = current
                        .phase_value
                        .as_ref()
                        .map(|slot| {
                            AxisPhaseValueDeclaration::new(
                                current.phase.clone(),
                                &slot.branches,
                                Rc::clone(&slot.graph),
                                slot.coverage.clone(),
                                slot.companions.clone(),
                                budget,
                            )
                        })
                        .transpose()
                        .map_err(|cause| LcPlanError::from(LcDrivenError::from(cause)))?;
                    LcDrivenPoint::declared_with_phase(
                        slot.point,
                        publication.clone(),
                        declared,
                        current.phase.clone(),
                        phase_value,
                        current.enclosure.clone(),
                        budget,
                    )?
                } else {
                    LcDrivenPoint::autonomous(slot.point, budget)?
                };
                rows.push(point);
            }
            Some(LcDrivenContinuations::prepare(
                batch.take().ok_or(LcPlanError::Capacity)?,
                rows,
                heap,
                context,
                limits,
                budget,
            )?)
        } else {
            None
        };
        let driven = if let Some(slot) = covariance {
            let table = driven.ok_or(LcPlanError::NoCurrent)?;
            let rows = covariance_rows(&self.slots, slot.points, budget);
            let [left, right] = rows;
            let declaration = LcDrivenStatisticsDeclaration::new(
                &table,
                slot.exact.clone(),
                slot.sources.clone(),
                [left?, right?],
                slot.literals,
                budget,
            )?;
            Some(BoundDriven::Statistical(
                LcDrivenStatistics::prepare_declared(table, declaration, budget)?,
            ))
        } else {
            driven.map(BoundDriven::Plain)
        };
        Ok(LcBoundPlan {
            batch,
            driven,
            impedance,
            frequency,
            energy,
        })
    }
}

/// Resolve two requested point keys through the plan's finite slot inventory.
fn covariance_rows(
    slots: &[LcPlanSlot],
    points: [u64; 2],
    budget: &mut Budget,
) -> [Result<usize, LcPlanError>; 2] {
    points.map(|point| {
        budget.work(lookup_tariff(slots.len())?, AT)?;
        let found = slots.iter().position(|candidate| candidate.point == point);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "physics.lc", operation = "LC covariance point lookup",
            tariff_revision = 1_u64, phase = "lookup", action = "key-comparison",
            count = found.map_or(slots.len(), |row| row + 1), unit = "comparisons",
            outcome = if found.is_some() { "hit" } else { "miss" }, complete = true, loss = false);
        found.ok_or(LcPlanError::UnknownPoint)
    })
}

/// Bound frequency declaration and its source-free pi authority.
#[derive(Clone, Debug)]
struct BoundFrequency<P: Scalar> {
    /// Validated connected output and statistical request.
    declaration: LcFrequencyDeclaration<P>,
    /// Original source-free pi owner declared before root execution.
    pi: PiConstant<P>,
}

/// The driven table, held directly or by its statistical family.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "both alternatives directly own the checked driven table under one plan allocation"
)]
enum BoundDriven<P: Scalar> {
    /// Driven table without a requested statistical family.
    Plain(LcDrivenContinuations<P>),
    /// Driven table owned by its declared statistical family.
    Statistical(LcDrivenStatistics<P>),
}

impl<P: Scalar + 'static> BoundDriven<P> {
    /// Borrow the sole driven table through either plan owner.
    const fn driven(&self) -> &LcDrivenContinuations<P> {
        match self {
            Self::Plain(driven) => driven,
            Self::Statistical(statistics) => statistics.driven(),
        }
    }
}

/// One actual numerical instance of a checked LC plan.
#[derive(Debug)]
pub struct LcBoundPlan<P: Scalar> {
    /// Existing autonomous owner of the only scheduled numerical stratum.
    batch: Option<LcSpectralBatch<P>>,
    /// The same batch consumed by the finite driven continuation owner when requested.
    driven: Option<BoundDriven<P>>,
    /// Validated impedance publications aligned with the bounded point-key inventory.
    impedance: Vec<Option<LcImpedancePublication<P>>>,
    /// Validated connected-frequency declarations aligned with the point inventory.
    frequency: Vec<Option<BoundFrequency<P>>>,
    /// Sparse checked native chains in declared point order.
    energy: Vec<(usize, ForwardChain<P>)>,
}

impl<P: Scalar + 'static> LcBoundPlan<P> {
    /// Borrow the selected phase group while its original impedance and sign remain live.
    /// # Errors
    /// Refuses an undeclared point, absent selected value, stale sources or caller resources.
    pub fn phase_value<'a>(
        &'a self,
        point: u64,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<&'a PublishedAxisPhaseValue<P>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        let driven = self
            .driven
            .as_ref()
            .map(BoundDriven::driven)
            .ok_or(LcPlanError::NoCurrent)?;
        Ok(driven.phase_value(row, heap, context, budget)?)
    }
    /// Historical impedance, decision, current and phase outcomes for a declared driven row.
    #[must_use]
    pub fn driven_statuses(&self, point: u64) -> Option<[nrz_matrix::LcDrivenStatus; 4]> {
        let row = self.row_for_point(point, None).ok()??;
        let driven = self.driven.as_ref().map(BoundDriven::driven)?;
        let [decision, current, phase] = driven.statuses(row)?;
        Some([driven.impedance_status(row)?, decision, current, phase])
    }

    /// Historical typed refusal for one declared driven stratum at a point key.
    ///
    /// The bounded point-key lookup prepays one Work plus one per retained key.
    /// This does not retry a refused numerical node or read a live heap value.
    /// # Errors
    /// Refuses an undeclared point, absent driven plan or exhausted caller Work.
    pub fn driven_failure(
        &self,
        point: u64,
        stratum: nrz_matrix::LcDrivenStratum,
        budget: &mut Budget,
    ) -> Result<Option<&LcDrivenError>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        let driven = self
            .driven
            .as_ref()
            .map(BoundDriven::driven)
            .ok_or(LcPlanError::NoCurrent)?;
        Ok(driven.failure(row, stratum))
    }

    /// Borrow a complete current only while its original impedance and RHS remain live.
    /// # Errors
    /// Refuses an undeclared point, absent current, stale readings or caller resources.
    pub fn current<'a>(
        &'a self,
        point: u64,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<&'a PublishedPhasorSolve<P>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        let driven = self
            .driven
            .as_ref()
            .map(BoundDriven::driven)
            .ok_or(LcPlanError::NoCurrent)?;
        if driven.impedance_status(row) == Some(nrz_matrix::LcDrivenStatus::NotRequested) {
            return Err(LcPlanError::NoCurrent);
        }
        Ok(driven.current(row, heap, context, budget)?)
    }

    /// Borrow the complete shared-voltage covariance family while its sources remain live.
    /// # Errors
    /// Refuses absent current rows, stale source or target readings and caller resources.
    pub fn current_covariance<'a>(
        &'a self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<&'a nrz_matrix::PhasorStatistics<P>, LcPlanError> {
        budget.work(1, AT)?;
        let Some(BoundDriven::Statistical(statistics)) = &self.driven else {
            return Err(LcPlanError::NoCurrent);
        };
        Ok(statistics.statistics(heap, context, budget)?)
    }

    /// Historical domain absence for the requested covariance family, if one was bound.
    #[must_use]
    pub const fn current_covariance_absence(
        &self,
    ) -> Option<nrz_matrix::LcDrivenStatisticsAbsence> {
        match &self.driven {
            Some(BoundDriven::Statistical(statistics)) => statistics.absence(),
            _ => None,
        }
    }

    /// The sole retained autonomous owner, either directly or inside the driven table.
    /// # Panics
    /// Panics only if internal binding construction drops both owners, which callers cannot arrange.
    const fn batch(&self) -> &LcSpectralBatch<P> {
        match &self.driven {
            Some(driven) => driven.driven().invariants(),
            None => self.batch.as_ref().expect("bound autonomous owner"),
        }
    }
    /// The predeclared native energy output, whether or not its producer has run.
    #[must_use]
    pub fn energy_symbols(
        &self,
        point: u64,
        step: usize,
        output: usize,
    ) -> Option<&nrz_bindings::BindingSymbols> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(index, _)| *index == row)?
            .1
            .symbols(step, output)
    }

    /// A successfully attached native energy output; heap access still revalidates it.
    #[must_use]
    pub fn energy_output(
        &self,
        point: u64,
        step: usize,
        output: usize,
    ) -> Option<&ValueBinding<P>> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(index, _)| *index == row)?
            .1
            .output(step, output)
    }

    /// A complete projected operand remains reachable after a later energy refusal.
    #[must_use]
    pub fn energy_projection_output(&self, point: u64, index: usize) -> Option<&ValueBinding<P>> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(position, _)| *position == row)?
            .1
            .projection_output(index)
    }

    /// Fixed status of one projected energy operand.
    #[must_use]
    pub fn energy_projection_status(&self, point: u64, index: usize) -> Option<ForwardStatus> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(position, _)| *position == row)?
            .1
            .projection_status(index)
    }

    /// A complete restored selection remains reachable after a later energy refusal.
    #[must_use]
    pub fn energy_restored_output(&self, point: u64, index: usize) -> Option<&ValueBinding<P>> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(position, _)| *position == row)?
            .1
            .restored_output(index)
    }

    /// Fixed status of one restored energy selection.
    #[must_use]
    pub fn energy_selection_status(&self, point: u64, index: usize) -> Option<ForwardStatus> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(position, _)| *position == row)?
            .1
            .selection_status(index)
    }

    /// Fixed status of the shared normalization and restoration producer.
    #[must_use]
    pub fn energy_restore_status(&self, point: u64) -> Option<ForwardStatus> {
        let row = self.row_for_point(point, None).ok()??;
        Some(
            self.energy
                .iter()
                .find(|(position, _)| *position == row)?
                .1
                .restore_status(),
        )
    }

    /// Fixed status of one declared native energy operation.
    #[must_use]
    pub fn energy_operation_status(&self, point: u64, step: usize) -> Option<ForwardStatus> {
        let row = self.row_for_point(point, None).ok()??;
        self.energy
            .iter()
            .find(|(position, _)| *position == row)?
            .1
            .operation_status(step)
    }

    /// Advance the requested restored-state native chain by one declared operation.
    ///
    /// Each attachment uses the named earlier result and the caller's cumulative ledger.
    /// # Errors
    /// Refuses an undeclared point, absent chain, stale original or failed attachment.
    pub fn advance_energy(
        &mut self,
        point: u64,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Option<Outcome<Vec<PublishedBundle<P>>>>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        budget.work(lookup_tariff(self.energy.len())?, AT)?;
        let found = self.energy.iter().position(|(index, _)| *index == row);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "physics.lc", operation = "LC energy chain lookup",
            tariff_revision = 1_u64, phase = "lookup", action = "key-comparison",
            count = found.map_or(self.energy.len(), |index| index + 1), unit = "comparisons",
            outcome = if found.is_some() { "hit" } else { "miss" }, complete = true, loss = false);
        let index = found.ok_or(LcPlanError::NoEnergy)?;
        self.energy
            .get_mut(index)
            .ok_or(LcPlanError::NoEnergy)?
            .1
            .advance(heap, context, budget)
            .map_err(LcPlanError::from)
    }
    /// Resolve a declared point by one bounded key walk.
    ///
    /// A supplied ledger prepays one plus the retained key count. Historical status
    /// uses the same lookup without a ledger or a numerical attempt.
    fn row_for_point(
        &self,
        point: u64,
        budget: Option<&mut Budget>,
    ) -> Result<Option<usize>, LcPlanError> {
        let keys = self.batch().point_keys().len();
        let metered = budget.is_some();
        if let Some(budget) = budget {
            budget.work(lookup_tariff(keys)?, AT)?;
        }
        let found = self.batch().point_keys().position(|key| key == point);
        if metered {
            tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                family = "physics.lc", operation = "LC point-key lookup",
                tariff_revision = 1_u64, phase = "lookup", action = "key-comparison",
                count = found.map_or(keys, |row| row + 1), unit = "comparisons",
                outcome = if found.is_some() { "hit" } else { "miss" }, complete = true, loss = false);
        }
        Ok(found)
    }

    /// Stable original point keys; only predeclared slots are returned.
    pub fn point_keys(&self) -> impl ExactSizeIterator<Item = u64> + '_ {
        self.batch().point_keys()
    }

    /// The historical autonomous-node status for a predeclared point key.
    #[must_use]
    pub fn status(&self, point: u64) -> Option<LcSpectralStatus> {
        let row = self.row_for_point(point, None).ok()??;
        self.batch().status(row)
    }

    /// Drive the plan's numerical strata once on the same ledger.
    ///
    /// This first owner executes only the autonomous stratum. A driven stratum
    /// consumes the unattempted autonomous batch inside this bound plan before
    /// any attempt, then shares this execution boundary.
    /// # Errors
    /// Refuses a second attempt, foreign heap or arithmetic revision.
    /// # Panics
    /// Panics only if internal binding construction drops both owners, which callers cannot arrange.
    pub fn execute(
        &mut self,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), LcPlanError> {
        if let Some(driven) = &mut self.driven {
            match driven {
                BoundDriven::Plain(driven) => Ok(driven.execute(heap, context, budget)?),
                BoundDriven::Statistical(statistics) => {
                    Ok(statistics.execute(heap, context, budget)?)
                }
            }
        } else {
            Ok(self
                .batch
                .as_mut()
                .expect("bound autonomous owner")
                .execute(heap, context, budget)?)
        }
    }

    /// Access a point's complete retained root only after batch revalidation.
    /// # Errors
    /// Refuses undeclared keys, missing or failed results, foreign or stale
    /// results, and exhausted allowances.
    pub fn result<'a>(
        &'a self,
        point: u64,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<&'a LcSpectralEvaluation<P>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        Ok(self.batch().result(row, heap, context, budget)?)
    }

    /// Publish one requested original-expression impedance after autonomous execution.
    ///
    /// The retained autonomous result is revalidated before the existing producer
    /// evaluates the written expression on the caller's cumulative ledger.
    /// # Errors
    /// Refuses an undeclared point, a point without impedance, stale inputs,
    /// occupied output symbols and exhausted caller resources.
    pub fn publish_impedance(
        &self,
        point: u64,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<PublishedLcImpedance<P>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        if let Some(driven) = self.driven.as_ref().map(BoundDriven::driven)
            && driven.impedance_status(row) != Some(nrz_matrix::LcDrivenStatus::NotRequested)
        {
            return Ok(driven.impedance(row, heap, context, budget)?.clone());
        }
        let publication = self.impedance[row]
            .as_ref()
            .ok_or(LcPlanError::NoImpedance)?;
        let invariant = self.batch().result(row, heap, context, budget)?;
        Ok(heap.publish_lc_impedance_reusing(publication, invariant, context, budget)?)
    }

    /// Attach the point's retained statistical root and publish its connected frequency.
    /// # Errors
    /// Refuses an undeclared point, absent or consumed declaration, unsuccessful root,
    /// stale statistical evidence, occupied symbols or caller resources.
    pub fn publish_frequency(
        &mut self,
        point: u64,
        heap: &mut Heap,
        pi: &PiConstant<P>,
        exact: &LimitsOverride,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<PublishedLcFrequency<P>, LcPlanError> {
        let row = self
            .row_for_point(point, Some(budget))?
            .ok_or(LcPlanError::UnknownPoint)?;
        let bound = self
            .frequency
            .get(row)
            .and_then(Option::as_ref)
            .ok_or(LcPlanError::NoFrequency)?
            .clone();
        if !bound.pi.same_region(pi) {
            return Err(LcPlanError::Spectral(SpectralError::Identity));
        }
        let publication =
            bound
                .declaration
                .attach(self.batch(), row, heap, &bound.pi, exact, context, budget)?;
        let published = heap.publish_lc_frequency(&publication, context, budget)?;
        self.frequency[row] = None;
        Ok(published)
    }
}

#[cfg(test)]
mod covariance_rows_tests {
    //! # Test index
    //!
    //! | Test | Level | Purpose |
    //! |------|-------|---------|
    //! | [`lc_plan_covariance_point_lookup_work`] | unit | Independent atomic point lookups. |
    //! | [`lc_plan_covariance_lookup_inventory_and_observation`] | unit | Empty, hit, miss, prior spend and observed lookup equivalence. |
    use super::{LcPlanError, LcPlanSlot, covariance_rows};
    use nrz_bindings::{
        Budget, Limits,
        readings::algebra::{FaultKind, limits::BudgetKind},
    };

    #[derive(Clone)]
    struct Observer(std::sync::Arc<std::sync::atomic::AtomicBool>);

    struct Operation(bool);

    impl tracing::field::Visit for Operation {
        fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
            self.0 |= field.name() == "operation"
                && format!("{value:?}") == "\"LC covariance point lookup\"";
        }
    }

    impl tracing::Subscriber for Observer {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            let mut operation = Operation(false);
            event.record(&mut operation);
            if event.metadata().name() == "nrz.layout" && operation.0 {
                self.0.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }

    /// Two independent lookups prepay four each; an absent point refuses distinctly.
    /// ´test:unit:lc-plan-covariance-point-lookup-work´
    #[test]
    fn lc_plan_covariance_point_lookup_work() -> Result<(), Box<dyn std::error::Error>> {
        let slots = [41, 57, 73].map(LcPlanSlot::new);
        let mut below = Budget::new(Limits {
            work: 7,
            ..Limits::default()
        })?;
        let [first, second] = covariance_rows(&slots, [41, 73], &mut below);
        assert_eq!(first?, 0);
        assert!(matches!(second, Err(LcPlanError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed: 8, .. })));
        let mut exact = Budget::new(Limits {
            work: 8,
            ..Limits::default()
        })?;
        let [first, second] = covariance_rows(&slots, [41, 73], &mut exact);
        assert_eq!([first?, second?], [0, 2]);
        assert_eq!(exact.usage().work, 8);
        let mut unknown = Budget::new(Limits::default())?;
        let [_, missing] = covariance_rows(&slots, [41, 99], &mut unknown);
        assert!(matches!(missing, Err(LcPlanError::UnknownPoint)));
        Ok(())
    }

    /// Empty and nonempty inventories preserve atomic prefixes and observation equivalence.
    /// ´test:unit:lc-plan-covariance-lookup-inventory-and-observation´
    #[test]
    fn lc_plan_covariance_lookup_inventory_and_observation()
    -> Result<(), Box<dyn std::error::Error>> {
        let empty: [LcPlanSlot; 0] = [];
        let mut budget = Budget::new(Limits {
            work: 2,
            ..Limits::default()
        })?;
        let [first, second] = covariance_rows(&empty, [1, 2], &mut budget);
        assert!(matches!(first, Err(LcPlanError::UnknownPoint)));
        assert!(matches!(second, Err(LcPlanError::UnknownPoint)));
        assert_eq!(budget.usage().work, 2);
        let slots = [41, 57, 73].map(LcPlanSlot::new);
        for points in [[41, 73], [73, 41], [41, 99]] {
            let mut budget = Budget::new(Limits::default())?;
            budget.work(5, super::AT)?;
            let [first, second] = covariance_rows(&slots, points, &mut budget);
            assert!(first.is_ok());
            assert_eq!(second.is_ok(), points[1] != 99);
            assert_eq!(budget.usage().work, 13);
        }
        let mut below = Budget::new(Limits {
            work: 12,
            ..Limits::default()
        })?;
        below.work(5, super::AT)?;
        let [first, second] = covariance_rows(&slots, [41, 73], &mut below);
        assert_eq!(first?, 0);
        assert!(matches!(second, Err(LcPlanError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed: 13, .. })));
        assert_eq!(below.usage().work, 9);

        let run = || -> Result<(u64, [usize; 2]), Box<dyn std::error::Error>> {
            let mut budget = Budget::new(Limits::default())?;
            let [first, second] = covariance_rows(&slots, [41, 73], &mut budget);
            Ok((budget.usage().work, [first?, second?]))
        };
        let disabled =
            tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), run)?;
        let seen = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
        let enabled = tracing::subscriber::with_default(Observer(seen.clone()), || {
            tracing::callsite::rebuild_interest_cache();
            run()
        })?;
        assert_eq!(enabled, disabled);
        assert!(seen.load(std::sync::atomic::Ordering::Relaxed));
        Ok(())
    }
}
