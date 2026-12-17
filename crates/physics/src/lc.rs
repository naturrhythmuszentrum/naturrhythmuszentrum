// SPDX-License-Identifier: AGPL-3.0-only
//! A checked LC declaration and its first autonomous numerical stratum.

use nrz_bindings::readings::algebra::Cas;
use nrz_bindings::{
    Budget, LcDrivenImpedance,
    readings::algebra::{Fault, Location, limits::BudgetKind},
};
use nrz_matrix::{
    CheckedOperation, CompanionAdapter, CoordinateContract, ExecutionLimits, ForwardChain,
    ForwardError, ForwardInput, ForwardOperation, ForwardRestore, Heap, LcDrivenError,
    LcImpedancePublication, LcSpectralBatch, LcSpectralBatchLimits, LcSpectralEvaluation,
    LcSpectralSchema, LcSpectralStatus, Outcome, PublishedBundle, PublishedLcImpedance,
    ReadingBinding, ReadingCoverage, SpectralError, ValueBinding,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;
use thiserror::Error;

/// Accounting location for the declaration and binding adapter.
const AT: Location = Location::new("LC physical plan");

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
            energy: None,
        }
    }

    /// Attach an original-expression impedance output to this point.
    #[must_use]
    pub fn with_impedance(mut self, impedance: LcImpedanceSlot) -> Self {
        self.impedance = Some(impedance);
        self
    }

    /// Attach an original restored-state energy chain to this point.
    #[must_use]
    pub fn with_energy(mut self, energy: LcEnergySlot<P>) -> Self {
        self.energy = Some(energy);
        self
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
    ) -> Self {
        Self {
            source,
            selected,
            contract,
            elements,
            operations,
            limits,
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
            ForwardInput::ExistingReading {
                binding: slot.elements[1].clone(),
                reading: lc[1].clone(),
            },
            ForwardInput::Produced { step: 0, output: 0 },
        ],
        vec![
            ForwardInput::ExistingReading {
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
    /// The point has no restored-state energy declaration.
    #[error("LC plan point has no restored-state energy declaration")]
    NoEnergy,
    /// State identity or one of the six checked native energy laws differs.
    #[error("LC plan restored-state energy declaration differs from the original law")]
    EnergyDefinition,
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
        let mut impedance = Vec::new();
        let mut energy = Vec::new();
        points
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        impedance
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        for (slot, pair) in self.slots.iter().zip(inputs) {
            budget.work(1, AT)?;
            if let Some(energy) = &pair.energy {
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
            points.push((slot.point, spectrum));
        }
        let batch =
            LcSpectralBatch::prepare(&self.schema, heap, &points, self.limits, context, budget)?;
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
        Ok(LcBoundPlan {
            batch,
            impedance,
            energy,
        })
    }
}

/// One actual numerical instance of a checked LC plan.
#[derive(Debug)]
pub struct LcBoundPlan<P: Scalar> {
    /// Existing autonomous owner of the only scheduled numerical stratum.
    batch: LcSpectralBatch<P>,
    /// Validated impedance publications aligned with the bounded point-key inventory.
    impedance: Vec<Option<LcImpedancePublication<P>>>,
    /// Sparse checked native chains in declared point order.
    energy: Vec<(usize, ForwardChain<P>)>,
}

impl<P: Scalar + 'static> LcBoundPlan<P> {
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
        for (index, chain) in &mut self.energy {
            budget.work(1, AT)?;
            if *index == row {
                return chain
                    .advance(heap, context, budget)
                    .map_err(LcPlanError::from);
            }
        }
        Err(LcPlanError::NoEnergy)
    }
    /// Resolve a declared point by one bounded key walk.
    ///
    /// A supplied ledger pays one Work for each visited key. Historical status
    /// uses the same lookup without a ledger or a numerical attempt.
    fn row_for_point(
        &self,
        point: u64,
        mut budget: Option<&mut Budget>,
    ) -> Result<Option<usize>, LcPlanError> {
        for (row, key) in self.batch.point_keys().enumerate() {
            if let Some(budget) = budget.as_deref_mut() {
                budget.work(1, AT)?;
            }
            if key == point {
                return Ok(Some(row));
            }
        }
        Ok(None)
    }

    /// Stable original point keys; only predeclared slots are returned.
    pub fn point_keys(&self) -> impl ExactSizeIterator<Item = u64> + '_ {
        self.batch.point_keys()
    }

    /// The historical autonomous-node status for a predeclared point key.
    #[must_use]
    pub fn status(&self, point: u64) -> Option<LcSpectralStatus> {
        let row = self.row_for_point(point, None).ok()??;
        self.batch.status(row)
    }

    /// Drive the plan's numerical strata once on the same ledger.
    ///
    /// This first owner executes only the autonomous stratum. A driven stratum
    /// consumes the unattempted autonomous batch inside this bound plan before
    /// any attempt, then shares this execution boundary.
    /// # Errors
    /// Refuses a second attempt, foreign heap or arithmetic revision.
    pub fn execute(
        &mut self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), LcPlanError> {
        Ok(self.batch.execute(heap, context, budget)?)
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
        Ok(self.batch.result(row, heap, context, budget)?)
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
        let publication = self.impedance[row]
            .as_ref()
            .ok_or(LcPlanError::NoImpedance)?;
        let invariant = self.batch.result(row, heap, context, budget)?;
        Ok(heap.publish_lc_impedance_reusing(publication, invariant, context, budget)?)
    }
}
