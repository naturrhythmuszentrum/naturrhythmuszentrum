// SPDX-License-Identifier: AGPL-3.0-only
//! A checked LC declaration and its first autonomous numerical stratum.

use nrz_bindings::readings::algebra::Cas;
use nrz_bindings::{
    Budget, LcDrivenImpedance,
    readings::algebra::{Fault, Location, limits::BudgetKind},
};
use nrz_matrix::{
    CompanionAdapter, Heap, LcDrivenError, LcImpedancePublication, LcSpectralBatch,
    LcSpectralBatchLimits, LcSpectralEvaluation, LcSpectralSchema, LcSpectralStatus,
    PublishedLcImpedance, ReadingBinding, ReadingCoverage, SpectralError,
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
}

impl<P: Scalar> LcSlotBinding<P> {
    /// Bind one point without driven inputs.
    #[must_use]
    pub const fn autonomous(lc: [ReadingBinding<P>; 2]) -> Self {
        Self {
            lc,
            impedance: None,
        }
    }

    /// Attach an original-expression impedance output to this point.
    #[must_use]
    pub fn with_impedance(mut self, impedance: LcImpedanceSlot) -> Self {
        self.impedance = Some(impedance);
        self
    }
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
    /// The caller's cumulative exact Work or storage allowance refused.
    #[error("LC plan allowance refused: {0:?}")]
    Exact(#[from] Fault),
    /// The checked schema or live numerical owner refused.
    #[error("LC plan numerical owner refused: {0:?}")]
    Spectral(#[from] SpectralError),
    /// The original-expression impedance declaration or producer refused.
    #[error("LC plan driven impedance refused: {0:?}")]
    Impedance(Rc<LcDrivenError>),
}

impl From<LcDrivenError> for LcPlanError {
    fn from(error: LcDrivenError) -> Self {
        Self::Impedance(Rc::new(error))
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
        })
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
        points
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        impedance
            .try_reserve_exact(inputs.len())
            .map_err(|_| LcPlanError::Capacity)?;
        for (slot, pair) in self.slots.iter().zip(inputs) {
            budget.work(1, AT)?;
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
        }
        Ok(LcBoundPlan { batch, impedance })
    }
}

/// One actual numerical instance of a checked LC plan.
#[derive(Debug)]
pub struct LcBoundPlan<P: Scalar> {
    /// Existing autonomous owner of the only scheduled numerical stratum.
    batch: LcSpectralBatch<P>,
    /// Validated impedance publications aligned with the bounded point-key inventory.
    impedance: Vec<Option<LcImpedancePublication<P>>>,
}

impl<P: Scalar + 'static> LcBoundPlan<P> {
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
