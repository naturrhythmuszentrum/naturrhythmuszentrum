// SPDX-License-Identifier: AGPL-3.0-only
//! A selected angle's complete output is declared before its sign attempt.

use super::{AT, AxisPhasePlan, LiveDecisionError, PublishedAxisPhase};
use crate::{
    CompanionAdapter, DependencyPolicy, Extent, Heap, HeapError, ReadingCoverage, ReadingImport,
    ReadingRegion,
};
use nrz_bindings::{
    Budget, CompanionKind,
    readings::{
        CompanionReadingKind,
        algebra::{Cas, Handle, limits::BudgetKind},
    },
};
use nrz_scalar::{ArithmeticContext, Enclosure, Scalar};
use std::rc::Rc;

/// One selected angle group shared by the mutually exclusive exact branches.
#[derive(Clone, Debug)]
pub struct AxisPhaseValueDeclaration<P: Scalar> {
    /// Original case and certified pi region, shared by both branches.
    plan: AxisPhasePlan<P>,
    /// Output symbols live in the original numerical graph.
    graph: Rc<Cas>,
    /// Exactly one selected value, regardless of which branch succeeds.
    coverage: ReadingCoverage<usize>,
    /// Total and numerical radii of that same selected value.
    companions: [CompanionAdapter<usize>; 2],
    /// Conservative new declaration shell and adapter storage.
    bytes: u64,
}

impl<P: Scalar + 'static> AxisPhaseValueDeclaration<P> {
    /// Check both exact branches and the common output before any sign attempt.
    ///
    /// Undefined and unresolved outcomes retain this declaration but publish no value.
    /// # Errors
    /// Refuses a substituted branch, wrong angle meaning, incomplete companions or resources.
    pub fn new(
        plan: AxisPhasePlan<P>,
        branches: &[Handle; 2],
        graph: Rc<Cas>,
        coverage: ReadingCoverage<usize>,
        companions: [CompanionAdapter<usize>; 2],
        budget: &mut Budget,
    ) -> Result<Self, LiveDecisionError> {
        budget.work(1, AT)?;
        if branches != plan.case().phases() {
            return Err(LiveDecisionError::Recipe);
        }
        let [reading] = coverage.readings() else {
            return Err(LiveDecisionError::Recipe);
        };
        let [meaning] = reading.reading().entries() else {
            return Err(LiveDecisionError::Recipe);
        };
        if meaning.descriptor() != plan.case().angle()
            || coverage.entries().len() != 1
            || reading.entries().len() != 1
            || !coverage.overlaps().is_empty()
        {
            return Err(LiveDecisionError::Recipe);
        }
        for (index, companion) in companions.iter().enumerate() {
            budget.work(1, AT)?;
            let kind = if index == 0 {
                CompanionKind::DeterministicBound
            } else {
                CompanionKind::NumericalError
            };
            if companion.companion().kind() != CompanionReadingKind::Radius(kind)
                || companion.targets().len() != 1
                || companion.targets()[0].reading().node() != reading.reading().node()
                || companion.entries().len() != 1
            {
                return Err(LiveDecisionError::Recipe);
            }
        }
        // Each output symbol is one sorted logical-index probe (at most
        // ceil(log2(V_max)) + 1 comparisons under the graph's configured vertex
        // ceiling); the declaration entry charge covers all three.
        for symbol in [
            reading.reading().symbol(),
            companions[0].companion().symbol(),
            companions[1].companion().symbol(),
        ] {
            graph.expression(symbol, budget)?;
        }
        let bytes = retained_bytes::<P>(&coverage, &companions)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            plan,
            graph,
            coverage,
            companions,
            bytes,
        })
    }

    /// Original case and certified source-free pi authority.
    #[must_use]
    pub const fn plan(&self) -> &AxisPhasePlan<P> {
        &self.plan
    }

    /// Selected output symbols in their single common group.
    pub fn output_symbols(&self) -> impl Iterator<Item = &Handle> {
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

    /// New declaration allowance, excluding the shared case and pi owners.
    #[must_use]
    pub const fn retained_payload_bytes(&self) -> u64 {
        self.bytes
    }

    /// Exact graph of the selected output declaration.
    #[must_use]
    pub const fn graph(&self) -> &Rc<Cas> {
        &self.graph
    }
}

/// Bound the directly retained adapter vectors and their exact witness envelopes.
fn retained_bytes<P: Scalar>(
    coverage: &ReadingCoverage<usize>,
    companions: &[CompanionAdapter<usize>; 2],
) -> Result<u64, LiveDecisionError> {
    fn sized(count: usize, width: usize) -> Result<u64, LiveDecisionError> {
        u64::try_from(
            count
                .checked_mul(width)
                .ok_or_else(|| LiveDecisionError::Snapshot(HeapError::ExtentOverflow.into()))?,
        )
        .map_err(|_| LiveDecisionError::Snapshot(HeapError::ExtentOverflow.into()))
    }
    fn add(total: &mut u64, extra: u64) -> Result<(), LiveDecisionError> {
        *total = total
            .checked_add(extra)
            .ok_or_else(|| LiveDecisionError::Snapshot(HeapError::ExtentOverflow.into()))?;
        Ok(())
    }
    let mut bytes = sized(1, size_of::<AxisPhaseValueDeclaration<P>>())?;
    add(
        &mut bytes,
        sized(
            coverage.entries().len(),
            size_of::<crate::EntryTicket<usize>>(),
        )?,
    )?;
    add(
        &mut bytes,
        sized(
            coverage.readings().len(),
            size_of::<crate::ReadingAdapter<usize>>(),
        )?,
    )?;
    for reading in coverage
        .readings()
        .iter()
        .chain(companions.iter().flat_map(CompanionAdapter::targets))
    {
        add(
            &mut bytes,
            sized(
                reading.entries().len(),
                size_of::<crate::EntryTicket<usize>>(),
            )?,
        )?;
        add(
            &mut bytes,
            sized(reading.representation().witness().exported_byte_len(), 1)?,
        )?;
    }
    for companion in companions {
        add(
            &mut bytes,
            sized(
                companion.entries().len(),
                size_of::<crate::EntryTicket<usize>>(),
            )?,
        )?;
        add(
            &mut bytes,
            sized(
                companion.targets().len(),
                size_of::<crate::ReadingAdapter<usize>>(),
            )?,
        )?;
        add(
            &mut bytes,
            sized(
                companion.companion().targets().len(),
                size_of::<nrz_bindings::readings::PhysicalReading>(),
            )?,
        )?;
        let units = companion
            .companion()
            .parameters()
            .units()
            .len()
            .checked_add(companion.companion().units().len())
            .ok_or_else(|| LiveDecisionError::Snapshot(HeapError::ExtentOverflow.into()))?;
        add(
            &mut bytes,
            sized(units, size_of::<nrz_bindings::PairingWitness>())?,
        )?;
        add(
            &mut bytes,
            sized(
                companion.companion().parameters().targets().len(),
                size_of::<Handle>()
                    + size_of::<Vec<nrz_bindings::readings::EntryMeaning>>()
                    + size_of::<nrz_bindings::readings::EntryMeaning>(),
            )?,
        )?;
    }
    Ok(bytes)
}

/// One heap group retaining the selected exact attempt and its live source closure.
#[derive(Clone, Debug)]
pub struct PublishedAxisPhaseValue<P: Scalar> {
    /// Atomically imported selected value and both companions.
    readings: ReadingImport<P>,
    /// Original sign, source and pi evidence used to produce them.
    selection: PublishedAxisPhase<P>,
}

impl<P: Scalar + 'static> PublishedAxisPhaseValue<P> {
    /// The one selected angle and its total and numerical companions. The two
    /// radii coincide because the declared L/C values are physically certain.
    #[must_use]
    pub const fn readings(&self) -> &ReadingImport<P> {
        &self.readings
    }

    /// Revalidate the original sign, source and pi authority before lending the phase.
    /// # Errors
    /// Refuses stale or unavailable original and published readings.
    pub fn phase(
        &self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Enclosure<P>, LiveDecisionError> {
        let value = self.selection.phase(heap, context, budget)?;
        for reading in self.readings.bindings() {
            heap.validate_reading(reading)
                .map_err(|error| LiveDecisionError::Binding(Box::new(error)))?;
        }
        Ok(value)
    }
}

impl Heap {
    /// Publish only the branch selected by this original live attempt into its declared group.
    /// # Errors
    /// Refuses undefined or undecided outcomes, foreign declarations, stale sources, occupied
    /// symbols and cumulative resources without a partial output group.
    pub fn publish_axis_phase_value<P: Scalar + 'static>(
        &mut self,
        declaration: &AxisPhaseValueDeclaration<P>,
        selection: &PublishedAxisPhase<P>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<PublishedAxisPhaseValue<P>, LiveDecisionError> {
        budget.work(1, AT)?;
        if !declaration
            .plan
            .case()
            .same_question(selection.plan().case())
        {
            return Err(LiveDecisionError::Recipe);
        }
        let phase = selection.phase(self, context, budget)?;
        let center = phase.lower();
        let error = phase
            .sub(Enclosure::singleton(center), context)?
            .upper()
            .get();
        let regions = [center.get(), error, error]
            .into_iter()
            .map(|value| {
                Ok(ReadingRegion {
                    extent: Extent::new(1, 1)?,
                    values: vec![value],
                })
            })
            .collect::<Result<Vec<_>, crate::HeapError>>()
            .map_err(|error| LiveDecisionError::Snapshot(error.into()))?;
        let frozen = selection.inputs();
        let operand = frozen.phasor().ok_or(LiveDecisionError::Recipe)?;
        let whole = operand.whole();
        let mut sources = whole.group.antecedents.clone();
        sources.push(whole.selected());
        let provenance = crate::binding::live::import::ImportProvenance {
            definition: crate::binding::live::ResultDefinition::Phase(
                declaration.plan.case().clone(),
            ),
            sources,
            dependencies: DependencyPolicy::WholeBase,
            coverage: [crate::Coverage::DeclaredBounds; 2],
        };
        let readings = self
            .import_readings_with_provenance(
                Rc::clone(&declaration.graph),
                declaration.coverage.clone(),
                declaration.companions.to_vec(),
                &regions,
                DependencyPolicy::WholeBase,
                Some(provenance),
                budget,
            )
            .map_err(|error| LiveDecisionError::Binding(Box::new(error)))?;
        Ok(PublishedAxisPhaseValue {
            readings,
            selection: selection.clone(),
        })
    }
}
