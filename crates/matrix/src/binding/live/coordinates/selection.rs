// SPDX-License-Identifier: AGPL-3.0-only
//! Checked restored projections retain the original immutable numerical and exact evidence.

use super::{CoordinateContract, CoordinateError, CoordinateReading};
use crate::binding::live::{
    Group, ReadingBinding, RegionTicket, ResultDefinition, selected::SelectedReading,
};
use crate::heap::identity::Key;
use crate::{
    BlockDraft, CheckedShape, CompanionAdapter, Coverage, EntryDraft, Heap, HeapError, Layout,
    ReadingAdapter, ReadingCoverage, RegionContract, ShapeDraft, ShapeLimits, StructureScope,
    ValueBinding, ValueId, ValueStamp, ValueVersion,
};
use nrz_bindings::{
    BindingSymbols, Budget, Measure,
    readings::{
        PhysicalReading,
        algebra::{Cas, Location, limits::BudgetKind, readings::AffineMap},
    },
};
use nrz_scalar::{ArithmeticContext, Scalar};
use std::{any::Any, fmt::Debug, rc::Rc};

/// One retained snapshot can be shared by native inputs of either supported precision.
pub(crate) trait RestoredSource: Debug {
    /// Checked contribution of the actual retained snapshot and selected source validation.
    fn logical_extent(&self, limit: u64) -> Result<u64, HeapError>;
    /// Original selected physical definition.
    fn reading(&self) -> &PhysicalReading;
    /// Original companions retain both ordered covariance targets.
    fn companions(&self) -> &[CompanionAdapter<usize>];
    /// Fixed normalization and restoration references.
    fn contract(&self) -> &CoordinateContract;
    /// Original assurance, independent of generated radius presence.
    fn coverage(&self) -> Coverage;
    /// Safe recovery of the sealed original precision.
    fn as_any(&self) -> &dyn Any;
}

impl<P: Scalar + 'static> RestoredSource for CoordinateReading<P> {
    fn logical_extent(&self, limit: u64) -> Result<u64, HeapError> {
        let mut extent = crate::binding::live::extent::Measure::new(limit);
        extent.add(2)?; // snapshot and original source reference
        extent.add(self.0.bytes)?;
        extent.add(self.0.source.group.complete_extent)?;
        extent.add(self.0.contract.0.bytes)?;
        Ok(extent.total())
    }

    fn reading(&self) -> &PhysicalReading {
        self.source().reading()
    }
    fn companions(&self) -> &[CompanionAdapter<usize>] {
        self.source().companions()
    }
    fn contract(&self) -> &CoordinateContract {
        self.contract()
    }
    fn coverage(&self) -> Coverage {
        self.coverage()
    }
    fn as_any(&self) -> &dyn Any {
        self
    }
}

/// A sized owner keeps type erasure out of the shared result-definition enum.
#[derive(Debug)]
pub(crate) struct Origin {
    /// Only coordinate selections pay for the dynamic precision-specific snapshot.
    pub(crate) snapshot: Box<dyn RestoredSource>,
}

/// Exact declarations and their full live source closure precede numerical copying.
#[derive(Debug)]
pub(crate) struct Plan {
    /// Immutable original snapshot, including both coordinate images.
    pub(crate) origin: SelectionOrigin,
    /// Assurance of the original selected source.
    pub(crate) assurance: Coverage,
    /// Fresh derived value and both radius associations.
    pub(crate) symbols: BindingSymbols,
    /// Original component representation mapped onto its own contiguous result.
    coverage: ReadingCoverage<usize>,
    /// Original immutable graph authority.
    graph: Rc<Cas>,
    /// Original state and its complete flattened producer closure.
    sources: Vec<SelectedReading>,
}

/// A selected original reading retained behind a fresh deterministic result.
#[derive(Debug)]
pub(crate) struct ProjectionOrigin {
    /// Original source and all of its checked companions.
    source: Box<dyn ProjectionSource>,
}

impl ProjectionOrigin {
    /// Retain the checked source behind one precision-erased projection origin.
    pub(crate) fn from_reading<P: Scalar + 'static>(source: ReadingBinding<P>) -> Self {
        Self {
            source: Box::new(source),
        }
    }

    /// Retained exact source within the group limit.
    pub(crate) fn logical_extent(&self, limit: u64) -> Result<u64, HeapError> {
        let mut extent = crate::binding::live::extent::Measure::new(limit);
        extent.add(self.source.logical_extent(limit)?)?;
        Ok(extent.total())
    }
}

/// The erased source retains its original precision without widening the result enum.
trait ProjectionSource: Debug {
    /// Checked retained extent of the sealed original source.
    fn logical_extent(&self, limit: u64) -> Result<u64, HeapError>;
}

impl<P: Scalar + 'static> ProjectionSource for ReadingBinding<P> {
    fn logical_extent(&self, limit: u64) -> Result<u64, HeapError> {
        let mut extent = crate::binding::live::extent::Measure::new(limit);
        extent.add(1)?;
        extent.add(self.group.complete_extent)?;
        Ok(extent.total())
    }
}

/// A publication is either a restored coordinate or a deterministic source copy.
#[derive(Debug)]
pub(crate) enum SelectionOrigin {
    /// Restored coordinate snapshot and references.
    Coordinate(Rc<Origin>),
    /// Original selected deterministic source and references.
    Deterministic(Rc<ProjectionOrigin>),
}

/// Checked source, destination and dependency closure for one deterministic operand.
#[derive(Clone, Debug)]
pub struct DeterministicReadingProjection<P: Scalar> {
    /// Original selected physical reading.
    source: ReadingBinding<P>,
    /// Original homogeneous value bound to that reading.
    binding: ValueBinding<P>,
    /// Checked operand shape under the plan's recipe owner.
    region: RegionContract,
    /// Fresh private output and companion symbols.
    symbols: BindingSymbols,
    /// Contiguous destination interpretation.
    coverage: ReadingCoverage<usize>,
    /// Original immutable physical graph.
    graph: Rc<Cas>,
    /// Flattened original dependency closure.
    sources: Vec<SelectedReading>,
}

impl<P: Scalar> DeterministicReadingProjection<P> {
    /// Exact fresh destination symbols reserved by declaration.
    #[must_use]
    pub const fn symbols(&self) -> &BindingSymbols {
        &self.symbols
    }

    /// Retained byte allowance checked when this declaration is made.
    /// # Errors
    /// Refuses an extent that cannot fit in the exact byte ledger.
    pub fn declaration_bytes(&self) -> Result<u64, HeapError> {
        projection_declaration_bytes::<P>(self.source.adapter().entries().len(), self.sources.len())
    }

    /// Staged and output byte allowance checked at materialization.
    /// # Errors
    /// Refuses an extent that cannot fit in the exact byte ledger.
    pub fn attachment_bytes(&self) -> Result<u64, HeapError> {
        projection_attachment_bytes(self)
    }
}

/// Exact restored selection prepared before any coordinate arithmetic runs.
#[derive(Clone, Debug)]
pub struct RestoredSelectionDeclaration<P: Scalar> {
    /// Original state reading.
    source: ReadingBinding<P>,
    /// Requested state component.
    selected: ReadingBinding<P>,
    /// Checked coordinate contract.
    contract: CoordinateContract,
    /// Original projection checked under the plan's retained operation owner.
    pub(crate) region: Option<RegionContract>,
    /// Ordered source positions.
    positions: Vec<usize>,
    /// Exact output symbols reserved by declaration.
    symbols: BindingSymbols,
    /// Output coverage.
    coverage: ReadingCoverage<usize>,
    /// Original expression graph.
    graph: Rc<Cas>,
    /// Flattened producer closure.
    sources: Vec<SelectedReading>,
}

impl<P: Scalar> RestoredSelectionDeclaration<P> {
    /// The exact value and companion symbols that attachment will publish.
    #[must_use]
    pub const fn symbols(&self) -> &BindingSymbols {
        &self.symbols
    }

    /// Original state reading shared by the declared selections.
    pub(crate) const fn source(&self) -> &ReadingBinding<P> {
        &self.source
    }

    /// Checked coordinate contract of this projection.
    pub(crate) const fn contract(&self) -> &CoordinateContract {
        &self.contract
    }

    /// Whether both projections share the exact original state and map.
    pub(crate) fn same_source(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.source.group, &other.source.group)
            && self.source.index == other.source.index
            && Rc::ptr_eq(&self.contract.0, &other.contract.0)
    }
}

impl Heap {
    /// Declare a fresh deterministic result for an original selected operand.
    /// # Errors
    /// Refuses stale, foreign, nonidentity or mismatched original readings and exact limits.
    pub fn declare_deterministic_reading<P: Scalar + 'static>(
        &self,
        source: &ReadingBinding<P>,
        binding: &ValueBinding<P>,
        projected: &RegionContract,
        budget: &mut Budget,
    ) -> Result<DeterministicReadingProjection<P>, CoordinateError> {
        budget.work(1, AT)?;
        self.validate_reading(source)?;
        self.value_by_symbol(binding.symbol(), binding)?;
        let selected = self
            .symbols
            .selection(binding.handle().key)
            .ok_or(CoordinateError::Identity)?;
        if !Rc::ptr_eq(&selected.group, &source.group) || selected.index != source.index {
            return Err(CoordinateError::Identity);
        }
        check_projection_source(source, budget)?;
        let snapshot = crate::binding::InputSnapshot::capture(self, binding.handle())
            .map_err(|_| CoordinateError::Identity)?;
        snapshot
            .validate(self, projected, 0)
            .map_err(|_| CoordinateError::Identity)?;
        self.validate_bound_shape(binding.handle(), projected, 0)
            .map_err(|_| CoordinateError::Identity)?;
        let entry_count = source.adapter().entries().len();
        let source_count = source
            .group
            .antecedents
            .len()
            .checked_add(1)
            .ok_or(HeapError::ExtentOverflow)?;
        budget.check(
            BudgetKind::OutputBytes,
            projection_declaration_bytes::<P>(entry_count, source_count)?,
            AT,
        )?;
        budget.work(
            u64::try_from(source_count).map_err(|_| HeapError::ExtentOverflow)?,
            AT,
        )?;
        let radii = selected
            .companions()
            .filter(|companion| {
                matches!(
                    companion.companion().kind(),
                    nrz_bindings::readings::CompanionReadingKind::Radius(_)
                )
            })
            .map(CompanionAdapter::companion)
            .collect::<Vec<_>>();
        let original = selected
            .symbols()
            .ok_or(HeapError::MissingBinding)?
            .clone()
            .with_reading_companions(&radii, budget)
            .map_err(HeapError::from)?;
        let shape = original.value().shape();
        let local =
            BindingSymbols::declare(original.value().descriptor(), shape, [true, true], budget)
                .map_err(HeapError::from)?;
        let symbols = local.copy_result(shape, budget).map_err(HeapError::from)?;
        let entries = (0..source.adapter().entries().len())
            .map(|index| {
                Ok(crate::EntryTicket {
                    region: 0,
                    index: u64::try_from(index).map_err(|_| HeapError::ExtentOverflow)?,
                })
            })
            .collect::<Result<Vec<_>, HeapError>>()?;
        let adapter = ReadingAdapter::new(
            source.adapter().representation().clone(),
            entries.clone(),
            budget,
        )
        .map_err(crate::LiveBindingError::from)?;
        let coverage = ReadingCoverage::new(entries, vec![adapter], Vec::new(), budget)
            .map_err(crate::LiveBindingError::from)?;
        let mut sources = source.group.antecedents.clone();
        sources.push(source.selected());
        let declaration = DeterministicReadingProjection {
            source: source.clone(),
            binding: binding.clone(),
            region: projected.clone(),
            symbols,
            coverage,
            graph: Rc::clone(&source.group.graph),
            sources,
        };
        Ok(declaration)
    }

    /// Materialize the checked source into private value and radius occupations.
    /// # Errors
    /// Refuses changed source or companion versions, allocation and caller limits atomically.
    pub fn attach_deterministic_reading<P: Scalar + 'static>(
        &mut self,
        declaration: &DeterministicReadingProjection<P>,
        budget: &mut Budget,
    ) -> Result<ValueBinding<P>, CoordinateError> {
        budget.work(1, AT)?;
        self.validate_reading(&declaration.source)?;
        self.value_by_symbol(declaration.binding.symbol(), &declaration.binding)?;
        let selected = self
            .symbols
            .selection(declaration.binding.handle().key)
            .ok_or(CoordinateError::Identity)?;
        if !Rc::ptr_eq(&selected.group, &declaration.source.group)
            || selected.index != declaration.source.index
        {
            return Err(CoordinateError::Identity);
        }
        check_projection_source(&declaration.source, budget)?;
        crate::binding::InputSnapshot::capture(self, declaration.binding.handle())
            .map_err(|_| CoordinateError::Identity)?
            .validate(self, &declaration.region, 0)
            .map_err(|_| CoordinateError::Identity)?;
        let bytes = projection_attachment_bytes(declaration)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.work(
            u64::try_from(declaration.sources.len()).map_err(|_| HeapError::ExtentOverflow)?,
            AT,
        )?;
        budget.with_retained_payload(bytes, AT, |budget| {
            let (values, assurance) = super::input::capture(self, &declaration.source, budget)?;
            let plan = Plan {
                origin: SelectionOrigin::Deterministic(Rc::new(ProjectionOrigin::from_reading(
                    declaration.source.clone(),
                ))),
                assurance,
                symbols: declaration.symbols.clone(),
                coverage: declaration.coverage.clone(),
                graph: Rc::clone(&declaration.graph),
                sources: declaration.sources.clone(),
            };
            self.publish_coordinate_selection(
                plan,
                &[values.centers, values.totals, values.errors],
                budget,
            )
        })
    }
    /// Validate a restored component's original source and exact output before restoration.
    ///
    /// This declaration reserves no heap storage. Attachment rechecks live versions and
    /// publishes only the selected result of this original source and coordinate contract.
    /// # Errors
    /// Refuses foreign, stale or unrelated readings, unsupported coordinates and exact limits.
    pub fn declare_restored_selection<P: Scalar + 'static>(
        &self,
        source: &ReadingBinding<P>,
        selected: &ReadingBinding<P>,
        contract: &CoordinateContract,
        projected: &CheckedShape,
        budget: &mut Budget,
    ) -> Result<RestoredSelectionDeclaration<P>, CoordinateError> {
        budget.work(1, AT)?;
        self.validate_reading(source)?;
        self.validate_reading(selected)?;
        if !Rc::ptr_eq(&source.group, &selected.group) {
            return Err(CoordinateError::Identity);
        }
        super::input::check(source, contract, budget)?;
        let positions = selected
            .adapter()
            .entries()
            .len()
            .checked_mul(size_of::<usize>())
            .ok_or(HeapError::ExtentOverflow)?;
        let sources = source
            .group
            .antecedents
            .len()
            .checked_add(1)
            .and_then(|count| count.checked_mul(size_of::<SelectedReading>()))
            .ok_or(HeapError::ExtentOverflow)?;
        let bytes = size_of::<RestoredSelectionDeclaration<P>>()
            .checked_add(positions)
            .and_then(|value| value.checked_add(sources))
            .and_then(|value| u64::try_from(value).ok())
            .ok_or(HeapError::ExtentOverflow)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        prepared_selection(source, selected, contract, Some(projected), budget)
    }

    /// Attach only the restored snapshot of this declaration's original source.
    /// # Errors
    /// Refuses a foreign snapshot, changed source, arithmetic or current heap evidence.
    pub fn attach_restored_selection<P: Scalar + 'static>(
        &mut self,
        declaration: &RestoredSelectionDeclaration<P>,
        restored: &CoordinateReading<P>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<ValueBinding<P>, CoordinateError> {
        budget.work(1, AT)?;
        self.validate_reading(&declaration.source)?;
        self.validate_reading(&declaration.selected)?;
        if restored.direction() != nrz_bindings::readings::CoordinateDirection::Restore
            || restored.0.revision != context.revision()
            || !Rc::ptr_eq(&restored.source().group, &declaration.source.group)
            || restored.source().index != declaration.source.index
            || !Rc::ptr_eq(&restored.contract().0, &declaration.contract.0)
        {
            return Err(CoordinateError::Identity);
        }
        let mut extent = crate::binding::live::extent::Measure::new(self.limits.group_extent);
        for source in &restored.source().group.antecedents {
            extent.add(2)?;
            extent.add(source.group.local_extent)?;
        }
        extent.add(2)?;
        extent.add(restored.source().group.local_extent)?;
        let bytes = reservation(restored, &declaration.selected, budget)?;
        budget.with_retained_payload(bytes, AT, |budget| {
            let plan = plan(restored, declaration.clone());
            let channels = channels(restored, &declaration.positions, budget)?;
            self.publish_coordinate_selection(plan, &channels, budget)
        })
    }

    /// Publish a restored homogeneous component as an ordinary native value binding.
    ///
    /// The selected reading must be a proved view in the original source group. Restored
    /// centers, totals and numerical errors are copied together; no supplied float enters
    /// this operation. The original snapshot, companions and fixed references remain live
    /// dependencies, and generated radii never upgrade the original assurance.
    /// # Errors
    /// Refuses normalized or stale snapshots, changed precision/arithmetic, unrelated views,
    /// mixed or point selections and cumulative resource or allocation failures atomically.
    /// A funded attempt spends one caller Work unit before either input validation.
    pub fn select_restored_reading<P: Scalar + 'static>(
        &mut self,
        restored: &CoordinateReading<P>,
        selected: &ReadingBinding<P>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<ValueBinding<P>, CoordinateError> {
        budget.work(1, AT)?;
        self.validate_reading(restored.source())?;
        self.validate_reading(selected)?;
        if restored.direction() != nrz_bindings::readings::CoordinateDirection::Restore
            || restored.0.revision != context.revision()
            || !Rc::ptr_eq(&restored.source().group, &selected.group)
        {
            return Err(CoordinateError::Identity);
        }
        let mut extent = crate::binding::live::extent::Measure::new(self.limits.group_extent);
        for source in &restored.source().group.antecedents {
            extent.add(2)?;
            extent.add(source.group.local_extent)?;
        }
        extent.add(2)?;
        extent.add(restored.source().group.local_extent)?;
        let bytes = reservation(restored, selected, budget)?;
        budget.with_retained_payload(bytes, AT, |budget| {
            let declaration = prepared_selection(
                restored.source(),
                selected,
                restored.contract(),
                None,
                budget,
            )?;
            let channels = channels(restored, &declaration.positions, budget)?;
            let plan = plan(restored, declaration);
            self.publish_coordinate_selection(plan, &channels, budget)
        })
    }

    /// Inspect the exact original restoration retained by a live native selection.
    /// # Errors
    /// Refuses unrelated, foreign, stale or differently typed bindings.
    pub fn coordinate_origin<P: Scalar + 'static>(
        &self,
        binding: &ValueBinding<P>,
    ) -> Result<&CoordinateReading<P>, CoordinateError> {
        self.value_by_symbol(binding.symbol(), binding)?;
        self.symbols
            .selection(binding.handle().key)
            .and_then(SelectedReading::restored)
            .and_then(|source| source.as_any().downcast_ref::<CoordinateReading<P>>())
            .ok_or(CoordinateError::Identity)
    }
}

/// One finite caller-ledger owner covers projection and publication metadata.
pub(crate) const AT: Location = Location::new("restored coordinate selection");

/// Retained declaration vectors own tickets and the flattened source closure.
pub(crate) fn projection_declaration_bytes<P: Scalar>(
    entries: usize,
    sources: usize,
) -> Result<u64, HeapError> {
    let bytes = size_of::<DeterministicReadingProjection<P>>()
        .checked_add(
            entries
                .checked_mul(2)
                .and_then(|count| count.checked_mul(size_of::<crate::EntryTicket<usize>>()))
                .ok_or(HeapError::ExtentOverflow)?,
        )
        .and_then(|total| {
            sources
                .checked_mul(size_of::<SelectedReading>())
                .and_then(|sources| total.checked_add(sources))
        })
        .ok_or(HeapError::ExtentOverflow)?;
    u64::try_from(bytes).map_err(|_| HeapError::ExtentOverflow)
}

/// The selected three channels coexist with preparation and atomic publication scratch.
fn projection_attachment_bytes<P: Scalar>(
    declaration: &DeterministicReadingProjection<P>,
) -> Result<u64, HeapError> {
    let entries = declaration.source.adapter().entries().len();
    let channels = entries
        .checked_mul(6)
        .and_then(|count| count.checked_mul(size_of::<P>()))
        .ok_or(HeapError::ExtentOverflow)?;
    let dependencies = declaration
        .sources
        .len()
        .checked_mul(size_of::<SelectedReading>())
        .ok_or(HeapError::ExtentOverflow)?;
    let bytes = size_of::<Plan>()
        .checked_add(size_of::<ProjectionOrigin>())
        .and_then(|total| total.checked_add(channels))
        .and_then(|total| total.checked_add(dependencies))
        .and_then(|total| total.checked_add(4096))
        .ok_or(HeapError::ExtentOverflow)?;
    u64::try_from(bytes).map_err(|_| HeapError::ExtentOverflow)
}

/// Projection copies preserve only original coherent identity channels.
fn check_projection_source<P: Scalar>(
    source: &ReadingBinding<P>,
    budget: &mut Budget,
) -> Result<(), CoordinateError> {
    let reading = source.reading();
    if reading.map() != &AffineMap::identity(reading.map().inputs(), budget)?
        || reading
            .entries()
            .iter()
            .any(|entry| entry.descriptor().measure() != &Measure::coherent())
    {
        return Err(CoordinateError::UnsupportedReading);
    }
    if !source.group.native.is_empty() {
        return Err(CoordinateError::UnsupportedCompanion);
    }
    let mut bound_seen = false;
    let mut error_seen = false;
    for companion in source.companions() {
        if companion
            .targets()
            .iter()
            .any(|target| target.reading() == reading)
            && let nrz_bindings::readings::CompanionReadingKind::Radius(kind) =
                companion.companion().kind()
        {
            let seen = match kind {
                nrz_bindings::CompanionKind::DeterministicBound => &mut bound_seen,
                nrz_bindings::CompanionKind::NumericalError => &mut error_seen,
            };
            if *seen
                || companion.companion().map()
                    != &AffineMap::identity(companion.companion().map().inputs(), budget)?
            {
                return Err(CoordinateError::UnsupportedCompanion);
            }
            *seen = true;
        }
    }
    if !bound_seen || !error_seen {
        return Err(CoordinateError::UnsupportedCompanion);
    }
    Ok(())
}

/// The existing witness envelope bounds cloned exact metadata; numerical copies have a separate share.
fn reservation<P: Scalar>(
    restored: &CoordinateReading<P>,
    selected: &ReadingBinding<P>,
    budget: &mut Budget,
) -> Result<u64, CoordinateError> {
    let entries = selected.adapter().entries().len();
    let witnesses = u64::try_from(
        selected
            .adapter()
            .representation()
            .witness()
            .exported_byte_len(),
    )
    .map_err(|_| HeapError::ExtentOverflow)?;
    let ancestors = restored
        .source()
        .group
        .antecedents
        .len()
        .checked_add(1)
        .ok_or(HeapError::ExtentOverflow)?;
    let metadata = ancestors
        .checked_mul(std::mem::size_of::<SelectedReading>())
        .ok_or(HeapError::ExtentOverflow)?;
    let bytes = witnesses
        .checked_mul(8)
        .and_then(|value| value.checked_add(restored.0.bytes))
        .and_then(|value| value.checked_add(4096))
        .and_then(|value| value.checked_add(u64::try_from(entries).ok()?.checked_mul(512)?))
        .and_then(|value| value.checked_add(u64::try_from(metadata).ok()?))
        .ok_or(HeapError::ExtentOverflow)?;
    budget.work(
        u64::try_from(
            entries
                .checked_add(ancestors)
                .ok_or(HeapError::ExtentOverflow)?,
        )
        .map_err(|_| HeapError::ExtentOverflow)?,
        AT,
    )?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(bytes)
}

/// Actual storage-copy positions must agree with the retained exact family projection.
fn positions<P: Scalar>(
    source: &ReadingBinding<P>,
    selected: &ReadingBinding<P>,
    budget: &mut Budget,
) -> Result<Vec<usize>, CoordinateError> {
    let mut result = crate::binding::buffer(selected.adapter().entries().len())?;
    for entry in selected.adapter().entries() {
        budget.work(
            u64::try_from(source.adapter().entries().len())
                .map_err(|_| HeapError::ExtentOverflow)?,
            AT,
        )?;
        result.push(
            source
                .adapter()
                .entries()
                .iter()
                .position(|candidate| candidate == entry)
                .ok_or(CoordinateError::Identity)?,
        );
    }
    Ok(result)
}

/// Bindings checks exact projection and derived symbols before any output allocation.
fn prepared_selection<P: Scalar + 'static>(
    source: &ReadingBinding<P>,
    selected: &ReadingBinding<P>,
    contract: &CoordinateContract,
    projected: Option<&CheckedShape>,
    budget: &mut Budget,
) -> Result<RestoredSelectionDeclaration<P>, CoordinateError> {
    let positions = positions(source, selected, budget)?;
    let region = projected
        .map(|shape| projected_region(selected, contract, &positions, shape, budget))
        .transpose()?;
    let graph = Rc::clone(&selected.group.graph);
    let symbols = BindingSymbols::restored_reading(
        Rc::clone(&graph),
        source.reading(),
        selected.reading(),
        &positions,
        budget,
    )
    .map_err(HeapError::from)?;
    let entries = (0..positions.len())
        .map(|index| {
            Ok(crate::EntryTicket {
                region: 0,
                index: u64::try_from(index).map_err(|_| HeapError::ExtentOverflow)?,
            })
        })
        .collect::<Result<Vec<_>, HeapError>>()?;
    let adapter = ReadingAdapter::new(
        selected.adapter().representation().clone(),
        entries.clone(),
        budget,
    )
    .map_err(crate::LiveBindingError::from)?;
    let coverage = ReadingCoverage::new(entries, vec![adapter], Vec::new(), budget)
        .map_err(crate::LiveBindingError::from)?;
    let mut sources = source.group.antecedents.clone();
    sources.push(source.selected());
    Ok(RestoredSelectionDeclaration {
        source: source.clone(),
        selected: selected.clone(),
        contract: contract.clone(),
        region,
        positions,
        symbols,
        coverage,
        graph,
        sources,
    })
}

/// Check the exact selected meanings and restoration support under the retained shape owner.
fn projected_region<P: Scalar>(
    selected: &ReadingBinding<P>,
    contract: &CoordinateContract,
    positions: &[usize],
    template: &CheckedShape,
    budget: &mut Budget,
) -> Result<RegionContract, CoordinateError> {
    let reading = selected.reading();
    let map = reading.map();
    let width = usize::try_from(map.inputs()).map_err(|_| CoordinateError::UnsupportedReading)?;
    let entries = reading.entries();
    if entries.len() != positions.len() || template.extent().entries() != entries.len() {
        return Err(CoordinateError::UnsupportedReading);
    }
    let image = contract.restoration();
    let mut drafts = Vec::new();
    drafts
        .try_reserve_exact(entries.len())
        .map_err(|_| CoordinateError::Heap(HeapError::Capacity))?;
    for (row, (meaning, position)) in entries.iter().zip(positions).enumerate() {
        let start = row
            .checked_mul(width)
            .ok_or(CoordinateError::UnsupportedReading)?;
        let end = start
            .checked_add(width)
            .ok_or(CoordinateError::UnsupportedReading)?;
        let coefficients = map
            .coefficients()
            .get(start..end)
            .ok_or(CoordinateError::UnsupportedReading)?;
        let selected_offset = map
            .offsets()
            .get(row)
            .ok_or(CoordinateError::UnsupportedReading)?;
        let scale = image
            .scales()
            .get(*position)
            .ok_or(CoordinateError::UnsupportedReading)?;
        let offset = image
            .offsets()
            .get(*position)
            .ok_or(CoordinateError::UnsupportedReading)?;
        let inspected = u64::try_from(coefficients.len())
            .map_err(|_| CoordinateError::UnsupportedReading)?
            .checked_add(1)
            .ok_or(CoordinateError::UnsupportedReading)?;
        budget.work(inspected, AT)?;
        let selected_zero = selected_offset.is_zero()
            && coefficients
                .iter()
                .all(nrz_bindings::readings::algebra::Rational::is_zero);
        let zero = offset.is_zero() && (scale.is_zero() || selected_zero);
        drafts.push(if zero {
            EntryDraft::Zero(meaning.descriptor().clone())
        } else {
            EntryDraft::Declared(meaning.descriptor().clone())
        });
    }
    let shape = ShapeDraft::new(
        template.domain().clone(),
        template.codomain().clone(),
        vec![BlockDraft::new(
            0..template.extent().rows(),
            0..template.extent().columns(),
            drafts,
        )],
        StructureScope::WholeFamily,
    )
    .check(Rc::clone(&template.declarations), ShapeLimits::default())
    .map_err(|_| CoordinateError::UnsupportedReading)?;
    RegionContract::check(shape).map_err(|_| CoordinateError::UnsupportedReading)
}

/// Prepare the exact restored selection without running coordinate arithmetic.
fn plan<P: Scalar + 'static>(
    restored: &CoordinateReading<P>,
    declaration: RestoredSelectionDeclaration<P>,
) -> Plan {
    Plan {
        origin: SelectionOrigin::Coordinate(Rc::new(Origin {
            snapshot: Box::new(restored.clone()),
        })),
        assurance: restored.coverage(),
        symbols: declaration.symbols,
        coverage: declaration.coverage,
        graph: declaration.graph,
        sources: declaration.sources,
    }
}

/// A bounded scatter selects the complete restored channels with no floating arithmetic.
fn channels<P: Scalar>(
    restored: &CoordinateReading<P>,
    positions: &[usize],
    budget: &mut Budget,
) -> Result<[Vec<P>; 3], CoordinateError> {
    super::numeric::reserve::<P>(positions.len(), 6, budget)?;
    budget.work(
        u64::try_from(positions.len())
            .map_err(|_| HeapError::ExtentOverflow)?
            .checked_mul(3)
            .ok_or(HeapError::ExtentOverflow)?,
        AT,
    )?;
    let [centers, totals, errors] =
        [restored.centers(), restored.totals(), restored.errors()].map(|values| {
            positions
                .iter()
                .map(|&index| values.get(index).copied().ok_or(HeapError::InvalidLayout))
                .collect::<Result<Vec<_>, _>>()
        });
    Ok([centers?, totals?, errors?])
}

/// Native tickets preserve the selected source closure without replaying its original proofs.
pub(crate) fn group(
    plan: Plan,
    tickets: Vec<RegionTicket>,
    native: Vec<crate::binding::live::companions::NativeCompanion>,
    scope: u64,
    precision: nrz_scalar::Precision,
    extent_limit: u64,
    budget: &mut Budget,
) -> Result<Rc<Group>, CoordinateError> {
    let mut group = crate::binding::live::dependencies::prepare(
        plan.graph,
        plan.coverage,
        Vec::new(),
        tickets,
        crate::DependencyPolicy::WholeBase,
        (scope, precision),
        extent_limit,
        budget,
    )?;
    let data = Rc::get_mut(&mut group).ok_or(HeapError::Capacity)?;
    data.homogeneous = vec![Some(plan.symbols)];
    data.reads = crate::binding::live::dependencies::ReadDependencies::Operands;
    data.antecedents = plan.sources;
    data.native = native;
    data.result_definition = Some(match plan.origin {
        SelectionOrigin::Coordinate(origin) => ResultDefinition::Coordinate(origin),
        SelectionOrigin::Deterministic(origin) => ResultDefinition::DeterministicProjection(origin),
    });
    crate::binding::live::extent::check_group(data, extent_limit)?;
    Ok(group)
}

/// Seal the same group shape before any heap-owned descriptor or symbol backing can grow.
pub(crate) fn provisional_group<P: Scalar + 'static>(
    plan: Plan,
    scope: u64,
    extent_limit: u64,
    budget: &mut Budget,
) -> Result<Rc<Group>, CoordinateError> {
    let [rows, columns] = plan.symbols.value().shape();
    let shape = crate::Extent::new(
        usize::try_from(rows).map_err(|_| HeapError::Capacity)?,
        usize::try_from(columns).map_err(|_| HeapError::Capacity)?,
    )?;
    let layout = Layout::contiguous(shape)?;
    let mut extent = crate::binding::live::extent::Measure::new(extent_limit);
    extent.coverage(&plan.coverage)?;
    for _ in 0..3 {
        extent.add(layout.logical_extent()?)?;
        extent.count(shape.entries())?;
    }
    for _ in 0..2 {
        extent.add(layout.logical_extent()?)?;
    }
    let key = Key {
        slot: 0,
        generation: 0,
    };
    let stamp = ValueStamp {
        id: ValueId(0),
        version: ValueVersion(1),
    };
    let tickets = (0..3)
        .map(|_| RegionTicket {
            scope,
            key,
            precision: P::PRECISION,
            layout: layout.clone(),
            identity: stamp.id(),
            generation: stamp.version(),
            schema: 0,
            versions: vec![1; shape.entries()],
        })
        .collect();
    let native = (0..2)
        .map(|_| crate::binding::live::companions::NativeCompanion {
            key,
            target: key,
            stamp,
            schema: 0,
            layout: layout.clone(),
        })
        .collect();
    group(
        plan,
        tickets,
        native,
        scope,
        P::PRECISION,
        extent_limit,
        budget,
    )
}

/// Replace shape-equivalent provisional identities with the prepared occupations.
pub(crate) fn finish_group(
    group: &mut Rc<Group>,
    tickets: Vec<RegionTicket>,
    native: Vec<crate::binding::live::companions::NativeCompanion>,
    extent_limit: u64,
) -> Result<(), CoordinateError> {
    let data = Rc::get_mut(group).ok_or(HeapError::Capacity)?;
    data.tickets = tickets;
    data.native = native;
    crate::binding::live::extent::check_group(data, extent_limit)?;
    Ok(())
}
