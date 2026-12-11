// SPDX-License-Identifier: AGPL-3.0-only
//! Concrete dependency snapshots are independent of storage addresses and relocation.

use nrz_bindings::readings::algebra::Location;
use nrz_bindings::{BindingSymbols, Budget};
use nrz_scalar::Scalar;

use super::{OperationError, RegionContract};
use crate::{Companion, Handle, Heap, Layout, SchemaId, StructureScope, Value, ValueStamp};

/// Fixed per-leaf validation charge; child heap checks keep their own resource limits.
const INPUT_AT: Location = Location::new("matrix numerical input snapshot");

/// Captured companion occupation, interpretation and exact target version.
#[derive(Clone, Debug)]
pub struct CompanionSnapshot<P: Scalar> {
    /// Current companion locator, including its occupation generation.
    handle: Handle<Companion, P>,
    /// Whole-base target locator.
    target: Handle<Value, P>,
    /// Target identity and content version.
    stamp: ValueStamp,
    /// Independent companion interpretation.
    schema: SchemaId,
}

impl<P: Scalar> CompanionSnapshot<P> {
    /// Companion locator; access must still resolve it through its owner.
    #[must_use]
    pub const fn handle(&self) -> Handle<Companion, P> {
        self.handle
    }
    /// Whole-base target, before applying the input snapshot's entry map.
    #[must_use]
    pub const fn target(&self) -> Handle<Value, P> {
        self.target
    }
    /// Actual target identity and version captured during binding.
    #[must_use]
    pub const fn stamp(&self) -> ValueStamp {
        self.stamp
    }
    /// Immutable independently derived radius schema.
    #[must_use]
    pub const fn schema(&self) -> SchemaId {
        self.schema
    }
}

/// One operation-ordered input dependency, retaining its selected logical map.
#[derive(Clone, Debug)]
pub struct InputSnapshot<P: Scalar> {
    /// Bindings-checked value and companion symbols for the owning base.
    pub(crate) symbols: nrz_bindings::BindingSymbols,
    /// Selected reading and its complete shared-entry/proof dependency closure.
    pub(crate) selected: Option<super::live::selected::SelectedReading>,
    /// Selected value occupation, possibly an alias.
    handle: Handle<Value, P>,
    /// Actual base value identity and content version.
    stamp: ValueStamp,
    /// Exact homogeneous schema identity, before selection.
    schema: SchemaId,
    /// Selection of base entries in operation order.
    layout: Layout,
    /// Complete supported companion dependency.
    companion: Option<CompanionSnapshot<P>>,
    /// Distinct numerical-error region, when carried by a derived value.
    pub(crate) evaluation: Option<CompanionSnapshot<P>>,
    /// Captured product contribution occupations and target versions.
    pub(crate) contributions: Option<[CompanionSnapshot<P>; 3]>,
    /// Physical-input coverage is retained independently of numerical companions.
    pub(crate) coverage: crate::Coverage,
}

impl<P: Scalar> InputSnapshot<P> {
    /// Selected value occupation.
    #[must_use]
    pub const fn handle(&self) -> Handle<Value, P> {
        self.handle
    }
    /// Actual base identity and content version.
    #[must_use]
    pub const fn stamp(&self) -> ValueStamp {
        self.stamp
    }
    /// Exact owning schema identity.
    #[must_use]
    pub const fn schema(&self) -> SchemaId {
        self.schema
    }
    /// Logical input map into the base value and its companion.
    #[must_use]
    pub const fn layout(&self) -> &Layout {
        &self.layout
    }
    /// Captured bound target and schema, when declared coverage is present.
    #[must_use]
    pub const fn companion(&self) -> Option<&CompanionSnapshot<P>> {
        self.companion.as_ref()
    }
}

impl<P: Scalar + 'static> InputSnapshot<P> {
    /// Authenticate one current scalar point against its captured source and error lineage.
    ///
    /// A represented source has zero import discrepancy. A declared source without a
    /// numerical-error companion has no point discrepancy evidence and refuses.
    /// # Errors
    /// Refuses changed occupation, version, selection, reading, companion or finite payload.
    pub(crate) fn numerical_point(
        &self,
        heap: &Heap,
        expected: &BindingSymbols,
        slot: usize,
        budget: &mut Budget,
    ) -> Result<(P, P), OperationError> {
        budget.work(12, INPUT_AT)?;
        self.numerical_point_paid(heap, expected, slot)
    }

    /// Validate a point after the containing native pass prepays its leaf checks.
    pub(crate) fn numerical_point_paid(
        &self,
        heap: &Heap,
        expected: &BindingSymbols,
        slot: usize,
    ) -> Result<(P, P), OperationError> {
        let current = Self::capture(heap, self.handle)?;
        let same_symbols = current.symbols.value() == expected.value()
            && current.symbols.value().shares_graph(expected.value())
            && current.symbols.bound() == expected.bound()
            && current.symbols.error() == expected.error();
        let same_selected = match (&self.selected, &current.selected) {
            (Some(first), Some(second)) => {
                first.index == second.index && std::rc::Rc::ptr_eq(&first.group, &second.group)
            }
            (None, None) => true,
            _ => false,
        };
        let same_metadata = current.stamp == self.stamp
            && current.schema == self.schema
            && current.layout == self.layout
            && current.coverage == self.coverage
            && same_companion(current.companion.as_ref(), self.companion.as_ref())
            && same_companion(current.evaluation.as_ref(), self.evaluation.as_ref());
        if !same_symbols || !same_selected || !same_metadata || self.contributions.is_some() {
            return Err(OperationError::InputMismatch { slot });
        }
        if let Some(reading) = expected.value().reading() {
            let selected = current
                .selected
                .as_ref()
                .ok_or(OperationError::InputMismatch { slot })?;
            let actual = selected
                .group
                .coverage
                .readings()
                .get(selected.index)
                .ok_or(OperationError::InputMismatch { slot })?;
            if actual.reading() != reading {
                return Err(OperationError::InputMismatch { slot });
            }
        }
        let value = heap.value(self.handle)?;
        if value.region().extent().entries() != 1 {
            return Err(OperationError::InputMismatch { slot });
        }
        let center = value.region().get(0, 0)?;
        let error = if let Some(evaluation) = heap.selected_evaluation(self.handle)? {
            if self.evaluation.is_none() && self.selected.is_none() {
                return Err(OperationError::InputMismatch { slot });
            }
            evaluation.region().get(0, 0)?
        } else if self.coverage == crate::Coverage::RepresentedInputs {
            P::ZERO
        } else {
            return Err(OperationError::InputMismatch { slot });
        };
        if !center.is_finite() || !error.is_finite() || error < P::ZERO {
            return Err(OperationError::InputMismatch { slot });
        }
        Ok((center, error))
    }

    /// Resolve the complete dependency set before numerical validation.
    pub(crate) fn capture(heap: &Heap, handle: Handle<Value, P>) -> Result<Self, OperationError> {
        heap.capture_joint_operation(handle)?;
        let value = heap.value(handle)?;
        let companion = value
            .bound()
            .map(|bound| {
                let view = heap.companion(bound)?;
                Ok::<_, crate::HeapError>(CompanionSnapshot {
                    handle: bound,
                    target: view.target(),
                    stamp: view.target_stamp(),
                    schema: view.region().schema_id(),
                })
            })
            .transpose()?;
        let evaluation = value
            .evaluation()
            .map(|handle| {
                let view = heap.companion(handle)?;
                Ok::<_, crate::HeapError>(CompanionSnapshot {
                    handle,
                    target: view.target(),
                    stamp: view.target_stamp(),
                    schema: view.region().schema_id(),
                })
            })
            .transpose()?;
        Ok(Self {
            symbols: super::symbols::capture(heap, handle)?,
            selected: heap.symbols.selection(handle.key).cloned(),
            handle,
            stamp: if heap.symbols.selection(handle.key).is_some() {
                heap.symbols.cover(heap.base_handle(handle)?.key)?.stamp
            } else {
                value.stamp()
            },
            schema: value.region().schema_id(),
            layout: value.region().layout().clone(),
            companion,
            evaluation,
            coverage: value.coverage(),
            contributions: capture_contributions(heap, value.contributions)?,
        })
    }

    /// Recheck concrete schema, finite payloads and structural obligations for this slot.
    pub(crate) fn validate(
        &self,
        heap: &Heap,
        contract: &RegionContract,
        slot: usize,
    ) -> Result<(), OperationError> {
        let value = heap.value(self.handle)?;
        let region = value.region();
        if let Some(selected) = &self.selected {
            selected.validate(heap)?;
        }
        let stamp_matches = self.selected.as_ref().map_or_else(
            || value.stamp() == self.stamp,
            |_| value.stamp().id() == self.stamp.id(),
        );
        if !stamp_matches
            || region.schema_id() != self.schema
            || region.layout() != &self.layout
            || region.extent() != contract.shape().extent()
        {
            return Err(OperationError::InputMismatch { slot });
        }
        self.symbols
            .value()
            .check_descriptor(contract.descriptor())
            .map_err(|_| OperationError::InputMismatch { slot })?;
        let current = super::symbols::capture(heap, self.handle)?;
        if current.value() != self.symbols.value()
            || current.bound() != self.symbols.bound()
            || current.error() != self.symbols.error()
        {
            return Err(OperationError::InputMismatch { slot });
        }
        let bounds = heap.selected_bound(self.handle)?;
        for (entry, meaning) in contract.shape().entries().iter().enumerate() {
            let row = entry % region.extent().rows();
            let column = entry / region.extent().rows();
            let center = region.get(row, column)?;
            let radius = bounds
                .as_ref()
                .map(|bound| bound.region().get(row, column))
                .transpose()?;
            check_entry(
                center,
                radius,
                meaning.is_zero(),
                contract.shape().structure_scope(),
                slot,
                entry,
            )?;
        }
        Ok(())
    }
}

/// Compare one companion's concrete occupation and target version without copying its payload.
fn same_companion<P: Scalar>(
    left: Option<&CompanionSnapshot<P>>,
    right: Option<&CompanionSnapshot<P>>,
) -> bool {
    match (left, right) {
        (Some(left), Some(right)) => {
            left.handle() == right.handle()
                && left.target() == right.target()
                && left.stamp() == right.stamp()
                && left.schema() == right.schema()
        }
        (None, None) => true,
        _ => false,
    }
}

/// Identity normalization has no rounding; structural zeros still need numerical proof.
fn check_entry<P: Scalar>(
    center: P,
    radius: Option<P>,
    zero: bool,
    scope: StructureScope,
    slot: usize,
    entry: usize,
) -> Result<(), OperationError> {
    if !center.is_finite() {
        return Err(crate::HeapError::NonFinite { index: entry }.into());
    }
    if radius.is_some_and(|value| !value.is_finite() || value < P::ZERO) {
        return Err(crate::HeapError::InvalidBound { index: entry }.into());
    }
    if zero
        && (center != P::ZERO
            || (scope == StructureScope::WholeFamily
                && radius.is_some_and(|value| value != P::ZERO)))
    {
        return Err(OperationError::StructureMismatch { slot, entry });
    }
    Ok(())
}

/// Capture all product regions as an all-or-none dependency inventory.
fn capture_contributions<P: Scalar + 'static>(
    heap: &Heap,
    handles: Option<[Handle<Companion, P>; 3]>,
) -> Result<Option<[CompanionSnapshot<P>; 3]>, OperationError> {
    let Some(handles) = handles else {
        return Ok(None);
    };
    let [first, second, interaction] = handles.map(|handle| {
        let view = heap.companion(handle)?;
        Ok::<_, OperationError>(CompanionSnapshot {
            handle,
            target: view.target(),
            stamp: view.target_stamp(),
            schema: view.region().schema_id(),
        })
    });
    Ok(Some([first?, second?, interaction?]))
}

impl<P: Scalar> InputSnapshot<P> {
    /// Whether the selected exact inventory carries a total radius in either storage form.
    #[must_use]
    pub const fn carries_bound(&self) -> bool {
        self.symbols.bound().is_some()
    }
    /// Whether the selected exact inventory carries a distinct numerical radius.
    #[must_use]
    pub const fn carries_evaluation(&self) -> bool {
        self.symbols.error().is_some()
    }
    /// Complete original general companion definitions, including their exact target selections.
    pub fn reading_companions(&self) -> impl Iterator<Item = &crate::CompanionAdapter<usize>> {
        self.selected
            .iter()
            .flat_map(super::live::selected::SelectedReading::companions)
    }
    /// Original coordinate references when this input selects a restored snapshot.
    #[must_use]
    pub fn coordinate_contract(&self) -> Option<&crate::CoordinateContract> {
        self.selected
            .as_ref()
            .and_then(super::live::selected::SelectedReading::restored)
            .map(super::live::coordinates::selection::RestoredSource::contract)
    }
    /// Actual repeated copies and their discrepancy evidence in the selected family.
    pub fn copy_discrepancies(&self) -> impl Iterator<Item = &crate::CopyDiscrepancy> {
        self.selected
            .iter()
            .flat_map(super::live::selected::SelectedReading::copies)
    }
}

#[cfg(test)]
mod numerical_tests {
    use super::InputSnapshot;
    use crate::{Extent, Heap, HeapLimits, OperationError, ValueVersion};
    use nrz_bindings::{Budget, Descriptor, Limits};
    use nrz_scalar::Scalar;

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    /// A captured represented point refuses an equal-valued new version.
    /// ´test:unit:numerical-input-snapshot-version´
    #[test]
    fn numerical_input_snapshot_version() -> TestResult {
        version_and_discrepancy::<f32>()?;
        version_and_discrepancy::<f64>()
    }

    fn version_and_discrepancy<P: Scalar + 'static>() -> TestResult {
        let mut heap = Heap::new(HeapLimits::default())?;
        let bundle =
            heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[P::ONE])?;
        let handle = bundle.value();
        let snapshot = InputSnapshot::capture(&heap, handle)?;
        let symbols = snapshot.symbols.clone();
        let mut budget = Budget::new(Limits::default())?;
        assert_eq!(
            snapshot.numerical_point(&heap, &symbols, 0, &mut budget)?,
            (P::ONE, P::ZERO)
        );
        assert_eq!(budget.usage().work, 12);
        let mut below = Budget::new(Limits {
            work: 11,
            ..Limits::default()
        })?;
        assert!(
            snapshot
                .numerical_point(&heap, &symbols, 0, &mut below)
                .is_err()
        );
        let mut changed_version = snapshot.clone();
        changed_version.stamp.version = ValueVersion(snapshot.stamp.version().number() + 1);
        let mut version_budget = Budget::new(Limits::default())?;
        assert!(
            changed_version
                .numerical_point(&heap, &symbols, 0, &mut version_budget)
                .is_err()
        );
        let declared = heap.import_declared_bounds(
            Extent::new(1, 1)?,
            &Descriptor::ratio(),
            &[P::ONE],
            &[P::ONE],
        )?;
        let declared_snapshot = InputSnapshot::capture(&heap, declared.value())?;
        assert!(matches!(
            declared_snapshot.numerical_point(
                &heap,
                &declared_snapshot.symbols,
                0,
                &mut Budget::new(Limits::default())?,
            ),
            Err(OperationError::InputMismatch { slot: 0 })
        ));
        let mut changed_discrepancy = snapshot.clone();
        changed_discrepancy.evaluation = declared_snapshot.companion;
        let mut discrepancy_budget = Budget::new(Limits::default())?;
        assert!(
            changed_discrepancy
                .numerical_point(&heap, &symbols, 0, &mut discrepancy_budget)
                .is_err()
        );
        heap.replace_represented(handle, snapshot.stamp().version(), &[P::ONE])?;
        assert!(
            snapshot
                .numerical_point(&heap, &symbols, 0, &mut budget)
                .is_err()
        );
        Ok(())
    }
}
