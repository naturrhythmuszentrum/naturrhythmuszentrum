// SPDX-License-Identifier: AGPL-3.0-only
//! Ordered original-source images authenticate selected readings across graph owners.

use super::CheckedNumericalInput;
use crate::{
    AdmissionError, BindingSymbols, CheckedDeclarations, LcWaveformBinding, NumericalInputNode,
    Role, readings::ReadingSource,
};
use nrz_cas::{
    Cas, Handle, Location,
    limits::{Budget, BudgetKind},
    syntax::{AtomicSort, Field, Operator, Sort},
};
use std::mem::size_of;

/// Resource location for request-local source correspondence replay.
const AT: Location = Location::new("bindings numerical input sources");

/// Verify that one declared source image is the exact Real leaf in the original context.
fn check_original_image(
    cas: &Cas,
    original: &Handle,
    header: &Handle,
    key: &str,
    budget: &mut Budget,
) -> Result<(), AdmissionError> {
    let syntax = cas.describe_syntax(original, budget)?;
    let (operator, sort) = cas.expression(original, budget)?;
    if syntax.header != *header
        || sort != &Sort::Value(AtomicSort::Scalar(Field::Real))
        || !matches!(operator, Operator::Free(actual) if actual == key)
    {
        return Err(AdmissionError::ValueMismatch);
    }
    Ok(())
}

/// A checked original syntax map whose every leaf has a retained exact reading construction.
///
/// The waveform declaration supplies the ordered original-key-to-source join. Each selected
/// graph may be distinct; this record checks its source definition and original syntax by
/// congruence, and retains the graph through the input's source symbols. It grants no live
/// numerical value, version or discrepancy authority.
#[derive(Debug)]
pub struct CheckedNumericalInputSources {
    /// Semantic original and the complete ordered source rows.
    input: CheckedNumericalInput,
    /// Exact graph source roots in leaf order, never inferred from equal values.
    roots: Vec<Handle>,
    /// Ordered definition ordinal for every original leaf occurrence.
    family_ordinals: Vec<usize>,
}

impl CheckedNumericalInput {
    /// Upgrade a conditional syntax map after checking every ordered original reading image.
    ///
    /// A source must be a selected identity reading with its exact graph definition. Repeated
    /// original keys reuse one selected source; distinct keys cannot alias one source merely
    /// because its numerical value or descriptor is equal.
    /// # Errors
    /// Refuses unproved, changed, repeated or reordered source construction and exhausted
    /// request-derived Work or retained bytes.
    #[expect(
        clippy::too_many_lines,
        reason = "the ordered original and reading checks seal one correspondence"
    )]
    pub fn authenticate_reading_sources(
        self,
        budget: &mut Budget,
    ) -> Result<CheckedNumericalInputSources, AdmissionError> {
        let count = self.leaves.len();
        let count_u64 = u64::try_from(count).map_err(|_| AdmissionError::ResourceLimit)?;
        budget.check(BudgetKind::MatrixEntries, count_u64, AT)?;
        let key_bytes = self
            .leaves
            .iter()
            .try_fold(0_u64, |sum, leaf| {
                sum.checked_add(u64::try_from(leaf.original_key.as_ref()?.len()).ok()?)
            })
            .ok_or(AdmissionError::ValueMismatch)?;
        let pairs = count_u64
            .checked_mul(count_u64.saturating_sub(1))
            .and_then(|n| n.checked_div(2))
            .ok_or(AdmissionError::ResourceLimit)?;
        let work = 1_u64
            .checked_add(count_u64)
            .and_then(|n| n.checked_add(pairs))
            .and_then(|n| n.checked_add(key_bytes.checked_mul(count_u64)?))
            .and_then(|n| n.checked_add(count_u64.checked_mul(2)?))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(work, AT)?;
        let bytes = size_of::<CheckedNumericalInputSources>()
            .checked_add(
                count
                    .checked_mul(size_of::<Handle>())
                    .ok_or(AdmissionError::ResourceLimit)?,
            )
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.check(BudgetKind::OutputBytes, bytes as u64, AT)?;
        let mut roots = Vec::new();
        roots
            .try_reserve_exact(count)
            .map_err(|_| AdmissionError::ResourceLimit)?;
        let original_cas = self.owner.cas()?;
        let original_header = original_cas
            .describe_syntax(&self.original.original().syntax, budget)?
            .header;
        for (index, leaf) in self.leaves.iter().enumerate() {
            let original_node = self
                .original_leaves
                .get(index)
                .and_then(Option::as_ref)
                .ok_or(AdmissionError::ValueMismatch)?;
            check_original_image(
                &original_cas,
                original_node,
                &original_header,
                leaf.original_key
                    .as_deref()
                    .ok_or(AdmissionError::ValueMismatch)?,
                budget,
            )?;
            let occurrence = self
                .declaration
                .occurrences()
                .get(leaf.occurrence)
                .ok_or(AdmissionError::ValueMismatch)?;
            let position = self
                .declaration
                .positions()
                .get(occurrence.position)
                .ok_or(AdmissionError::ValueMismatch)?;
            let value = leaf.symbols.value();
            let reading = value.reading().ok_or(AdmissionError::ValueMismatch)?;
            if value.node() != reading.node()
                || reading.sort() != &Sort::Value(AtomicSort::Scalar(Field::Real))
                || reading.entries().len() != 1
                || reading.entries()[0].descriptor() != position.descriptor()
            {
                return Err(AdmissionError::ValueMismatch);
            }
            let selected = reading.selection().indices();
            let [index] = selected else {
                return Err(AdmissionError::ValueMismatch);
            };
            let [rows, columns] = reading.family().shape();
            if index.row >= rows || index.column >= columns {
                return Err(AdmissionError::ValueMismatch);
            }
            let selected =
                usize::try_from(u64::from(index.column) * u64::from(rows) + u64::from(index.row))
                    .map_err(|_| AdmissionError::ResourceLimit)?;
            if selected != leaf.selection {
                return Err(AdmissionError::ValueMismatch);
            }
            let graph = value.cas()?;
            let source_header = graph.context_header(reading.family().context(), budget)?;
            for source_node in [
                reading.family().root(),
                reading.selected(),
                reading.symbol(),
                reading.node(),
            ] {
                if graph.describe_syntax(source_node, budget)?.header != source_header {
                    return Err(AdmissionError::ValueMismatch);
                }
            }
            ReadingSource::new(reading.clone(), budget)
                .map_err(|_| AdmissionError::ValueMismatch)?;
            roots.push(reading.family().root().clone());
        }
        for (index, left) in self.leaves.iter().enumerate() {
            for (right_index, right) in self.leaves.iter().enumerate().skip(index + 1) {
                let same_original = left.original_key == right.original_key;
                let same_reading = left.symbols.value().shares_graph(right.symbols.value())
                    && roots[index].logical_id() == roots[right_index].logical_id()
                    && left.selection == right.selection;
                if same_original != same_reading {
                    return Err(AdmissionError::ValueMismatch);
                }
            }
        }
        let actual_bytes = size_of::<CheckedNumericalInputSources>()
            .checked_add(
                roots
                    .capacity()
                    .checked_mul(size_of::<Handle>())
                    .ok_or(AdmissionError::ResourceLimit)?,
            )
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.check(BudgetKind::OutputBytes, actual_bytes as u64, AT)?;
        drop(original_cas);
        Ok(CheckedNumericalInputSources {
            input: self,
            roots,
            family_ordinals: Vec::new(),
        })
    }
}

impl CheckedNumericalInputSources {
    /// Authenticate a direct leaf as a receiving source with its own physical conversion.
    ///
    /// This does not equate its coordinate with another expression's coordinate.
    /// # Errors
    /// Refuses a foreign owner, leaf, root, snapshot, conversion or exhausted Work.
    pub fn authenticate_receiving_direct_leaf(
        &self,
        owner: &CheckedDeclarations,
        expected_binding: &LcWaveformBinding,
        selected_root: &Handle,
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        budget.work(1, AT)?;
        if !std::ptr::eq(self.input.owner(), owner)
            || !matches!(self.input.nodes(), [NumericalInputNode::Leaf(0)])
        {
            return Err(AdmissionError::ValueMismatch);
        }
        owner
            .validate_checked(self.input.original())
            .map_err(|_| AdmissionError::ValueMismatch)?;
        self.input.check_leaf(0, expected_binding, budget)?;
        let Some((root, retained)) = self.direct_leaf() else {
            return Err(AdmissionError::ValueMismatch);
        };
        let original = self.input.original();
        let conversion = original.nodes().last().map(|node| &node.conversion);
        if root != selected_root
            || retained.snapshot.as_ref() != Some(original.snapshot_id())
            || original.descriptor().role() != Role::Difference
            || conversion != Some(&retained.conversion)
            || retained.conversion.scale != *original.descriptor().measure().scale()
            || !retained.conversion.shift.is_zero()
        {
            return Err(AdmissionError::ValueMismatch);
        }
        Ok(())
    }

    /// Coherent coordinate of a direct-leaf-shaped input, without authenticating it.
    ///
    /// Call `authenticate_receiving_direct_leaf` before relying on it.
    #[must_use]
    pub fn direct_leaf_coordinate(&self) -> Option<&Handle> {
        self.direct_leaf().map(|_| &self.input.original.coordinates)
    }

    /// Authenticate and retain each leaf's ordered source-family definition.
    pub(crate) fn attach_source_families(
        &mut self,
        definitions: &[BindingSymbols],
        ordinals: &[usize],
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        let count = u64::try_from(ordinals.len()).map_err(|_| AdmissionError::ResourceLimit)?;
        budget.work(
            count
                .checked_add(
                    count
                        .checked_mul(count.saturating_sub(1))
                        .and_then(|n| n.checked_div(2))
                        .ok_or(AdmissionError::ResourceLimit)?,
                )
                .ok_or(AdmissionError::ResourceLimit)?,
            AT,
        )?;
        if ordinals.len() != self.input.leaves.len() {
            return Err(AdmissionError::ValueMismatch);
        }
        let mut attached = Vec::new();
        attached
            .try_reserve_exact(ordinals.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        for (index, ordinal) in ordinals.iter().copied().enumerate() {
            let definition = definitions
                .get(ordinal)
                .ok_or(AdmissionError::ValueMismatch)?;
            let leaf = &self.input.leaves[index];
            let reading = leaf
                .symbols
                .value()
                .reading()
                .ok_or(AdmissionError::ValueMismatch)?;
            let defined = definition
                .value()
                .reading()
                .ok_or(AdmissionError::ValueMismatch)?;
            if !leaf.symbols.value().shares_graph(definition.value())
                || reading.family().root() != defined.family().root()
                || reading.family().context() != defined.family().context()
                || self.roots[index] != *defined.family().root()
            {
                return Err(AdmissionError::ValueMismatch);
            }
            attached.push(ordinal);
        }
        for (index, leaf) in self.input.leaves.iter().enumerate() {
            for (other, prior) in self.input.leaves[..index].iter().enumerate() {
                if leaf.original_key == prior.original_key && attached[index] != attached[other] {
                    return Err(AdmissionError::ValueMismatch);
                }
            }
        }
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(
                attached
                    .capacity()
                    .checked_mul(size_of::<usize>())
                    .ok_or(AdmissionError::ResourceLimit)?,
            )
            .map_err(|_| AdmissionError::ResourceLimit)?,
            AT,
        )?;
        self.family_ordinals = attached;
        Ok(())
    }

    /// Borrow the exact selected graph root and original direct leaf.
    ///
    /// The pair retains syntax and source identity, not a live value or bound.
    /// Composite schedules and rows with more than one source have no direct leaf.
    #[must_use]
    pub const fn direct_leaf(&self) -> Option<(&Handle, &LcWaveformBinding)> {
        if !matches!(self.input.nodes.as_slice(), [NumericalInputNode::Leaf(0)]) {
            return None;
        }
        let [root] = self.roots.as_slice() else {
            return None;
        };
        let [leaf] = self.input.leaves.as_slice() else {
            return None;
        };
        Some((root, leaf))
    }

    /// Ordered source-family definition for one original leaf occurrence.
    #[must_use]
    pub fn family_ordinal(&self, leaf: usize) -> Option<usize> {
        self.family_ordinals.get(leaf).copied()
    }
    /// Actual backing owned by this row beyond its inline table slot.
    pub(crate) fn retained_backing_bytes(&self) -> Option<usize> {
        super::retained_bytes(
            self.input.leaves.capacity(),
            self.input.original_leaves.capacity(),
            self.input.nodes.capacity(),
        )
        .ok()?
        .checked_sub(size_of::<CheckedNumericalInput>())?
        .checked_add(self.roots.capacity().checked_mul(size_of::<Handle>())?)
        .and_then(|n| {
            n.checked_add(
                self.family_ordinals
                    .capacity()
                    .checked_mul(size_of::<usize>())?,
            )
        })
    }
    /// Checked original syntax and ordered physical source correspondence.
    #[must_use]
    pub const fn input(&self) -> &CheckedNumericalInput {
        &self.input
    }
    /// Number of exact graph sources retained in original leaf order.
    #[must_use]
    pub const fn source_count(&self) -> usize {
        self.roots.len()
    }
}
