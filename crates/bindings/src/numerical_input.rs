// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional original-expression replay for a finite numerical input map.
//!
//! This semantic record does not certify native values or discrepancies. The
//! matrix owner must authenticate live versioned leaves before application.

use crate::{
    AdmissionError, BindingSymbols, CheckedDeclarations, CheckedExpression, LcWaveformBinding,
    LcWaveformDeclaration, LcWaveformDeclarationToken, Role,
};
use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::syntax::{AtomicSort, Field, Operator, Sort};
use nrz_cas::{Cas, Handle, Location, Rational};
use std::{mem::size_of, rc::Rc};

mod sources;
pub use sources::CheckedNumericalInputSources;

/// Resource location for request-local semantic schedule replay.
const AT: Location = Location::new("bindings numerical input map");

/// One checked topological Real operation, in original operand order.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NumericalInputNode {
    /// One original bound occurrence, addressed in the supplied row inventory.
    Leaf(usize),
    /// Source-free exact rational from the original expression.
    Rational(Rational),
    /// Negation of an earlier node.
    Neg(usize),
    /// Ordered sum of earlier nodes.
    Add(usize, usize),
    /// Ordered product of earlier nodes.
    Mul(usize, usize),
}

/// Independently expected original and the proposed finite input realization.
#[derive(Debug)]
pub struct NumericalInputRequest<'a> {
    /// Immutable original declarations and revision.
    pub owner: Rc<CheckedDeclarations>,
    /// Proposed checked expression retained by the map.
    pub original: Rc<CheckedExpression>,
    /// Ordered requested expression held by the receiving physical question.
    pub requested: usize,
    /// Exact waveform question allocation.
    pub declaration: Rc<LcWaveformDeclaration>,
    /// Sealed positional comparison for that declaration.
    pub token: &'a LcWaveformDeclarationToken,
    /// Ordered proposed bound leaves.
    pub leaves: &'a [LcWaveformBinding],
    /// Closed topological schedule.
    pub nodes: &'a [NumericalInputNode],
}

impl NumericalInputNode {
    /// Number of construction edges in this node.
    const fn edges(&self) -> u64 {
        match self {
            Self::Leaf(_) | Self::Rational(_) => 0,
            Self::Neg(_) => 1,
            Self::Add(_, _) | Self::Mul(_, _) => 2,
        }
    }
}

/// Checked original syntax and source identities, conditional on live numerical leaves.
#[derive(Debug)]
pub struct CheckedNumericalInput {
    /// Immutable original declarations and revision.
    owner: Rc<CheckedDeclarations>,
    /// Original checked physical expression, before simplification.
    original: Rc<CheckedExpression>,
    /// The exact waveform question allocation and its source comparison capability.
    declaration: Rc<LcWaveformDeclaration>,
    /// Sealed token sharing the declaration's source rows.
    token: LcWaveformDeclarationToken,
    /// Frozen original leaf rows, still conditional on live numerical validation.
    leaves: Vec<LcWaveformBinding>,
    /// Exact original-context image of every ordered source leaf.
    original_leaves: Vec<Option<Handle>>,
    /// Checked finite topological schedule.
    nodes: Vec<NumericalInputNode>,
}

/// One explicit logical entry selects a previously checked row.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NumericalInputEntry {
    /// Column-major cell ordinal.
    pub cell: usize,
    /// Component ordinal within the cell.
    pub component: usize,
    /// Ordinal of the checked row, allowing an explicit broadcast.
    pub row: usize,
}

/// A finite checked table of original numerical source selections.
#[derive(Debug)]
pub struct CheckedNumericalInputEntries {
    /// Checked tile dimensions in cell and component order.
    shape: [u32; 2],
    /// Original argument owned by each component, including empty capacity.
    originals: Vec<Rc<CheckedExpression>>,
    /// Independently authenticated distinct source rows.
    rows: Vec<CheckedNumericalInputSources>,
    /// Column-major ordinal of the source row selected by each entry.
    entries: Vec<usize>,
    /// Ordered source-family definitions; leaf ordinals refer to this table.
    source_families: Vec<BindingSymbols>,
}

impl CheckedNumericalInputEntries {
    /// Check every distinct row and every logical cell/component selection.
    ///
    /// The table is column-major, with cells varying inside each component.
    /// Reuse of a row is expressed by its ordinal, never inferred from values.
    /// # Errors
    /// Refuses missing, duplicate, foreign or out-of-order selections and
    /// exhausted request-derived Work or storage limits.
    #[expect(
        clippy::too_many_arguments,
        reason = "the tile, independent expectations, and caller ledger are separate admission inputs"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the finite table preflight and row authentication seal one atomic owner"
    )]
    fn new_unvalidated(
        shape: [u32; 2],
        owner: &Rc<CheckedDeclarations>,
        component_originals: &[Rc<CheckedExpression>],
        requests: Vec<NumericalInputRequest<'_>>,
        selections: &[NumericalInputEntry],
        source_families: &[BindingSymbols],
        family_ordinals: &[&[usize]],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        budget.work(1, AT)?;
        if shape[1] == 0 {
            return Err(AdmissionError::ValueMismatch);
        }
        let cells = usize::try_from(shape[0]).map_err(|_| AdmissionError::ResourceLimit)?;
        let components = usize::try_from(shape[1]).map_err(|_| AdmissionError::ResourceLimit)?;
        if component_originals.len() != components {
            return Err(AdmissionError::ValueMismatch);
        }
        let count = cells
            .checked_mul(components)
            .ok_or(AdmissionError::ResourceLimit)?;
        if selections.len() != count
            || family_ordinals.len() != requests.len()
            || (cells == 0 && (!requests.is_empty() || !source_families.is_empty()))
        {
            return Err(AdmissionError::ValueMismatch);
        }
        budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
        budget.check(BudgetKind::MatrixEntries, requests.len() as u64, AT)?;
        budget.check(BudgetKind::MatrixEntries, components as u64, AT)?;
        budget.check(BudgetKind::MatrixEntries, source_families.len() as u64, AT)?;
        let family_bytes = source_families
            .len()
            .checked_mul(size_of::<BindingSymbols>())
            .ok_or(AdmissionError::ResourceLimit)?;
        let bytes = size_of::<Self>()
            .checked_add(
                count
                    .checked_mul(size_of::<usize>())
                    .ok_or(AdmissionError::ResourceLimit)?,
            )
            .and_then(|total| {
                total.checked_add(
                    requests
                        .len()
                        .checked_mul(size_of::<CheckedNumericalInputSources>())?,
                )
            })
            .and_then(|total| total.checked_add(requests.len()))
            .and_then(|total| total.checked_add(family_bytes))
            .and_then(|total| total.checked_add(source_families.len()))
            .and_then(|total| {
                total.checked_add(family_ordinals.iter().try_fold(0_usize, |sum, ordinals| {
                    sum.checked_add(ordinals.len().checked_mul(size_of::<usize>())?)
                })?)
            })
            .and_then(|total| {
                total.checked_add(components.checked_mul(size_of::<Rc<CheckedExpression>>())?)
            })
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.check(BudgetKind::OutputBytes, bytes as u64, AT)?;
        let visits = count
            .checked_add(requests.len())
            .and_then(|total| total.checked_add(components))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(
            u64::try_from(visits).map_err(|_| AdmissionError::ResourceLimit)?,
            AT,
        )?;
        for original in component_originals {
            owner
                .validate_checked(original)
                .map_err(|_| AdmissionError::ValueMismatch)?;
        }
        let mut used = Vec::new();
        used.try_reserve_exact(requests.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        used.resize(requests.len(), false);
        for (index, entry) in selections.iter().enumerate() {
            if entry.cell != index % cells
                || entry.component != index / cells
                || entry.row >= requests.len()
            {
                return Err(AdmissionError::ValueMismatch);
            }
            if !Rc::ptr_eq(
                &requests[entry.row].original,
                &component_originals[entry.component],
            ) || !Rc::ptr_eq(&requests[entry.row].owner, owner)
            {
                return Err(AdmissionError::ValueMismatch);
            }
            used[entry.row] = true;
        }
        if used.iter().any(|used| !used) {
            return Err(AdmissionError::ValueMismatch);
        }
        let family_pairs = source_families
            .len()
            .checked_mul(source_families.len().saturating_sub(1))
            .and_then(|n| n.checked_div(2))
            .ok_or(AdmissionError::ResourceLimit)?;
        let citations = family_ordinals
            .iter()
            .try_fold(0_usize, |sum, ordinals| sum.checked_add(ordinals.len()))
            .ok_or(AdmissionError::ResourceLimit)?;
        let family_visits = source_families
            .len()
            .checked_add(family_pairs)
            .and_then(|n| n.checked_add(citations))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(
            u64::try_from(family_visits).map_err(|_| AdmissionError::ResourceLimit)?,
            AT,
        )?;
        let mut cited = Vec::new();
        cited
            .try_reserve_exact(source_families.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        cited.resize(source_families.len(), false);
        for ordinals in family_ordinals {
            for &ordinal in *ordinals {
                *cited
                    .get_mut(ordinal)
                    .ok_or(AdmissionError::ValueMismatch)? = true;
            }
        }
        if cited.iter().any(|used| !used) {
            return Err(AdmissionError::ValueMismatch);
        }
        for (index, definition) in source_families.iter().enumerate() {
            let reading = definition
                .value()
                .reading()
                .ok_or(AdmissionError::ValueMismatch)?;
            for prior in &source_families[..index] {
                let earlier = prior
                    .value()
                    .reading()
                    .ok_or(AdmissionError::ValueMismatch)?;
                if definition.value().shares_graph(prior.value())
                    && reading.family().root() == earlier.family().root()
                    && reading.family().context() == earlier.family().context()
                {
                    return Err(AdmissionError::ValueMismatch);
                }
            }
        }
        let pair_visits = requests
            .len()
            .checked_mul(requests.len().saturating_sub(1))
            .and_then(|n| n.checked_div(2))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(
            u64::try_from(pair_visits).map_err(|_| AdmissionError::ResourceLimit)?,
            AT,
        )?;
        for (index, request) in requests.iter().enumerate() {
            for prior in &requests[..index] {
                if Rc::ptr_eq(&request.declaration, &prior.declaration)
                    || std::ptr::eq(request.token, prior.token)
                {
                    return Err(AdmissionError::ValueMismatch);
                }
            }
        }
        let mut originals = Vec::new();
        originals
            .try_reserve_exact(components)
            .map_err(|_| AdmissionError::ResourceLimit)?;
        originals.extend_from_slice(component_originals);
        let mut rows = Vec::new();
        rows.try_reserve_exact(requests.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        let mut total_bytes = size_of::<Self>()
            .checked_add(
                originals
                    .capacity()
                    .checked_mul(size_of::<Rc<CheckedExpression>>())
                    .ok_or(AdmissionError::ResourceLimit)?,
            )
            .and_then(|n| {
                n.checked_add(
                    rows.capacity()
                        .checked_mul(size_of::<CheckedNumericalInputSources>())?,
                )
            })
            .and_then(|n| n.checked_add(count.checked_mul(size_of::<usize>())?))
            .and_then(|n| n.checked_add(used.capacity()))
            .and_then(|n| n.checked_add(family_bytes))
            .and_then(|n| n.checked_add(cited.capacity()))
            .ok_or(AdmissionError::ResourceLimit)?;
        for (request, ordinals) in requests.into_iter().zip(family_ordinals) {
            if ordinals.len() != request.leaves.len() {
                return Err(AdmissionError::ValueMismatch);
            }
            let mut row = CheckedNumericalInput::new(request, budget)?
                .authenticate_reading_sources(budget)?;
            row.attach_source_families(source_families, ordinals, budget)?;
            total_bytes = total_bytes
                .checked_add(
                    row.retained_backing_bytes()
                        .ok_or(AdmissionError::ResourceLimit)?,
                )
                .ok_or(AdmissionError::ResourceLimit)?;
            budget.check(BudgetKind::OutputBytes, total_bytes as u64, AT)?;
            rows.push(row);
        }
        let mut entries = Vec::new();
        entries
            .try_reserve_exact(count)
            .map_err(|_| AdmissionError::ResourceLimit)?;
        entries.extend(selections.iter().map(|entry| entry.row));
        let mut families = Vec::new();
        families
            .try_reserve_exact(source_families.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        families.extend_from_slice(source_families);
        let table = Self {
            shape,
            originals,
            rows,
            entries,
            source_families: families,
        };
        budget.check(BudgetKind::OutputBytes, table.retained_bytes() as u64, AT)?;
        Ok(table)
    }

    /// Seal each selected row against independently expected entry leaf bindings.
    /// # Errors
    /// Refuses a substituted source, entry or leaf order and preserves spent Work.
    #[expect(
        clippy::too_many_arguments,
        reason = "the tile, independent expectations, and caller ledger are separate admission inputs"
    )]
    pub fn new(
        shape: [u32; 2],
        owner: &Rc<CheckedDeclarations>,
        component_originals: &[Rc<CheckedExpression>],
        requests: Vec<NumericalInputRequest<'_>>,
        selections: &[NumericalInputEntry],
        expected: &[&[LcWaveformBinding]],
        source_families: &[BindingSymbols],
        family_ordinals: &[&[usize]],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let table = Self::new_unvalidated(
            shape,
            owner,
            component_originals,
            requests,
            selections,
            source_families,
            family_ordinals,
            budget,
        )?;
        if expected.len() != table.entries.len() {
            return Err(AdmissionError::ValueMismatch);
        }
        let visits = expected
            .iter()
            .try_fold(0_u64, |sum, leaves| {
                sum.checked_add(u64::try_from(leaves.len()).ok()?)
            })
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(visits, AT)?;
        for (index, leaves) in expected.iter().enumerate() {
            let row = table
                .rows
                .get(table.entries[index])
                .ok_or(AdmissionError::ValueMismatch)?;
            if leaves.len() != row.source_count() {
                return Err(AdmissionError::ValueMismatch);
            }
            for (position, binding) in leaves.iter().enumerate() {
                row.input().check_leaf(position, binding, budget)?;
            }
        }
        Ok(table)
    }

    /// Return the checked row selected at one logical entry.
    #[must_use]
    pub fn row(&self, cell: usize, component: usize) -> Option<&CheckedNumericalInputSources> {
        self.row_ordinal(cell, component)
            .and_then(|row| self.rows.get(row))
    }

    /// Explicit checked-row ordinal at one attached logical entry.
    #[must_use]
    pub fn row_ordinal(&self, cell: usize, component: usize) -> Option<usize> {
        let cells = usize::try_from(self.shape[0]).ok()?;
        let index = component.checked_mul(cells)?.checked_add(cell)?;
        (cell < cells && component < self.originals.len()).then_some(())?;
        self.entries.get(index).copied()
    }

    /// Number of independently checked rows.
    #[must_use]
    pub const fn row_count(&self) -> usize {
        self.rows.len()
    }

    /// One independently checked row, before explicit broadcasts are applied.
    #[must_use]
    pub fn distinct_row(&self, ordinal: usize) -> Option<&CheckedNumericalInputSources> {
        self.rows.get(ordinal)
    }

    /// Independently checked original for one component, including empty capacity.
    #[must_use]
    pub fn component_original(&self, component: usize) -> Option<&Rc<CheckedExpression>> {
        self.originals.get(component)
    }

    /// Checked tile shape.
    #[must_use]
    pub const fn shape(&self) -> [u32; 2] {
        self.shape
    }

    /// Ordered unique source-family definitions, each cited by a checked row leaf.
    #[must_use]
    pub fn source_families(&self) -> &[BindingSymbols] {
        &self.source_families
    }

    /// Actual retained owner, row and table-vector backing bytes.
    #[must_use]
    pub fn retained_bytes(&self) -> usize {
        let vectors = self
            .originals
            .capacity()
            .saturating_mul(size_of::<Rc<CheckedExpression>>())
            .saturating_add(
                self.rows
                    .capacity()
                    .saturating_mul(size_of::<CheckedNumericalInputSources>()),
            )
            .saturating_add(self.entries.capacity().saturating_mul(size_of::<usize>()));
        let vectors = vectors.saturating_add(
            self.source_families
                .capacity()
                .saturating_mul(size_of::<BindingSymbols>()),
        );
        self.rows
            .iter()
            .fold(size_of::<Self>().saturating_add(vectors), |total, row| {
                total.saturating_add(row.retained_backing_bytes().unwrap_or(usize::MAX))
            })
    }
}

impl CheckedNumericalInput {
    /// Replay one proposed schedule against the independently checked original expression.
    ///
    /// Each bound leaf must name the same original declaration key and source symbol
    /// retained by the waveform token. Repeated leaves reuse that source identity.
    /// The root conversion and every leaf conversion remain in the retained records;
    /// this check grants no native input authority.
    /// # Errors
    /// Refuses unsupported syntax, changed order, a foreign source or snapshot,
    /// unvisited schedule nodes and exhausted finite caller resources.
    pub fn new(
        request: NumericalInputRequest<'_>,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        let NumericalInputRequest {
            owner,
            original,
            requested,
            declaration,
            token,
            leaves,
            nodes,
        } = request;
        budget.work(1, AT)?;
        let edge_count = nodes
            .iter()
            .try_fold(0_u64, |sum, node| sum.checked_add(node.edges()))
            .ok_or(AdmissionError::ResourceLimit)?;
        let counts = [nodes.len(), leaves.len()];
        for count in counts {
            budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
        }
        let copied = nodes
            .len()
            .checked_mul(size_of::<NumericalInputNode>())
            .and_then(|n| n.checked_add(leaves.len().checked_mul(size_of::<LcWaveformBinding>())?))
            .and_then(|n| n.checked_add(leaves.len().checked_mul(size_of::<Option<Handle>>())?))
            .ok_or(AdmissionError::ResourceLimit)?;
        let copied = u64::try_from(copied).map_err(|_| AdmissionError::ResourceLimit)?;
        let work = u64::try_from(nodes.len())
            .map_err(|_| AdmissionError::ResourceLimit)?
            .checked_add(u64::try_from(leaves.len()).map_err(|_| AdmissionError::ResourceLimit)?)
            .and_then(|n| n.checked_add(edge_count))
            .and_then(|n| n.checked_add(copied))
            .and_then(|n| n.checked_add(8))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(work, AT)?;
        let expected_original = declaration
            .requested()
            .get(requested)
            .ok_or(AdmissionError::ValueMismatch)?;
        let same_original = original.original().root == expected_original.original().root
            && original.original().syntax == expected_original.original().syntax
            && original.descriptor() == expected_original.descriptor()
            && original.snapshot_id() == expected_original.snapshot_id();
        if nodes.is_empty()
            || original.descriptor().role() != Role::Difference
            || owner.validate_checked(&original).is_err()
            || owner.validate_checked(expected_original).is_err()
            || !same_original
        {
            return Err(AdmissionError::ValueMismatch);
        }
        token.check_originals(&declaration, leaves, budget)?;
        let cas = owner.cas()?;
        let (visited, original_leaves) = replay_vectors(nodes.len(), leaves.len())?;
        let mut replay = Replay {
            cas: &cas,
            owner: &owner,
            declaration: &declaration,
            token,
            leaves,
            nodes,
            visited,
            original_leaves,
            budget,
        };
        replay.visit(&original.original().syntax, nodes.len() - 1, 1)?;
        if replay.visited.iter().any(|visited| !visited) {
            return Err(AdmissionError::ValueMismatch);
        }
        if replay.original_leaves.iter().any(Option::is_none) {
            return Err(AdmissionError::ValueMismatch);
        }
        let original_leaves = std::mem::take(&mut replay.original_leaves);
        drop(replay);
        drop(cas);
        let token = token.share(budget)?;
        let mut retained_leaves = Vec::new();
        let mut retained_nodes = Vec::new();
        retained_leaves
            .try_reserve_exact(leaves.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        retained_nodes
            .try_reserve_exact(nodes.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        retained_leaves.extend_from_slice(leaves);
        retained_nodes.extend_from_slice(nodes);
        let bytes = retained_bytes(
            retained_leaves.capacity(),
            original_leaves.capacity(),
            retained_nodes.capacity(),
        )?;
        budget.check(BudgetKind::OutputBytes, bytes as u64, AT)?;
        Ok(Self {
            owner,
            original,
            declaration,
            token,
            leaves: retained_leaves,
            original_leaves,
            nodes: retained_nodes,
        })
    }

    /// The exact original expression whose source syntax was replayed.
    #[must_use]
    pub fn original(&self) -> &CheckedExpression {
        &self.original
    }
    /// Require the receiving question's immutable original occurrence, not equal syntax alone.
    #[must_use]
    pub fn has_original(&self, expected: &Rc<CheckedExpression>) -> bool {
        Rc::ptr_eq(&self.original, expected)
    }
    /// Frozen checked topological schedule, without live values.
    #[must_use]
    pub fn nodes(&self) -> &[NumericalInputNode] {
        &self.nodes
    }
    /// Authenticate one externally held leaf without exporting the retained symbol.
    /// # Errors
    /// Refuses an altered row, foreign declaration or exhausted Work.
    pub fn check_leaf(
        &self,
        index: usize,
        expected: &LcWaveformBinding,
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        let retained = self
            .leaves
            .get(index)
            .ok_or(AdmissionError::ValueMismatch)?;
        self.token
            .check_binding(&self.declaration, expected, budget)?;
        if retained.occurrence == expected.occurrence
            && retained.selection == expected.selection
            && retained.original_key == expected.original_key
            && retained.snapshot == expected.snapshot
        {
            Ok(())
        } else {
            Err(AdmissionError::ValueMismatch)
        }
    }
    /// Retained original declaration revision, for the matrix's independent check.
    #[must_use]
    pub fn owner(&self) -> &CheckedDeclarations {
        &self.owner
    }
}

/// Allocate the two exact replay inventories without an infallible vector constructor.
fn replay_vectors(
    nodes: usize,
    leaves: usize,
) -> Result<(Vec<bool>, Vec<Option<Handle>>), AdmissionError> {
    let mut visited = Vec::new();
    visited
        .try_reserve_exact(nodes)
        .map_err(|_| AdmissionError::ResourceLimit)?;
    visited.resize(nodes, false);
    let mut original_leaves = Vec::new();
    original_leaves
        .try_reserve_exact(leaves)
        .map_err(|_| AdmissionError::ResourceLimit)?;
    original_leaves.resize(leaves, None);
    Ok((visited, original_leaves))
}

/// Direct owner and actual backing bytes for the three retained inventories.
fn retained_bytes(leaves: usize, images: usize, nodes: usize) -> Result<usize, AdmissionError> {
    size_of::<CheckedNumericalInput>()
        .checked_add(
            leaves
                .checked_mul(size_of::<LcWaveformBinding>())
                .ok_or(AdmissionError::ResourceLimit)?,
        )
        .and_then(|n| n.checked_add(images.checked_mul(size_of::<Option<Handle>>())?))
        .and_then(|n| n.checked_add(nodes.checked_mul(size_of::<NumericalInputNode>())?))
        .ok_or(AdmissionError::ResourceLimit)
}

/// Bounded exact syntax traversal against one proposed schedule.
struct Replay<'a> {
    /// Original CAS authority.
    cas: &'a Cas,
    /// Original physical declarations.
    owner: &'a CheckedDeclarations,
    /// Original waveform position inventory.
    declaration: &'a LcWaveformDeclaration,
    /// Sealed exact symbol comparison.
    token: &'a LcWaveformDeclarationToken,
    /// Independently supplied source rows.
    leaves: &'a [LcWaveformBinding],
    /// Proposed closed schedule.
    nodes: &'a [NumericalInputNode],
    /// Every node must be reached from the original root.
    visited: Vec<bool>,
    /// Original-context free image for each supplied leaf row.
    original_leaves: Vec<Option<Handle>>,
    /// Shared cumulative exact ledger.
    budget: &'a mut Budget,
}

impl Replay<'_> {
    /// Match one original source subtree with its proposed schedule node.
    fn visit(&mut self, source: &Handle, index: usize, depth: u64) -> Result<(), AdmissionError> {
        self.budget.check(BudgetKind::Depth, depth, AT)?;
        self.budget.work(1, AT)?;
        let node = self.nodes.get(index).ok_or(AdmissionError::ValueMismatch)?;
        if self.visited[index] && !matches!(node, NumericalInputNode::Leaf(_)) {
            return Err(AdmissionError::ValueMismatch);
        }
        self.visited[index] = true;
        let (operator, sort) = self.cas.expression(source, self.budget)?;
        if *sort != Sort::Value(AtomicSort::Scalar(Field::Real)) {
            return Err(AdmissionError::UnsupportedRecipe);
        }
        match (operator, node) {
            (Operator::Free(name), NumericalInputNode::Leaf(leaf_index)) => {
                let leaf = self
                    .leaves
                    .get(*leaf_index)
                    .ok_or(AdmissionError::ValueMismatch)?;
                if leaf.original_key.as_deref() != Some(name.as_str())
                    || leaf.snapshot.as_ref() != Some(self.owner.id())
                {
                    return Err(AdmissionError::ValueMismatch);
                }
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
                let declaration = self
                    .owner
                    .declarations()
                    .get(name)
                    .ok_or(AdmissionError::ValueMismatch)?;
                if !matches!(declaration, crate::Declaration::Input { .. })
                    || declaration.descriptor() != Some(position.descriptor())
                {
                    return Err(AdmissionError::ValueMismatch);
                }
                self.token
                    .check_binding(self.declaration, leaf, self.budget)?;
                let image = self
                    .original_leaves
                    .get_mut(*leaf_index)
                    .ok_or(AdmissionError::ValueMismatch)?;
                if image.as_ref().is_some_and(|earlier| earlier != source) {
                    return Err(AdmissionError::ValueMismatch);
                }
                *image = Some(source.clone());
            }
            (Operator::Rational(value), NumericalInputNode::Rational(expected))
                if value == expected => {}
            (Operator::Neg, NumericalInputNode::Neg(child)) => {
                let operands = self.cas.operands(source, self.budget)?;
                let operand = operands.first().ok_or(AdmissionError::ValueMismatch)?;
                if operands.len() != 1 || *child >= index {
                    return Err(AdmissionError::ValueMismatch);
                }
                self.visit(operand, *child, depth + 1)?;
            }
            (Operator::Add, NumericalInputNode::Add(left, right))
            | (Operator::Mul, NumericalInputNode::Mul(left, right)) => {
                let operands = self.cas.operands(source, self.budget)?;
                if operands.len() != 2 || *left >= index || *right >= index {
                    return Err(AdmissionError::ValueMismatch);
                }
                self.visit(&operands[0], *left, depth + 1)?;
                self.visit(&operands[1], *right, depth + 1)?;
            }
            (Operator::Rational(_), NumericalInputNode::Rational(_)) => {
                return Err(AdmissionError::ValueMismatch);
            }
            _ => return Err(AdmissionError::UnsupportedRecipe),
        }
        Ok(())
    }
}
