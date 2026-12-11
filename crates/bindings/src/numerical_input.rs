// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional original-expression replay for a finite numerical input map.
//!
//! This semantic record does not certify native values or discrepancies. The
//! matrix owner must authenticate live versioned leaves before application.

use crate::{
    AdmissionError, CheckedDeclarations, CheckedExpression, LcWaveformBinding,
    LcWaveformDeclaration, LcWaveformDeclarationToken, Role,
};
use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::syntax::{AtomicSort, Field, Operator, Sort};
use nrz_cas::{Cas, Handle, Location, Rational};
use std::rc::Rc;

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
