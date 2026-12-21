// SPDX-License-Identifier: AGPL-3.0-only
//! Durable graph claim for one independently checked joint implication.

use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_joint::{Direction, Form, Question, Relation};
use crate::graph::{Handle, NodeIndex, StoredKey, size, storage_check};
use crate::{Fault, InvalidCode, Location};
use std::sync::Arc;

/// Resource and reference-fault owner for checked relation publication.
const AT: Location = Location::new("LC joint relation publication");

/// Checked root, bounded certificate and implication retained by one graph owner.
#[derive(Clone, Debug)]
pub(crate) struct LcJointLemma {
    /// Canonical graph key, shared with the intern index and rollback journal.
    pub(super) key: Arc<[u8]>,
    /// Complete independently expected original claim.
    question: Box<Question>,
    /// Complete checked child-before-parent proposal.
    forms: Vec<Form>,
    /// Only the implication established by replay.
    direction: Direction,
    /// Checked parameter maps, binders, reconstruction, guards and branches.
    relation: Box<Relation>,
    /// Edge from the original context to this checked judgment.
    pub(crate) citation: EdgeIndex<u32>,
    /// Charged retained payload residence.
    pub(super) bytes: u64,
}

impl Cas {
    /// Authenticate the exact root claim and its checked evidence edge.
    pub(crate) fn lc_joint_claim(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<(&Question, Direction, &Relation), Fault> {
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcJoint(node) = node.as_ref() else {
            return Err(invalid());
        };
        let source = self
            .state
            .index(self.checked(&node.question.context, budget)?, budget)?;
        let target = self.state.index(id, budget)?;
        if self.state.graph.edge_endpoints(node.citation) != Some((source, target))
            || !matches!(
                self.state.graph.edge_weight(node.citation),
                Some(Edge::CheckedEvidence)
            )
        {
            return Err(invalid());
        }
        Ok((&node.question, node.direction, &node.relation))
    }

    /// Borrow the canonical proposal only after authenticating the checked graph edge.
    pub(crate) fn lc_joint_wire(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<&[u8], Fault> {
        self.lc_joint_claim(handle, budget)?;
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcJoint(node) = node.as_ref() else {
            return Err(invalid());
        };
        Ok(&node.key[2..])
    }

    /// Publish only a claim already replayed against the independent expected root.
    #[expect(
        clippy::too_many_lines,
        reason = "atomic graph preflight and append share one owner"
    )]
    pub(crate) fn retain_lc_joint(
        &mut self,
        question: Question,
        forms: Vec<Form>,
        relation: Relation,
        authorities: &[Handle],
        wire: &[u8],
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        let count = question.handles().count().saturating_add(authorities.len());
        let slots = u32::try_from(count).map_err(|_| Fault::capacity(BudgetKind::Edges, AT))?;
        let key_bytes = (wire.len() as u64).saturating_add(2);
        let relation_bytes = relation.retained_bytes(budget)?;
        let bytes = size_of::<AnonymousLemma>() as u64
            + size_of::<LcJointLemma>() as u64
            + size_of::<Question>() as u64
            + (question.handles().count() as u64).saturating_mul(size_of::<Handle>() as u64)
            + forms_bytes(&forms)
            + relation_bytes
            + key_bytes
            + 16;
        let scratch = (count as u64).saturating_mul(size_of::<NodeIndex<u32>>() as u64);
        self.judgment_reservation(self.state.judgment_bytes, budget, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            bytes.saturating_add(scratch).saturating_add(key_bytes),
            AT,
        )?;
        budget.work(bytes.saturating_add(count as u64), AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(wire.len().saturating_add(2))
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(8);
        key.extend_from_slice(wire);
        let key: Arc<[u8]> = key.into();
        let floor = size(key.len(), AT)?.saturating_add(1);
        if let Some(id) = self
            .state
            .intern
            .get(key.as_ref(), floor, budget, AT)?
            .copied()
        {
            let handle = self.handle(id);
            let (existing, checked, retained) = self.lc_joint_claim(&handle, budget)?;
            if existing != &question || checked != relation.direction || retained != &relation {
                return Err(invalid());
            }
            let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
                return Err(invalid());
            };
            let AnonymousLemma::LcJoint(node) = node.as_ref() else {
                return Err(invalid());
            };
            if node.forms != forms {
                return Err(invalid());
            }
            return Ok(handle);
        }
        preflight(self, count, bytes, budget, AT)?;
        let mut dependencies = Vec::new();
        dependencies
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for handle in question.handles().chain(authorities) {
            budget.work(1, AT)?;
            dependencies.push(self.state.index(self.checked(handle, budget)?, budget)?);
        }
        let source = self.state.index(question.context.logical_id(), budget)?;
        let stored_key: StoredKey = Arc::clone(&key).into();
        let (intern_position, _) = self.state.intern.prepare_insert_key(
            &stored_key,
            self.state.journal.is_some(),
            budget,
            AT,
        )?;
        let serial = self
            .token
            .identities
            .reserve(VertexKind::AnonymousLemma, 1, AT)?;
        let id = LogicalId {
            kind: VertexKind::AnonymousLemma,
            serial,
        };
        let index_position = self.state.prepare_index_insert(id, budget)?;
        let (count_position, next_count) = self
            .state
            .prepare_retain(VertexKind::AnonymousLemma, budget)?;
        self.state.record(Undo::Vertex {
            id,
            key: Some(Arc::clone(&key).into()),
            policy: None,
        })?;
        let citation = EdgeIndex::new(self.state.graph.edge_count() + dependencies.len());
        let index =
            self.state
                .graph
                .add_node(Vertex::AnonymousLemma(Box::new(AnonymousLemma::LcJoint(
                    Box::new(LcJointLemma {
                        key: Arc::clone(&key),
                        question: Box::new(question),
                        forms,
                        direction: relation.direction,
                        relation: Box::new(relation),
                        citation,
                        bytes,
                    }),
                ))));
        for (slot, target) in (0..slots).zip(dependencies) {
            self.state.graph.add_edge(
                index,
                target,
                if slot == 0 {
                    Edge::InContext
                } else {
                    Edge::Input(slot)
                },
            );
        }
        self.state
            .graph
            .add_edge(source, index, Edge::CheckedEvidence);
        self.state
            .indices
            .insert_prepared(index_position, id, index);
        self.state
            .intern
            .insert_prepared_key(intern_position, key.into(), id, &self.token);
        self.state
            .retain_prepared(VertexKind::AnonymousLemma, count_position, next_count);
        self.state.payload = self.state.payload.saturating_add(bytes);
        self.state.judgment_bytes = self.state.judgment_bytes.saturating_add(bytes);
        self.state.judgment_count += 1;
        Ok(self.handle(id))
    }
}

/// Count retained form records and their nested arrays after the checked copy.
fn forms_bytes(forms: &[Form]) -> u64 {
    let mut bytes = (forms.len() as u64).saturating_mul(size_of::<Form>() as u64);
    for form in forms {
        bytes = bytes.saturating_add(match form {
            Form::Leaf {
                premise,
                variables,
                constraints,
                ..
            } => {
                premise.capacity() as u64
                    + ((variables.capacity() + constraints.capacity()) as u64).saturating_mul(4)
            }
            Form::Restriction { .. } => 0,
            Form::ChangeOfCoordinates {
                forward, reverse, ..
            } => ((forward.capacity() + reverse.capacity()) as u64).saturating_mul(4),
            Form::CoveredUnion { children, .. } => (children.capacity() as u64).saturating_mul(4),
            Form::Join {
                omitted,
                residuals,
                shared,
                ..
            } => {
                ((omitted.capacity() + residuals.capacity()) as u64).saturating_mul(4)
                    + (shared.capacity() as u64).saturating_mul(8)
            }
        });
    }
    bytes
}

/// Reserve graph, edge, payload and judgment bounds before atomic publication.
pub(super) fn preflight(
    cas: &Cas,
    count: usize,
    bytes: u64,
    budget: &mut Budget,
    at: Location,
) -> Result<(), Fault> {
    let nodes = size(cas.state.graph.node_count(), at)?.saturating_add(1);
    let edges = size(cas.state.graph.edge_count(), at)?
        .saturating_add(count as u64)
        .saturating_add(1);
    cas.judgment_reservation(cas.state.judgment_bytes.saturating_add(bytes), budget, at)?;
    for (kind, amount) in [
        (BudgetKind::Vertices, nodes),
        (BudgetKind::StagedVertices, nodes),
        (BudgetKind::Edges, edges),
        (BudgetKind::StagedEdges, edges),
        (
            BudgetKind::PayloadBytes,
            cas.state.payload.saturating_add(bytes),
        ),
        (
            BudgetKind::OutputBytes,
            cas.state.judgment_bytes.saturating_add(bytes),
        ),
    ] {
        storage_check(&cas.limits, budget, kind, amount, at)?;
    }
    if nodes >= u64::from(u32::MAX) || edges >= u64::from(u32::MAX) {
        return Err(Fault::capacity(BudgetKind::Vertices, at));
    }
    Ok(())
}

/// Wrong graph kind or missing checked citation.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Reference, AT)
}
