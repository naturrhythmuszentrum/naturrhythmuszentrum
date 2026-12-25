// SPDX-License-Identifier: AGPL-3.0-only
//! Durable graph claim for one checked original-to-future-fibre implication.

use super::lc_future_ray::CheckedFutureRay;
use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_fibre_map::relation::Relation;
use crate::enclosure::lc_joint::Question;
use crate::graph::{Handle, NodeIndex, StoredKey, size};
use crate::{Fault, InvalidCode, Location};
use std::mem::size_of;
use std::sync::Arc;

/// Resource and reference-fault owner for bridge judgment publication.
const AT: Location = Location::new("LC future fibre map publication");

/// Independently expected root and the exact checked relation it reaches.
#[derive(Clone, Debug)]
pub(crate) struct LcFutureFibreMapLemma {
    /// Canonical kind-qualified proposal key.
    pub(super) key: Arc<[u8]>,
    /// Exact graph question received outside the child proposal.
    question: Box<Question>,
    /// One tagged, checked whole-domain map direction and both fibre graphs.
    relation: Box<Relation>,
    /// Retained authenticated child ray.
    child: Handle,
    /// Dependency edge to the checked child ray.
    child_edge: EdgeIndex<u32>,
    /// Checked evidence edge from the original context.
    citation: EdgeIndex<u32>,
    /// Charged direct residence including nested relation vectors.
    pub(super) bytes: u64,
}

impl Cas {
    /// Judgment bytes already resident before a bridge publication control.
    #[cfg(test)]
    pub(crate) const fn lc_future_fibre_map_prior_bytes(&self) -> u64 {
        self.state.judgment_bytes
    }

    /// Authenticate one graph-owned bridge claim and its checked evidence edge.
    pub(crate) fn lc_future_fibre_map_claim(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<(&Question, &Relation), Fault> {
        let (question, relation, _) = self.lc_future_fibre_map_attachment(handle, budget)?;
        Ok((question, relation))
    }

    /// Authenticate a bridge together with its exact checked child reference.
    pub(crate) fn lc_future_fibre_map_attachment(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<(&Question, &Relation, &Handle), Fault> {
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureFibreMap(node) = node.as_ref() else {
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
        let child = self
            .state
            .index(self.checked(&node.child, budget)?, budget)?;
        if self.state.graph.edge_endpoints(node.child_edge) != Some((target, child))
            || !matches!(
                self.state.graph.edge_weight(node.child_edge),
                Some(Edge::Input(_))
            )
        {
            return Err(invalid());
        }
        let (context, _, _, _) = self.checked_future_ray_handle(&node.child, budget)?;
        if context != &node.question.context {
            return Err(invalid());
        }
        Ok((&node.question, &node.relation, &node.child))
    }

    /// Borrow the canonical proposal only after authenticating its graph edge.
    pub(crate) fn lc_future_fibre_map_wire(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<&[u8], Fault> {
        self.lc_future_fibre_map_claim(handle, budget)?;
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureFibreMap(node) = node.as_ref() else {
            return Err(invalid());
        };
        Ok(&node.key[2..])
    }

    /// Retained residence of the selected immutable bridge judgment.
    #[cfg(test)]
    pub(crate) fn lc_future_fibre_map_bytes(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<u64, Fault> {
        self.lc_future_fibre_map_claim(handle, budget)?;
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureFibreMap(node) = node.as_ref() else {
            return Err(invalid());
        };
        Ok(node.bytes)
    }

    /// Atomically retain an already checked whole-domain relation.
    #[expect(
        clippy::too_many_lines,
        reason = "one preflight and append preserve the graph owner boundary"
    )]
    pub(crate) fn retain_lc_future_fibre_map(
        &mut self,
        question: Question,
        relation: Relation,
        child: &CheckedFutureRay,
        authorities: &[Handle],
        wire: &[u8],
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        let (child_context, _, _, _) = self.checked_future_ray(child, budget)?;
        if child_context != &question.context {
            return Err(invalid());
        }
        let question_work =
            crate::enclosure::lc_future_fibre_map::relation::question_work_handles(&question, AT)?;
        let question_count =
            usize::try_from(question_work).map_err(|_| Fault::capacity(BudgetKind::Edges, AT))?;
        let count = question_count
            .checked_add(relation.max_handle_count()?)
            .and_then(|n| n.checked_add(authorities.len()))
            .and_then(|n| n.checked_add(1))
            .ok_or_else(invalid)?;
        let slots = u32::try_from(count).map_err(|_| Fault::capacity(BudgetKind::Edges, AT))?;
        let key_bytes = (wire.len() as u64).saturating_add(2);
        let relation_bytes = relation.retained_bytes(budget)?;
        let bytes = size_of::<AnonymousLemma>() as u64
            + size_of::<LcFutureFibreMapLemma>() as u64
            + size_of::<Question>() as u64
            + question.heap_bytes()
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
        let work = question_work
            .checked_add(relation.work_slots()?)
            .and_then(|value| value.checked_add(u64::try_from(authorities.len()).ok()?))
            .and_then(|value| value.checked_add(u64::try_from(wire.len()).ok()?))
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        budget.work(work, AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(wire.len().saturating_add(2))
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(9);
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
            let (existing, checked) = self.lc_future_fibre_map_claim(&handle, budget)?;
            let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
                return Err(invalid());
            };
            let AnonymousLemma::LcFutureFibreMap(node) = node.as_ref() else {
                return Err(invalid());
            };
            if existing != &question || checked != &relation || node.child != *child.handle() {
                return Err(invalid());
            }
            return Ok(handle);
        }
        super::lc_joint::preflight(self, count, bytes, budget, AT)?;
        let mut dependencies = Vec::new();
        dependencies
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for handle in question.handles().chain(authorities) {
            budget.work(1, AT)?;
            dependencies.push(self.state.index(self.checked(handle, budget)?, budget)?);
        }
        relation.visit_handles(|handle| {
            budget.work(1, AT)?;
            dependencies.push(self.state.index(self.checked(handle, budget)?, budget)?);
            Ok(())
        })?;
        budget.work(1, AT)?;
        dependencies.push(
            self.state
                .index(self.checked(child.handle(), budget)?, budget)?,
        );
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
        let child_edge = EdgeIndex::new(self.state.graph.edge_count() + dependencies.len() - 1);
        let index = self.state.graph.add_node(Vertex::AnonymousLemma(Box::new(
            AnonymousLemma::LcFutureFibreMap(Box::new(LcFutureFibreMapLemma {
                key: Arc::clone(&key),
                question: Box::new(question),
                relation: Box::new(relation),
                child: child.handle().clone(),
                child_edge,
                citation,
                bytes,
            })),
        )));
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

/// Wrong graph kind or missing checked citation.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Reference, AT)
}
