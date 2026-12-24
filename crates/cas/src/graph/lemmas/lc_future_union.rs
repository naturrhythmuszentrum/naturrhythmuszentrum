// SPDX-License-Identifier: AGPL-3.0-only
//! Durable checked inventory for one complete original future union.

use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_union::ExpectedUnionRequest;
use crate::graph::{CheckedFutureRay, Handle, StoredKey, size};
use crate::{Fault, InvalidCode, Location};
use std::mem::size_of;
use std::sync::Arc;

/// Resource and reference fault owner for a checked union.
const AT: Location = Location::new("LC future union publication");

/// Checked claim, canonical wire and direct dependency edges.
#[derive(Clone, Debug)]
pub(crate) struct LcFutureUnionLemma {
    /// Kind-qualified canonical retained receipt bytes.
    pub(super) key: Arc<[u8]>,
    /// Complete independently compared mathematical request.
    claim: Box<ExpectedUnionRequest>,
    /// Authenticated child ray dependencies.
    children: Vec<Handle>,
    /// Authenticated leaf bridge dependencies.
    bridges: Vec<Handle>,
    /// Checked evidence edge from the original context.
    citation: EdgeIndex<u32>,
    /// Charged direct residence.
    pub(super) bytes: u64,
}

impl Cas {
    /// Full direct residence of one retained checked union judgment.
    pub(crate) fn lc_future_union_publication_bytes(
        claim: &ExpectedUnionRequest,
        wire_len: usize,
        child_count: usize,
        bridge_count: usize,
    ) -> u64 {
        let count = child_count.saturating_add(bridge_count).saturating_add(1);
        (size_of::<AnonymousLemma>() as u64)
            .saturating_add(size_of::<LcFutureUnionLemma>() as u64)
            .saturating_add(size_of::<ExpectedUnionRequest>() as u64)
            .saturating_add(claim.heap_bytes())
            .saturating_add((wire_len as u64).saturating_mul(2))
            .saturating_add((count as u64).saturating_mul(size_of::<Handle>() as u64))
            .saturating_add(2)
    }

    /// Output residence including judgments already present before publication.
    pub(crate) const fn lc_future_union_output_bytes(&self, publication: u64) -> u64 {
        self.state.judgment_bytes.saturating_add(publication)
    }
    /// Authenticate the retained context and dependency edges before borrowing its claim.
    pub(crate) fn lc_future_union_claim(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<&ExpectedUnionRequest, Fault> {
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureUnion(node) = node.as_ref() else {
            return Err(invalid());
        };
        let source = self
            .state
            .index(self.checked(&node.claim.question.context, budget)?, budget)?;
        let target = self.state.index(id, budget)?;
        if self.state.graph.edge_endpoints(node.citation) != Some((source, target))
            || !matches!(
                self.state.graph.edge_weight(node.citation),
                Some(Edge::CheckedEvidence)
            )
        {
            return Err(invalid());
        }
        let edge_start = node
            .citation
            .index()
            .checked_sub(node.children.len().saturating_add(node.bridges.len()))
            .ok_or_else(invalid)?;
        for (slot, dependency) in node.children.iter().chain(&node.bridges).enumerate() {
            let dependency_index = self
                .state
                .index(self.checked(dependency, budget)?, budget)?;
            let edge = EdgeIndex::new(edge_start + slot);
            let expected_slot = u32::try_from(slot + 1).map_err(|_| invalid())?;
            if self.state.graph.edge_endpoints(edge) != Some((target, dependency_index))
                || !matches!(
                    self.state.graph.edge_weight(edge),
                    Some(Edge::Input(value)) if *value == expected_slot
                )
            {
                return Err(invalid());
            }
        }
        Ok(&node.claim)
    }

    /// Borrow the canonical portable transcript only after graph authentication.
    pub(crate) fn lc_future_union_wire(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<&[u8], Fault> {
        self.lc_future_union_claim(handle, budget)?;
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureUnion(node) = node.as_ref() else {
            return Err(invalid());
        };
        Ok(&node.key[2..])
    }

    /// Retain the checked inventory and all direct ray and map dependencies.
    #[expect(
        clippy::too_many_lines,
        reason = "one preflight and append preserve the graph owner boundary"
    )]
    pub(crate) fn retain_lc_future_union(
        &mut self,
        claim: ExpectedUnionRequest,
        wire: &[u8],
        children: &[CheckedFutureRay],
        bridges: &[Handle],
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        let count = children
            .len()
            .checked_add(bridges.len())
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| Fault::capacity(BudgetKind::Edges, AT))?;
        let slots = u32::try_from(count).map_err(|_| Fault::capacity(BudgetKind::Edges, AT))?;
        let bytes = Self::lc_future_union_publication_bytes(
            &claim,
            wire.len(),
            children.len(),
            bridges.len(),
        );
        self.judgment_reservation(self.state.judgment_bytes, budget, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.work(bytes.saturating_add(count as u64), AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(wire.len().saturating_add(2))
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(12);
        // The canonical wire is a conservative evidence-specific key. A
        // proof-independent claim key could merge equivalent inventories, but
        // would need a separate encoder for every typed union field.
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
            if self.lc_future_union_claim(&handle, budget)? != &claim {
                return Err(invalid());
            }
            return Ok(handle);
        }
        super::lc_joint::preflight(self, count, bytes, budget, AT)?;
        let mut targets = Vec::new();
        targets
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        let context_index = self
            .state
            .index(self.checked(&claim.question.context, budget)?, budget)?;
        targets.push(context_index);
        let mut child_handles = Vec::new();
        child_handles
            .try_reserve_exact(children.len())
            .map_err(|_| Fault::allocation(AT))?;
        for child in children {
            self.checked_future_ray(child, budget)?;
            child_handles.push(child.handle().clone());
            targets.push(
                self.state
                    .index(self.checked(child.handle(), budget)?, budget)?,
            );
        }
        for bridge in bridges {
            self.lc_future_fibre_map_claim(bridge, budget)?;
            targets.push(self.state.index(self.checked(bridge, budget)?, budget)?);
        }
        let mut bridge_handles = Vec::new();
        bridge_handles
            .try_reserve_exact(bridges.len())
            .map_err(|_| Fault::allocation(AT))?;
        bridge_handles.extend_from_slice(bridges);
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
        let citation = EdgeIndex::new(self.state.graph.edge_count() + count);
        let index = self.state.graph.add_node(Vertex::AnonymousLemma(Box::new(
            AnonymousLemma::LcFutureUnion(Box::new(LcFutureUnionLemma {
                key: Arc::clone(&key),
                claim: Box::new(claim),
                children: child_handles,
                bridges: bridge_handles,
                citation,
                bytes,
            })),
        )));
        for (slot, target) in (0..slots).zip(targets) {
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
            .add_edge(context_index, index, Edge::CheckedEvidence);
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

/// Wrong graph kind, edge or context is not a checked union.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Reference, AT)
}
