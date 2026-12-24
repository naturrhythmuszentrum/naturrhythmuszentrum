// SPDX-License-Identifier: AGPL-3.0-only
//! Checked original-union inventory and its graph-owned portable receipt.

use super::{AT, wire};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_ray::{self, FutureRayRequest};
use crate::enclosure::lc_joint::Question;
use crate::{Cas, Fault, Handle, InvalidCode, Rational};
use std::sync::Arc;

/// Complete independently supplied mathematical inventory claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ExpectedUnionRequest {
    /// Complete original question in declaration order.
    pub question: Question,
    /// Independently expected original source request.
    pub sources: FutureRayRequest,
    /// Guarded original domain.
    pub domain: Handle,
    /// Optional original rest predicate.
    pub rest: Option<Handle>,
    /// Original Integer selector coordinate.
    pub selector: Handle,
    /// Ordered complete child requests.
    pub children: Vec<FutureRayRequest>,
    /// Ordered typed original-to-child map claims.
    pub bridges: Vec<crate::wire_build::UnionBridgeClaim>,
    /// Expected selector values in leaf order.
    pub values: Vec<Rational>,
    /// Original and child branch positions in leaf order.
    pub branches: Vec<[u32; 2]>,
    /// First requested original time.
    pub start: PiAffine,
}

impl ExpectedUnionRequest {
    /// Heap retained by a cloned complete claim, including exact number limbs.
    pub(crate) fn heap_bytes(&self) -> u64 {
        use std::mem::size_of;
        let question = [
            self.question.variables.len(),
            self.question.constraints.len(),
            self.question.predicates.len(),
            self.question.denominators.len(),
            self.question.queries.len(),
        ]
        .into_iter()
        .fold(0_u64, |sum, len| {
            sum.saturating_add((len as u64).saturating_mul(size_of::<Handle>() as u64))
        });
        let children = (self.children.len() as u64)
            .saturating_mul(size_of::<FutureRayRequest>() as u64)
            .saturating_add(self.children.iter().fold(0_u64, |sum, child| {
                sum.saturating_add(lc_future_ray::request_heap_storage(child))
            }));
        let bridges = (self.bridges.len() as u64)
            .saturating_mul(size_of::<crate::wire_build::UnionBridgeClaim>() as u64)
            .saturating_add(self.bridges.iter().fold(0_u64, |sum, bridge| {
                sum.saturating_add(
                    (bridge.roles.len() as u64).saturating_mul(size_of::<u32>() as u64),
                )
                .saturating_add(
                    (bridge.occurrences.len() as u64).saturating_mul(size_of::<[u32; 2]>() as u64),
                )
                .saturating_add(
                    (bridge.leaf_guards.len() as u64).saturating_mul(size_of::<[u32; 2]>() as u64),
                )
                .saturating_add((bridge.restrictions.len() as u64).saturating_mul(size_of::<
                    crate::wire_build::UnionInitialRestriction,
                >(
                )
                    as u64))
                .saturating_add(
                    (bridge.coordinates.observations.len() as u64).saturating_mul(size_of::<
                        crate::wire_build::UnionBridgeObservation,
                    >(
                    )
                        as u64),
                )
                .saturating_add(lc_future_ray::rational_storage(&bridge.start.base))
                .saturating_add(lc_future_ray::rational_storage(&bridge.start.pi))
            }));
        question
            .saturating_add(lc_future_ray::request_heap_storage(&self.sources))
            .saturating_add(children)
            .saturating_add(bridges)
            .saturating_add((self.values.len() as u64).saturating_mul(size_of::<Rational>() as u64))
            .saturating_add(self.values.iter().fold(0_u64, |sum, value| {
                sum.saturating_add(lc_future_ray::rational_storage(value))
            }))
            .saturating_add(
                (self.branches.len() as u64).saturating_mul(size_of::<[u32; 2]>() as u64),
            )
            .saturating_add(lc_future_ray::rational_storage(&self.start.base))
            .saturating_add(lc_future_ray::rational_storage(&self.start.pi))
    }
    /// Borrow the single canonical inventory decoder's expected fields.
    fn borrowed(&self) -> wire::ExpectedInventory<'_> {
        wire::ExpectedInventory {
            question: &self.question,
            sources: &self.sources,
            domain: &self.domain,
            rest: self.rest.as_ref(),
            selector: &self.selector,
            children: &self.children,
            bridges: &self.bridges,
            values: &self.values,
            branches: &self.branches,
            start: &self.start,
        }
    }
}

/// Store-qualified checked union inventory.
#[derive(Clone, Debug)]
pub struct Receipt {
    /// Graph-owned checked judgment.
    judgment: Handle,
    /// Store identity guard for direct same-store access.
    owner: Arc<()>,
}

impl Receipt {
    /// Borrow the generation-qualified judgment handle.
    #[must_use]
    pub const fn judgment(&self) -> &Handle {
        &self.judgment
    }

    /// Authenticate and borrow the complete checked claim.
    ///
    /// # Errors
    /// Refuses a foreign receipt or an invalid graph judgment.
    pub fn claim<'a>(
        &self,
        cas: &'a Cas,
        budget: &mut Budget,
    ) -> Result<&'a ExpectedUnionRequest, Fault> {
        if !Arc::ptr_eq(&self.owner, &cas.memo_owner) {
            return Err(Fault::invalid(InvalidCode::ForeignHandle, AT));
        }
        cas.lc_future_union_claim(&self.judgment, budget)
    }

    /// Export the canonical portable dependency and inventory transcript.
    ///
    /// # Errors
    /// Refuses a foreign receipt or an exhausted byte or work limit.
    pub fn certificate(&self, cas: &Cas, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
        self.claim(cas, budget)?;
        let bytes = cas.lc_future_union_wire(&self.judgment, budget)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes.len() as u64, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes.len() as u64, AT)?;
        budget.work(bytes.len() as u64 + 1, AT)?;
        let mut copy = Vec::new();
        copy.try_reserve_exact(bytes.len())
            .map_err(|_| Fault::allocation(AT))?;
        copy.extend_from_slice(bytes);
        Ok(copy)
    }
}

impl Cas {
    /// Check the canonical candidate before publishing a graph-owned inventory.
    pub(crate) fn construct_lc_future_union(
        &mut self,
        candidate: &wire::CandidateInventory<'_>,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        let bytes = wire::encode_inventory(self, candidate, budget)?;
        let expected = ExpectedUnionRequest::from(candidate.expected);
        self.check_lc_future_union(&expected, &bytes, budget)
    }

    /// Export the canonical portable inventory from a checked receipt.
    ///
    /// # Errors
    /// Refuses a foreign receipt or a resource limit exceeded by export.
    pub fn export_lc_future_union(
        &self,
        receipt: &Receipt,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, Fault> {
        receipt.certificate(self, budget)
    }

    /// Replay one union against a separate complete expected request.
    ///
    /// # Errors
    /// Refuses altered claims, malformed wire, foreign handles, and exhausted limits.
    pub fn check_lc_future_union(
        &mut self,
        expected: &ExpectedUnionRequest,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        self.transaction(budget, |cas, budget| {
            let checked = wire::replay_inventory(cas, &expected.borrowed(), bytes, budget)?;
            let publication = Self::lc_future_union_publication_bytes(
                expected,
                bytes.len(),
                checked.children.len(),
                checked.bridges.len(),
            );
            budget.check(BudgetKind::StagedPayloadBytes, publication, AT)?;
            budget.check(
                BudgetKind::OutputBytes,
                cas.lc_future_union_output_bytes(publication),
                AT,
            )?;
            let handle = cas.retain_lc_future_union(
                expected.clone(),
                bytes,
                &checked.children,
                &checked.bridges,
                budget,
            )?;
            Ok(Receipt {
                judgment: handle,
                owner: Arc::clone(&cas.memo_owner),
            })
        })
    }
}

impl<'a> From<wire::ExpectedInventory<'a>> for ExpectedUnionRequest {
    fn from(value: wire::ExpectedInventory<'a>) -> Self {
        Self {
            question: value.question.clone(),
            sources: value.sources.clone(),
            domain: value.domain.clone(),
            rest: value.rest.cloned(),
            selector: value.selector.clone(),
            children: value.children.to_vec(),
            bridges: value.bridges.to_vec(),
            values: value.values.to_vec(),
            branches: value.branches.to_vec(),
            start: value.start.clone(),
        }
    }
}

#[cfg(test)]
mod tests {
    /// The closed union inventory is visible in the executable schema register.
    #[test]
    fn lc_future_union_closed_schema_is_registered() {
        assert!(crate::enclosure::ENCLOSURE_SCHEMAS.iter().any(|schema| {
            schema.name == "lc-future-union"
                && schema.version == 1
                && schema.label == "thm:cas:lc-future-union"
        }));
    }
}
