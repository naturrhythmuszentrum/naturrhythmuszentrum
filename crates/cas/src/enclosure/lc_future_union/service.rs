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
    pub(super) fn borrowed(&self) -> wire::ExpectedInventory<'_> {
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

/// One typed bridge record supplied for checked inventory construction.
#[derive(Clone, Debug)]
pub struct UnionBridgeEvidence<'a> {
    /// Child position in the independently expected ordered inventory.
    pub child: u32,
    /// Complete original-to-child claim.
    pub claim: crate::wire_build::UnionBridgeClaim,
    /// Canonical checked direction transcript.
    pub transcript: &'a [u8],
    /// Store-owned objects and proof roots in transcript key order.
    pub paths: &'a [Handle],
}

/// Borrowed producer evidence for a new checked union inventory.
/// The complete expected request is supplied separately from these proof records.
#[derive(Clone, Copy, Debug)]
pub struct UnionConstructionRequest<'a> {
    /// Complete independently expected union claim.
    pub expected: &'a ExpectedUnionRequest,
    /// Checked child judgments in expected order.
    pub children: &'a [Handle],
    /// Source certificate bindings for every original branch.
    pub root_bindings: &'a [super::dependencies::RootBranchBinding<'a>],
    /// Typed checked bridge evidence in future-leaf order.
    pub bridges: &'a [UnionBridgeEvidence<'a>],
    /// Complete mathematical cover in parent-before-child order.
    pub cover: &'a [super::cover::Node],
    /// Checked cover theorems cited by the cover.
    pub cover_authorities: &'a [&'a crate::proof_model::VerifiedWitness],
    /// Checked selector facts in future-leaf order.
    pub selector_facts: &'a [&'a crate::proof_model::VerifiedWitness],
}

impl Cas {
    /// Construct a checked portable union from typed original and child evidence.
    ///
    /// # Errors
    /// Refuses foreign handles, changed claims, unsupported proofs, and exhausted limits.
    #[expect(
        clippy::too_many_lines,
        reason = "charged typed evidence conversion remains one path"
    )]
    pub fn construct_lc_future_union(
        &mut self,
        request: &UnionConstructionRequest<'_>,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        let count = [
            request.children.len(),
            request.bridges.len(),
            request.cover.len(),
            request.cover_authorities.len(),
            request.selector_facts.len(),
            request.root_bindings.len(),
        ]
        .into_iter()
        .try_fold(1_u64, |sum, len| sum.checked_add(len as u64))
        .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        // The existing inventory tariff charges each requested record and edge
        // before conversion; transcript bytes use their existing byte debit.
        budget.check(BudgetKind::StagedVertices, count, AT)?;
        budget.work(count, AT)?;
        let path_count = request
            .bridges
            .iter()
            .try_fold(0_u64, |sum, bridge| {
                sum.checked_add(bridge.paths.len() as u64)
            })
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        let visits = count
            .checked_add(path_count)
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        budget.check(BudgetKind::StagedVertices, visits, AT)?;
        budget.work(path_count, AT)?;
        let transcript_bytes = request
            .bridges
            .iter()
            .try_fold(0_u64, |sum, bridge| {
                sum.checked_add(bridge.transcript.len() as u64)
            })
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        let staged = request
            .expected
            .heap_bytes()
            .checked_mul(2)
            .and_then(|bytes| bytes.checked_add(transcript_bytes))
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, staged, AT)?;
        budget.work(transcript_bytes, AT)?;
        let scope = lc_future_ray::request_scope(&request.expected.sources, budget)?;
        let bindings = super::dependencies::encode_root_bindings(request.root_bindings, budget)?;
        let path_bytes = path_count
            .checked_mul(std::mem::size_of::<crate::LogicalId>() as u64)
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        let staged = staged
            .checked_add(scope.len() as u64)
            .and_then(|bytes| bytes.checked_add(bindings.len() as u64))
            .and_then(|bytes| bytes.checked_add(path_bytes))
            .and_then(|bytes| {
                bytes.checked_add(
                    (request.children.len() as u64)
                        .saturating_mul(std::mem::size_of::<crate::LogicalId>() as u64),
                )
            })
            .and_then(|bytes| {
                bytes.checked_add((request.bridges.len() as u64).saturating_mul(
                    std::mem::size_of::<crate::wire_build::UnionBridgeClosure>() as u64,
                ))
            })
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, staged, AT)?;
        if request.bridges.len() != request.expected.bridges.len() {
            return Err(Fault::invalid(InvalidCode::UnsupportedCertificate, AT));
        }
        let claim_items = request
            .bridges
            .iter()
            .try_fold(0_u64, |sum, bridge| {
                let claim = &bridge.claim;
                let items = [
                    claim.roles.len(),
                    claim.occurrences.len(),
                    claim.leaf_guards.len(),
                    claim.restrictions.len(),
                    claim.coordinates.observations.len(),
                ]
                .into_iter()
                .try_fold(1_u64, |items, len| items.checked_add(len as u64))?;
                sum.checked_add(items)
            })
            .ok_or_else(|| Fault::invalid(InvalidCode::UnsupportedCertificate, AT))?;
        budget.work(claim_items, AT)?;
        if request
            .bridges
            .iter()
            .zip(&request.expected.bridges)
            .any(|(bridge, expected)| bridge.claim != *expected)
        {
            return Err(Fault::invalid(InvalidCode::UnsupportedCertificate, AT));
        }
        let mut children = Vec::new();
        children
            .try_reserve_exact(request.children.len())
            .map_err(|_| Fault::allocation(AT))?;
        for child in request.children {
            self.checked_future_ray_from_handle(child, budget)?;
            children.push(child.logical_id());
        }
        let root = Arc::new(crate::wire_build::UnionRootClosure {
            question: request.expected.question.clone(),
            scope,
            bindings,
            children,
        });
        let mut bridges = Vec::new();
        bridges
            .try_reserve_exact(request.bridges.len())
            .map_err(|_| Fault::allocation(AT))?;
        for bridge in request.bridges {
            let mut paths = Vec::new();
            paths
                .try_reserve_exact(bridge.paths.len())
                .map_err(|_| Fault::allocation(AT))?;
            for path in bridge.paths {
                self.checked(path, budget)?;
                paths.push(path.logical_id());
            }
            bridges.push(crate::wire_build::UnionBridgeClosure {
                root: Arc::clone(&root),
                child: bridge.child,
                claim: bridge.claim.clone(),
                transcript: {
                    let mut transcript = Vec::new();
                    transcript
                        .try_reserve_exact(bridge.transcript.len())
                        .map_err(|_| Fault::allocation(AT))?;
                    transcript.extend_from_slice(bridge.transcript);
                    transcript
                },
                paths,
            });
        }
        let candidate = wire::CandidateInventory {
            root: (*root).clone(),
            bridges: &bridges,
            nodes: request.cover,
            cover_authorities: request.cover_authorities,
            selector_facts: request.selector_facts,
            expected: request.expected.borrowed(),
        };
        let bytes = wire::encode_inventory(self, &candidate, budget)?;
        self.check_lc_future_union(request.expected, &bytes, budget)
    }

    /// Check the canonical candidate before publishing a graph-owned inventory.
    pub(crate) fn construct_lc_future_union_candidate(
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
            let wire::ReplayedInventory {
                children,
                bridges,
                nodes,
                checked,
            } = checked;
            drop(nodes);
            drop(checked);
            let handle =
                cas.retain_lc_future_union(expected.clone(), bytes, &children, &bridges, budget)?;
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
