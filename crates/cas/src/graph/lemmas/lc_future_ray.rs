// SPDX-License-Identifier: AGPL-3.0-only
//! One immutable checked future ray owned by the anonymous-lemma graph.

use super::{AnonymousLemma, Cas, Edge, EdgeIndex, LogicalId, Undo, Vertex, VertexKind};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_ray::{
    self, FutureRayProposal, FutureRayReceipt, FutureRayRequest,
};
use crate::graph::{Handle, StoredKey, size};
use crate::{Fault, InvalidCode, Location};
use std::mem::size_of;
use std::sync::Arc;

/// Resource and reference-fault owner for checked child retention.
const AT: Location = Location::new("LC checked future ray");

/// A checked ray claim with one graph-owned copy of its original receipt.
#[derive(Clone, Debug)]
pub(crate) struct LcFutureRayLemma {
    /// Kind-qualified canonical claim key.
    pub(super) key: Arc<[u8]>,
    /// Independently authenticated original context.
    context: Handle,
    /// Complete checked original and theorem result, moved into graph ownership.
    receipt: FutureRayReceipt,
    /// Checked context citation.
    citation: EdgeIndex<u32>,
    /// Direct graph residence, including the moved receipt's buffers once.
    pub(super) bytes: u64,
}

/// A generation-qualified reference to one graph-owned checked ray.
#[derive(Clone, Debug)]
pub(crate) struct CheckedFutureRay {
    /// The graph's checked judgment node.
    handle: Handle,
    /// Store identity; a copied graph cannot authenticate this reference.
    owner: Arc<()>,
}

impl CheckedFutureRay {
    /// The authenticated graph node cited by a bridge dependency.
    pub(crate) const fn handle(&self) -> &Handle {
        &self.handle
    }
}

impl Cas {
    /// Recover a store-qualified child reference only after its graph edges check.
    pub(crate) fn checked_future_ray_from_handle(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<CheckedFutureRay, Fault> {
        self.checked_future_ray_handle(handle, budget)?;
        Ok(CheckedFutureRay {
            handle: handle.clone(),
            owner: Arc::clone(&self.memo_owner),
        })
    }

    /// Export the retained child artifact through an authenticated graph handle.
    pub(crate) fn checked_future_ray_certificate_handle(
        &self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<lc_future_ray::FutureRayCertificate, Fault> {
        self.checked_future_ray_handle(handle, budget)?;
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureRay(node) = node.as_ref() else {
            return Err(invalid());
        };
        node.receipt.certificate(self, budget)
    }

    /// Export the retained child artifact for independent receiving-store replay.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "receiving-store replay supplies the exported child artifact"
        )
    )]
    pub(crate) fn checked_future_ray_certificate(
        &self,
        checked: &CheckedFutureRay,
        budget: &mut Budget,
    ) -> Result<lc_future_ray::FutureRayCertificate, Fault> {
        self.checked_future_ray(checked, budget)?;
        let id = self.checked(checked.handle(), budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureRay(node) = node.as_ref() else {
            return Err(invalid());
        };
        node.receipt.export_checked(self, budget)
    }

    /// Borrow an immutable checked ray after authenticating its graph kind and context edge.
    pub(crate) fn checked_future_ray<'a>(
        &'a self,
        checked: &CheckedFutureRay,
        budget: &mut Budget,
    ) -> Result<
        (
            &'a Handle,
            &'a FutureRayRequest,
            &'a FutureRayProposal,
            &'a [u8],
        ),
        Fault,
    > {
        budget.work(1, AT)?;
        if !Arc::ptr_eq(&checked.owner, &self.memo_owner) {
            return Err(invalid());
        }
        self.checked_future_ray_handle(&checked.handle, budget)
    }

    /// Authenticate a child reached through a retained graph dependency.
    pub(crate) fn checked_future_ray_handle<'a>(
        &'a self,
        handle: &Handle,
        budget: &mut Budget,
    ) -> Result<
        (
            &'a Handle,
            &'a FutureRayRequest,
            &'a FutureRayProposal,
            &'a [u8],
        ),
        Fault,
    > {
        let id = self.checked(handle, budget)?;
        let Vertex::AnonymousLemma(node) = self.state.node(id, budget)? else {
            return Err(invalid());
        };
        let AnonymousLemma::LcFutureRay(node) = node.as_ref() else {
            return Err(invalid());
        };
        let source = self
            .state
            .index(self.checked(&node.context, budget)?, budget)?;
        let target = self.state.index(id, budget)?;
        if self.state.graph.edge_endpoints(node.citation) != Some((source, target))
            || !matches!(
                self.state.graph.edge_weight(node.citation),
                Some(Edge::CheckedEvidence)
            )
        {
            return Err(invalid());
        }
        let (original, proposal) = node.receipt.checked_parts(self, budget)?;
        Ok((&node.context, original, proposal, &node.key))
    }

    /// Move an already checked ray into the graph with one independently cited context.
    /// # Errors
    /// Refuses foreign or stale inputs and preserves bounded Work and bytes on every outcome.
    #[expect(
        clippy::too_many_lines,
        reason = "one graph preflight and append preserve the owner boundary"
    )]
    pub(crate) fn retain_checked_future_ray(
        &mut self,
        receipt: FutureRayReceipt,
        context: &Handle,
        budget: &mut Budget,
    ) -> Result<CheckedFutureRay, Fault> {
        budget.work(1, AT)?;
        let context_id = self.checked(context, budget)?;
        self.state.context(context_id, budget)?;
        let (request, proposal) = receipt.checked_parts(self, budget)?;
        let claim = lc_future_ray::claim_key(self, context, request, proposal, budget)?;
        let key_bytes = claim.len().saturating_add(2);
        let shell = size_of::<AnonymousLemma>() as u64
            + size_of::<LcFutureRayLemma>() as u64
            + key_bytes as u64
            + 16;
        let bytes = shell.saturating_add(receipt.heap_bytes());
        self.judgment_reservation(self.state.judgment_bytes, budget, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            shell.saturating_add(key_bytes as u64),
            AT,
        )?;
        budget.work(shell.saturating_add(1), AT)?;
        let mut key = Vec::new();
        key.try_reserve_exact(key_bytes)
            .map_err(|_| Fault::allocation(AT))?;
        key.push(VertexKind::AnonymousLemma.tag());
        key.push(11);
        key.extend_from_slice(&claim);
        let key: Arc<[u8]> = key.into();
        let floor = size(key.len(), AT)?.saturating_add(1);
        if let Some(id) = self
            .state
            .intern
            .get(key.as_ref(), floor, budget, AT)?
            .copied()
        {
            let checked = CheckedFutureRay {
                handle: self.handle(id),
                owner: Arc::clone(&self.memo_owner),
            };
            let (old_context, old_request, old_proposal, old_key) =
                self.checked_future_ray(&checked, budget)?;
            if old_context != context
                || old_proposal != proposal
                || old_key != key.as_ref()
                || lc_future_ray::claim_key(self, context, old_request, old_proposal, budget)?
                    != claim
            {
                return Err(invalid());
            }
            return Ok(checked);
        }
        super::lc_joint::preflight(self, 1, bytes, budget, AT)?;
        let context_index = self.state.index(context_id, budget)?;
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
        let citation = EdgeIndex::new(self.state.graph.edge_count() + 1);
        let index = self.state.graph.add_node(Vertex::AnonymousLemma(Box::new(
            AnonymousLemma::LcFutureRay(Box::new(LcFutureRayLemma {
                key: Arc::clone(&key),
                context: context.clone(),
                receipt,
                citation,
                bytes,
            })),
        )));
        self.state
            .graph
            .add_edge(index, context_index, Edge::InContext);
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
        Ok(CheckedFutureRay {
            handle: self.handle(id),
            owner: Arc::clone(&self.memo_owner),
        })
    }
}

/// A wrong graph kind, owner, context or citation is not a checked ray.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Reference, AT)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
    use crate::enclosure::lc_future_ray::future_ray_test_request;
    use crate::graph::{Draft, Reference};
    use crate::model::Environment;

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

    fn budget() -> Result<Budget, Fault> {
        Budget::new(Limits::blind_cubic())
    }

    fn make_context(cas: &mut Cas) -> TestResult<Handle> {
        let header = cas
            .admit(
                &[Draft::Header(HeaderDraft::Core(Environment::default()))],
                &mut budget()?,
            )?
            .pop()
            .ok_or("header")?;
        let region = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("region")?;
        Ok(cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header),
                    admissible: Reference::Existing(region),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("context")?)
    }

    /// ´test:unit:lc-future-union-checked-growth-owner´
    #[test]
    fn checked_growth_uses_the_retained_child_and_final_ray() -> TestResult {
        use crate::enclosure::lc_affine_fibre::PiAffine;
        use crate::enclosure::lc_future_union::growth::check_outer_growth_tail;
        use crate::pi_bounds::PiBoundCertificate;

        let mut cas = Cas::new(Limits::blind_cubic())?;
        let context = make_context(&mut cas)?;
        let request = future_ray_test_request(&cas)?;
        let receipt = cas.construct_lc_future_ray(&request, &mut budget()?)?;
        let checked = cas.retain_checked_future_ray(receipt, &context, &mut budget()?)?;
        let pi = PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                crate::Rational::from_ratio(74, 375, &mut budget()?)?,
                crate::Rational::from_ratio(1, 239, &mut budget()?)?,
            ],
            lower: crate::Rational::from_ratio(128, 41, &mut budget()?)?,
            upper: crate::Rational::from_ratio(640, 203, &mut budget()?)?,
        }
        .check(&mut budget()?)?;
        let begin = PiAffine::rational(crate::Rational::from_ratio(10, 1, &mut budget()?)?);
        let mut measured = budget()?;
        let tail = check_outer_growth_tail(&cas, &request, &checked, &begin, &pi, &mut measured)?;
        assert_eq!(measured.usage().work, 13_954);
        assert_eq!(tail.begin(), &begin);
        assert_eq!(tail.child().handle(), checked.handle());
        crate::enclosure::lc_future_union::growth::check_tail_after_root(
            &tail,
            &PiAffine::rational(crate::Rational::one()),
            &pi,
            &mut budget()?,
        )?;
        assert!(
            crate::enclosure::lc_future_union::growth::check_tail_after_root(
                &tail,
                &PiAffine::rational(crate::Rational::from_ratio(11, 1, &mut budget()?)?),
                &pi,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        let mut one_below = Budget::new(Limits {
            work: 13_953,
            ..Limits::blind_cubic()
        })?;
        assert!(matches!(
            check_outer_growth_tail(&cas, &request, &checked, &begin, &pi, &mut one_below)
                .expect_err("one-below growth Work")
                .kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                limit: 13_953,
                needed: 13_954,
                ..
            }
        ));
        let before = PiAffine::rational(crate::Rational::from_ratio(-1, 1, &mut budget()?)?);
        assert!(
            crate::enclosure::lc_future_union::authenticated_ray_lines(
                &cas,
                std::slice::from_ref(&request),
                std::slice::from_ref(&checked),
                &before,
                &pi,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        assert!(
            check_outer_growth_tail(&cas, &request, &checked, &before, &pi, &mut budget()?)
                .is_err()
        );
        let foreign = Cas::new(Limits::blind_cubic())?;
        assert!(
            check_outer_growth_tail(&foreign, &request, &checked, &begin, &pi, &mut budget()?)
                .is_err()
        );
        Ok(())
    }

    /// ´test:unit:lc-future-ray-graph-owner-and-context´
    #[test]
    fn checked_ray_refuses_foreign_receipt_and_context() -> TestResult {
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let context = make_context(&mut cas)?;
        let request = future_ray_test_request(&cas)?;
        let receipt = cas.construct_lc_future_ray(&request, &mut budget()?)?;
        let checked = cas.retain_checked_future_ray(receipt.clone(), &context, &mut budget()?)?;
        let (cited, original, _, _) = cas.checked_future_ray(&checked, &mut budget()?)?;
        assert_eq!(cited, &context);
        assert_eq!(original, &request);
        let exported = cas.checked_future_ray_certificate(&checked, &mut budget()?)?;
        assert_eq!(
            exported.to_bytes(&mut budget()?)?,
            receipt
                .certificate(&cas, &mut budget()?)?
                .to_bytes(&mut budget()?)?
        );
        let mut foreign = Cas::new(Limits::blind_cubic())?;
        let foreign_context = make_context(&mut foreign)?;
        assert_eq!(
            cas.retain_checked_future_ray(receipt.clone(), &foreign_context, &mut budget()?)
                .expect_err("foreign context")
                .kind,
            crate::FaultKind::Invalid(InvalidCode::ForeignHandle)
        );
        assert_eq!(
            foreign
                .retain_checked_future_ray(receipt, &foreign_context, &mut budget()?)
                .expect_err("foreign receipt")
                .kind,
            crate::FaultKind::Invalid(InvalidCode::ForeignHandle)
        );
        assert!(
            foreign
                .checked_future_ray(&checked, &mut budget()?)
                .is_err()
        );
        let forged_owner = CheckedFutureRay {
            handle: checked.handle.clone(),
            owner: Arc::clone(&foreign.memo_owner),
        };
        assert_eq!(
            cas.checked_future_ray(&forged_owner, &mut budget()?)
                .expect_err("a live handle with a foreign owner must refuse")
                .kind,
            crate::FaultKind::Invalid(InvalidCode::Reference)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-ray-graph-work-and-storage´
    #[test]
    fn checked_ray_work_storage_and_intern_hit() -> TestResult {
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let context = make_context(&mut cas)?;
        let request = future_ray_test_request(&cas)?;
        let receipt = cas.construct_lc_future_ray(&request, &mut budget()?)?;
        let mut measured = budget()?;
        let checked = cas.retain_checked_future_ray(receipt, &context, &mut measured)?;
        let work = measured.usage().work;
        let bytes = cas.lc_future_fibre_map_prior_bytes();
        assert_eq!(work, 10_760);
        assert_eq!(bytes, 12_448);
        let separately_checked = cas.construct_lc_future_ray(&request, &mut budget()?)?;
        let hit = cas.retain_checked_future_ray(separately_checked, &context, &mut budget()?)?;
        assert_eq!(hit.handle(), checked.handle());
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), bytes);
        let mut work_case = Cas::new(Limits::blind_cubic())?;
        let work_context = make_context(&mut work_case)?;
        let work_request = future_ray_test_request(&work_case)?;
        let work_receipt = work_case.construct_lc_future_ray(&work_request, &mut budget()?)?;
        let mut one_below_work = Budget::new(Limits {
            work: 10_759,
            ..Limits::blind_cubic()
        })?;
        let fault = work_case
            .retain_checked_future_ray(work_receipt, &work_context, &mut one_below_work)
            .expect_err("one-below wrapper Work");
        assert!(
            matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    limit: 10_759,
                    needed: 10_760,
                    ..
                }
            ),
            "{fault:?}"
        );
        assert_eq!(work_case.lc_future_fibre_map_prior_bytes(), 0);
        let mut byte_case = Cas::new(Limits::blind_cubic())?;
        let byte_context = make_context(&mut byte_case)?;
        let byte_request = future_ray_test_request(&byte_case)?;
        let byte_receipt = byte_case.construct_lc_future_ray(&byte_request, &mut budget()?)?;
        let mut one_below_bytes = Budget::new(Limits {
            output_bytes: 12_447,
            ..Limits::blind_cubic()
        })?;
        let fault = byte_case
            .retain_checked_future_ray(byte_receipt, &byte_context, &mut one_below_bytes)
            .expect_err("one-below wrapper OutputBytes");
        assert!(
            matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::OutputBytes,
                    limit: 12_447,
                    needed: 12_448,
                    ..
                }
            ),
            "{fault:?}"
        );
        assert_eq!(byte_case.lc_future_fibre_map_prior_bytes(), 0);
        Ok(())
    }

    /// ´test:unit:lc-future-ray-graph-rolled-back-child´
    #[test]
    fn checked_ray_refuses_rolled_back_child() -> TestResult {
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let context = make_context(&mut cas)?;
        let request = future_ray_test_request(&cas)?;
        let receipt = cas.construct_lc_future_ray(&request, &mut budget()?)?;
        let before = cas.lc_future_fibre_map_prior_bytes();
        let mut discarded = None;
        let refusal = cas.transaction(&mut budget()?, |cas, budget| {
            discarded = Some(cas.retain_checked_future_ray(receipt, &context, budget)?);
            Err::<(), _>(invalid())
        });
        assert!(refusal.is_err());
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before);
        assert!(
            cas.checked_future_ray(&discarded.ok_or("checked child")?, &mut budget()?)
                .is_err()
        );
        Ok(())
    }
}
