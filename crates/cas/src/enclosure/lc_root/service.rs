// SPDX-License-Identifier: AGPL-3.0-only
//! One caller ledger and atomic graph publication for construction and independent replay.

use super::{
    AT, Candidate, Events, Request, SCHEMA, candidate_bytes, capacity, invalid, request_bytes,
};
use crate::budget::{Budget, BudgetKind};
use crate::{Cas, Fault, Handle, InvalidCode};
use std::sync::Arc;

/// Untrusted portable bytes; decoding or possession alone establishes no mathematical authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Certificate(Vec<u8>);

impl Certificate {
    /// Whether both certificates refer to the same allocated byte buffer.
    ///
    /// This identity-only observation survives wrapper moves. Equal independent
    /// copies are distinct; zero-capacity certificates have no buffer and return
    /// false, including against themselves. No address, bytes, capacity or proof
    /// authority is exported, and no allocation or reservation occurs.
    #[must_use]
    pub fn shares_allocation(&self, other: &Self) -> bool {
        self.0.capacity() != 0
            && other.0.capacity() != 0
            && std::ptr::eq(self.0.as_ptr(), other.0.as_ptr())
    }

    /// Actual retained input residence, available without copying untrusted bytes.
    #[must_use]
    pub const fn retained_bytes(&self) -> u64 {
        size_of::<Self>() as u64 + self.0.capacity() as u64
    }

    /// Copy a bounded untrusted transcript; semantic checking occurs only in `Cas::check_lc_root`.
    /// # Errors
    /// Refuses exhausted witness, staged-byte or Work limits before copying.
    pub fn from_bytes(bytes: &[u8], budget: &mut Budget) -> Result<Self, Fault> {
        budget.with_retained_payload(bytes.len() as u64, AT, |budget| {
            copy(bytes, budget).map(Self)
        })
    }

    /// Export the exact proposed bytes without granting them checked status.
    /// # Errors
    /// Refuses exhausted witness, staged-byte or Work limits before copying.
    pub fn to_bytes(&self, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
        budget.with_retained_payload(
            self.0.capacity() as u64 + size_of::<Self>() as u64,
            AT,
            |budget| copy(&self.0, budget),
        )
    }
}

/// Sealed durable judgment identity; its original CAS must remain live to inspect its claim.
#[derive(Clone, Debug)]
pub struct Receipt {
    /// A graph handle authenticates store identity and rollback lifetime.
    pub(crate) judgment: Handle,
    /// Exact graph owner, distinct even for an internal copy sharing logical handle identities.
    owner: Arc<()>,
    /// Ordered discovery evidence, separate from the graph-owned proof.
    pub(crate) cache_probes: Option<Arc<crate::exact_cache::ProbeReceipt>>,
}

impl Receipt {
    /// Ordered warm and session probes for an indexed preparation.
    #[must_use]
    pub fn probe_receipt(&self) -> Option<&crate::exact_cache::ProbeReceipt> {
        self.cache_probes.as_deref()
    }

    /// Check the final record and trace peak before another allocation or publication.
    fn check_probe_receipt(
        probes: &crate::exact_cache::ProbeReceipt,
        graph_bytes: u64,
        staged_other: u64,
        budget: &Budget,
    ) -> Result<u64, Fault> {
        let bytes = probes.allocated_bytes().saturating_add(16);
        budget.check(
            BudgetKind::StagedPayloadBytes,
            crate::exact_cache::storage_sum(&[staged_other, bytes])?,
            AT,
        )?;
        budget.check(
            BudgetKind::OutputBytes,
            graph_bytes
                .saturating_add(size_of::<Self>() as u64)
                .saturating_add(bytes),
            AT,
        )?;
        Ok(bytes)
    }
    /// Read the complete original request from the authenticated graph-owned claim.
    /// The mathematical result is the conditional implication in `SCHEMA`, not a ground bound.
    /// # Errors
    /// Refuses a foreign store, rolled-back identity or missing checked-evidence edge.
    pub fn request<'a>(&self, cas: &'a Cas, budget: &mut Budget) -> Result<&'a Request, Fault> {
        self.authenticate(cas)?;
        cas.lc_root_request(&self.judgment, budget)
    }

    /// A logical-token copy alone cannot import a source store's checked receipt.
    fn authenticate(&self, cas: &Cas) -> Result<(), Fault> {
        if Arc::ptr_eq(&self.owner, &cas.memo_owner) {
            Ok(())
        } else {
            Err(Fault::invalid(InvalidCode::ForeignHandle, AT))
        }
    }

    /// Closed mathematical schema, whose premises remain conditional in every receipt.
    #[must_use]
    pub const fn formal_schema(&self) -> &'static crate::proof::LemmaSchema {
        &SCHEMA
    }

    /// Borrow the authenticated transcript length without exporting it.
    /// # Errors
    /// Refuses a foreign or stale receipt or exhausted caller resources.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "joint replay intake awaits the tariff switch")
    )]
    pub(crate) fn authenticated_transcript_byte_len(
        &self,
        cas: &Cas,
        budget: &mut Budget,
    ) -> Result<u64, Fault> {
        self.authenticate(cas)?;
        let length = cas.lc_root_wire(&self.judgment, budget)?.len();
        u64::try_from(length).map_err(|_| Fault::capacity(BudgetKind::Work, AT))
    }

    /// Export a portable transcript from the retained graph, independent of source allocation IDs.
    /// # Errors
    /// Refuses foreign or stale receipts and exhausted caller resources.
    pub fn certificate(&self, cas: &Cas, budget: &mut Budget) -> Result<Certificate, Fault> {
        self.authenticate(cas)?;
        cas.with_retained_graph(budget, |budget| {
            copy(cas.lc_root_wire(&self.judgment, budget)?, budget).map(Certificate)
        })
    }
}

/// Candidate-only graph and active-ceiling query for ordered local discovery.
fn root_cache_eligible(
    cas: &Cas,
    request: &Request,
    judgment: &Handle,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let same = cas.lc_root_request(judgment, budget)? == request;
    if same {
        budget.check(
            BudgetKind::OutputBytes,
            cas.retained_judgment_bytes()
                .saturating_add(size_of::<Receipt>() as u64),
            AT,
        )?;
    }
    Ok(same)
}

impl Cas {
    /// Construct and independently check the conditional LC family before durable publication.
    /// # Errors
    /// Refuses invalid original syntax, unsupported arithmetic revisions and exhausted resources.
    /// An error publishes no judgment and preserves consumed caller Work.
    pub fn construct_lc_root(
        &mut self,
        request: &Request,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        run(self, request, None, false, 0, budget).map(|result| result.0)
    }

    /// Independently replay portable evidence against this store's complete expected original claim.
    /// # Errors
    /// Refuses foreign or modified originals, invalid or wrong-category evidence and exhaustion.
    /// No producer is called and no partial checked receipt is published.
    pub fn check_lc_root(
        &mut self,
        request: &Request,
        certificate: &Certificate,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        run(self, request, Some(certificate), false, 0, budget).map(|result| result.0)
    }

    /// Reuse a checked graph root in one caller-held rollback generation.
    /// # Errors
    /// Refuses nested publication, foreign sessions, invalid originals and exhausted resources.
    pub fn construct_lc_root_indexed(
        &mut self,
        session: &mut crate::exact_cache::ExactCacheSession,
        request: &Request,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        self.construct_lc_root_indexed_inner(session, None, request, budget)
    }

    /// Probe an optional bounded warm index before the session index.
    /// # Errors
    /// Refuses foreign references, exhausted history, invalid originals or resources.
    pub fn construct_lc_root_indexed_with_warm(
        &mut self,
        session: &mut crate::exact_cache::ExactCacheSession,
        warm: &mut crate::exact_cache::ExactWarmIndex,
        request: &Request,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        self.construct_lc_root_indexed_inner(session, Some(warm), request, budget)
    }

    /// Shared opt-in route; a missing warm index preserves the session-only tariff.
    #[expect(
        clippy::too_many_lines,
        reason = "the ordered cache phases share one live reservation"
    )]
    fn construct_lc_root_indexed_inner(
        &mut self,
        session: &mut crate::exact_cache::ExactCacheSession,
        mut warm: Option<&mut crate::exact_cache::ExactWarmIndex>,
        request: &Request,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        if self.state.is_journaled() {
            return Err(Fault::invalid(InvalidCode::Reference, AT));
        }
        session.bind_owner(self)?;
        if let Some(index) = warm.as_deref_mut() {
            index.bind_owner(self)?;
        }
        let query = crate::exact_cache::discover("root", budget, |budget| {
            super::capacity(request, budget)?;
            let graph = self
                .counts()
                .payload_bytes
                .saturating_sub(self.retained_judgment_bytes());
            let judgments =
                crate::exact_cache::unregistered_graph_bytes(self, budget).saturating_sub(graph);
            let live = super::request_bytes(request).saturating_add(judgments);
            let indexes = crate::exact_cache::storage_sum(&[
                session.allocated_bytes(),
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
            ])?;
            budget.with_retained_payload(
                graph.saturating_add(live).saturating_add(indexes),
                AT,
                |budget| {
                    crate::wire_build::measure_originals(self, request.handles(), 2, budget)
                        .map(|measure| (measure, 0))
                },
            )
        })?;
        {
            let key_owners = crate::exact_cache::storage_sum(&[
                crate::exact_cache::unregistered_graph_bytes(self, budget),
                session.allocated_bytes(),
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
            ])?;
            let statement =
                budget.with_work_phase("lc-root-index", "key-construction", |budget| {
                    budget.with_retained_payload(key_owners, AT, |budget| {
                        super::wire::scope_prepaid(self, request, budget, "index")
                    })
                })?;
            session.prepare(self)?;
            if let Some(index) = warm.as_deref_mut() {
                index.prepare(self)?;
            }
            let mut warm_hit = false;
            let mut first_refusal = None;
            let mut probe_receipt = crate::exact_cache::ProbeReceipt::default();
            let found = budget.with_work_phase("lc-root-index", "probe", |budget| {
                if let Some(index) = warm.as_deref_mut() {
                    // The warm probe Vec controls its crowded peak; the graph, session
                    // backing and statement remain live outside that index owner.
                    let other = crate::exact_cache::storage_sum(&[
                        crate::exact_cache::unregistered_graph_bytes(self, budget),
                        session.allocated_bytes(),
                        statement.capacity() as u64,
                    ])?;
                    let outcome = budget.with_retained_payload(other, AT, |budget| {
                        index.lookup_prepaid(
                            crate::exact_cache::Kind::Root,
                            &statement,
                            None,
                            None,
                            budget,
                            |judgment, budget| root_cache_eligible(self, request, judgment, budget),
                        )
                    })?;
                    probe_receipt.warm = Some(outcome.probes);
                    if let Some(hit) = outcome.selected {
                        warm_hit = true;
                        return Ok(Some(hit));
                    }
                    first_refusal = outcome.first_refusal;
                }
                // Session probe backing can set the next peak while the warm probe
                // Vec remains live; neither index owns the other's allocation.
                let other = crate::exact_cache::storage_sum(&[
                    crate::exact_cache::unregistered_graph_bytes(self, budget),
                    warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                    statement.capacity() as u64,
                    probe_receipt
                        .allocated_bytes()
                        .saturating_sub(size_of::<crate::exact_cache::ProbeReceipt>() as u64),
                ])?;
                let outcome = budget.with_retained_payload(other, AT, |budget| {
                    session.lookup_prepaid(
                        crate::exact_cache::Kind::Root,
                        &statement,
                        None,
                        None,
                        budget,
                        |judgment, budget| root_cache_eligible(self, request, judgment, budget),
                    )
                })?;
                probe_receipt.session = Some(outcome.probes);
                if outcome.selected.is_none()
                    && let Some(refusal) = first_refusal.or(outcome.first_refusal)
                {
                    return Err(refusal);
                }
                Ok(outcome.selected)
            })?;
            // Cold publication may dominate this receipt check, but a hit returns
            // its Arc receipt without publication, after both probe Vecs exist.
            let probe_bytes = Receipt::check_probe_receipt(
                &probe_receipt,
                self.retained_judgment_bytes(),
                crate::exact_cache::storage_sum(&[
                    crate::exact_cache::unregistered_graph_bytes(self, budget),
                    session.allocated_bytes(),
                    warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                    statement.capacity() as u64,
                ])?,
                budget,
            )?;
            if let Some(judgment) = found {
                let matches =
                    budget.with_work_phase("lc-root-index", "authentication", |budget| {
                        Ok::<_, Fault>(self.lc_root_request(&judgment, budget)? == request)
                    })?;
                if matches {
                    let warm_proposal = if warm_hit {
                        None
                    } else {
                        if warm.is_some() {
                            query.retain("warm", budget)?;
                        }
                        // The incoming warm key and slot set admission's peak;
                        // session backing and the completed trace remain live.
                        let trace = probe_receipt.allocated_bytes().saturating_add(16);
                        let staged_other = crate::exact_cache::storage_sum(&[
                            crate::exact_cache::unregistered_graph_bytes(self, budget),
                            session.allocated_bytes(),
                            statement.capacity() as u64,
                            trace,
                        ])?;
                        let payload_other = crate::exact_cache::storage_sum(&[
                            self.counts().payload_bytes,
                            session.allocated_bytes(),
                            trace,
                        ])?;
                        warm.as_deref_mut()
                            .map(|index| {
                                index.reserve_prepaid(
                                    &statement,
                                    budget,
                                    staged_other,
                                    payload_other,
                                )
                            })
                            .transpose()?
                    };
                    let proof = if warm_proposal.is_some() {
                        Some(
                            session
                                .proof_for(&judgment)
                                .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?,
                        )
                    } else {
                        None
                    };
                    let mut receipt =
                        budget.with_work_phase("lc-root-index", "copy", |budget| {
                            budget.check(
                                BudgetKind::OutputBytes,
                                self.retained_judgment_bytes()
                                    .saturating_add(size_of::<Receipt>() as u64),
                                AT,
                            )?;
                            Ok(Receipt {
                                judgment,
                                owner: Arc::clone(&self.memo_owner),
                                cache_probes: None,
                            })
                        })?;
                    receipt.cache_probes = Some(Arc::new(probe_receipt));
                    if let (Some(proposal), Some(proof)) = (warm_proposal, proof) {
                        proposal.admit(
                            crate::exact_cache::Kind::Root,
                            proof,
                            None,
                            receipt.judgment.clone(),
                        );
                    }
                    return Ok(receipt);
                }
            }
            // Publication may later dominate, but each proposal allocates its
            // key and replacement Vec backing while the trace stays live.
            query.retain("session", budget)?;
            let trace = probe_receipt.allocated_bytes().saturating_add(16);
            let session_staged_other = crate::exact_cache::storage_sum(&[
                crate::exact_cache::unregistered_graph_bytes(self, budget),
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                statement.capacity() as u64,
                trace,
            ])?;
            let session_payload_other = crate::exact_cache::storage_sum(&[
                self.counts().payload_bytes,
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                trace,
            ])?;
            let proposal = session.reserve_prepaid(
                &statement,
                budget,
                session_staged_other,
                session_payload_other,
            )?;
            let warm_proposal = warm
                .map(|index| {
                    query.retain("warm", budget)?;
                    let staged_other = crate::exact_cache::storage_sum(&[
                        crate::exact_cache::unregistered_graph_bytes(self, budget),
                        session.allocated_bytes(),
                        statement.capacity() as u64,
                        statement.len() as u64,
                        trace,
                    ])?;
                    let payload_other = crate::exact_cache::storage_sum(&[
                        self.counts().payload_bytes,
                        session.allocated_bytes(),
                        statement.len() as u64,
                        trace,
                    ])?;
                    index.reserve_prepaid(&statement, budget, staged_other, payload_other)
                })
                .transpose()?;
            let warm_retained = warm_proposal
                .as_ref()
                .map_or(0, crate::exact_cache::WarmProposal::retained_bytes);
            let publication_storage = crate::exact_cache::storage_sum(&[
                session.allocated_bytes(),
                proposal.key_capacity(),
                warm_proposal
                    .as_ref()
                    .map_or(0, crate::exact_cache::WarmProposal::index_allocated_bytes),
                warm_proposal
                    .as_ref()
                    .map_or(0, crate::exact_cache::WarmProposal::key_capacity),
                statement.capacity() as u64,
                trace,
            ])?;
            let (mut receipt, proof) =
                budget.with_retained_payload(publication_storage, AT, |budget| {
                    run(
                        self,
                        request,
                        None,
                        true,
                        proposal
                            .retained_bytes()
                            .saturating_add(warm_retained)
                            .saturating_add(size_of::<Receipt>() as u64)
                            .saturating_add(probe_bytes),
                        budget,
                    )
                })?;
            receipt.cache_probes = Some(Arc::new(probe_receipt));
            session.admit(
                crate::exact_cache::Kind::Root,
                proposal,
                Arc::clone(&proof),
                None,
                receipt.judgment.clone(),
            );
            if let Some(proposal) = warm_proposal {
                proposal.admit(
                    crate::exact_cache::Kind::Root,
                    proof,
                    None,
                    receipt.judgment.clone(),
                );
            }
            Ok(receipt)
        }
    }
}

/// Restrict permanent storage and reserve the shared original graph once for the entire attempt.
#[expect(
    clippy::too_many_lines,
    reason = "the root transaction and its phase-boundary observations share one live attempt"
)]
fn run(
    cas: &mut Cas,
    request: &Request,
    certificate: Option<&Certificate>,
    indexed: bool,
    additional_output: u64,
    budget: &mut Budget,
) -> Result<(Receipt, Arc<[u8]>), Fault> {
    let previous = budget.restrict_storage(&cas.limits);
    let original_graph = cas
        .counts()
        .payload_bytes
        .saturating_sub(cas.retained_judgment_bytes());
    let external = certificate.map_or(0, Certificate::retained_bytes);
    let judgments =
        crate::exact_cache::unregistered_graph_bytes(cas, budget).saturating_sub(original_graph);
    let live = request_bytes(request).saturating_add(judgments);
    let result = crate::work_observation::observe!(budget, AT, {
        let entry = budget.work(1, AT);
        tracing::event!(name: "nrz.root.realization", target: "nrz::work", tracing::Level::TRACE,
            family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
            tariff_revision = 1_u8, action = "entry", phase = "entry", unit = "steps", attempt = 1_u64,
            count = usize::from(entry.is_ok()),
            outcome = if entry.is_ok() { "completed" } else { "refused" },
            complete = entry.is_ok(), loss = false);
        entry.and_then(|()| {
            budget.with_retained_payload(original_graph.saturating_add(external), AT, |budget| {
                capacity(request, budget)?;
                let acquired = budget.with_retained_payload(live, AT, |budget| {
                    crate::wire_build::measure_originals(cas, request.handles(), 2, budget)
                });
                if acquired.is_err() {
                    tracing::event!(name: "nrz.root.measure", target: "nrz::work", tracing::Level::TRACE,
                        family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
                        tariff_revision = 1_u8, action = "typed-closure", phase = "measure",
                        unit = "vertices", attempt = 1_u64, count = 0_u64,
                        outcome = "refused", complete = false, loss = true);
                }
                let measures = acquired?;
                let supplied = if let Some(certificate) = certificate {
                    let length = u64::try_from(certificate.0.len())
                        .map_err(|_| Fault::capacity(BudgetKind::Work, AT))?;
                    budget.check(BudgetKind::WitnessBytes, length, AT)?;
                    budget.check(
                        BudgetKind::StagedPayloadBytes,
                        live,
                        AT,
                    )?;
                    length
                } else {
                    0
                };
                let remainder = measures.remainder(supplied)?;
                let debit = budget.work(remainder, AT);
                tracing::event!(name: "nrz.root.measure", target: "nrz::work", tracing::Level::TRACE,
                    family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
                    tariff_revision = 1_u8, action = "typed-closure", phase = "measure", unit = "vertices", attempt = 1_u64,
                    count = measures.vertices,
                    vertices = measures.vertices, incidences = measures.incidences,
                    rational_bits = measures.rational_bits, supplied_bytes = supplied,
                    outcome = if debit.is_ok() { "completed" } else { "refused" },
                    complete = debit.is_ok(), loss = false);
                debit?;
                cas.transaction(budget, |cas, budget| {
                    cas.judgment_reservation(cas.retained_judgment_bytes(), budget, AT)?;
                    let (candidate, wire) = budget.with_retained_payload(0, AT, |budget| {
                        prepare(cas, request, certificate, budget)
                    })?;
                    let live = request_bytes(request)
                        .saturating_add(wire.capacity() as u64)
                        .saturating_add(size_of::<Vec<u8>>() as u64)
                        .saturating_add(size_of::<Receipt>() as u64);
                    budget.with_retained_payload(live, AT, |budget| {
                        budget.with_work_phase("lc-root", "publication", |budget| {
                            let before = cas.counts();
                            let attempted_edges = candidate.original.handles().count();
                            let result = cas
                                .retain_lc_root(candidate, &wire, indexed, additional_output, budget)
                                .map(|(judgment, proof)| {
                                    (
                                        Receipt {
                                            judgment,
                                            owner: Arc::clone(&cas.memo_owner),
                                            cache_probes: None,
                                        },
                                        proof,
                                    )
                                });
                            let after = cas.counts();
                            tracing::event!(name: "nrz.root.publication", target: "nrz::work", tracing::Level::TRACE,
                                family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
                                tariff_revision = 1_u8, action = "retained-vertices", phase = "publication", unit = "vertices", attempt = 1_u64,
                                count = after.vertices.saturating_sub(before.vertices),
                                attempted_vertices = 1_u64, attempted_edges,
                                acquired_vertices = after.vertices.saturating_sub(before.vertices),
                                acquired_edges = after.edges.saturating_sub(before.edges),
                                outcome = if result.is_ok() { "completed" } else { "refused" },
                                complete = result.is_ok(), loss = false);
                            tracing::event!(name: "nrz.root.publication", target: "nrz::work", tracing::Level::TRACE,
                                family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
                                tariff_revision = 1_u8, action = "retained-edges", phase = "publication", unit = "edges", attempt = 1_u64,
                                count = after.edges.saturating_sub(before.edges),
                                outcome = if result.is_ok() { "completed" } else { "refused" },
                                complete = result.is_ok(), loss = false);
                            result
                        })
                    })
                })
            })
        })
    });
    tracing::event!(name: "nrz.root.realization", target: "nrz::work", tracing::Level::TRACE,
        family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
        tariff_revision = 1_u8, action = "attempt", phase = "root", unit = "steps", attempt = 1_u64,
        count = usize::from(result.is_ok()),
        outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = result.is_ok(), loss = false);
    // Publication has no fallible suffix after append, so failed attempts release
    // no acquired root vertex; the transaction can still discard temporary owners.
    tracing::event!(name: "nrz.root.publication", target: "nrz::work", tracing::Level::TRACE,
        family = "lc-root", operation = if certificate.is_some() { "check" } else { "construct" },
        tariff_revision = 1_u8, action = "rollback-releases", phase = "rollback", unit = "vertices",
        attempt = 1_u64, count = 0_u64,
        outcome = if result.is_ok() { "completed" } else { "refused" },
        complete = result.is_ok(), loss = false);
    budget.restore_limits(previous);
    result
}

/// Produce or decode an untrusted candidate, then invoke the same independent checker.
fn prepare(
    cas: &Cas,
    request: &Request,
    certificate: Option<&Certificate>,
    budget: &mut Budget,
) -> Result<(Candidate, Vec<u8>), Fault> {
    let action = if certificate.is_some() {
        "check"
    } else {
        "construct"
    };
    // Reauthenticate before serializing a potentially foreign original inventory.
    budget.with_work_phase("lc-root", "originals", |budget| {
        let mut events = Events::prepaid(action);
        let result = super::claim::validate(cas, request, budget, &mut events);
        events.emit("originals", result.is_ok());
        result
    })?;
    let scope = budget.with_retained_payload(request_bytes(request), AT, |budget| {
        budget.with_work_phase("lc-root", "scope", |budget| {
            super::wire::scope_prepaid(cas, request, budget, "root")
        })
    })?;
    budget.with_retained_payload(
        scope.capacity() as u64 + size_of::<Vec<u8>>() as u64,
        AT,
        |budget| {
            let candidate = budget.with_work_phase("lc-root", "candidate", |budget| {
                if let Some(certificate) = certificate {
                    budget.with_retained_payload(
                        request_bytes(request).saturating_add(super::bytes(request)),
                        AT,
                        |budget| super::wire::decode(request, &scope, &certificate.0, budget),
                    )
                } else {
                    let mut events = Events::prepaid("construct");
                    let result = super::claim::construct(cas, request, budget, &mut events);
                    events.emit("candidate", result.is_ok());
                    result
                }
            })?;
            let wire = budget.with_retained_payload(
                request_bytes(request).saturating_add(candidate_bytes(&candidate)),
                AT,
                |budget| {
                    budget.with_work_phase("lc-root", "encoding", |budget| {
                        super::wire::encode_prepaid(&candidate, &scope, budget)
                    })
                },
            )?;
            if let Some(certificate) = certificate {
                let mut compared = 0_u64;
                let equal = wire.len() == certificate.0.len()
                    && wire.iter().zip(&certificate.0).all(|(left, right)| {
                        compared += 1;
                        left == right
                    });
                tracing::event!(name: "nrz.root.wire", target: "nrz::work", tracing::Level::TRACE,
                    family = "lc-root", operation = "check", tariff_revision = 1_u8,
                    phase = "comparison", action = "compared-wire-bytes", count = compared,
                    unit = "bytes", attempt = 1_u64,
                    outcome = if equal { "completed" } else { "refused" },
                    complete = equal, loss = false);
                if !equal {
                    return Err(invalid());
                }
            }
            budget.with_retained_payload(
                wire.capacity() as u64 + size_of::<Vec<u8>>() as u64,
                AT,
                |budget| {
                    budget.with_work_phase("lc-root", "checking", |budget| {
                        let mut events = Events::prepaid("check");
                        let result =
                            super::check::verify(cas, request, &candidate, budget, &mut events);
                        events.emit("checking", result.is_ok());
                        result.map(|_| ())
                    })
                },
            )?;
            Ok((candidate, wire))
        },
    )
}

/// Check all copy bounds before reserving the caller-visible untrusted buffer.
fn copy(bytes: &[u8], budget: &mut Budget) -> Result<Vec<u8>, Fault> {
    let length = bytes.len() as u64;
    budget.check(BudgetKind::WitnessBytes, length, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        length.saturating_add(size_of::<Certificate>() as u64),
        AT,
    )?;
    budget.work(length, AT)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(bytes.len())
        .map_err(|_| Fault::allocation(AT))?;
    result.extend_from_slice(bytes);
    Ok(result)
}

/// Owning-layer move witness, extending the existing registered replay control.
#[cfg(test)]
pub(super) fn certificate_allocation_control(value: Certificate) {
    let pointer = value.0.as_ptr();
    let moved = Box::new(value);
    assert_eq!(pointer, moved.0.as_ptr());
    let same_buffer = moved.shares_allocation(&moved);
    assert!(same_buffer);
    let copy = (*moved).clone();
    assert_eq!(*moved, copy);
    let distinct_copy = !moved.shares_allocation(&copy);
    assert!(distinct_copy);
    let empty = Certificate(Vec::new());
    let empty_copy = Certificate(Vec::new());
    let no_buffer = !empty.shares_allocation(&empty) && !empty.shares_allocation(&empty_copy);
    assert!(no_buffer);
}
