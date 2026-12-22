// SPDX-License-Identifier: AGPL-3.0-only
//! Checked conditional source substitution and independent receiving-store replay.

use super::{AT, Request, SCHEMA, check, wire};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_root;
use crate::{Cas, Fault, Handle, InvalidCode};
use std::sync::Arc;

/// Untrusted portable proposal; possession grants no checked theorem.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Certificate(Vec<u8>);

impl Certificate {
    /// Copy bounded untrusted evidence before independent replay.
    /// # Errors
    /// Refuses caller resource exhaustion.
    pub fn from_bytes(bytes: &[u8], budget: &mut Budget) -> Result<Self, Fault> {
        budget.check(BudgetKind::WitnessBytes, bytes.len() as u64, AT)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes.len() as u64, AT)?;
        budget.work(bytes.len() as u64, AT)?;
        let mut copy = Vec::new();
        copy.try_reserve_exact(bytes.len())
            .map_err(|_| Fault::allocation(AT))?;
        copy.extend_from_slice(bytes);
        Ok(Self(copy))
    }

    /// Export only untrusted portable bytes.
    /// # Errors
    /// Refuses caller resource exhaustion.
    pub fn to_bytes(&self, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
        Self::from_bytes(&self.0, budget).map(|value| value.0)
    }
}

/// Store-scoped conditional theorem, retaining its original graph and root authority.
#[derive(Clone, Debug)]
pub struct Receipt {
    /// Complete original statement.
    pub(crate) request: Request,
    /// Live registered root theorem.
    pub(crate) root: lc_root::Receipt,
    /// Portable checked proposal, copied on export.
    pub(crate) wire: Vec<u8>,
    /// Exact receiving-store owner.
    pub(crate) owner: Arc<()>,
    /// Ordered discovery evidence, separate from the checked substitution proof.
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
            size_of::<Self>() as u64 + bytes,
            AT,
        )?;
        Ok(bytes)
    }

    /// Actual local retained record and transcript residence, excluding the shared graph.
    #[must_use]
    pub fn retained_bytes(&self) -> u64 {
        let count = self.request.sources.capacity()
            + self.request.constraints.capacity()
            + self.request.substitution.capacity()
            + self.request.root.inputs.capacity()
            + self.request.root.constraints.capacity();
        size_of::<Self>() as u64
            + (count as u64).saturating_mul(size_of::<crate::Handle>() as u64)
            + self.wire.capacity() as u64
            + self
                .cache_probes
                .as_ref()
                .map_or(0, |probes| probes.allocated_bytes().saturating_add(16))
    }

    /// Recheck the complete live original inventory before exposing the claim.
    /// # Errors
    /// Refuses a foreign store, stale original or exhausted caller ledger.
    pub fn request<'a>(&'a self, cas: &Cas, budget: &mut Budget) -> Result<&'a Request, Fault> {
        if !Arc::ptr_eq(&self.owner, &cas.memo_owner) {
            return Err(Fault::invalid(InvalidCode::ForeignHandle, AT));
        }
        check::verify(cas, &self.request, &self.root, budget)?;
        Ok(&self.request)
    }

    /// This schema asserts conditional coverage, never image equality.
    #[must_use]
    pub const fn formal_schema(&self) -> &'static crate::proof::LemmaSchema {
        &SCHEMA
    }

    /// Export a copy of the complete portable proposal.
    /// # Errors
    /// Refuses foreign/stale authority or exhausted caller resources.
    pub fn certificate(&self, cas: &Cas, budget: &mut Budget) -> Result<Certificate, Fault> {
        self.request(cas, budget)?;
        Certificate::from_bytes(&self.wire, budget)
    }
}

/// Candidate-only checked-edge, proof-dependency and caller-ceiling query.
fn substitution_cache_eligible(
    cas: &Cas,
    request: &Request,
    root: &lc_root::Receipt,
    judgment: &Handle,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let retained = cas.lc_source_substitution_receipt(judgment, budget)?;
    let same = &retained.request == request && retained.root.judgment == root.judgment;
    if same {
        budget.check(
            BudgetKind::OutputBytes,
            cas.retained_judgment_bytes()
                .saturating_add(retained.retained_bytes()),
            AT,
        )?;
    }
    Ok(same)
}

impl Cas {
    /// Reuse or publish a graph-owned source substitution for one particular root proof.
    /// # Errors
    /// Refuses nested publication, foreign sessions, changed originals and exhausted resources.
    pub fn construct_lc_source_substitution_indexed(
        &mut self,
        session: &mut crate::exact_cache::ExactCacheSession,
        request: &Request,
        root: &lc_root::Receipt,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        self.construct_lc_source_substitution_indexed_inner(session, None, request, root, budget)
    }

    /// Probe a bounded warm index before session references and publish on a miss.
    /// # Errors
    /// Refuses foreign or stale authority, exhausted history and caller resources.
    pub fn construct_lc_source_substitution_indexed_with_warm(
        &mut self,
        session: &mut crate::exact_cache::ExactCacheSession,
        warm: &mut crate::exact_cache::ExactWarmIndex,
        request: &Request,
        root: &lc_root::Receipt,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        self.construct_lc_source_substitution_indexed_inner(
            session,
            Some(warm),
            request,
            root,
            budget,
        )
    }

    /// Shared opt-in route; statement and proof keys are built before either index is probed.
    #[expect(
        clippy::too_many_lines,
        reason = "the ordered cache phases share one live reservation"
    )]
    fn construct_lc_source_substitution_indexed_inner(
        &mut self,
        session: &mut crate::exact_cache::ExactCacheSession,
        mut warm: Option<&mut crate::exact_cache::ExactWarmIndex>,
        request: &Request,
        root: &lc_root::Receipt,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        if self.state.is_journaled() {
            return Err(Fault::invalid(InvalidCode::Reference, AT));
        }
        session.bind_owner(self)?;
        if let Some(index) = warm.as_deref_mut() {
            index.bind_owner(self)?;
        }
        let query = crate::exact_cache::discover("substitution", budget, |budget| {
            for count in [
                request.root.inputs.len(),
                request.root.constraints.len(),
                request.sources.len(),
                request.constraints.len(),
                request.substitution.len(),
            ] {
                budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
            }
            if root.request(self, budget)? != &request.root {
                return Err(Fault::invalid(InvalidCode::UnsupportedCertificate, AT));
            }
            let proof_bytes = u64::try_from(self.lc_root_wire(&root.judgment, budget)?.len())
                .map_err(|_| Fault::capacity(BudgetKind::Work, AT))?;
            let graph = self
                .counts()
                .payload_bytes
                .saturating_sub(self.retained_judgment_bytes());
            let judgments =
                crate::exact_cache::unregistered_graph_bytes(self, budget).saturating_sub(graph);
            let handles = request
                .sources
                .capacity()
                .saturating_add(request.constraints.capacity())
                .saturating_add(request.substitution.capacity())
                .saturating_add(request.root.inputs.capacity())
                .saturating_add(request.root.constraints.capacity());
            let request_bytes = (size_of::<Request>() as u64)
                .saturating_add((handles as u64).saturating_mul(size_of::<crate::Handle>() as u64));
            let indexes = crate::exact_cache::storage_sum(&[
                session.allocated_bytes(),
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
            ])?;
            budget.with_retained_payload(
                graph
                    .saturating_add(request_bytes)
                    .saturating_add(judgments)
                    .saturating_add(indexes),
                AT,
                |budget| {
                    crate::wire_build::measure_originals(
                        self,
                        request.root.handles().chain(request.handles()),
                        2,
                        budget,
                    )
                    .map(|measure| (measure, proof_bytes))
                },
            )
        })?;
        {
            let key_owners = crate::exact_cache::storage_sum(&[
                crate::exact_cache::unregistered_graph_bytes(self, budget),
                session.allocated_bytes(),
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
            ])?;
            let scope = budget.with_work_phase("lc-substitution-index", "scope-key", |budget| {
                budget.with_retained_payload(key_owners, AT, |budget| {
                    wire::scope_prepaid(self, request, budget)
                })
            })?;
            let root_wire =
                budget.with_work_phase("lc-substitution-index", "root-proof-key", |budget| {
                    let cache_and_scope = crate::exact_cache::storage_sum(&[
                        session.allocated_bytes(),
                        warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                        scope.capacity() as u64,
                    ])?;
                    let certificate =
                        // The source-scope DAG scratch and the certificate's own graph-held
                        // wire copy set the tested peaks; keep the two indexes and scope live.
                        budget.with_retained_payload(cache_and_scope, AT, |budget| {
                            root.certificate(self, budget)
                        })?;
                    let copy_owners = crate::exact_cache::storage_sum(&[
                        crate::exact_cache::unregistered_graph_bytes(self, budget),
                        cache_and_scope,
                    ])?;
                    // The nested copy reserves its new wire Vec and dominates both fixed
                    // fixtures; this scope also holds the graph, indexes and source key.
                    budget.with_retained_payload(copy_owners, AT, |budget| {
                        certificate.to_bytes(budget)
                    })
                })?;
            let wire = budget.with_work_phase(
                "lc-substitution-index",
                "proof-encoding-key",
                |budget| {
                    let retained = crate::exact_cache::storage_sum(&[
                        crate::exact_cache::unregistered_graph_bytes(self, budget),
                        session.allocated_bytes(),
                        warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                        scope.capacity() as u64,
                        root_wire.capacity() as u64,
                    ])?;
                    // The encoder's growing proof-key Vec controls the measured phase;
                    // the source and root keys and both indexes overlap that growth.
                    budget.with_retained_payload(retained, AT, |budget| {
                        wire::encode_prepaid(&scope, &root_wire, budget)
                    })
                },
            )?;
            session.prepare(self)?;
            if let Some(index) = warm.as_deref_mut() {
                index.prepare(self)?;
            }
            let mut warm_hit = false;
            let mut first_refusal = None;
            let mut probe_receipt = crate::exact_cache::ProbeReceipt::default();
            let found = budget.with_work_phase("lc-substitution-index", "probe", |budget| {
                if let Some(index) = warm.as_deref_mut() {
                    // The warm probe Vec can set this peak; source and root keys,
                    // the graph and session backing stay outside its owner.
                    let other = crate::exact_cache::storage_sum(&[
                        crate::exact_cache::unregistered_graph_bytes(self, budget),
                        session.allocated_bytes(),
                        scope.capacity() as u64,
                        root_wire.capacity() as u64,
                        wire.capacity() as u64,
                    ])?;
                    let outcome = budget.with_retained_payload(other, AT, |budget| {
                        index.lookup_prepaid(
                            crate::exact_cache::Kind::Substitution,
                            &scope,
                            Some(&wire),
                            Some(&root.judgment),
                            budget,
                            |judgment, budget| {
                                substitution_cache_eligible(self, request, root, judgment, budget)
                            },
                        )
                    })?;
                    probe_receipt.warm = Some(outcome.probes);
                    if let Some(hit) = outcome.selected {
                        warm_hit = true;
                        return Ok(Some(hit));
                    }
                    first_refusal = outcome.first_refusal;
                }
                // The session probe Vec overlaps the warm trace and both keys;
                // its owner cannot account for those other live allocations.
                let other = crate::exact_cache::storage_sum(&[
                    crate::exact_cache::unregistered_graph_bytes(self, budget),
                    warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                    scope.capacity() as u64,
                    root_wire.capacity() as u64,
                    wire.capacity() as u64,
                    probe_receipt
                        .allocated_bytes()
                        .saturating_sub(size_of::<crate::exact_cache::ProbeReceipt>() as u64),
                ])?;
                let outcome = budget.with_retained_payload(other, AT, |budget| {
                    session.lookup_prepaid(
                        crate::exact_cache::Kind::Substitution,
                        &scope,
                        Some(&wire),
                        Some(&root.judgment),
                        budget,
                        |judgment, budget| {
                            substitution_cache_eligible(self, request, root, judgment, budget)
                        },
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
            // Publication can dominate this check, while an eligible hit still
            // allocates the Arc receipt after both probe Vecs are complete.
            let probe_bytes = Receipt::check_probe_receipt(
                &probe_receipt,
                crate::exact_cache::storage_sum(&[
                    crate::exact_cache::unregistered_graph_bytes(self, budget),
                    session.allocated_bytes(),
                    warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                    scope.capacity() as u64,
                    root_wire.capacity() as u64,
                    wire.capacity() as u64,
                ])?,
                budget,
            )?;
            if let Some(judgment) = found {
                let retained = budget.with_work_phase(
                    "lc-substitution-index",
                    "authentication",
                    |budget| self.lc_source_substitution_receipt(&judgment, budget),
                )?;
                if &retained.request == request && retained.root.judgment == root.judgment {
                    let warm_proposal = if warm_hit {
                        None
                    } else {
                        if warm.is_some() {
                            query.retain("warm", budget)?;
                        }
                        // The warm key and replacement slot control admission;
                        // the graph, other index and trace coexist with them.
                        let trace = probe_receipt.allocated_bytes().saturating_add(16);
                        let staged_other = crate::exact_cache::storage_sum(&[
                            crate::exact_cache::unregistered_graph_bytes(self, budget),
                            session.allocated_bytes(),
                            scope.capacity() as u64,
                            root_wire.capacity() as u64,
                            wire.capacity() as u64,
                            trace,
                        ])?;
                        let payload_other = crate::exact_cache::storage_sum(&[
                            self.counts().payload_bytes,
                            session.allocated_bytes(),
                            trace,
                        ])?;
                        warm.as_deref_mut()
                            .map(|index| {
                                index.reserve_prepaid(&scope, budget, staged_other, payload_other)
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
                        budget.with_work_phase("lc-substitution-index", "copy", |budget| {
                            budget.check(
                                BudgetKind::OutputBytes,
                                self.retained_judgment_bytes()
                                    .saturating_add(retained.retained_bytes()),
                                AT,
                            )?;
                            retain(
                                self,
                                &retained.request,
                                &retained.root,
                                &retained.wire,
                                budget,
                                true,
                            )
                        })?;
                    budget.check(
                        BudgetKind::OutputBytes,
                        self.retained_judgment_bytes()
                            .saturating_add(receipt.retained_bytes())
                            .saturating_add(probe_bytes),
                        AT,
                    )?;
                    receipt.cache_probes = Some(Arc::new(probe_receipt));
                    if let (Some(proposal), Some(proof)) = (warm_proposal, proof) {
                        proposal.admit(
                            crate::exact_cache::Kind::Substitution,
                            proof,
                            Some(root.judgment.clone()),
                            judgment,
                        );
                    }
                    return Ok(receipt);
                }
            }
            // Each proposal reserves key and replacement Vec backing before
            // publication, while both key wires and the trace remain live.
            query.retain("session", budget)?;
            let trace = probe_receipt.allocated_bytes().saturating_add(16);
            let session_staged_other = crate::exact_cache::storage_sum(&[
                crate::exact_cache::unregistered_graph_bytes(self, budget),
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                scope.capacity() as u64,
                root_wire.capacity() as u64,
                wire.capacity() as u64,
                trace,
            ])?;
            let session_payload_other = crate::exact_cache::storage_sum(&[
                self.counts().payload_bytes,
                warm.as_ref().map_or(0, |index| index.allocated_bytes()),
                trace,
            ])?;
            let proposal = session.reserve_prepaid(
                &scope,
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
                        scope.capacity() as u64,
                        root_wire.capacity() as u64,
                        wire.capacity() as u64,
                        scope.len() as u64,
                        trace,
                    ])?;
                    let payload_other = crate::exact_cache::storage_sum(&[
                        self.counts().payload_bytes,
                        session.allocated_bytes(),
                        scope.len() as u64,
                        trace,
                    ])?;
                    index.reserve_prepaid(&scope, budget, staged_other, payload_other)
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
                scope.capacity() as u64,
                root_wire.capacity() as u64,
                wire.capacity() as u64,
                trace,
            ])?;
            let (mut receipt, judgment, proof) =
                budget.with_retained_payload(publication_storage, AT, |budget| {
                    check::verify(self, request, root, budget)?;
                    let receipt = retain(self, request, root, &wire, budget, false)?;
                    let (judgment, proof) =
                        budget.with_retained_payload(receipt.retained_bytes(), AT, |budget| {
                            self.transaction(budget, |cas, budget| {
                                cas.retain_lc_source_substitution(
                                    receipt.clone(),
                                    proposal
                                        .retained_bytes()
                                        .saturating_add(warm_retained)
                                        .saturating_add(receipt.retained_bytes())
                                        .saturating_add(probe_bytes),
                                    budget,
                                )
                            })
                        })?;
                    Ok((receipt, judgment, proof))
                })?;
            budget.check(
                BudgetKind::OutputBytes,
                self.retained_judgment_bytes()
                    .saturating_add(receipt.retained_bytes())
                    .saturating_add(probe_bytes),
                AT,
            )?;
            receipt.cache_probes = Some(Arc::new(probe_receipt));
            session.admit(
                crate::exact_cache::Kind::Substitution,
                proposal,
                Arc::clone(&proof),
                Some(root.judgment.clone()),
                judgment.clone(),
            );
            if let Some(proposal) = warm_proposal {
                proposal.admit(
                    crate::exact_cache::Kind::Substitution,
                    proof,
                    Some(root.judgment.clone()),
                    judgment,
                );
            }
            Ok(receipt)
        }
    }

    /// Compose a checked registered root with one original source grammar.
    /// # Errors
    /// Refuses unsupported source syntax, an invalid root or exhausted resources.
    pub fn construct_lc_source_substitution(
        &self,
        request: &Request,
        root: &lc_root::Receipt,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        check::verify(self, request, root, budget)?;
        let scope = wire::scope(self, request, budget)?;
        let root_wire = root.certificate(self, budget)?.to_bytes(budget)?;
        let wire = wire::encode(&scope, &root_wire, budget)?;
        retain(self, request, root, &wire, budget, false)
    }

    /// Replay against a receiver's expected original claim and registered root law.
    /// # Errors
    /// Refuses changed originals, wrong tags, invalid proof bytes and exhausted resources.
    pub fn check_lc_source_substitution(
        &mut self,
        expected: &Request,
        certificate: &Certificate,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        let scope = wire::scope(self, expected, budget)?;
        let root_wire = wire::decode(&certificate.0, &scope, budget)?;
        let root_certificate = lc_root::Certificate::from_bytes(root_wire, budget)?;
        // Original syntax is checked before the root replay publishes its judgment.
        check::verify_originals(self, expected, budget)?;
        self.transaction(budget, |candidate, budget| {
            let root = candidate.check_lc_root(&expected.root, &root_certificate, budget)?;
            check::verify(candidate, expected, &root, budget)?;
            retain(candidate, expected, &root, &certificate.0, budget, false)
        })
    }
}

/// Prepay positional copies and the complete retained output before allocation.
fn retain(
    cas: &Cas,
    request: &Request,
    root: &lc_root::Receipt,
    wire: &[u8],
    budget: &mut Budget,
    prepaid: bool,
) -> Result<Receipt, Fault> {
    let handles = request.handles().count() + request.root.handles().count();
    let arrays = request.sources.len()
        + request.constraints.len()
        + request.substitution.len()
        + request.root.inputs.len()
        + request.root.constraints.len();
    let bytes = (size_of::<Receipt>() as u64)
        .saturating_add((arrays as u64).saturating_mul(size_of::<crate::Handle>() as u64))
        .saturating_add(wire.len() as u64);
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    if !prepaid {
        budget.work((handles as u64).saturating_add(wire.len() as u64), AT)?;
    }
    let mut copy = Vec::new();
    copy.try_reserve_exact(wire.len())
        .map_err(|_| Fault::allocation(AT))?;
    copy.extend_from_slice(wire);
    let mut root = root.clone();
    root.cache_probes = None;
    let result = Receipt {
        request: request.clone(),
        root,
        wire: copy,
        owner: Arc::clone(&cas.memo_owner),
        cache_probes: None,
    };
    budget.check(BudgetKind::OutputBytes, result.retained_bytes(), AT)?;
    Ok(result)
}
