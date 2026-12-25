// SPDX-License-Identifier: AGPL-3.0-only
//! Independently checked future-fibre bridge and graph-owned receipt.

use super::{
    AT, ExpectedAttachment, PendingAttachment, RootDirection, RootScope, check_direction_wire,
    check_pending_attachment, check_root_direction, check_root_direction_from_attachment,
    direction, invalid, relation, replay_root_direction, steps, wire,
};
use crate::budget::{Budget, BudgetKind};
use crate::proof_model::VerifiedWitness;
use crate::{Cas, Fault, Handle, InvalidCode};
use std::borrow::Cow;
use std::mem::size_of;
use std::sync::Arc;

/// A checked graph claim for exactly one original-to-child implication.
#[derive(Clone, Debug)]
pub(crate) struct Receipt {
    /// Graph-owned judgment with the checked evidence edge.
    judgment: Handle,
    /// Direct same-store citation guard.
    owner: Arc<()>,
}

impl Receipt {
    /// Graph handle that a later checked inventory may cite as one premise.
    pub(crate) const fn judgment(&self) -> &Handle {
        &self.judgment
    }

    /// Read the checked root and relation after owner and evidence-edge checks.
    pub(crate) fn claim<'a>(
        &self,
        cas: &'a Cas,
        budget: &mut Budget,
    ) -> Result<
        (
            &'a crate::enclosure::lc_joint::Question,
            &'a relation::Relation,
        ),
        Fault,
    > {
        if !Arc::ptr_eq(&self.owner, &cas.memo_owner) {
            return Err(Fault::invalid(InvalidCode::ForeignHandle, AT));
        }
        cas.lc_future_fibre_map_claim(&self.judgment, budget)
    }

    /// Export the complete canonical candidate for receiving-store replay.
    pub(crate) fn certificate(&self, cas: &Cas, budget: &mut Budget) -> Result<Vec<u8>, Fault> {
        if !Arc::ptr_eq(&self.owner, &cas.memo_owner) {
            return Err(Fault::invalid(InvalidCode::ForeignHandle, AT));
        }
        let bytes = cas.lc_future_fibre_map_wire(&self.judgment, budget)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes.len() as u64, AT)?;
        budget.work((bytes.len() as u64).saturating_add(2), AT)?;
        let mut copy = Vec::new();
        copy.try_reserve_exact(bytes.len())
            .map_err(|_| Fault::allocation(AT))?;
        copy.extend_from_slice(bytes);
        Ok(copy)
    }
}

/// Visit each consumed checked proof, including internally constructed root
/// inclusions, positive-rate paths and both scalar composition directions.
fn visit_proofs(
    checked: &RootDirection,
    local: &[direction::OccurrencePath<'_>],
    root: &[direction::OccurrencePath<'_>],
    mut visit: impl FnMut(&VerifiedWitness),
) {
    let attachment = match checked {
        RootDirection::Timing(value) => &value.attachment,
        RootDirection::Affine(value) => &value.attachment,
    };
    for (_, witness) in &attachment.root_chain.path {
        visit(witness);
    }
    if let Some(algebra) = &attachment.algebra {
        for component in algebra
            .original_compositions
            .iter()
            .chain(&algebra.child_compositions)
        {
            if let Some(proof) = &component.proof {
                visit(proof);
            }
        }
        visit(&algebra.phase);
        visit(&algebra.reverse_phase);
    }
    if let Some(phases) = &attachment.phases {
        for phase in phases {
            for edge in &phase.positive.edges {
                visit(edge);
            }
        }
    }
    let root_scope = match checked {
        RootDirection::Timing(value) => &value.root_scope,
        RootDirection::Affine(value) => &value.root_scope,
    };
    {
        let edges = match root_scope {
            RootScope::Forward(inclusion) => &inclusion.edges,
            RootScope::Lifting(reverse) => &reverse.source_inclusion.edges,
        };
        for edge in edges {
            visit(edge);
        }
        if let RootScope::Lifting(reverse) = root_scope
            && let Some(inclusion) = &reverse.fixed_inclusion
        {
            for edge in &inclusion.edges {
                visit(edge);
            }
        }
    }
    for path in local.iter().chain(root) {
        for link in &path.links {
            match link.step {
                steps::Step::SameOccurrence | steps::Step::StrictWeakening => {}
                steps::Step::RegionMeet { subset } => visit(subset),
                steps::Step::EqualityTransport { equality }
                | steps::Step::CommonTranslation { equality } => visit(equality),
                steps::Step::PositiveScale { positive, .. }
                | steps::Step::PositiveDivide { positive, .. } => visit(positive),
                steps::Step::FixedInteger { authority, .. } => match authority {
                    steps::FixedIntegerAuthority::Fact(fact) => visit(fact),
                    steps::FixedIntegerAuthority::GuardPath { inclusion, .. } => {
                        for edge in &inclusion.edges {
                            visit(edge);
                        }
                    }
                },
                steps::Step::LinearOrder { premises, .. } => {
                    for premise in premises {
                        if let Some((_, positive)) = premise.scaled {
                            visit(positive);
                        }
                    }
                }
            }
        }
    }
}

/// Prepay and copy only live proof handles, preserving ordered occurrences.
fn proofs(
    checked: &RootDirection,
    local: &[direction::OccurrencePath<'_>],
    root: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let mut count = 0_usize;
    visit_proofs(checked, local, root, |_| count += 1);
    let bytes = (count as u64)
        .checked_mul(size_of::<Handle>() as u64)
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.work((count as u64).saturating_mul(2), AT)?;
    let mut refs = Vec::new();
    refs.try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    visit_proofs(checked, local, root, |witness| {
        refs.push(witness.proof().clone());
    });
    Ok(refs)
}

/// Move a checked result into the graph after all clone and edge reservations.
fn retain(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    checked: RootDirection,
    local: &[direction::OccurrencePath<'_>],
    root: &[direction::OccurrencePath<'_>],
    bytes: &[u8],
    budget: &mut Budget,
) -> Result<Receipt, Fault> {
    let authorities = proofs(&checked, local, root, budget)?;
    let relation = relation::from_checked(checked, expected.branch, expected.cell)?;
    // A clone allocates by length, so the caller's spare capacity is not copied.
    let question = expected.question;
    let listed = [
        question.variables.len(),
        question.constraints.len(),
        question.predicates.len(),
        question.denominators.len(),
        question.queries.len(),
    ]
    .into_iter()
    .fold(0_u64, |sum, len| sum.saturating_add(len as u64));
    let question_bytes = listed
        .saturating_mul(size_of::<Handle>() as u64)
        .saturating_add(size_of::<crate::enclosure::lc_joint::Question>() as u64);
    let copy_bytes = question_bytes;
    budget.check(BudgetKind::StagedPayloadBytes, copy_bytes, AT)?;
    let work = relation::question_work_handles(question, AT)?
        .checked_add(4)
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(work, AT)?;
    let judgment = cas.retain_lc_future_fibre_map(
        expected.question.clone(),
        relation,
        expected.checked,
        &authorities,
        bytes,
        budget,
    )?;
    Ok(Receipt {
        judgment,
        owner: Arc::clone(&cas.memo_owner),
    })
}

impl Cas {
    /// Check one complete bridge implication against the caller's independent
    /// root and retain its exact tagged graph relation.
    pub(crate) fn check_lc_future_fibre_map(
        &mut self,
        expected: &ExpectedAttachment<'_>,
        direction: direction::Direction,
        local: &[direction::OccurrencePath<'_>],
        root: &[direction::OccurrencePath<'_>],
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        budget.work(1, AT)?;
        let checked = check_root_direction(self, expected, direction, local, root, budget)?;
        let bytes = wire::encode(self, expected, direction, local, root, budget)?;
        retain(self, expected, checked, local, root, &bytes, budget)
    }

    /// Replay one proposed bridge transcript in the receiving graph, using
    /// separately supplied checked proof authorities at its indexed steps.
    pub(crate) fn check_lc_future_fibre_map_certificate(
        &mut self,
        expected: &ExpectedAttachment<'_>,
        direction: direction::Direction,
        local: &[direction::OccurrencePath<'_>],
        root: &[direction::OccurrencePath<'_>],
        certificate: &[u8],
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        budget.work(1, AT)?;
        let checked =
            replay_root_direction(self, expected, direction, local, root, certificate, budget)?;
        retain(self, expected, checked, local, root, certificate, budget)
    }

    /// Certify coordinate isomorphism only from separately checked forward
    /// and lifting claims whose retained maps and root scopes agree exactly.
    pub(crate) fn check_lc_future_fibre_map_invertible(
        &mut self,
        expected: &ExpectedAttachment<'_>,
        forward_local: &[direction::OccurrencePath<'_>],
        lifting_local: &[direction::OccurrencePath<'_>],
        lifting_root: &[direction::OccurrencePath<'_>],
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        budget.work(1, AT)?;
        let attachment = check_pending_attachment(self, expected, budget)?;
        self.finish_lc_future_fibre_map_invertible(
            expected,
            forward_local,
            lifting_local,
            lifting_root,
            attachment,
            None,
            budget,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "both directions share one checked attachment"
    )]
    /// Retain both checked directions under one authenticated attachment.
    fn finish_lc_future_fibre_map_invertible(
        &mut self,
        expected: &ExpectedAttachment<'_>,
        forward_local: &[direction::OccurrencePath<'_>],
        lifting_local: &[direction::OccurrencePath<'_>],
        lifting_root: &[direction::OccurrencePath<'_>],
        attachment: PendingAttachment,
        supplied: Option<(&[u8], &[u8])>,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        // The graph shape and its algebra have already been checked once.
        // This request-sized prepayment covers the temporary copy needed to
        // retain two separately tagged directions from the same attachment.
        let copy_units = attachment
            .fibre
            .coordinates
            .len()
            .saturating_add(attachment.fibre.occurrences.len())
            .saturating_add(attachment.bound.roles.len())
            .saturating_add(attachment.bound.occurrences.len())
            .saturating_add(attachment.bound.residual_constraints.len())
            .saturating_add(attachment.root_chain.path.len())
            .saturating_add(attachment.fibre.phase.len())
            .saturating_add(attachment.fibre.physical_phase.len())
            .saturating_add(attachment.map.as_ref().map_or(0, |map| {
                map.forward.len() + map.lifting.len() + map.denominators.len()
            }))
            .saturating_add(attachment.child.as_ref().map_or(0, |child| {
                child.variables.len()
                    + child.occurrences.len()
                    + child.original.coordinates.len()
                    + child.original.occurrences.len()
                    + child.original.phase.len()
                    + child.original.physical_phase.len()
            }))
            .saturating_add(attachment.frame.as_ref().map_or(0, |frame| {
                frame.original.observations.len() + frame.child.errors.len()
            }))
            .saturating_add(attachment.algebra.as_ref().map_or(0, |algebra| {
                algebra.original_compositions.len() + algebra.child_compositions.len()
            }))
            .saturating_add(attachment.phases.as_ref().map_or(0, |phases| {
                phases.iter().map(|phase| phase.positive.edges.len()).sum()
            }));
        // Two Work per copied record and 64 for at most 32 temporary vector
        // acquisitions and cleanups in this fixed attachment shape.
        budget.work((copy_units as u64).saturating_mul(2).saturating_add(64), AT)?;
        let forward_checked = check_root_direction_from_attachment(
            self,
            expected,
            attachment.clone(),
            direction::Direction::Forward,
            forward_local,
            &[],
            budget,
        )?;
        let lifting_checked = check_root_direction_from_attachment(
            self,
            expected,
            attachment,
            direction::Direction::Lifting,
            lifting_local,
            lifting_root,
            budget,
        )?;
        let forward_bytes = match supplied {
            Some((bytes, _)) => Cow::Borrowed(bytes),
            None => Cow::Owned(wire::encode(
                self,
                expected,
                direction::Direction::Forward,
                forward_local,
                &[],
                budget,
            )?),
        };
        let lifting_bytes = match supplied {
            Some((_, bytes)) => Cow::Borrowed(bytes),
            None => Cow::Owned(wire::encode(
                self,
                expected,
                direction::Direction::Lifting,
                lifting_local,
                lifting_root,
                budget,
            )?),
        };
        let forward = retain(
            self,
            expected,
            forward_checked,
            forward_local,
            &[],
            &forward_bytes,
            budget,
        )?;
        let lifting = retain(
            self,
            expected,
            lifting_checked,
            lifting_local,
            lifting_root,
            &lifting_bytes,
            budget,
        )?;
        self.retain_lc_future_fibre_map_invertible(expected, &forward, &lifting, budget)
    }

    /// Replay both supplied component certificates before claiming their
    /// conjunction and checked component recovery in a receiving graph.
    #[expect(
        clippy::too_many_arguments,
        reason = "the two independently checked directions each retain their proof paths"
    )]
    pub(crate) fn check_lc_future_fibre_map_invertible_certificate(
        &mut self,
        expected: &ExpectedAttachment<'_>,
        forward_local: &[direction::OccurrencePath<'_>],
        lifting_local: &[direction::OccurrencePath<'_>],
        lifting_root: &[direction::OccurrencePath<'_>],
        forward_bytes: &[u8],
        lifting_bytes: &[u8],
        certificate: &[u8],
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        budget.work(1, AT)?;
        budget.check(BudgetKind::WitnessBytes, certificate.len() as u64, AT)?;
        budget.work((certificate.len() as u64).saturating_add(1), AT)?;
        if !certificate.starts_with(b"NRZLFBI1") {
            return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
        }
        if wire::invertible(forward_bytes, lifting_bytes, budget)? != certificate {
            return Err(invalid());
        }
        check_direction_wire(
            self,
            expected,
            direction::Direction::Forward,
            forward_local,
            &[],
            forward_bytes,
            budget,
        )?;
        check_direction_wire(
            self,
            expected,
            direction::Direction::Lifting,
            lifting_local,
            lifting_root,
            lifting_bytes,
            budget,
        )?;
        let attachment = check_pending_attachment(self, expected, budget)?;
        self.finish_lc_future_fibre_map_invertible(
            expected,
            forward_local,
            lifting_local,
            lifting_root,
            attachment,
            Some((forward_bytes, lifting_bytes)),
            budget,
        )
    }

    /// Retain the checked conjunction with edges to both live component claims.
    fn retain_lc_future_fibre_map_invertible(
        &mut self,
        expected: &ExpectedAttachment<'_>,
        forward: &Receipt,
        lifting: &Receipt,
        budget: &mut Budget,
    ) -> Result<Receipt, Fault> {
        let (_, forward_relation) = forward.claim(self, budget)?;
        let (_, lifting_relation) = lifting.claim(self, budget)?;
        let relation = forward_relation.invertible_with(lifting_relation, budget)?;
        let forward_bytes = forward.certificate(self, budget)?;
        let lifting_bytes = lifting.certificate(self, budget)?;
        let bytes = wire::invertible(&forward_bytes, &lifting_bytes, budget)?;
        let question_bytes = expected
            .question
            .heap_bytes()
            .saturating_add(size_of::<crate::enclosure::lc_joint::Question>() as u64);
        let copy_bytes = question_bytes;
        budget.check(BudgetKind::StagedPayloadBytes, copy_bytes, AT)?;
        let work = relation::question_work_handles(expected.question, AT)?
            .checked_add(4)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
        budget.work(work, AT)?;
        let judgment = self.retain_lc_future_fibre_map(
            expected.question.clone(),
            relation,
            expected.checked,
            &[forward.judgment.clone(), lifting.judgment.clone()],
            &bytes,
            budget,
        )?;
        Ok(Receipt {
            judgment,
            owner: Arc::clone(&self.memo_owner),
        })
    }
}
