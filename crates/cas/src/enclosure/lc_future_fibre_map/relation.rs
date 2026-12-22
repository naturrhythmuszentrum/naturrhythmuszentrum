// SPDX-License-Identifier: AGPL-3.0-only
//! Retained content of one checked whole-domain future-fibre relation.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the bridge graph owner retains the checked relation"
    )
)]

use super::{
    BoundFibre, ExtendedFrame, Fibre, MapBodies, RootDirection, child, direction, invalid,
};
use crate::budget::{Budget, BudgetKind};
use crate::{Fault, Handle};
use std::mem::size_of;

/// Disjoint whole-domain conclusions; an inverse is never inferred from one
/// direction or from a syntactic coordinate permutation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Conclusion {
    /// Original guarded points map into the child fibre.
    Forward,
    /// Every child point has a total original reconstruction.
    Lifting,
    /// Both directions and both component compositions are checked.
    Invertible,
}

/// A checked map and both complete source graphs, retained without a caller
/// strength flag. Its direction is copied only from the checked judgment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Relation {
    /// One proved whole-domain implication.
    pub(super) direction: Conclusion,
    /// Original and child branch positions in their authenticated requests.
    pub(super) branch: [u32; 2],
    /// Exact guarded leaf cell on which this map was checked.
    pub(super) cell: Handle,
    /// Complete independently expected root cell after its ordered guards.
    pub(super) root_domain: Handle,
    /// Every point of this reconstructed child fibre is in its own domain.
    pub(super) child_domain: Handle,
    /// Original graph before projection or elimination.
    pub(super) original: Fibre,
    /// Ordered original position associations and residuals.
    pub(super) bound: BoundFibre,
    /// The entire child source graph, including both phase layers.
    pub(super) child: child::ChildFibre,
    /// The checked forward and optional lifting component expressions.
    pub(super) map: MapBodies,
    /// Checker-created affine extension; timing keeps the exact source frame.
    pub(super) frame: Option<ExtendedFrame>,
}

/// Move only checked content into a relation; pending local results have no
/// constructor here and cannot be submitted as whole-root authority.
pub(super) fn from_checked(
    value: RootDirection,
    branch: [u32; 2],
    cell: &Handle,
) -> Result<Relation, Fault> {
    let (attachment, direction, root_domain) = match value {
        RootDirection::Timing(checked) => {
            let root_domain = checked.attachment.root_domain.clone();
            (checked.attachment, checked.direction, root_domain)
        }
        RootDirection::Affine(checked) => {
            (checked.attachment, checked.direction, checked.root_domain)
        }
    };
    let child_domain = attachment.child_domain.ok_or_else(invalid)?;
    let child = attachment.child.ok_or_else(invalid)?;
    let map = attachment.map.ok_or_else(invalid)?;
    Ok(Relation {
        direction: match direction {
            direction::Direction::Forward => Conclusion::Forward,
            direction::Direction::Lifting => Conclusion::Lifting,
        },
        branch,
        cell: cell.clone(),
        root_domain,
        child_domain,
        original: attachment.fibre,
        bound: attachment.bound,
        child,
        map,
        frame: attachment.frame,
    })
}

/// Count a retained vector's actual allocation, including unused capacity.
const fn vector_bytes<T>(values: &Vec<T>) -> u64 {
    (values.capacity() as u64).saturating_mul(size_of::<T>() as u64)
}

/// Account for each nested allocation held directly by one source graph.
const fn fibre_bytes(value: &Fibre) -> u64 {
    vector_bytes(&value.coordinates)
        .saturating_add(vector_bytes(&value.occurrences))
        .saturating_add(vector_bytes(&value.phase))
        .saturating_add(vector_bytes(&value.physical_phase))
}

impl Relation {
    /// Exact guarded original cell proved by this relation.
    pub(crate) const fn cell(&self) -> &Handle {
        &self.cell
    }

    /// Exact original and child branch positions proved by this bridge.
    pub(crate) const fn branch(&self) -> [u32; 2] {
        self.branch
    }

    /// Request-derived ceiling for directly retained graph references.
    pub(crate) fn max_handle_count(&self) -> usize {
        const fn fibre_count(value: &Fibre) -> usize {
            value.coordinates.len()
                + value.occurrences.len() * 2
                + value.phase.len()
                + value.physical_phase.len()
                + 2
        }
        let frame_count = self.frame.as_ref().map_or(0, |frame| {
            1 + 4 + frame.original.observations.len() * 3 + 3 + frame.child.errors.len()
        });
        3 + fibre_count(&self.original)
            + fibre_count(&self.child.original)
            + self.child.variables.len()
            + self.child.occurrences.len() * 2
            + 2
            + self.map.forward.len()
            + self.map.lifting.len()
            + self.map.denominators.len()
            + frame_count
    }

    /// Traverse only directly retained graph references in stable field order.
    pub(crate) fn visit_handles<E>(
        &self,
        mut visit: impl FnMut(&Handle) -> Result<(), E>,
    ) -> Result<(), E> {
        fn fibre<E>(
            value: &Fibre,
            visit: &mut impl FnMut(&Handle) -> Result<(), E>,
        ) -> Result<(), E> {
            for handle in &value.coordinates {
                visit(handle)?;
            }
            for occurrence in &value.occurrences {
                visit(&occurrence.lower)?;
                visit(&occurrence.upper)?;
            }
            visit(&value.rate_positive)?;
            for handle in &value.phase {
                visit(handle)?;
            }
            for handle in &value.physical_phase {
                visit(handle)?;
            }
            visit(&value.future_phase)?;
            Ok(())
        }
        visit(&self.cell)?;
        visit(&self.root_domain)?;
        visit(&self.child_domain)?;
        fibre(&self.original, &mut visit)?;
        fibre(&self.child.original, &mut visit)?;
        for handle in &self.child.variables {
            visit(handle)?;
        }
        for occurrence in &self.child.occurrences {
            visit(&occurrence.lower)?;
            visit(&occurrence.upper)?;
        }
        visit(&self.child.rate_positive)?;
        visit(&self.child.future_phase)?;
        for handle in &self.map.forward {
            visit(handle)?;
        }
        for handle in &self.map.lifting {
            visit(handle)?;
        }
        for handle in &self.map.denominators {
            visit(handle)?;
        }
        if let Some(frame) = &self.frame {
            visit(&frame.header)?;
            visit(&frame.original.rate)?;
            visit(&frame.original.initial)?;
            if let Some(handle) = &frame.original.clock {
                visit(handle)?;
            }
            if let Some(handle) = &frame.original.offset {
                visit(handle)?;
            }
            for observation in &frame.original.observations {
                if let Some(handle) = &observation.time {
                    visit(handle)?;
                }
                if let Some(handle) = &observation.error {
                    visit(handle)?;
                }
                visit(&observation.turn)?;
            }
            visit(&frame.child.gamma)?;
            visit(&frame.child.z)?;
            for handle in &frame.child.errors {
                visit(handle)?;
            }
            visit(&frame.future_time)?;
        }
        Ok(())
    }

    /// Checked direction available to the graph owner and direct citer.
    pub(crate) const fn direction(&self) -> Conclusion {
        self.direction
    }

    /// Promote only paired checked directions over exactly the same relation
    /// content. The map algebra checker has already checked both compositions.
    pub(crate) fn invertible_with(
        &self,
        lifting: &Self,
        budget: &mut Budget,
    ) -> Result<Self, Fault> {
        budget.work(1, super::AT)?;
        if self.direction != Conclusion::Forward || lifting.direction != Conclusion::Lifting {
            return Err(super::invalid());
        }
        let bytes = lifting.retained_bytes(budget)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            bytes.saturating_mul(2),
            super::AT,
        )?;
        budget.work(bytes.saturating_add(2), super::AT)?;
        let mut candidate = lifting.clone();
        candidate.direction = Conclusion::Forward;
        if &candidate != self {
            return Err(super::invalid());
        }
        candidate.direction = Conclusion::Invertible;
        Ok(candidate)
    }

    /// All allocation bytes directly owned by this checked relation. Graph
    /// nodes referenced through handles keep their own owner accounting.
    pub(crate) fn retained_bytes(&self, budget: &mut Budget) -> Result<u64, Fault> {
        budget.work(1, super::AT)?;
        let mut bytes = size_of::<Self>() as u64;
        bytes = bytes
            .saturating_add(fibre_bytes(&self.original))
            .saturating_add(vector_bytes(&self.bound.roles))
            .saturating_add(vector_bytes(&self.bound.occurrences))
            .saturating_add(vector_bytes(&self.bound.residual_constraints))
            .saturating_add(fibre_bytes(&self.child.original))
            .saturating_add(vector_bytes(&self.child.variables))
            .saturating_add(vector_bytes(&self.child.occurrences))
            .saturating_add(vector_bytes(&self.map.forward))
            .saturating_add(vector_bytes(&self.map.lifting))
            .saturating_add(vector_bytes(&self.map.denominators));
        if let Some(frame) = &self.frame {
            bytes = bytes
                .saturating_add(vector_bytes(&frame.original.observations))
                .saturating_add(vector_bytes(&frame.child.errors));
        }
        budget.check(BudgetKind::StagedPayloadBytes, bytes, super::AT)?;
        Ok(bytes)
    }
}
