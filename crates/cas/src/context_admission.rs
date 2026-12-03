// SPDX-License-Identifier: AGPL-3.0-only
//! Atomic root and local frame admission with explicit restriction provenance.

use std::collections::{BTreeMap, BTreeSet};

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{ContextDraft, Region, RegionExpr};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{
    AssumptionDraft, Cas, Context, Edge, LogicalId, State, Vertex, position_u32, size, vertex_key,
};

/// Context admission and scoped ancestry location.
const AT: Location = Location::new("context frame");

impl Cas {
    /// Build a root frame or an exact local restriction in the candidate graph.
    pub(crate) fn admit_context_frame(
        &self,
        state: &mut State,
        draft: &ContextDraft,
        locals: &[LogicalId],
        pending: u64,
        budget: &mut Budget,
    ) -> Result<LogicalId, Fault> {
        let value = self.context_frame_value(state, draft, locals, pending, budget)?;
        let mut edges = vec![
            (value.header_id, Edge::InHeader),
            (value.admissible, Edge::AdmissibleRegion),
        ];
        if let Some(introduction) = value.introduction {
            edges.push((introduction, Edge::DependsOn));
        }
        if let Some(parent) = value.parent {
            edges.push((parent, Edge::ParentContext));
        }
        let hypotheses = if value.parent.is_some() {
            &value.frame
        } else {
            &value.assumptions
        };
        for (position, (_, condition)) in hypotheses.iter().enumerate() {
            let position = position_u32(position)?;
            let slot = if value.parent.is_some() {
                position
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::ConditionAtoms, AT))?
            } else {
                position
            };
            edges.push((*condition, Edge::Assumption(slot)));
        }
        let local = value.parent.is_some();
        let vertex = Vertex::Context(value);
        if local {
            let (_, key) = vertex_key(&vertex, state, budget)?;
            if state.interned(&key, budget)?.is_none() {
                budget.specialized(BudgetKind::LocalContexts, 1, true, AT)?;
            }
        }
        self.insert(state, vertex, &edges, pending, budget)
    }

    /// Reconstruct the exact frame before interning or publishing any context edge.
    fn context_frame_value(
        &self,
        state: &mut State,
        draft: &ContextDraft,
        locals: &[LogicalId],
        pending: u64,
        budget: &mut Budget,
    ) -> Result<Context, Fault> {
        Ok(match draft {
            ContextDraft::Certified {
                parent,
                region,
                introduction,
            } => {
                let parent = self.resolve(state, parent, locals, budget)?;
                let region = self.resolve(state, region, locals, budget)?;
                let introduction = self.resolve(state, introduction, locals, budget)?;
                crate::decision_introduction::frame(state, parent, region, introduction, budget)?;
                let mut context =
                    self.local_context(state, parent, region, &[], locals, pending, budget)?;
                context.introduction = Some(introduction);
                context
            }
            ContextDraft::Root {
                header,
                admissible,
                assumptions,
            } => {
                let header_id = self.resolve(state, header, locals, budget)?;
                let admissible = self.resolve(state, admissible, locals, budget)?;
                let region = state.region(admissible, budget)?;
                if !crate::header::embeds(state, region.header, header_id, budget)? {
                    return Err(Fault::invalid(InvalidCode::Context, AT));
                }
                let declared = self.frame_predicates(
                    state,
                    header_id,
                    &region.scope,
                    assumptions,
                    locals,
                    budget,
                )?;
                let assumptions: Vec<_> = declared
                    .into_iter()
                    .collect::<BTreeMap<_, _>>()
                    .into_iter()
                    .collect();
                let canonical_assumptions =
                    crate::context::canonical(state, &region.scope, &assumptions, budget)?;
                let header = state.header(header_id, budget)?;
                Context {
                    introduction: None,
                    header_id,
                    admissible,
                    parent: None,
                    restriction: None,
                    frame: Vec::new(),
                    depth: 0,
                    environment: header.environment.environment().clone(),
                    header: header.environment.canonical_bytes().to_vec(),
                    assumptions,
                    canonical_assumptions,
                }
            }
            ContextDraft::Local {
                parent,
                region,
                hypotheses,
            } => {
                let parent = self.resolve(state, parent, locals, budget)?;
                let region = self.resolve(state, region, locals, budget)?;
                self.local_context(state, parent, region, hypotheses, locals, pending, budget)?
            }
        })
    }

    /// Validate predicate slots before copying them, without reordering local frames.
    fn frame_predicates(
        &self,
        state: &State,
        header: LogicalId,
        scope: &crate::model::Scope,
        drafts: &[AssumptionDraft],
        locals: &[LogicalId],
        budget: &mut Budget,
    ) -> Result<Vec<(String, LogicalId)>, Fault> {
        crate::work_observation::observe!(budget, AT, {
            budget.check(BudgetKind::ConditionAtoms, size(drafts.len(), AT)?, AT)?;
            let mut result = Vec::new();
            result
                .try_reserve_exact(drafts.len())
                .map_err(|_| Fault::allocation(AT))?;
            let mut names = BTreeSet::new();
            for draft in drafts {
                budget.condition_lazy(|| size(draft.key.len(), AT), AT)?;
                if draft.key.is_empty() || !names.insert(draft.key.clone()) {
                    return Err(Fault::invalid(InvalidCode::Context, AT));
                }
                let id = self.resolve(state, &draft.condition, locals, budget)?;
                let Vertex::Condition(value) = state.node(id, budget)? else {
                    return Err(Fault::invalid(InvalidCode::Reference, AT));
                };
                if value.scope != *scope
                    || !crate::header::embeds(state, value.header, header, budget)?
                {
                    return Err(Fault::invalid(InvalidCode::Scope, AT));
                }
                result.push((draft.key.clone(), id));
            }
            Ok(result)
        })
    }

    /// Retain the exact meet and reject recognized contradictions along the ancestry.
    #[expect(
        clippy::too_many_arguments,
        reason = "all transaction resources are explicit"
    )]
    fn local_context(
        &self,
        state: &mut State,
        parent: LogicalId,
        restriction: LogicalId,
        drafts: &[AssumptionDraft],
        locals: &[LogicalId],
        pending: u64,
        budget: &mut Budget,
    ) -> Result<Context, Fault> {
        let enclosing = state.context(parent, budget)?.clone();
        let depth = enclosing
            .depth
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::HypothesisDepth, AT))?;
        budget.specialized(BudgetKind::HypothesisDepth, depth, false, AT)?;
        let base = state.region(enclosing.admissible, budget)?.clone();
        if crate::solving::coefficients::formal_close::introduction(
            state,
            enclosing.admissible,
            restriction,
            budget,
        )? {
            return self.formal_context(state, parent, restriction, drafts, locals, budget);
        }
        crate::domain_admission::region_context(
            state,
            restriction,
            enclosing.header_id,
            &base.scope,
            &base.ambient,
            budget,
        )?;
        let frame = self.frame_predicates(
            state,
            enclosing.header_id,
            &base.scope,
            drafts,
            locals,
            budget,
        )?;
        let mut hypotheses = enclosing.assumptions.clone();
        let mut ancestor = Some(parent);
        while let Some(id) = ancestor {
            budget.condition(1, AT)?;
            let context = state.context(id, budget)?;
            hypotheses
                .try_reserve(context.frame.len())
                .map_err(|_| Fault::allocation(AT))?;
            hypotheses.extend_from_slice(&context.frame);
            ancestor = context.parent;
        }
        hypotheses
            .try_reserve(frame.len())
            .map_err(|_| Fault::allocation(AT))?;
        hypotheses.extend_from_slice(&frame);
        let canonical_assumptions =
            crate::context::canonical(state, &base.scope, &hypotheses, budget)?;
        let admissible =
            self.restricted_region(state, &enclosing, restriction, base, pending, budget)?;
        Ok(Context {
            introduction: None,
            header_id: enclosing.header_id,
            admissible,
            parent: Some(parent),
            restriction: Some(restriction),
            frame,
            depth,
            environment: enclosing.environment,
            header: enclosing.header,
            assumptions: enclosing.assumptions,
            canonical_assumptions,
        })
    }

    /// Retain exactly the existing meet and family projection without changing ordinary costs.
    fn restricted_region(
        &self,
        state: &mut State,
        enclosing: &Context,
        restriction: LogicalId,
        base: Region,
        pending: u64,
        budget: &mut Budget,
    ) -> Result<LogicalId, Fault> {
        let mut members = vec![enclosing.admissible, restriction];
        members.sort_unstable();
        members.dedup();
        let mut edges = vec![(enclosing.header_id, Edge::InHeader)];
        for (position, member) in members.iter().enumerate() {
            edges.push((*member, Edge::RegionInput(position_u32(position)?)));
        }
        let projection = if base.lies_over.is_some() {
            crate::solving::family::context::projection(
                state,
                enclosing.admissible,
                restriction,
                &mut edges,
                budget,
            )?
        } else {
            base.lies_over
        };
        self.retain_region(
            state,
            Region {
                lies_over: projection,
                header: enclosing.header_id,
                scope: base.scope,
                ambient: base.ambient,
                expression: RegionExpr::Meet(members),
            },
            &edges,
            pending,
            budget,
        )
    }

    /// A formal-root frame retains the exact original parent and its lifted region without restriction.
    fn formal_context(
        &self,
        state: &State,
        parent: LogicalId,
        region: LogicalId,
        drafts: &[AssumptionDraft],
        locals: &[LogicalId],
        budget: &mut Budget,
    ) -> Result<Context, Fault> {
        let enclosing = state.context(parent, budget)?;
        let scope = &state.region(region, budget)?.scope;
        let frame =
            self.frame_predicates(state, enclosing.header_id, scope, drafts, locals, budget)?;
        // Ancestor assumptions retain their original qualified identities through the parent edge.
        let canonical_assumptions = crate::context::canonical(state, scope, &frame, budget)?;
        Ok(Context {
            introduction: None,
            header_id: enclosing.header_id,
            admissible: region,
            parent: Some(parent),
            restriction: Some(region),
            frame,
            depth: enclosing
                .depth
                .checked_add(1)
                .ok_or_else(|| Fault::capacity(BudgetKind::HypothesisDepth, AT))?,
            environment: enclosing.environment.clone(),
            header: enclosing.header.clone(),
            assumptions: enclosing.assumptions.clone(),
            canonical_assumptions,
        })
    }

    /// Read the exact admissible domain of a checked context.
    ///
    /// # Errors
    /// Refuses a foreign handle or a handle of another kind.
    pub fn admissible_region(
        &self,
        context: &crate::graph::Handle,
        budget: &mut crate::budget::Budget,
    ) -> Result<crate::graph::Handle, Fault> {
        Ok(self.handle(
            self.state
                .context(self.checked(context, budget)?, budget)?
                .admissible,
        ))
    }
}

impl Cas {
    /// Inspect the provenance name of a qualified hypothesis.
    ///
    /// The implicit local membership binder has no user-supplied name.
    ///
    /// # Errors
    /// Refuses foreign contexts, incorrect context kinds and out-of-range slots.
    pub fn hypothesis_name(
        &self,
        reference: &crate::domain_model::HypothesisRef,
        budget: &mut crate::budget::Budget,
    ) -> Result<Option<&str>, Fault> {
        let frame = self
            .state
            .context(self.checked(&reference.context, budget)?, budget)?;
        let slot = usize::try_from(reference.slot)
            .map_err(|_| Fault::invalid(InvalidCode::Reference, AT))?;
        let (entries, slot) = if frame.parent.is_some() {
            let Some(slot) = slot.checked_sub(1) else {
                return Ok(None);
            };
            (&frame.frame, slot)
        } else {
            (&frame.assumptions, slot)
        };
        let entry = entries
            .get(slot)
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?;
        Ok(Some(entry.0.as_str()))
    }
}
