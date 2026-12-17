// SPDX-License-Identifier: AGPL-3.0-only
//! Checked finite region-cover skeleton for a future original question.
//!
//! This proves only that every root-domain point reaches a retained leaf or
//! checked empty domain. A future leaf still needs its checked source map,
//! child-ray scope and optional original Lift before a union claim is issued.

use super::AT;
use crate::Rational;
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::enclosure::lc_joint::{Question, authenticate_original_question};
use crate::graph::Vertex;
use crate::model::{AtomicSort, PredicateKind, Sort};
use crate::proof_model::{Certificate, Statement, VerifiedWitness};
use crate::rule::Primitive;
use crate::solving::{PredicateSplitMode, SolveCertificate, SolveSchema};
use crate::{Cas, Fault, Handle, InvalidCode};

/// A checked edge's source cell, target node and two regional inclusions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Edge {
    /// Exact guarded cell reached from the parent.
    pub(super) cell: Handle,
    /// Later node in parent-before-child replay order.
    pub(super) target: u32,
    /// Checked cell-to-parent subset authority, or identity when absent.
    pub(super) within_parent: Option<u32>,
    /// Checked cell-to-target subset authority, or identity when absent.
    pub(super) into_target: Option<u32>,
}

/// Closed forms already supported by the first cover skeleton.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum Form {
    /// The same mathematical region reaches one successor.
    Identity(Edge),
    /// A checked exact zero/nonzero split of one total predicate.
    Split {
        /// Checked complete two-cell cover.
        authority: u32,
        /// Checked disjointness for a constructed exact true/false cover.
        disjoint: Option<u32>,
        /// Ordered zero and nonzero guarded cells.
        edges: [Edge; 2],
    },
    /// Checked finite inclusive Integer range, enumerated as equality cells.
    IntegerCells {
        /// Original Integer binder being enumerated.
        binder: Handle,
        /// Checked lower endpoint, included.
        lower: Rational,
        /// Checked upper endpoint, included.
        upper: Rational,
        /// Regional fact that the binder is in the corresponding range.
        bounds: u32,
        /// Complete checked cover of this node by the listed cells.
        cover: u32,
        /// One edge for each consecutive signed Integer value.
        edges: Vec<Edge>,
    },
    /// A checked empty domain removes no original point.
    Excluded {
        /// Checked empty-region theorem.
        authority: u32,
    },
    /// One rest outcome, guarded by a checked predicate fact.
    Rest {
        /// Exact original rest predicate.
        predicate: Handle,
        /// Checked fact on the whole node domain.
        authority: u32,
    },
    /// Pending source map to a named checked future child.
    Future {
        /// Position in the independently expected child inventory.
        child: u32,
    },
}

/// One mathematical domain, retaining the original binder and constraint frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Node {
    /// Exact region of this cell.
    pub(super) domain: Handle,
    /// Original variable bindings in their declared order.
    pub(super) binders: Vec<Handle>,
    /// Original constraint occurrences in their declared order.
    pub(super) constraints: Vec<Handle>,
    /// The checked step or scoped leaf disposition.
    pub(super) form: Form,
}

/// Pending source-map obligations after a complete structural cover replay.
#[derive(Debug, Eq, PartialEq)]
pub(super) struct Pending {
    /// Position of every covered future cell, including repeated child citations.
    pub(super) future: Vec<u32>,
    /// Position of every separately retained rest outcome.
    pub(super) rest: Vec<u32>,
    /// Positions whose full original domains have checked empty proofs.
    pub(super) excluded: Vec<u32>,
}

/// Independently supplied mathematical question and complete child inventory.
pub(super) struct Expected<'a> {
    /// Original proof context supplied independently of the cover transcript.
    pub(super) context: &'a Handle,
    /// Original guarded domain.
    pub(super) domain: &'a Handle,
    /// Ordered original binders.
    pub(super) binders: &'a [Handle],
    /// Ordered original constraint occurrences.
    pub(super) constraints: &'a [Handle],
    /// Explicit rest predicate, when the root allows one.
    pub(super) rest: Option<&'a Handle>,
    /// Number of independently expected future children.
    pub(super) child_count: usize,
}

/// Independently supplied original root for the pending mathematical cover.
#[derive(Clone, Copy)]
pub(super) struct Original<'a> {
    /// Full original mathematical question.
    pub(super) question: &'a Question,
    /// Original guarded domain handle, never read from producer nodes.
    pub(super) domain: &'a Handle,
    /// Optional explicit original rest predicate.
    pub(super) rest: Option<&'a Handle>,
    /// Number of independently expected future children.
    pub(super) child_count: usize,
}

/// Derive the entire mathematical root frame from a question received
/// independently of the cover producer. This does not authenticate physical
/// source attachment, which remains the managed bindings owner's duty.
///
/// # Errors
/// Refuses a changed root, malformed original question or unsupported scope.
#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the inventory receipt will call the original-root entry"
    )
)]
pub(super) fn check_original(
    cas: &Cas,
    original: &Original<'_>,
    nodes: &[Node],
    authorities: &[&VerifiedWitness],
    budget: &mut Budget,
) -> Result<Pending, Fault> {
    let Original {
        question,
        domain: root_domain,
        rest,
        child_count,
    } = original;
    authenticate_original_question(cas, question, budget)?;
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    cas.checked(root_domain, budget)?;
    let matches_root = question.solve_domain.as_ref().map_or_else(
        || root_domain.logical_id() == context.admissible,
        |domain| domain == *root_domain,
    );
    if !matches_root {
        return Err(invalid());
    }
    let expected = Expected {
        context: &question.context,
        domain: root_domain,
        binders: &question.variables,
        constraints: &question.constraints,
        rest: *rest,
        child_count: *child_count,
    };
    check(cas, &expected, nodes, authorities, budget)
}

/// Store and checked authorities used by this one replay.
struct Replay<'a> {
    /// Store that owns each cited proof.
    cas: &'a Cas,
    /// Independently expected proof context.
    context: &'a Handle,
    /// Producer's finite node transcript.
    nodes: &'a [Node],
    /// Checked authorities available to that transcript.
    authorities: &'a [&'a VerifiedWitness],
}

/// Mutable bounded traversal state.
struct State {
    /// Nodes reached from the independently expected root.
    reached: Vec<bool>,
    /// Longest checked root-to-node path in parent-before-child order.
    depths: Vec<u32>,
    /// Independently expected children cited by a future leaf.
    used_children: Vec<bool>,
    /// Source-node positions awaiting checked child maps.
    future: Vec<u32>,
    /// Explicit original rest outcomes.
    rest: Vec<u32>,
    /// Checked empty original domains, kept as explicit dispositions.
    excluded: Vec<u32>,
}

/// Refuse malformed cover structure or a theorem for another claim.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Authenticate a checked theorem and its store-owned proof application.
pub(super) fn theorem(
    cas: &Cas,
    authorities: &[&VerifiedWitness],
    index: u32,
    context: &Handle,
    budget: &mut Budget,
) -> Result<crate::proof_model::CheckedApplication, Fault> {
    budget.work(1, AT)?;
    let witness = authorities.get(index as usize).ok_or_else(invalid)?;
    if !witness.is_unconditional() || witness.judgment().context != *context {
        return Err(invalid());
    }
    let proof = cas.checked(witness.proof(), budget)?;
    let application = crate::proof_view::application(cas, proof, budget)?;
    if application.judgment != *witness.judgment() {
        return Err(invalid());
    }
    Ok(application)
}

/// Authenticate one edge's two inclusions, even when its target was seen before.
fn edge(
    cas: &Cas,
    authorities: &[&VerifiedWitness],
    context: &Handle,
    parent: &Node,
    candidate: &Edge,
    target: &Node,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    for (superset, authority) in [
        (&parent.domain, candidate.within_parent),
        (&target.domain, candidate.into_target),
    ] {
        budget.work(1, AT)?;
        if candidate.cell == *superset {
            if authority.is_some() {
                return Err(invalid());
            }
            continue;
        }
        let application = theorem(
            cas,
            authorities,
            authority.ok_or_else(invalid)?,
            context,
            budget,
        )?;
        if !matches!(
            &application.judgment.statement,
            Statement::Subset { subset, superset: proved }
                if subset == &candidate.cell && proved == superset
        ) {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Visit a directed edge and record its target only after checking its own map.
fn forward(
    replay: &Replay<'_>,
    index: usize,
    candidate: &Edge,
    reached: &mut [bool],
    depths: &mut [u32],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let target = usize::try_from(candidate.target).map_err(|_| invalid())?;
    if target <= index {
        return Err(invalid());
    }
    let parent = replay.nodes.get(index).ok_or_else(invalid)?;
    let next = replay.nodes.get(target).ok_or_else(invalid)?;
    edge(
        replay.cas,
        replay.authorities,
        replay.context,
        parent,
        candidate,
        next,
        budget,
    )?;
    budget.work(1, AT)?;
    let depth = depths[index]
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::Depth, AT))?;
    budget.check(BudgetKind::Depth, u64::from(depth), AT)?;
    depths[target] = depths[target].max(depth);
    reached[target] = true;
    Ok(())
}

/// A constructed two-cell cover must name complementary faces and prove disjointness.
fn constructed_split(
    replay: &Replay<'_>,
    disjoint: Option<u32>,
    edges: &[Edge; 2],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let Some(disjoint) = disjoint else {
        return Ok(false);
    };
    let application = theorem(
        replay.cas,
        replay.authorities,
        disjoint,
        replay.context,
        budget,
    )?;
    let proved = matches!(
        &application.judgment.statement,
        Statement::Disjoint { left, right }
            if (left == &edges[0].cell && right == &edges[1].cell)
                || (left == &edges[1].cell && right == &edges[0].cell)
    );
    if !proved {
        return Ok(false);
    }
    let left = replay
        .cas
        .state
        .region(replay.cas.checked(&edges[0].cell, budget)?, budget)?;
    let right = replay
        .cas
        .state
        .region(replay.cas.checked(&edges[1].cell, budget)?, budget)?;
    budget.work(2, AT)?;
    Ok(matches!(
        (&left.expression, &right.expression),
        (
            RegionExpr::GuardTrue { base, predicate },
            RegionExpr::GuardFalse { base: other, predicate: second }
        ) | (
            RegionExpr::GuardFalse { base, predicate },
            RegionExpr::GuardTrue { base: other, predicate: second }
        ) if base == other && predicate == second
    ))
}

/// Authenticate an exhaustive two-face partition before visiting either child.
fn checked_split(
    replay: &Replay<'_>,
    node: &Node,
    authority: u32,
    disjoint: Option<u32>,
    edges: &[Edge; 2],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let application = theorem(
        replay.cas,
        replay.authorities,
        authority,
        replay.context,
        budget,
    )?;
    let valid_cover = matches!(
        &application.judgment.statement,
        Statement::Cover { domain, members }
            if domain == &node.domain
                && members.len() == 2
                && members.contains(&edges[0].cell)
                && members.contains(&edges[1].cell)
    );
    let checked_total_split = disjoint.is_none()
        && matches!(
            (&application.rule, &application.certificate),
            (
                Primitive::Solve(SolveSchema::TotalPredicateSplit),
                Certificate::Solve(certificate)
            ) if matches!(
                certificate.as_ref(),
                SolveCertificate::TotalPredicateSplit(split)
                    if split.mode == PredicateSplitMode::ZeroNonzero
                        && split.region == node.domain
                        && split.children.first() == Some(&edges[0].cell)
                        && split.children.get(1) == Some(&edges[1].cell)
                        && split.children.len() == 2
            )
        );
    let checked_constructed_split = matches!(
        (&application.rule, &application.certificate),
        (Primitive::RegionConstruct, Certificate::None)
    ) && constructed_split(replay, disjoint, edges, budget)?;
    if !valid_cover
        || !(checked_total_split || checked_constructed_split)
        || edges[0].cell == edges[1].cell
    {
        return Err(invalid());
    }
    Ok(())
}

/// Verify an inclusive signed range and its exact equality-cell inventory.
#[expect(
    clippy::too_many_lines,
    reason = "the bounded range, checked authorities and every equality cell form one replay"
)]
fn integer_cells(
    replay: &Replay<'_>,
    node: &Node,
    form: &Form,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let Form::IntegerCells {
        binder,
        lower,
        upper,
        bounds,
        cover,
        edges,
    } = form
    else {
        return Err(invalid());
    };
    budget.work(1, AT)?;
    if !node.binders.contains(binder) || !lower.is_integer() || !upper.is_integer() {
        return Err(invalid());
    }
    let binder_expression = replay
        .cas
        .state
        .expression(replay.cas.checked(binder, budget)?, budget)?;
    if binder_expression.sort != Sort::Value(AtomicSort::Integer) {
        return Err(invalid());
    }
    let count = upper.sub(lower, budget)?.add(&Rational::one(), budget)?;
    let count = count.integer_exponent(budget)?.ok_or_else(invalid)?;
    let count = usize::try_from(count).map_err(|_| invalid())?;
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.check(BudgetKind::StagedEdges, count as u64, AT)?;
    if count == 0 || count != edges.len() {
        return Err(invalid());
    }
    let fact = theorem(
        replay.cas,
        replay.authorities,
        *bounds,
        replay.context,
        budget,
    )?;
    let Statement::PredicateFact { region, predicate } = fact.judgment.statement else {
        return Err(invalid());
    };
    if region != node.domain {
        return Err(invalid());
    }
    let Vertex::Condition(range) = replay
        .cas
        .state
        .node(replay.cas.checked(&predicate, budget)?, budget)?
    else {
        return Err(invalid());
    };
    let valid_range = range.kind == PredicateKind::IntegerRange
        && range.arguments.len() == 3
        && range.arguments[0] == binder.logical_id();
    if !valid_range {
        return Err(invalid());
    }
    let lower_handle = replay.cas.handle(range.arguments[1]);
    let upper_handle = replay.cas.handle(range.arguments[2]);
    let found_lower = crate::integer::literal(replay.cas, &lower_handle, budget)?;
    let found_upper = crate::integer::literal(replay.cas, &upper_handle, budget)?;
    if found_lower.as_ref() != Some(lower)
        || found_upper.as_ref() != Some(&upper.add(&Rational::one(), budget)?)
    {
        return Err(invalid());
    }
    let theorem = theorem(
        replay.cas,
        replay.authorities,
        *cover,
        replay.context,
        budget,
    )?;
    let Statement::Cover { domain, members } = theorem.judgment.statement else {
        return Err(invalid());
    };
    if domain != node.domain || members.len() != count {
        return Err(invalid());
    }
    budget.work(
        (count as u64)
            .checked_mul(count as u64)
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let mut value = lower.clone();
    for edge in edges {
        let cell = replay
            .cas
            .state
            .region(replay.cas.checked(&edge.cell, budget)?, budget)?;
        let RegionExpr::GuardTrue { predicate, .. } = &cell.expression else {
            return Err(invalid());
        };
        // The edge's checked inclusion permits a cell guard on an earlier base.
        if members
            .iter()
            .filter(|member| *member == &edge.cell)
            .count()
            != 1
        {
            return Err(invalid());
        }
        let Vertex::Condition(equality) = replay.cas.state.node(*predicate, budget)? else {
            return Err(invalid());
        };
        if equality.kind != PredicateKind::Equal
            || equality.arguments.len() != 2
            || equality.arguments[0] != binder.logical_id()
        {
            return Err(invalid());
        }
        let literal = replay.cas.handle(equality.arguments[1]);
        if crate::integer::literal(replay.cas, &literal, budget)?.as_ref() != Some(&value) {
            return Err(invalid());
        }
        value = value.add(&Rational::one(), budget)?;
    }
    Ok(())
}

/// Bind the independently expected root domain to its unscoped proof context.
fn root_frame(cas: &Cas, expected: &Expected<'_>, budget: &mut Budget) -> Result<(), Fault> {
    let root_context = cas
        .state
        .context(cas.checked(expected.context, budget)?, budget)?;
    let root_domain = cas
        .state
        .region(cas.checked(expected.domain, budget)?, budget)?;
    budget.work(1, AT)?;
    if !root_domain.scope.is_empty()
        || !crate::header::embeds(
            &cas.state,
            root_domain.header,
            root_context.header_id,
            budget,
        )?
    {
        return Err(invalid());
    }
    Ok(())
}

/// Check a complete finite structural cover without promoting its pending leaves.
///
/// The first node is the independently expected root. All edges point forward
/// in this array, so both edges into a shared node are checked before it is
/// visited. An unused node or child is invalid evidence, not an additional
/// original face.
///
/// # Errors
/// Refuses a false edge implication, missing face or stale checked theorem.
#[expect(
    clippy::too_many_lines,
    reason = "the bounded preflight and complete node scan share one state"
)]
pub(super) fn check(
    cas: &Cas,
    expected: &Expected<'_>,
    nodes: &[Node],
    authorities: &[&VerifiedWitness],
    budget: &mut Budget,
) -> Result<Pending, Fault> {
    budget.work(1, AT)?;
    if nodes.is_empty() || nodes[0].domain != *expected.domain {
        return Err(invalid());
    }
    root_frame(cas, expected, budget)?;
    let count = u64::try_from(nodes.len()).map_err(|_| invalid())?;
    let child_count = u64::try_from(expected.child_count).map_err(|_| invalid())?;
    let authority_count = u64::try_from(authorities.len()).map_err(|_| invalid())?;
    let slots = count
        .checked_add(child_count)
        .and_then(|value| value.checked_add(authority_count))
        .ok_or_else(invalid)?;
    let original_occurrences = expected
        .binders
        .len()
        .checked_add(expected.constraints.len())
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::MatrixEntries, original_occurrences as u64, AT)?;
    let bytes = count
        .checked_mul(17)
        .and_then(|value| value.checked_add(child_count))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedVertices, slots, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    // The node scan and six vector acquisitions and cleanups are prepaid.
    budget.work(count.checked_add(12).ok_or_else(invalid)?, AT)?;
    let edge_count = nodes.iter().try_fold(0_u64, |total, node| {
        let next = match &node.form {
            Form::Identity(_) => 1,
            Form::Split { .. } => 2,
            Form::IntegerCells { edges, .. } => {
                u64::try_from(edges.len()).map_err(|_| invalid())?
            }
            Form::Excluded { .. } | Form::Rest { .. } | Form::Future { .. } => 0,
        };
        total.checked_add(next).ok_or_else(invalid)
    })?;
    budget.check(BudgetKind::StagedEdges, edge_count, AT)?;
    let mut state = State {
        reached: Vec::new(),
        depths: Vec::new(),
        used_children: Vec::new(),
        future: Vec::new(),
        rest: Vec::new(),
        excluded: Vec::new(),
    };
    state
        .reached
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    state.reached.resize(nodes.len(), false);
    state.reached[0] = true;
    state
        .depths
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    state.depths.resize(nodes.len(), 0);
    state
        .future
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    state
        .rest
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    state
        .excluded
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    state
        .used_children
        .try_reserve_exact(expected.child_count)
        .map_err(|_| Fault::allocation(AT))?;
    state.used_children.resize(expected.child_count, false);
    let replay = Replay {
        cas,
        context: expected.context,
        nodes,
        authorities,
    };
    for (index, node) in nodes.iter().enumerate() {
        budget.work(
            (expected.binders.len() as u64)
                .checked_add(expected.constraints.len() as u64)
                .and_then(|value| value.checked_add(1))
                .ok_or_else(invalid)?,
            AT,
        )?;
        if !state.reached[index]
            || node.binders != expected.binders
            || node.constraints != expected.constraints
        {
            return Err(invalid());
        }
        cas.checked(&node.domain, budget)?;
        visit_form(&replay, expected, index, node, &mut state, budget)?;
    }
    budget.work(child_count, AT)?;
    if state.used_children.iter().any(|used| !used) {
        return Err(invalid());
    }
    Ok(Pending {
        future: state.future,
        rest: state.rest,
        excluded: state.excluded,
    })
}

/// Authenticate the one form reached by the original-domain cover traversal.
fn visit_form(
    replay: &Replay<'_>,
    expected: &Expected<'_>,
    index: usize,
    node: &Node,
    state: &mut State,
    budget: &mut Budget,
) -> Result<(), Fault> {
    match &node.form {
        Form::Identity(candidate) => {
            if candidate.cell != node.domain {
                return Err(invalid());
            }
            forward(
                replay,
                index,
                candidate,
                &mut state.reached,
                &mut state.depths,
                budget,
            )?;
        }
        Form::Split {
            authority,
            disjoint,
            edges,
        } => {
            checked_split(replay, node, *authority, *disjoint, edges, budget)?;
            for candidate in edges {
                forward(
                    replay,
                    index,
                    candidate,
                    &mut state.reached,
                    &mut state.depths,
                    budget,
                )?;
            }
        }
        Form::IntegerCells { edges, .. } => {
            integer_cells(replay, node, &node.form, budget)?;
            for candidate in edges {
                forward(
                    replay,
                    index,
                    candidate,
                    &mut state.reached,
                    &mut state.depths,
                    budget,
                )?;
            }
        }
        Form::Excluded { authority } => {
            let application = theorem(
                replay.cas,
                replay.authorities,
                *authority,
                replay.context,
                budget,
            )?;
            if !matches!(
                &application.judgment.statement,
                Statement::Empty { region } if region == &node.domain
            ) {
                return Err(invalid());
            }
            state
                .excluded
                .push(u32::try_from(index).map_err(|_| invalid())?);
        }
        Form::Rest {
            predicate,
            authority,
        } => {
            if expected.rest != Some(predicate) {
                return Err(invalid());
            }
            let application = theorem(
                replay.cas,
                replay.authorities,
                *authority,
                replay.context,
                budget,
            )?;
            if !matches!(
                &application.judgment.statement,
                Statement::PredicateFact { region, predicate: proved }
                    if region == &node.domain && proved == predicate
            ) {
                return Err(invalid());
            }
            state
                .rest
                .push(u32::try_from(index).map_err(|_| invalid())?);
        }
        Form::Future { child } => {
            let slot = state
                .used_children
                .get_mut(*child as usize)
                .ok_or_else(invalid)?;
            *slot = true;
            state
                .future
                .push(u32::try_from(index).map_err(|_| invalid())?);
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::fixture::fixture;
    use super::{Edge, Expected, Form, Node, Original, check, check_original};
    use crate::Handle;
    use crate::budget::{Budget, Limits};
    use crate::domain_model::{AmbientDomain, HeaderDraft, RegionDraft, RegionExpr};
    use crate::enclosure::lc_joint::Question;
    use crate::graph::{Draft, Reference};
    use crate::model::{Declaration, Environment, PredicateKind};
    use crate::proof_model::{ApplicationDraft, Certificate, Statement, VerifiedWitness};
    use crate::region::RegionCertificate;
    use crate::rule::Primitive;
    use crate::solving::{
        CertificateTotalPredicateSplit, PredicateSplitMode, SolveCertificate, SolveSchema,
    };
    use crate::testing::common::{TestResult, real};
    use crate::testing::native::{Fixture, admit, predicate};

    fn budget() -> TestResult<Budget> {
        Ok(Budget::new(Limits::blind_cubic())?)
    }

    /// ´test:unit:lc-future-union-independent-original-binders´
    #[test]
    fn independent_original_binders() -> TestResult {
        let fixture = Fixture::new()?;
        let question = Question {
            context: fixture.context.clone(),
            variables: vec![fixture.x.clone()],
            constraints: Vec::new(),
            predicates: Vec::new(),
            denominators: Vec::new(),
            queries: Vec::new(),
            solve_problem: None,
            solve_domain: None,
        };
        let nodes = [Node {
            domain: fixture.domain.clone(),
            binders: vec![fixture.x.clone()],
            constraints: Vec::new(),
            form: Form::Future { child: 0 },
        }];
        let pending = check_original(
            &fixture.cas,
            &Original {
                question: &question,
                domain: &fixture.domain,
                rest: None,
                child_count: 1,
            },
            &nodes,
            &[],
            &mut budget()?,
        )?;
        assert_eq!(pending.future, [0]);
        let changed = Question {
            variables: Vec::new(),
            ..question
        };
        let refusal = check_original(
            &fixture.cas,
            &Original {
                question: &changed,
                domain: &fixture.domain,
                rest: None,
                child_count: 1,
            },
            &nodes,
            &[],
            &mut budget()?,
        )
        .expect_err("the producer's binder list must not replace the original root");
        assert_eq!(
            refusal.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    fn theorem(
        fixture: &mut Fixture,
        rule: Primitive,
        conclusion: Statement,
        certificate: Certificate,
    ) -> TestResult<VerifiedWitness> {
        let context = fixture.context.clone();
        Ok(fixture.cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule,
                context: context.clone(),
                conclusion,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            }],
            &mut budget()?,
        )?)
    }

    fn guard(fixture: &mut Fixture, truth: bool, predicate: &Handle) -> TestResult<Handle> {
        admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression: if truth {
                    RegionExpr::GuardTrue {
                        base: Reference::Existing(fixture.domain.clone()),
                        predicate: Reference::Existing(predicate.clone()),
                    }
                } else {
                    RegionExpr::GuardFalse {
                        base: Reference::Existing(fixture.domain.clone()),
                        predicate: Reference::Existing(predicate.clone()),
                    }
                },
            }),
        )
    }

    fn empty(fixture: &mut Fixture) -> TestResult<Handle> {
        admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression: RegionExpr::Empty,
            }),
        )
    }

    /// ´test:unit:lc-future-union-constructed-complement-needs-disjointness´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the fixture separately checks the cover, disjointness and each regional edge"
    )]
    fn constructed_complement_needs_its_disjointness() -> TestResult {
        let mut fixture = Fixture::new()?;
        let x = fixture.x.clone();
        let zero = fixture.zero.clone();
        let header = fixture.header.clone();
        let equality = predicate(&mut fixture.cas, &header, PredicateKind::Equal, &[x, zero])?;
        let yes = guard(&mut fixture, true, &equality)?;
        let no = guard(&mut fixture, false, &equality)?;
        let domain = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression: RegionExpr::Union(vec![
                    Reference::Existing(yes.clone()),
                    Reference::Existing(no.clone()),
                ]),
            }),
        )?;
        let cover = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Cover {
                domain: domain.clone(),
                members: vec![yes.clone(), no.clone()],
            },
            Certificate::None,
        )?;
        let disjoint = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Disjoint {
                left: yes.clone(),
                right: no.clone(),
            },
            Certificate::None,
        )?;
        let yes_subset = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: yes.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
        )?;
        let no_subset = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: no.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
        )?;
        let nodes = [
            Node {
                domain: domain.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Split {
                    authority: 0,
                    disjoint: Some(1),
                    edges: [
                        Edge {
                            cell: yes.clone(),
                            target: 1,
                            within_parent: Some(2),
                            into_target: None,
                        },
                        Edge {
                            cell: no.clone(),
                            target: 2,
                            within_parent: Some(3),
                            into_target: None,
                        },
                    ],
                },
            },
            Node {
                domain: yes,
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Future { child: 0 },
            },
            Node {
                domain: no,
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Future { child: 1 },
            },
        ];
        let expected = Expected {
            context: &fixture.context,
            domain: &domain,
            binders: &[],
            constraints: &[],
            rest: None,
            child_count: 2,
        };
        let authorities = [&cover, &disjoint, &yes_subset, &no_subset];
        let accepted = check(
            &fixture.cas,
            &expected,
            &nodes,
            &authorities,
            &mut budget()?,
        )?;
        assert_eq!(accepted.future, [1, 2]);
        let mut forged = nodes;
        let Form::Split { disjoint, .. } = &mut forged[0].form else {
            return Err("expected constructed split".into());
        };
        *disjoint = Some(0);
        let fault = check(
            &fixture.cas,
            &expected,
            &forged,
            &authorities,
            &mut budget()?,
        )
        .expect_err("cover theorem does not prove disjointness");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-exclusion-needs-empty-proof´
    #[test]
    fn excluded_cell_needs_its_own_empty_proof() -> TestResult {
        let mut fixture = Fixture::new()?;
        let domain = empty(&mut fixture)?;
        let proved = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Empty {
                region: domain.clone(),
            },
            Certificate::None,
        )?;
        let unrelated = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: domain.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
        )?;
        let nodes = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Excluded { authority: 0 },
        }];
        let expected = Expected {
            context: &fixture.context,
            domain: &domain,
            binders: &[],
            constraints: &[],
            rest: None,
            child_count: 0,
        };
        let accepted = check(&fixture.cas, &expected, &nodes, &[&proved], &mut budget()?)?;
        assert_eq!(accepted.excluded, [0]);
        let forged = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Excluded { authority: 1 },
        }];
        let fault = check(
            &fixture.cas,
            &expected,
            &forged,
            &[&proved, &unrelated],
            &mut budget()?,
        )
        .expect_err("unrelated checked theorem does not prove the cell empty");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-exclusion-from-contradiction´
    #[test]
    fn contradictory_cell_uses_checked_empty_judgment() -> TestResult {
        let mut fixture = Fixture::new()?;
        let x = fixture.x.clone();
        let zero = fixture.zero.clone();
        let header = fixture.header.clone();
        let equality = predicate(&mut fixture.cas, &header, PredicateKind::Equal, &[x, zero])?;
        let yes = guard(&mut fixture, true, &equality)?;
        let no = guard(&mut fixture, false, &equality)?;
        let domain = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression: RegionExpr::Meet(vec![
                    Reference::Existing(yes),
                    Reference::Existing(no),
                ]),
            }),
        )?;
        let proof = theorem(
            &mut fixture,
            Primitive::RegionDecide,
            Statement::Empty {
                region: domain.clone(),
            },
            Certificate::Region(RegionCertificate {
                cuts: vec![crate::Rational::zero()],
                membership: vec![vec![false, false, false]],
            }),
        )?;
        let nodes = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Excluded { authority: 0 },
        }];
        check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 0,
            },
            &nodes,
            &[&proof],
            &mut budget()?,
        )?;
        Ok(())
    }

    /// ´test:unit:lc-future-union-rest-has-checked-predicate´
    #[test]
    fn rest_cell_needs_its_checked_predicate() -> TestResult {
        let mut fixture = Fixture::new()?;
        let x = fixture.x.clone();
        let zero = fixture.zero.clone();
        let header = fixture.header.clone();
        let predicate = predicate(&mut fixture.cas, &header, PredicateKind::Equal, &[x, zero])?;
        let domain = guard(&mut fixture, true, &predicate)?;
        let proved = theorem(
            &mut fixture,
            Primitive::RegionDecide,
            Statement::PredicateFact {
                region: domain.clone(),
                predicate: predicate.clone(),
            },
            Certificate::Region(RegionCertificate {
                cuts: vec![crate::Rational::zero()],
                membership: vec![vec![false, true, false], vec![false, true, false]],
            }),
        )?;
        let nodes = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Rest {
                predicate: predicate.clone(),
                authority: 0,
            },
        }];
        let accepted = check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &domain,
                binders: &[],
                constraints: &[],
                rest: Some(&predicate),
                child_count: 0,
            },
            &nodes,
            &[&proved],
            &mut budget()?,
        )?;
        assert_eq!(accepted.rest, [0]);
        let fault = check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 0,
            },
            &nodes,
            &[&proved],
            &mut budget()?,
        )
        .expect_err("original root did not authorize a rest outcome");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-expected-constraints-and-child-count´
    #[test]
    fn original_occurrences_and_child_count_are_independent() -> TestResult {
        let mut fixture = Fixture::new()?;
        let x = fixture.x.clone();
        let zero = fixture.zero.clone();
        let header = fixture.header.clone();
        let constraint = predicate(&mut fixture.cas, &header, PredicateKind::Equal, &[x, zero])?;
        let domain = fixture.domain.clone();
        let occurrences = [constraint.clone(), constraint.clone()];
        let nodes = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: occurrences.to_vec(),
            form: Form::Future { child: 0 },
        }];
        let expected = Expected {
            context: &fixture.context,
            domain: &domain,
            binders: &[],
            constraints: &occurrences,
            rest: None,
            child_count: 1,
        };
        let pending = check(&fixture.cas, &expected, &nodes, &[], &mut budget()?)?;
        assert_eq!(pending.future, [0]);
        let mut narrow_original = Limits::blind_cubic();
        narrow_original.matrix_entries = (occurrences.len() - 1) as u64;
        let fault = check(
            &fixture.cas,
            &expected,
            &nodes,
            &[],
            &mut Budget::new(narrow_original)?,
        )
        .expect_err("original occurrences exceed the declared finite envelope");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::MatrixEntries,
                ..
            }
        ));
        let mut narrow_records = Limits::blind_cubic();
        narrow_records.staged_vertices = nodes.len() as u64;
        let fault = check(
            &fixture.cas,
            &expected,
            &nodes,
            &[],
            &mut Budget::new(narrow_records)?,
        )
        .expect_err("the root node and expected child exceed the record envelope");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedVertices,
                ..
            }
        ));
        let wrong_context = Expected {
            context: &fixture.header,
            domain: &domain,
            binders: &[],
            constraints: &occurrences,
            rest: None,
            child_count: 1,
        };
        let fault = check(&fixture.cas, &wrong_context, &nodes, &[], &mut budget()?)
            .expect_err("header handle is not the expected proof context");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::Reference)
        );
        let shortened = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: vec![constraint],
            form: Form::Future { child: 0 },
        }];
        let fault = check(&fixture.cas, &expected, &shortened, &[], &mut budget()?)
            .expect_err("one repeated original occurrence was omitted");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let missing_child = Expected {
            child_count: 2,
            ..expected
        };
        let fault = check(&fixture.cas, &missing_child, &nodes, &[], &mut budget()?)
            .expect_err("one expected child has no source cell");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-cover-edge-and-depth-envelopes´
    #[test]
    fn cover_edges_and_longest_path_have_separate_limits() -> TestResult {
        let fixture = Fixture::new()?;
        let domain = fixture.domain.clone();
        let identity = |target| Edge {
            cell: domain.clone(),
            target,
            within_parent: None,
            into_target: None,
        };
        let nodes = [
            Node {
                domain: domain.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Identity(identity(1)),
            },
            Node {
                domain: domain.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Identity(identity(2)),
            },
            Node {
                domain: domain.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Future { child: 0 },
            },
        ];
        let expected = Expected {
            context: &fixture.context,
            domain: &domain,
            binders: &[],
            constraints: &[],
            rest: None,
            child_count: 1,
        };
        let accepted = check(&fixture.cas, &expected, &nodes, &[], &mut budget()?)?;
        assert_eq!(accepted.future, [2]);

        let mut one_edge = Limits::blind_cubic();
        one_edge.staged_edges = 1;
        let fault = check(
            &fixture.cas,
            &expected,
            &nodes,
            &[],
            &mut Budget::new(one_edge)?,
        )
        .expect_err("two cover edges exceed the declared finite edge envelope");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedEdges,
                ..
            }
        ));

        let mut one_step = Limits::blind_cubic();
        one_step.depth = 1;
        let fault = check(
            &fixture.cas,
            &expected,
            &nodes,
            &[],
            &mut Budget::new(one_step)?,
        )
        .expect_err("the second edge exceeds the declared longest path");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Depth,
                ..
            }
        ));
        Ok(())
    }

    /// ´test:unit:lc-future-union-expected-root-header´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the fixture separately exercises same-header success and two distinct root-scope refusals"
    )]
    fn expected_root_domain_belongs_to_its_context() -> TestResult {
        let mut fixture = Fixture::new()?;
        let domain = fixture.domain.clone();
        let positive = [Node {
            domain: domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Future { child: 0 },
        }];
        check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 1,
            },
            &positive,
            &[],
            &mut budget()?,
        )?;
        let foreign_header = admit(
            &mut fixture.cas,
            Draft::Header(HeaderDraft::Core(Environment {
                declarations: vec![Declaration {
                    key: "y".into(),
                    display_name: "y".into(),
                    sort: real(),
                }],
                ..Environment::default()
            })),
        )?;
        let foreign_domain = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(foreign_header),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("y".into()),
                expression: RegionExpr::Ambient,
            }),
        )?;
        let forged = [Node {
            domain: foreign_domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Future { child: 0 },
        }];
        let fault = check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &foreign_domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 1,
            },
            &forged,
            &[],
            &mut budget()?,
        )
        .expect_err("a same-store foreign domain is not this expected context's root");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let scoped_domain = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: vec![vec![crate::model::AtomicSort::Scalar(
                    crate::model::Field::Real,
                )]],
                ambient: AmbientDomain::Real("x".into()),
                expression: RegionExpr::Ambient,
            }),
        )?;
        let scoped = [Node {
            domain: scoped_domain.clone(),
            binders: Vec::new(),
            constraints: Vec::new(),
            form: Form::Future { child: 0 },
        }];
        let fault = check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &scoped_domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 1,
            },
            &scoped,
            &[],
            &mut budget()?,
        )
        .expect_err("a binder-local domain cannot replace the expected root domain");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-union-checked-shared-edge-inclusion´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the fixture builds checked statements for both incoming edges"
    )]
    fn second_parent_must_prove_its_own_shared_edge() -> TestResult {
        let mut fixture = Fixture::new()?;
        let x = fixture.x.clone();
        let zero = fixture.zero.clone();
        let header = fixture.header.clone();
        let equality = predicate(&mut fixture.cas, &header, PredicateKind::Equal, &[x, zero])?;
        let zero_cell = guard(&mut fixture, true, &equality)?;
        let nonzero_cell = guard(&mut fixture, false, &equality)?;
        let domain = fixture.domain.clone();
        let expression = fixture.x.clone();
        let cover = theorem(
            &mut fixture,
            Primitive::Solve(SolveSchema::TotalPredicateSplit),
            Statement::Cover {
                domain: domain.clone(),
                members: vec![zero_cell.clone(), nonzero_cell.clone()],
            },
            Certificate::Solve(Box::new(SolveCertificate::TotalPredicateSplit(
                CertificateTotalPredicateSplit {
                    mode: PredicateSplitMode::ZeroNonzero,
                    expression,
                    region: domain.clone(),
                    children: vec![zero_cell.clone(), nonzero_cell.clone()],
                    branches: Vec::new(),
                    cover: None,
                },
            ))),
        )?;
        let zero_subset = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: zero_cell.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
        )?;
        let nonzero_subset = theorem(
            &mut fixture,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: nonzero_cell.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
        )?;
        let nodes = vec![
            Node {
                domain: domain.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Split {
                    authority: 0,
                    disjoint: None,
                    edges: [
                        Edge {
                            cell: zero_cell.clone(),
                            target: 1,
                            within_parent: Some(1),
                            into_target: None,
                        },
                        Edge {
                            cell: nonzero_cell.clone(),
                            target: 2,
                            within_parent: Some(2),
                            into_target: None,
                        },
                    ],
                },
            },
            Node {
                domain: zero_cell.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Identity(Edge {
                    cell: zero_cell,
                    target: 3,
                    within_parent: None,
                    into_target: Some(1),
                }),
            },
            Node {
                domain: nonzero_cell.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Identity(Edge {
                    cell: nonzero_cell,
                    target: 3,
                    within_parent: None,
                    into_target: Some(2),
                }),
            },
            Node {
                domain: domain.clone(),
                binders: Vec::new(),
                constraints: Vec::new(),
                form: Form::Future { child: 0 },
            },
        ];
        let authorities = [&cover, &zero_subset, &nonzero_subset];
        let positive = check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 1,
            },
            &nodes,
            &authorities,
            &mut budget()?,
        )?;
        assert_eq!(positive.future, [3]);
        let mut forged = nodes;
        let Form::Identity(edge) = &mut forged[2].form else {
            return Err("expected shared edge".into());
        };
        edge.into_target = Some(1);
        let fault = check(
            &fixture.cas,
            &Expected {
                context: &fixture.context,
                domain: &domain,
                binders: &[],
                constraints: &[],
                rest: None,
                child_count: 1,
            },
            &forged,
            &authorities,
            &mut budget()?,
        )
        .expect_err("second edge cited the first edge's theorem");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the control keeps repeated and foreign original occurrences separate"
    )]
    fn original_integer_cells_keep_residual_occurrences() -> TestResult {
        let fixture = fixture()?;
        let authorities = [
            &fixture.bounds,
            &fixture.cover,
            &fixture.wide_bounds,
            &fixture.subsets[0],
            &fixture.subsets[1],
        ];
        let question = Question {
            context: fixture.context.clone(),
            variables: vec![fixture.k.clone()],
            constraints: Vec::new(),
            predicates: Vec::new(),
            denominators: Vec::new(),
            queries: Vec::new(),
            solve_problem: None,
            solve_domain: None,
        };
        let original = Original {
            question: &question,
            domain: &fixture.domain,
            rest: None,
            child_count: 2,
        };
        assert_eq!(
            check_original(
                &fixture.cas,
                &original,
                &fixture.nodes,
                &authorities,
                &mut budget()?,
            )?
            .future,
            [1, 2]
        );
        let correlated = Question {
            constraints: vec![
                fixture.zero_expression.clone(),
                fixture.zero_expression.clone(),
            ],
            predicates: vec![
                fixture.zero_expression.clone(),
                fixture.zero_expression.clone(),
            ],
            ..question.clone()
        };
        let correlated_original = Original {
            question: &correlated,
            ..original
        };
        let correlated_nodes: Vec<_> = fixture
            .nodes
            .iter()
            .cloned()
            .map(|mut node| {
                node.constraints = correlated.constraints.clone();
                node
            })
            .collect();
        check_original(
            &fixture.cas,
            &correlated_original,
            &correlated_nodes,
            &authorities,
            &mut budget()?,
        )?;
        let missing: Vec<_> = correlated_nodes
            .iter()
            .cloned()
            .map(|mut node| {
                node.constraints.pop();
                node
            })
            .collect();
        let refusal = check_original(
            &fixture.cas,
            &correlated_original,
            &missing,
            &authorities,
            &mut budget()?,
        )
        .expect_err("each repeated original occurrence remains present");
        assert_eq!(
            refusal.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let refusal = check_original(
            &fixture.cas,
            &correlated_original,
            &fixture.nodes,
            &authorities,
            &mut budget()?,
        )
        .expect_err("the original residual cannot be omitted");
        assert_eq!(
            refusal.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let foreign = Question {
            constraints: vec![fixture.foreign_expression.clone()],
            predicates: vec![fixture.foreign_expression.clone()],
            ..question.clone()
        };
        let foreign_nodes: Vec<_> = fixture
            .nodes
            .iter()
            .cloned()
            .map(|mut node| {
                node.constraints = foreign.constraints.clone();
                node
            })
            .collect();
        check_original(
            &fixture.cas,
            &Original {
                question: &foreign,
                ..original
            },
            &foreign_nodes,
            &authorities,
            &mut budget()?,
        )?;
        Ok(())
    }

    /// ´test:unit:lc-future-union-checked-signed-integer-cells´
    #[test]
    fn signed_integer_cells_keep_ordered_bounds() -> TestResult {
        let fixture = fixture()?;
        let authorities = [
            &fixture.bounds,
            &fixture.cover,
            &fixture.wide_bounds,
            &fixture.subsets[0],
            &fixture.subsets[1],
        ];
        let expected = Expected {
            context: &fixture.context,
            domain: &fixture.domain,
            binders: std::slice::from_ref(&fixture.k),
            constraints: &[],
            rest: None,
            child_count: 2,
        };
        check(
            &fixture.cas,
            &expected,
            &fixture.nodes,
            &authorities,
            &mut budget()?,
        )?;
        let mut reversed = fixture.nodes.clone();
        if let Form::IntegerCells { edges, .. } = &mut reversed[0].form {
            edges.swap(0, 1);
        }
        let order_refusal = check(
            &fixture.cas,
            &expected,
            &reversed,
            &authorities,
            &mut budget()?,
        )
        .expect_err("reversed cells do not enumerate consecutive signed values");
        assert_eq!(
            order_refusal.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        let mut changed = fixture.nodes.clone();
        if let Form::IntegerCells { bounds, .. } = &mut changed[0].form {
            *bounds = 2;
        }
        let refusal = check(
            &fixture.cas,
            &expected,
            &changed,
            &authorities,
            &mut budget()?,
        )
        .expect_err("a changed inclusive bound cannot reuse the checked cell");
        assert_eq!(
            refusal.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }
}
