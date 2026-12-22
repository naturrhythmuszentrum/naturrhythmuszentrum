// SPDX-License-Identifier: AGPL-3.0-only
//! Checker-built graph form of one complete original future source branch.

#![cfg_attr(
    not(test),
    expect(dead_code, reason = "the checked map consumes the rebuilt graph fibre")
)]
#![expect(
    clippy::redundant_pub_crate,
    reason = "the bridge relation is retained by the graph owner"
)]

mod child;
pub(super) mod direction;
pub(super) mod domain;
mod map;
pub(crate) mod relation;
mod service;
mod steps;
mod wire;

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{
    AmbientDomain, ContextDraft, HeaderDraft, Layer, RegionDraft, RegionExpr,
};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_affine_fibre::{
    ClockPhaseSourceKind, TimingClockPhaseSourceKind, TimingSourceKind,
};
use crate::enclosure::lc_future_ray::{self, FutureRayForm, FutureRayRequest, FutureRaySource};
use crate::enclosure::lc_joint::{Question, authenticate_original_question};
use crate::graph::{AssumptionDraft, Draft, ExpressionDraft, Reference, Vertex};
use crate::model::{AtomicSort, Constant, Declaration, Field, Operator, PredicateKind, Sort};
use crate::proof_model::{
    ApplicationDraft, Certificate, DomainContract, Statement, VerifiedWitness,
};
use crate::rule::Primitive;
use crate::substitution::Substitution;
use crate::{Cas, Fault, Handle, InvalidCode, Location, Rational};
use std::collections::BTreeMap;
use std::mem::size_of;

/// Resource and refusal site for graph elaboration.
const AT: Location = Location::new("LC future fibre graph");

/// Closed first graph-to-fibre bridge; forward and lifting are disjoint tags.
pub(crate) const SCHEMA: crate::proof::LemmaSchema = crate::proof::LemmaSchema {
    name: "lc-future-fibre-map",
    label: "thm:cas:lc-future-fibre-map",
    version: 1,
    standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
    statement: "One checked whole-domain map from an independently expected original LC source cell into a checker-rebuilt future fibre, or a separately checked total time-independent lifting back to that cell, preserves the future phase on the stated ray. Neither direction asserts a witness or the opposite direction.",
    premises: "Authenticated revision-one future-ray source and its original request; complete independently supplied graph root and ordered source associations; checked guarded-domain inclusion and definedness; every substituted target predicate through an explicit closed occurrence path; exact scoped phase identity and positive-rate premise; for a lifting, every root residual and nonzero guard. An invertible claim additionally requires both checked directions and both component compositions.",
};

/// Independently associated original coordinates, in their physical roles.
/// `time` is present only for an independent timing observation; `error` only
/// for an observation with independent timestamp error.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ObservationCoordinates {
    /// Independent physical timestamp, for timing-only observations.
    pub time: Option<Handle>,
    /// Independent timestamp error, for timing-clock-phase observations.
    pub error: Option<Handle>,
    /// Original Integer turn coordinate shared by both phase layers.
    pub turn: Handle,
}

/// The complete original Real and Integer frame used by one source kind.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Coordinates {
    /// Positive physical rate.
    pub rate: Handle,
    /// Physical phase at the common epoch.
    pub initial: Handle,
    /// One shared physical clock displacement.
    pub clock: Option<Handle>,
    /// One shared measured phase displacement.
    pub offset: Option<Handle>,
    /// Ordered observation coordinates and turns.
    pub observations: Vec<ObservationCoordinates>,
}

/// A separate ordered declaration occurrence, even if its graph predicates
/// are shared with an earlier declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Occurrence {
    /// Position in the complete original declaration order.
    pub source_position: u32,
    /// Authenticated version at that original position.
    pub version: u64,
    /// Inclusive lower comparison of the original expression.
    pub lower: Handle,
    /// Inclusive upper comparison of the original expression.
    pub upper: Handle,
}

/// The original graph before projection or elimination.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Fibre {
    /// Real coordinates and fixed Integer turns in original order.
    pub coordinates: Vec<Handle>,
    /// Complete original support inventory, repeats retained.
    pub occurrences: Vec<Occurrence>,
    /// Explicit positive-rate premise.
    pub rate_positive: Handle,
    /// Measured phase with its selected turn removed.
    pub phase: Vec<Handle>,
    /// Physical phase with that same selected turn removed.
    pub physical_phase: Vec<Handle>,
    /// Future physical phase at the requested time coordinate.
    pub future_phase: Handle,
}

/// A checked positional comparison with the independently supplied graph root.
/// Residual predicates remain original obligations; this record grants no map
/// or lifting direction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct BoundFibre {
    /// Ordered original positions for the physical coordinate and turn roles.
    pub roles: Vec<u32>,
    /// Original constraint positions for every lower and upper source occurrence.
    pub occurrences: Vec<[u32; 2]>,
    /// Original constraints outside the exact source occurrence list.
    pub residual_constraints: Vec<u32>,
}

/// Fresh child coordinates in the extended graph header. Shared rate, offset
/// and turn coordinates keep their exact authenticated original identities.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct AffineCoordinates {
    /// Measured intercept gamma in the lifted affine fibre.
    pub gamma: Handle,
    /// Rate-scaled common clock offset z.
    pub z: Handle,
    /// Rate-scaled independent errors, in observation order.
    pub errors: Vec<Handle>,
}

/// Deterministically constructed candidate map bodies. This record carries
/// no direction: a checker must prove domain transport, definedness, phase
/// correspondence and both compositions before issuing such a conclusion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct MapBodies {
    /// Original coordinates expressed in child coordinates, in root order.
    pub lifting: Vec<Handle>,
    /// Child coordinates expressed in original coordinates, in child order.
    pub forward: Vec<Handle>,
    /// Original rate denominators used by the lifting body.
    pub denominators: Vec<Handle>,
}

/// A checker-created graph extension for independent affine child coordinates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ExtendedFrame {
    /// Conservative extension of the independent root's declaration header.
    pub header: Handle,
    /// Original coordinates re-declared under that extension, in the same roles.
    pub original: Coordinates,
    /// Fresh gamma, z and independent w coordinates.
    pub child: AffineCoordinates,
    /// The same future coordinate in the extended header.
    pub future_time: Handle,
}

/// One component of a checked composite tuple, including trivial identities.
#[derive(Clone, Debug)]
struct Composition {
    /// Ordered coordinate position, including components that are identities.
    index: u32,
    /// Expression after simultaneous substitution.
    composed: Handle,
    /// Exact identity coordinate in the same frame.
    target: Handle,
    /// Checked equality for a nonidentical graph expression.
    proof: Option<VerifiedWitness>,
}

/// Checked scalar identities in a fresh positive-rate graph context. These
/// witnesses alone do not prove source-region transport or a map direction.
#[derive(Clone, Debug)]
struct MapAlgebra {
    /// Full positive-rate domain of each closed identity.
    domain: Handle,
    /// Checker-created context for that domain.
    context: Handle,
    /// Explicit positive-rate hypothesis that a later domain implication must prove.
    positive_premise: Handle,
    /// Original tuple components after lifting the forward tuple.
    original_compositions: Vec<Composition>,
    /// Child tuple components after forwarding the lifted tuple.
    child_compositions: Vec<Composition>,
    /// Exact plain or narrow phase identity on the same future coordinate.
    phase: VerifiedWitness,
    /// Phase identity after the independently checked inverse substitution.
    reverse_phase: VerifiedWitness,
}

/// Independent root and checked child for one pending source attachment.
#[derive(Clone, Copy)]
pub(crate) struct ExpectedAttachment<'a> {
    /// Original graph question received outside the child proposal.
    pub(super) question: &'a Question,
    /// Candidate original leaf cell; only the inventory cover may validate it.
    pub(super) cell: &'a Handle,
    /// Full original source and time scope.
    pub(super) sources: &'a FutureRayRequest,
    /// Exact graph role association of this original source.
    pub(super) coordinates: &'a Coordinates,
    /// Original variable positions for those roles.
    pub(super) roles: &'a [u32],
    /// Original constraint positions for every source declaration.
    pub(super) occurrences: &'a [[u32; 2]],
    /// Original and child branch positions, not selector labels.
    pub(super) branch: [u32; 2],
    /// Exact future coordinate in the independent root frame.
    pub(super) future_time: &'a Handle,
    /// Independently expected child request and checked receipt.
    pub(super) child: &'a FutureRayRequest,
    /// Graph-owned checked child theorem.
    pub(super) checked: &'a crate::graph::CheckedFutureRay,
    /// First time in the union's requested domain.
    pub(super) start: &'a PiAffine,
}

/// A checked source attachment with no original-to-child map direction yet.
#[derive(Clone, Debug)]
pub(super) struct PendingAttachment {
    /// Complete original graph reconstructed from the authenticated source.
    fibre: Fibre,
    /// Exact source positions in the independent root, with residuals retained.
    bound: BoundFibre,
    /// Original guarded source question over the still-pending leaf cell.
    root_domain: Handle,
    /// Checked inclusion path through every ordered original guard.
    root_chain: domain::RootChain,
    /// Full guarded root rebuilt in the checked affine header, when present.
    extended_root: Option<Handle>,
    /// Full child source graph, rebuilt only from the authenticated child.
    child: Option<child::ChildFibre>,
    /// Every child source predicate and the positive-rate denominator guard.
    child_domain: Option<Handle>,
    /// Checker-created affine child frame, if this source has one.
    frame: Option<ExtendedFrame>,
    /// Candidate forward and lifting map bodies without a verdict tag.
    map: Option<MapBodies>,
    /// Closed scalar identities, still conditional on root and child domains.
    algebra: Option<MapAlgebra>,
    /// Both local phase identities on their complete source-fibre domains.
    phases: Option<[direction::PhaseTransport; 2]>,
}

/// One complete source-fibre implication, still awaiting checked transport
/// from the independently expected original root cell.
#[derive(Clone, Debug)]
pub(super) struct LocalDirection<'a> {
    /// Full guarded source-fibre domain for this one implication.
    domain: Handle,
    /// Forward and lifting remain distinct results.
    direction: direction::Direction,
    /// Affine phase proof; timing uses exact graph identity.
    phase: Option<&'a direction::PhaseTransport>,
}

/// Compose the complete ordered source strips with the phase proof. This
/// result does not authenticate the root cell or grant original strength.
fn check_local_direction<'a>(
    cas: &mut Cas,
    attachment: &'a PendingAttachment,
    direction: direction::Direction,
    paths: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<LocalDirection<'a>, Fault> {
    let child = attachment.child.as_ref().ok_or_else(invalid)?;
    let map = attachment.map.as_ref().ok_or_else(invalid)?;
    if let (Some(frame), Some(algebra), Some(phases)) = (
        attachment.frame.as_ref(),
        attachment.algebra.as_ref(),
        attachment.phases.as_ref(),
    ) {
        let domain = direction::check(cas, frame, child, map, direction, paths, budget)?;
        let phase = phases
            .iter()
            .find(|proof| proof.direction == direction)
            .ok_or_else(invalid)?;
        budget.work(1, AT)?;
        if phase.domain != domain || phase.positive.positive_region != algebra.domain {
            return Err(invalid());
        }
        return Ok(LocalDirection {
            domain,
            direction,
            phase: Some(phase),
        });
    }
    // The timing graph is an identity before its separately checked
    // timestamp projection; it never receives an affine inverse claim.
    let coordinates = attachment.fibre.coordinates.len() as u64;
    let occurrences = attachment.fibre.occurrences.len() as u64;
    budget.work(
        coordinates
            .checked_mul(5)
            .and_then(|n| n.checked_add(occurrences.checked_mul(2)?))
            .and_then(|n| n.checked_add(5))
            .ok_or_else(invalid)?,
        AT,
    )?;
    let no_affine =
        attachment.frame.is_none() && attachment.algebra.is_none() && attachment.phases.is_none();
    let same_fibre = child.original == attachment.fibre
        && child.variables == attachment.fibre.coordinates
        && child.occurrences == attachment.fibre.occurrences
        && child.rate_positive == attachment.fibre.rate_positive
        && child.future_phase == attachment.fibre.future_phase;
    let identity_map = map.forward == attachment.fibre.coordinates
        && map.lifting == attachment.fibre.coordinates
        && map.denominators.is_empty();
    if !paths.is_empty() || !no_affine || !same_fibre || !identity_map {
        return Err(invalid());
    }
    Ok(LocalDirection {
        domain: attachment.child_domain.clone().ok_or_else(invalid)?,
        direction,
        phase: None,
    })
}

/// Verify that the checker-created affine header preserves the independent
/// original coordinate frame. This association grants no domain implication.
fn check_frame_extension(
    cas: &Cas,
    parent: &Handle,
    future_time: &Handle,
    original: &Fibre,
    frame: &ExtendedFrame,
    child: &child::ChildFibre,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let count = original.coordinates.len();
    budget.work(
        (count as u64)
            .checked_mul(4)
            .and_then(|n| n.checked_add(5))
            .ok_or_else(invalid)?,
        AT,
    )?;
    let extension = cas
        .state
        .header(cas.checked(&frame.header, budget)?, budget)?;
    if extension.parent != Some(cas.checked(parent, budget)?)
        || child.original.coordinates.len() != count
    {
        return Err(invalid());
    }
    for (old, lifted) in original
        .coordinates
        .iter()
        .zip(&child.original.coordinates)
        .chain(std::iter::once((future_time, &frame.future_time)))
    {
        let old = cas.state.expression(cas.checked(old, budget)?, budget)?;
        let lifted = cas.state.expression(cas.checked(lifted, budget)?, budget)?;
        if old.header != parent.logical_id()
            || lifted.header != frame.header.logical_id()
            || old.sort != lifted.sort
            || old.operator != lifted.operator
            || !matches!(old.operator, Operator::Free(_))
        {
            return Err(invalid());
        }
    }
    let lifted = &child.original;
    let same_lengths = original.occurrences.len() == lifted.occurrences.len()
        && original.phase.len() == lifted.phase.len()
        && original.physical_phase.len() == lifted.physical_phase.len();
    if !same_lengths {
        return Err(invalid());
    }
    same_extended_expression(
        cas,
        parent,
        &frame.header,
        &original.rate_positive,
        &lifted.rate_positive,
        budget,
    )?;
    same_extended_expression(
        cas,
        parent,
        &frame.header,
        &original.future_phase,
        &lifted.future_phase,
        budget,
    )?;
    for (old, new) in original.occurrences.iter().zip(&lifted.occurrences) {
        budget.work(2, AT)?;
        if old.source_position != new.source_position || old.version != new.version {
            return Err(invalid());
        }
        for (old, new) in [(&old.lower, &new.lower), (&old.upper, &new.upper)] {
            same_extended_expression(cas, parent, &frame.header, old, new, budget)?;
        }
    }
    for (old, new) in original
        .phase
        .iter()
        .zip(&lifted.phase)
        .chain(original.physical_phase.iter().zip(&lifted.physical_phase))
    {
        same_extended_expression(cas, parent, &frame.header, old, new, budget)?;
    }
    Ok(())
}

/// Compare an entire typed expression under one declared header extension.
/// Shared subexpressions may be revisited; the unfolded count prepays them.
fn same_extended_expression(
    cas: &Cas,
    parent: &Handle,
    extended: &Handle,
    original: &Handle,
    lifted: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let old = cas
        .state
        .expression(cas.checked(original, budget)?, budget)?;
    let new = cas.state.expression(cas.checked(lifted, budget)?, budget)?;
    let count = old.unfolded.max(new.unfolded);
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count
            .checked_mul((2 * size_of::<crate::graph::LogicalId>()) as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(count.checked_mul(6).ok_or_else(invalid)?, AT)?;
    let mut stack = Vec::new();
    stack
        .try_reserve_exact(usize::try_from(count).map_err(|_| invalid())?)
        .map_err(|_| Fault::allocation(AT))?;
    stack.push((original.logical_id(), lifted.logical_id()));
    let mut visited = 0_u64;
    while let Some((old, new)) = stack.pop() {
        visited = visited.checked_add(1).ok_or_else(invalid)?;
        if visited > count {
            return Err(invalid());
        }
        let old = cas.state.expression(old, budget)?;
        let new = cas.state.expression(new, budget)?;
        if old.header != parent.logical_id()
            || new.header != extended.logical_id()
            || old.scope != new.scope
            || old.sort != new.sort
            || old.layer != new.layer
            || old.space.is_some()
            || new.space.is_some()
            || old.domain.is_some()
            || new.domain.is_some()
            || old.attachment.is_some()
            || new.attachment.is_some()
            || !old.arms.is_empty()
            || !new.arms.is_empty()
            || old.operator != new.operator
            || old.operands.len() != new.operands.len()
        {
            return Err(invalid());
        }
        let next = stack
            .len()
            .checked_add(old.operands.len())
            .ok_or_else(invalid)?;
        if next > usize::try_from(count).map_err(|_| invalid())? {
            return Err(invalid());
        }
        stack.extend(
            old.operands
                .iter()
                .copied()
                .zip(new.operands.iter().copied()),
        );
    }
    Ok(())
}

/// Rebuild one original expression in the checker-created affine header.
/// The bounded postorder walk retains a single copy of each graph node, while
/// the unfolded count prepays every revisited edge of shared source syntax.
fn lift_original_expression(
    cas: &mut Cas,
    parent: &Handle,
    extended: &Handle,
    original: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let root = cas.checked(original, budget)?;
    let node = cas.state.expression(root, budget)?;
    if node.header != parent.logical_id() || !node.scope.is_empty() || node.binding.is_some() {
        return Err(invalid());
    }
    let count = node.unfolded;
    budget.check(BudgetKind::ProofNodes, count, AT)?;
    // One B-tree leaf can exceed the per-node share for a tiny graph.
    let map_ceiling = count
        .checked_mul(256)
        .and_then(|bytes| bytes.checked_add(512))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedPayloadBytes, map_ceiling, AT)?;
    budget.work(count.checked_mul(16).ok_or_else(invalid)?, AT)?;
    let capacity =
        usize::try_from(count.checked_mul(2).ok_or_else(invalid)?).map_err(|_| invalid())?;
    let mut pending = Vec::new();
    pending
        .try_reserve_exact(capacity)
        .map_err(|_| Fault::allocation(AT))?;
    pending.push((root, false));
    let mut copied = BTreeMap::new();
    let mut copied_bytes = 0_u64;
    let mut visits = 0_u64;
    while let Some((id, ready)) = pending.pop() {
        visits = visits.checked_add(1).ok_or_else(invalid)?;
        if visits > count.checked_mul(2).ok_or_else(invalid)? {
            return Err(invalid());
        }
        if copied.contains_key(&id) {
            continue;
        }
        let node = cas.state.expression(id, budget)?;
        if node.header != parent.logical_id()
            || !node.scope.is_empty()
            || node.binding.is_some()
            || node.space.is_some()
            || node.domain.is_some()
            || node.attachment.is_some()
            || !node.arms.is_empty()
            || !matches!(node.layer, Layer::Logic | Layer::Pointwise)
        {
            return Err(invalid());
        }
        if !ready {
            let operands = node.operands.clone();
            if pending
                .len()
                .checked_add(operands.len() + 1)
                .ok_or_else(invalid)?
                > capacity
            {
                return Err(invalid());
            }
            pending.push((id, true));
            pending.extend(operands.into_iter().rev().map(|operand| (operand, false)));
            continue;
        }
        let mut encoded = crate::encoding::Encoder::new(budget, AT);
        crate::encoding::operator(&node.operator, &mut encoded)?;
        let operator_bytes = encoded.finish().len() as u64;
        copied_bytes = copied_bytes
            .checked_add(operator_bytes)
            .ok_or_else(invalid)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            map_ceiling.checked_add(copied_bytes).ok_or_else(invalid)?,
            AT,
        )?;
        budget.work(operator_bytes, AT)?;
        let operator = node.operator.clone();
        let sort = node.sort.clone();
        let operands: Vec<_> = node
            .operands
            .iter()
            .map(|child| copied.get(child).cloned().ok_or_else(invalid))
            .collect::<Result<_, _>>()?;
        let lifted = graph_term(cas, extended, operator, sort, &operands, budget)?;
        copied.insert(id, lifted);
    }
    let lifted = copied.remove(&root).ok_or_else(invalid)?;
    same_extended_expression(cas, parent, extended, original, &lifted, budget)?;
    Ok(lifted)
}

/// Copy a closed Boolean graph predicate under the checked header extension.
/// Conditions retain their ordered arguments; expressions use the bounded
/// graph copier above. Neither constructor asserts that the predicate holds.
fn lift_original_predicate(
    cas: &mut Cas,
    parent: &Handle,
    extended: &Handle,
    original: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let node = cas.state.node(cas.checked(original, budget)?, budget)?;
    match node {
        Vertex::Expression(_) => lift_original_expression(cas, parent, extended, original, budget),
        Vertex::Condition(condition) => {
            if condition.header != parent.logical_id() || !condition.scope.is_empty() {
                return Err(invalid());
            }
            let kind = condition.kind.clone();
            let old = condition.arguments.clone();
            let count = old.len() as u64;
            budget.check(BudgetKind::ProofNodes, count, AT)?;
            budget.check(
                BudgetKind::StagedPayloadBytes,
                count
                    .checked_mul(size_of::<Handle>() as u64)
                    .ok_or_else(invalid)?,
                AT,
            )?;
            budget.work(count.checked_mul(4).ok_or_else(invalid)?, AT)?;
            let mut arguments = Vec::new();
            arguments
                .try_reserve_exact(old.len())
                .map_err(|_| Fault::allocation(AT))?;
            for value in old {
                let value = cas.handle(value);
                arguments.push(Reference::Existing(lift_original_expression(
                    cas, parent, extended, &value, budget,
                )?));
            }
            cas.admit(
                &[Draft::Condition {
                    header: Reference::Existing(extended.clone()),
                    scope: Vec::new(),
                    kind,
                    arguments,
                }],
                budget,
            )?
            .pop()
            .ok_or_else(invalid)
        }
        _ => Err(invalid()),
    }
}

/// A timing implication on one independently expected original cell. The
/// cover still has to authenticate that cell's place in the whole root.
#[derive(Debug)]
pub(super) struct RootTimingDirection {
    /// Full checked source attachment retained for later cover incidence.
    attachment: PendingAttachment,
    /// Exact original cell domain on which this one implication holds.
    domain: Handle,
    /// Forward and lifting are separate claims even for an identity graph.
    direction: direction::Direction,
    /// Checked inclusion or separately scoped restoration of the root cell.
    root_scope: RootScope,
}

/// The one whole-domain conclusion selected by an authenticated source kind.
/// The variants preserve the distinct frame and premise closures for replay.
#[derive(Debug)]
pub(super) enum RootDirection {
    /// An exact timing source retains its original timestamp coordinates.
    Timing(RootTimingDirection),
    /// A clock source uses a checked affine coordinate transport.
    Affine(RootAffineDirection),
}

/// Authenticate the source kind before choosing its whole-root implication.
/// A producer cannot select a weaker timing identity for an affine source.
fn check_root_direction(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    local_paths: &[direction::OccurrencePath<'_>],
    root_paths: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<RootDirection, Fault> {
    let attachment = check_pending_attachment(cas, expected, budget)?;
    check_root_direction_from_attachment(
        cas,
        expected,
        attachment,
        direction,
        local_paths,
        root_paths,
        budget,
    )
}

/// Use one previously checked source shape for a selected whole-root direction.
pub(super) fn check_root_direction_from_attachment(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    attachment: PendingAttachment,
    direction: direction::Direction,
    local_paths: &[direction::OccurrencePath<'_>],
    root_paths: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<RootDirection, Fault> {
    budget.work(1, AT)?;
    let source = &expected
        .sources
        .branches
        .get(expected.branch[0] as usize)
        .ok_or_else(invalid)?
        .source;
    match source {
        FutureRaySource::Timing(..) => {
            if !local_paths.is_empty() {
                return Err(invalid());
            }
            Ok(RootDirection::Timing(check_timing_root(
                cas, expected, attachment, direction, root_paths, budget,
            )?))
        }
        FutureRaySource::ClockPhase(..) | FutureRaySource::TimingClockPhase(..) => {
            Ok(RootDirection::Affine(check_affine_root(
                cas,
                expected,
                attachment,
                direction,
                local_paths,
                root_paths,
                budget,
            )?))
        }
    }
}

/// Compare an untrusted portable transcript with the receiver's independently
/// rebuilt graph, then replay its one tagged whole-domain implication.
fn replay_root_direction(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    local_paths: &[direction::OccurrencePath<'_>],
    root_paths: &[direction::OccurrencePath<'_>],
    certificate: &[u8],
    budget: &mut Budget,
) -> Result<RootDirection, Fault> {
    check_direction_wire(
        cas,
        expected,
        direction,
        local_paths,
        root_paths,
        certificate,
        budget,
    )?;
    check_root_direction(cas, expected, direction, local_paths, root_paths, budget)
}

/// Compare one portable direction with the receiver's independent request scope.
fn check_direction_wire(
    cas: &Cas,
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    local_paths: &[direction::OccurrencePath<'_>],
    root_paths: &[direction::OccurrencePath<'_>],
    certificate: &[u8],
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.check(BudgetKind::WitnessBytes, certificate.len() as u64, AT)?;
    budget.work((certificate.len() as u64).saturating_add(1), AT)?;
    if !certificate.starts_with(b"NRZLFBM1") {
        return Err(Fault::invalid(InvalidCode::UnsupportedVersion, AT));
    }
    let canonical = wire::encode(cas, expected, direction, local_paths, root_paths, budget)?;
    if canonical != certificate {
        return Err(invalid());
    }
    Ok(())
}

/// One checked root-to-child implication. Its direction is part of the proof
/// shape, and no union leaf consumes it before a complete checked bridge claim exists.
#[derive(Debug)]
pub(super) struct RootAffineDirection {
    /// Full checked source attachment retained for later cover incidence.
    attachment: PendingAttachment,
    /// The one implication proved by the checked local path.
    direction: direction::Direction,
    /// Full original root domain, independently authenticated.
    root_domain: Handle,
    /// Forward inclusion or separately checked reverse restoration.
    root_scope: RootScope,
}

/// Distinct root implications; no forward proof can be read as a Lift.
#[derive(Debug)]
enum RootScope {
    /// Every point of the guarded root reaches the original source fibre.
    Forward(domain::GuardInclusion),
    /// Every child point restores every true guard of the original root.
    Lifting(direction::ReverseRootGuards),
}

/// A guarded root implies its original source fibre when every source strip
/// and the positive-rate premise occur in the independently built guard meet.
/// Residual root guards only narrow this forward implication.
fn authenticate_affine_root_forward(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    attachment: &PendingAttachment,
    local: &LocalDirection<'_>,
    budget: &mut Budget,
) -> Result<domain::GuardInclusion, Fault> {
    let frame = attachment.frame.as_ref().ok_or_else(invalid)?;
    let child = attachment.child.as_ref().ok_or_else(invalid)?;
    let context = cas
        .state
        .context(cas.checked(&expected.question.context, budget)?, budget)?;
    let context_header = context.header_id;
    let assumption_count = context.assumptions.len();
    let cell = cas
        .state
        .region(cas.checked(expected.cell, budget)?, budget)?;
    let cell_header = cell.header;
    let cell_scope_empty = cell.scope.is_empty();
    let assignments = cell.ambient == AmbientDomain::Assignments;
    let count = expected.question.constraints.len();
    budget.work(
        (count as u64)
            .checked_add(expected.question.variables.len() as u64)
            .and_then(|n| n.checked_add(expected.question.queries.len() as u64))
            .and_then(|n| n.checked_add(6))
            .ok_or_else(invalid)?,
        AT,
    )?;
    if local.direction != direction::Direction::Forward
        || context_header != cell_header
        || !cell_scope_empty
        || !assignments
        || expected.question.queries.as_slice()
            != std::slice::from_ref(&attachment.fibre.future_phase)
        || attachment.root_chain.domain != attachment.root_domain
        || attachment.root_chain.path.len()
            != count + assumption_count + expected.question.denominators.len()
        || local.domain != child::original_domain(cas, frame, child, budget)?
    {
        return Err(invalid());
    }
    let root = attachment.extended_root.as_ref().ok_or_else(invalid)?;
    domain::forward_inclusion(
        cas,
        &frame.header,
        root,
        &frame.original.rate,
        &child.original.rate_positive,
        &child.original.occurrences,
        budget,
    )
}

/// Bind exactly one checked local direction to the independent guarded root.
/// Reverse paths cover every root residual as well as the source strips.
fn check_affine_root(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    attachment: PendingAttachment,
    direction: direction::Direction,
    local_paths: &[direction::OccurrencePath<'_>],
    root_paths: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<RootAffineDirection, Fault> {
    let local = check_local_direction(cas, &attachment, direction, local_paths, budget)?;
    check_affine_root_scope(cas, expected, &attachment, &local, budget)?;
    let fixed_coordinates = fixed_root_coordinates(expected, &attachment, budget)?;
    let root_scope = match direction {
        direction::Direction::Forward => {
            if !root_paths.is_empty() {
                return Err(invalid());
            }
            RootScope::Forward(authenticate_affine_root_forward(
                cas,
                expected,
                &attachment,
                &local,
                budget,
            )?)
        }
        direction::Direction::Lifting => {
            let frame = attachment.frame.as_ref().ok_or_else(invalid)?;
            let mut lifted_fixed = Vec::new();
            lifted_fixed
                .try_reserve_exact(fixed_coordinates.len())
                .map_err(|_| Fault::allocation(AT))?;
            for coordinate in &fixed_coordinates {
                lifted_fixed.push(redeclare(cas, &frame.header, coordinate, budget)?);
            }
            let child = attachment.child.as_ref().ok_or_else(invalid)?;
            let map = attachment.map.as_ref().ok_or_else(invalid)?;
            let root = attachment.extended_root.as_ref().ok_or_else(invalid)?;
            RootScope::Lifting(direction::check_root_reverse(
                cas,
                &frame.header,
                &frame.original.rate,
                &child.original.coordinates,
                &lifted_fixed,
                child,
                map,
                root,
                attachment.child_domain.as_ref().ok_or_else(invalid)?,
                root_paths,
                budget,
            )?)
        }
    };
    Ok(RootAffineDirection {
        root_domain: attachment.root_domain.clone(),
        attachment,
        direction,
        root_scope,
    })
}

/// Compare the complete independently supplied root with the checked local
/// affine implication. A local direction never authenticates the root itself.
fn check_affine_root_scope(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    attachment: &PendingAttachment,
    local: &LocalDirection<'_>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let frame = attachment.frame.as_ref().ok_or_else(invalid)?;
    let child = attachment.child.as_ref().ok_or_else(invalid)?;
    let cell = cas
        .state
        .region(cas.checked(expected.cell, budget)?, budget)?;
    let context = cas
        .state
        .context(cas.checked(&expected.question.context, budget)?, budget)?;
    let matching_header = context.header_id == cell.header;
    let closed_cell = cell.scope.is_empty() && cell.ambient == AmbientDomain::Assignments;
    let assumption_count = context.assumptions.len();
    let guard_count = expected
        .question
        .constraints
        .len()
        .checked_add(assumption_count)
        .and_then(|n| n.checked_add(expected.question.denominators.len()))
        .ok_or_else(invalid)?;
    budget.work(
        (expected.question.variables.len() as u64)
            .checked_add(expected.question.queries.len() as u64)
            .and_then(|n| n.checked_add(expected.question.constraints.len() as u64))
            .and_then(|n| n.checked_add(assumption_count as u64))
            .and_then(|n| n.checked_add(expected.question.denominators.len() as u64))
            .and_then(|n| n.checked_add(7))
            .ok_or_else(invalid)?,
        AT,
    )?;
    if !matching_header
        || !closed_cell
        || expected.question.queries.as_slice()
            != std::slice::from_ref(&attachment.fibre.future_phase)
        || attachment.root_chain.path.len() != guard_count
    {
        return Err(invalid());
    }
    let original_domain = child::original_domain(cas, frame, child, budget)?;
    if local.domain
        != match local.direction {
            direction::Direction::Forward => original_domain,
            direction::Direction::Lifting => attachment.child_domain.clone().ok_or_else(invalid)?,
        }
    {
        return Err(invalid());
    }
    Ok(())
}

/// Keep every original bridge coordinate while identifying fixed Integer selectors.
fn fixed_root_coordinates(
    expected: &ExpectedAttachment<'_>,
    attachment: &PendingAttachment,
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let variables = &expected.question.variables;
    let roles = &attachment.bound.roles;
    if variables.len() == attachment.fibre.coordinates.len()
        && variables == &attachment.fibre.coordinates
    {
        return Ok(Vec::new());
    }
    if roles.len() != attachment.fibre.coordinates.len() || variables.len() < roles.len() {
        return Err(invalid());
    }
    budget.work(
        (variables.len() as u64)
            .checked_mul(roles.len() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.check(BudgetKind::StagedVertices, variables.len() as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (variables.len() as u64)
            .checked_mul(std::mem::size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    for (coordinate, role) in attachment.fibre.coordinates.iter().zip(roles) {
        if variables.get(*role as usize) != Some(coordinate) {
            return Err(invalid());
        }
    }
    let mut fixed = Vec::new();
    fixed
        .try_reserve_exact(variables.len() - roles.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (index, variable) in variables.iter().enumerate() {
        if !roles.contains(&u32::try_from(index).map_err(|_| invalid())?) {
            fixed.push(variable.clone());
        }
    }
    Ok(fixed)
}

/// Bind the timing graph identity to an independent root only when its whole
/// guarded region and ordered phase query equal the rebuilt source fibre.
fn check_timing_root(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    attachment: PendingAttachment,
    direction: direction::Direction,
    root_paths: &[direction::OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<RootTimingDirection, Fault> {
    let local = check_local_direction(cas, &attachment, direction, &[], budget)?;
    budget.work(
        (expected.question.variables.len() as u64)
            .checked_add(expected.question.queries.len() as u64)
            .and_then(|n| n.checked_add(2))
            .ok_or_else(invalid)?,
        AT,
    )?;
    if attachment.frame.is_some()
        || expected.question.queries.as_slice()
            != std::slice::from_ref(&attachment.fibre.future_phase)
    {
        return Err(invalid());
    }
    let root_context = cas
        .state
        .context(cas.checked(&expected.question.context, budget)?, budget)?;
    let cell = cas
        .state
        .region(cas.checked(expected.cell, budget)?, budget)?;
    if cell.header != root_context.header_id
        || !cell.scope.is_empty()
        || cell.ambient != AmbientDomain::Assignments
    {
        return Err(invalid());
    }
    let header = cas.handle(root_context.header_id);
    let fixed_coordinates = fixed_root_coordinates(expected, &attachment, budget)?;
    let root_scope = match direction {
        direction::Direction::Forward => {
            if !root_paths.is_empty() {
                return Err(invalid());
            }
            RootScope::Forward(domain::forward_inclusion(
                cas,
                &header,
                &attachment.root_domain,
                &attachment.fibre.coordinates[0],
                &attachment.fibre.rate_positive,
                &attachment.fibre.occurrences,
                budget,
            )?)
        }
        direction::Direction::Lifting => RootScope::Lifting(direction::check_root_reverse(
            cas,
            &header,
            &attachment.fibre.coordinates[0],
            &attachment.fibre.coordinates,
            &fixed_coordinates,
            attachment.child.as_ref().ok_or_else(invalid)?,
            attachment.map.as_ref().ok_or_else(invalid)?,
            &attachment.root_domain,
            &local.domain,
            root_paths,
            budget,
        )?),
    };
    let domain = match direction {
        direction::Direction::Forward => attachment.root_domain.clone(),
        direction::Direction::Lifting => local.domain,
    };
    Ok(RootTimingDirection {
        attachment,
        domain,
        direction,
        root_scope,
    })
}

/// Authenticate one child source and reconstruct its original graph occurrence
/// inventory before any future map conclusion is considered.
#[expect(
    clippy::too_many_lines,
    reason = "source authentication and each checker-built child form share one pending boundary"
)]
pub(super) fn check_pending_attachment(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    budget: &mut Budget,
) -> Result<PendingAttachment, Fault> {
    budget.work(1, AT)?;
    authenticate_original_question(cas, expected.question, budget)?;
    let (child_context, _, child_proposal, child_key) =
        cas.checked_future_ray(expected.checked, budget)?;
    if child_context != &expected.question.context {
        return Err(invalid());
    }
    let expected_key = lc_future_ray::claim_key(
        cas,
        &expected.question.context,
        expected.child,
        child_proposal,
        budget,
    )?;
    if child_key.get(2..) != Some(expected_key.as_slice()) {
        return Err(invalid());
    }
    let source = &expected
        .sources
        .branches
        .get(expected.branch[0] as usize)
        .ok_or_else(invalid)?
        .source;
    let pi = match source {
        FutureRaySource::Timing(request, _) => request.pi.check(budget)?,
        FutureRaySource::ClockPhase(request, _) => request.pi.check(budget)?,
        FutureRaySource::TimingClockPhase(request, _) => request.pi.check(budget)?,
    };
    super::lc_future_union::check_source_identity(
        expected.sources,
        expected.child,
        super::lc_future_union::IdentitySourceMap {
            original: expected.branch[0],
            child: expected.branch[1],
        },
        expected.start,
        &pi,
        budget,
    )?;
    let context = cas
        .state
        .context(cas.checked(&expected.question.context, budget)?, budget)?;
    let header = cas.handle(context.header_id);
    let fibre = elaborate(
        cas,
        &header,
        source,
        expected.sources.form,
        expected.coordinates,
        expected.future_time,
        budget,
    )?;
    let bound = bind_original(
        cas,
        expected.question,
        &fibre,
        expected.roles,
        expected.occurrences,
        budget,
    )?;
    let root_domain = domain::complete(cas, expected.question, expected.cell, budget)?;
    let root_chain =
        domain::root_chain(cas, expected.question, expected.cell, &root_domain, budget)?;
    let (frame, map, algebra, child, child_domain, phases, extended_root) =
        if matches!(source, FutureRaySource::Timing(..)) {
            let timing = child::identity(&fibre, budget)?;
            let timing_domain =
                child::identity_domain(cas, &header, &expected.coordinates.rate, &timing, budget)?;
            let identity = map::identity(&fibre.coordinates, budget)?;
            (
                None,
                Some(identity),
                None,
                Some(timing),
                Some(timing_domain),
                None,
                None,
            )
        } else {
            let frame = extend_affine_frame(
                cas,
                &header,
                source,
                expected.coordinates,
                expected.future_time,
                budget,
            )?;
            let map = affine_map_bodies(
                cas,
                &frame.header,
                source,
                &frame.original,
                &frame.child,
                budget,
            )?;
            let child = child::rebuild(cas, &frame, source, expected.sources.form, &map, budget)?;
            check_frame_extension(
                cas,
                &header,
                expected.future_time,
                &fibre,
                &frame,
                &child,
                budget,
            )?;
            let extended_root = domain::lift_complete(
                cas,
                expected.question,
                expected.cell,
                &header,
                &frame.header,
                budget,
            )?;
            map::check(cas, &frame, &child, &map, budget)?;
            let child_domain = child::domain(cas, &frame, &child, budget)?;
            let algebra =
                check_affine_algebra(cas, &frame, source, expected.sources.form, &map, budget)?;
            let phases = [
                direction::check_phase(
                    cas,
                    &frame,
                    &child,
                    &map,
                    &algebra,
                    direction::Direction::Forward,
                    budget,
                )?,
                direction::check_phase(
                    cas,
                    &frame,
                    &child,
                    &map,
                    &algebra,
                    direction::Direction::Lifting,
                    budget,
                )?,
            ];
            (
                Some(frame),
                Some(map),
                Some(algebra),
                Some(child),
                Some(child_domain),
                Some(phases),
                Some(extended_root),
            )
        };
    Ok(PendingAttachment {
        fibre,
        bound,
        root_domain,
        root_chain,
        extended_root,
        child,
        child_domain,
        frame,
        map,
        algebra,
        phases,
    })
}

/// Read one free graph key only after checking its exact node identity.
fn free_key(cas: &Cas, value: &Handle, budget: &mut Budget) -> Result<String, Fault> {
    let node = cas.state.expression(cas.checked(value, budget)?, budget)?;
    let Operator::Free(key) = &node.operator else {
        return Err(invalid());
    };
    budget.work(key.len() as u64 + 1, AT)?;
    Ok(key.clone())
}

/// Apply one closed rational-field identity on a positive-rate domain. An
/// undischarged denominator obligation is a refusal, never an identity fact.
fn prove_scalar_equal(
    cas: &mut Cas,
    context: &Handle,
    domain: &Handle,
    left: &Handle,
    right: &Handle,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    let witness = cas.check_proof(
        context,
        &[ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: context.clone(),
            conclusion: Statement::Equality {
                left: left.clone(),
                right: right.clone(),
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        budget,
    )?;
    if !witness.is_discharged() {
        return Err(invalid());
    }
    Ok(witness)
}

/// Build one scoped test equality through every original guard inclusion.
#[cfg(test)]
#[expect(
    clippy::too_many_arguments,
    clippy::too_many_lines,
    reason = "the fixture keeps independent graph frames and a complete guarded proof DAG"
)]
fn prove_guarded_scalar_equal(
    cas: &mut Cas,
    header: &Handle,
    domain: &Handle,
    positive: &Handle,
    rate: &Handle,
    left: &Handle,
    right: &Handle,
    budget: &mut Budget,
) -> Result<VerifiedWitness, Box<dyn std::error::Error>> {
    let mut cursor = domain.clone();
    let mut edges = Vec::new();
    loop {
        let region = cas.state.region(cas.checked(&cursor, budget)?, budget)?;
        let RegionExpr::GuardTrue { base, predicate } = &region.expression else {
            return Err("positive guard".into());
        };
        if *predicate == positive.logical_id() {
            break;
        }
        let parent = cas.handle(*base);
        edges.push((cursor.clone(), parent.clone()));
        cursor = parent;
    }
    let positive_region = cursor;
    let condition = cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Positive,
                arguments: vec![Reference::Existing(rate.clone())],
            }],
            budget,
        )?
        .pop()
        .ok_or("positive condition")?;
    let context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(positive_region.clone()),
                assumptions: vec![crate::graph::AssumptionDraft {
                    key: "positive-rate".into(),
                    condition: Reference::Existing(condition.clone()),
                }],
            })],
            budget,
        )?
        .pop()
        .ok_or("positive context")?;
    let mut applications = vec![ApplicationDraft {
        rule: Primitive::RationalIdentity,
        context,
        conclusion: Statement::Equality {
            left: left.clone(),
            right: right.clone(),
            domain: positive_region,
            domain_contract: DomainContract::DefinedAndEqual,
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::None,
    }];
    let mut equality = 0;
    for (child, parent) in edges.into_iter().rev() {
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(child.clone()),
                    assumptions: vec![crate::graph::AssumptionDraft {
                        key: "positive-rate".into(),
                        condition: Reference::Existing(condition.clone()),
                    }],
                })],
                budget,
            )?
            .pop()
            .ok_or("child context")?;
        let subset = u32::try_from(applications.len())?;
        applications.push(ApplicationDraft {
            rule: Primitive::RegionConstruct,
            context: context.clone(),
            conclusion: Statement::Subset {
                subset: child.clone(),
                superset: parent,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        });
        applications.push(ApplicationDraft {
            rule: Primitive::ContextWeaken,
            context,
            conclusion: Statement::Equality {
                left: left.clone(),
                right: right.clone(),
                domain: child,
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: vec![equality, subset],
            substitutions: Vec::new(),
            certificate: Certificate::None,
        });
        equality = u32::try_from(applications.len() - 1)?;
    }
    Ok(cas.check_proof(
        &applications[equality as usize].context.clone(),
        &applications,
        budget,
    )?)
}

/// Admit the exact region a>0 and a visible positive-rate premise. The
/// enclosing bridge must prove this premise on both claimed map domains.
fn positive_rate_context(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    budget: &mut Budget,
) -> Result<(Handle, Handle, Handle), Fault> {
    let positive = predicate(
        cas,
        &frame.header,
        PredicateKind::Positive,
        &frame.original.rate,
        budget,
    )?;
    let ambient = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let domain = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(ambient),
                    predicate: Reference::Existing(positive),
                },
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let condition = cas
        .admit(
            &[Draft::Condition {
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Positive,
                arguments: vec![Reference::Existing(frame.original.rate.clone())],
            }],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(frame.header.clone()),
                admissible: Reference::Existing(domain.clone()),
                assumptions: vec![AssumptionDraft {
                    key: "positive-rate".into(),
                    condition: Reference::Existing(condition.clone()),
                }],
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    Ok((domain, context, condition))
}

/// Build exact child future phase syntax for plain or reported narrow time.
fn affine_future_phase(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    form: FutureRayForm,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let gamma_offset = binary(
        cas,
        &frame.header,
        Operator::Add,
        &frame.child.gamma,
        frame.original.offset.as_ref().ok_or_else(invalid)?,
        budget,
    )?;
    let intercept = if form == FutureRayForm::Plain {
        binary(
            cas,
            &frame.header,
            Operator::Sub,
            &gamma_offset,
            &frame.child.z,
            budget,
        )?
    } else {
        gamma_offset
    };
    let slope = binary(
        cas,
        &frame.header,
        Operator::Mul,
        &frame.original.rate,
        &frame.future_time,
        budget,
    )?;
    binary(
        cas,
        &frame.header,
        Operator::Add,
        &intercept,
        &slope,
        budget,
    )
}

/// Prove each tuple composition and the phase identity by checked field laws.
/// This deliberately does not infer a forward or lifting relation: the source
/// and child domain predicates still need scoped implication proofs.
#[expect(
    clippy::too_many_lines,
    reason = "both ordered compositions use their own simultaneous substitution"
)]
fn check_affine_algebra(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    source: &FutureRaySource,
    form: FutureRayForm,
    map: &MapBodies,
    budget: &mut Budget,
) -> Result<MapAlgebra, Fault> {
    let (observations, independent_errors) = match source {
        FutureRaySource::Timing(..) => return Err(invalid()),
        FutureRaySource::ClockPhase(request, _) => (request.observations.len(), false),
        FutureRaySource::TimingClockPhase(request, _) => (request.observations.len(), true),
    };
    let coordinates = 4_usize
        .checked_add(
            observations
                .checked_mul(if independent_errors { 2 } else { 1 })
                .ok_or_else(invalid)?,
        )
        .ok_or_else(invalid)?;
    if map.forward.len() != coordinates
        || map.lifting.len() != coordinates
        || frame.original.observations.len() != observations
    {
        return Err(invalid());
    }
    let (domain, context, positive_premise) = positive_rate_context(cas, frame, budget)?;
    let mut child_substitutions = Vec::new();
    child_substitutions
        .try_reserve_exact(2 + frame.child.errors.len())
        .map_err(|_| Fault::allocation(AT))?;
    child_substitutions.push(Substitution {
        key: free_key(cas, &frame.child.gamma, budget)?,
        replacement: map.forward[1].clone(),
    });
    child_substitutions.push(Substitution {
        key: free_key(cas, &frame.child.z, budget)?,
        replacement: map.forward[3].clone(),
    });
    for (index, variable) in frame.child.errors.iter().enumerate() {
        child_substitutions.push(Substitution {
            key: free_key(cas, variable, budget)?,
            replacement: map.forward[4 + index].clone(),
        });
    }
    child_substitutions.sort_by(|left, right| left.key.cmp(&right.key));
    let mut original_substitutions = Vec::new();
    original_substitutions
        .try_reserve_exact(2 + frame.child.errors.len())
        .map_err(|_| Fault::allocation(AT))?;
    original_substitutions.push(Substitution {
        key: free_key(cas, &frame.original.initial, budget)?,
        replacement: map.lifting[1].clone(),
    });
    original_substitutions.push(Substitution {
        key: free_key(
            cas,
            frame.original.clock.as_ref().ok_or_else(invalid)?,
            budget,
        )?,
        replacement: map.lifting[2].clone(),
    });
    if independent_errors {
        for (index, item) in frame.original.observations.iter().enumerate() {
            original_substitutions.push(Substitution {
                key: free_key(cas, item.error.as_ref().ok_or_else(invalid)?, budget)?,
                replacement: map.lifting[4 + 2 * index].clone(),
            });
        }
    }
    original_substitutions.sort_by(|left, right| left.key.cmp(&right.key));
    budget.check(
        BudgetKind::StagedVertices,
        (coordinates as u64).checked_mul(2).ok_or_else(invalid)?,
        AT,
    )?;
    budget.work((coordinates as u64).checked_mul(4).ok_or_else(invalid)?, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (coordinates as u64)
            .checked_mul(2)
            .and_then(|n| n.checked_mul(size_of::<Composition>() as u64))
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut original_compositions = Vec::new();
    let mut child_compositions = Vec::new();
    original_compositions
        .try_reserve_exact(coordinates)
        .map_err(|_| Fault::allocation(AT))?;
    child_compositions
        .try_reserve_exact(coordinates)
        .map_err(|_| Fault::allocation(AT))?;
    let mut original_targets = vec![
        frame.original.rate.clone(),
        frame.original.initial.clone(),
        frame.original.clock.clone().ok_or_else(invalid)?,
        frame.original.offset.clone().ok_or_else(invalid)?,
    ];
    for item in &frame.original.observations {
        if independent_errors {
            original_targets.push(item.error.clone().ok_or_else(invalid)?);
        }
        original_targets.push(item.turn.clone());
    }
    let mut child_targets = vec![
        frame.original.rate.clone(),
        frame.child.gamma.clone(),
        frame.original.offset.clone().ok_or_else(invalid)?,
        frame.child.z.clone(),
    ];
    child_targets.extend(frame.child.errors.iter().cloned());
    child_targets.extend(
        frame
            .original
            .observations
            .iter()
            .map(|item| item.turn.clone()),
    );
    for (index, (body, target)) in map.lifting.iter().zip(&original_targets).enumerate() {
        let composed = cas.substitute(body, &child_substitutions, budget)?;
        let proof = if composed == *target {
            None
        } else {
            Some(prove_scalar_equal(
                cas, &context, &domain, &composed, target, budget,
            )?)
        };
        original_compositions.push(Composition {
            index: u32::try_from(index).map_err(|_| invalid())?,
            composed,
            target: target.clone(),
            proof,
        });
    }
    for (index, (body, target)) in map.forward.iter().zip(&child_targets).enumerate() {
        let composed = cas.substitute(body, &original_substitutions, budget)?;
        let proof = if composed == *target {
            None
        } else {
            Some(prove_scalar_equal(
                cas, &context, &domain, &composed, target, budget,
            )?)
        };
        child_compositions.push(Composition {
            index: u32::try_from(index).map_err(|_| invalid())?,
            composed,
            target: target.clone(),
            proof,
        });
    }
    let original_fibre = elaborate(
        cas,
        &frame.header,
        source,
        form,
        &frame.original,
        &frame.future_time,
        budget,
    )?;
    let child_phase = affine_future_phase(cas, frame, form, budget)?;
    let forward_phase = cas.substitute(&child_phase, &child_substitutions, budget)?;
    let phase = prove_scalar_equal(
        cas,
        &context,
        &domain,
        &forward_phase,
        &original_fibre.future_phase,
        budget,
    )?;
    let lifted_phase = cas.substitute(
        &original_fibre.future_phase,
        &original_substitutions,
        budget,
    )?;
    let reverse_phase =
        prove_scalar_equal(cas, &context, &domain, &lifted_phase, &child_phase, budget)?;
    Ok(MapAlgebra {
        domain,
        context,
        positive_premise,
        original_compositions,
        child_compositions,
        phase,
        reverse_phase,
    })
}

/// Pick a bounded fresh declaration key without treating a display spelling
/// or a caller-selected graph as an association authority.
fn fresh_key(
    cas: &Cas,
    parent: &Handle,
    role: &str,
    chosen: &[String],
    budget: &mut Budget,
) -> Result<String, Fault> {
    let header = cas.state.header(cas.checked(parent, budget)?, budget)?;
    let declarations = &header.environment.declarations;
    let attempts = declarations
        .len()
        .checked_add(chosen.len())
        .and_then(|value| value.checked_add(1))
        .ok_or_else(invalid)?;
    let name_bound = role.len().checked_add(32).ok_or_else(invalid)?;
    budget.check(BudgetKind::NameBytes, name_bound as u64, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, name_bound as u64, AT)?;
    let comparisons = declarations
        .len()
        .checked_add(chosen.len())
        .and_then(|value| value.checked_add(name_bound))
        .ok_or_else(invalid)?;
    budget.work(
        (attempts as u64)
            .checked_mul(comparisons as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    for candidate in 0..attempts {
        let name = format!("__nrz_lc_future_{role}_{candidate}");
        if !declarations.iter().any(|entry| entry.key == name)
            && !chosen.iter().any(|entry| entry == &name)
        {
            return Ok(name);
        }
    }
    Err(invalid())
}

/// Re-declare one authenticated original free coordinate in the child header.
fn redeclare(
    cas: &mut Cas,
    header: &Handle,
    root: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let expression = cas.state.expression(cas.checked(root, budget)?, budget)?;
    let Operator::Free(key) = &expression.operator else {
        return Err(invalid());
    };
    let key = key.clone();
    let sort = expression.sort.clone();
    graph_term(cas, header, Operator::Free(key), sort, &[], budget)
}

/// Create exactly the extra child coordinate declarations needed for the
/// closed affine maps. The root graph remains independently authenticated.
#[expect(
    clippy::too_many_lines,
    reason = "each original coordinate is re-declared in its source role"
)]
pub(super) fn extend_affine_frame(
    cas: &mut Cas,
    parent: &Handle,
    source: &FutureRaySource,
    original: &Coordinates,
    future_time: &Handle,
    budget: &mut Budget,
) -> Result<ExtendedFrame, Fault> {
    let observations = match source {
        FutureRaySource::Timing(..) => return Err(invalid()),
        FutureRaySource::ClockPhase(request, _) => request.observations.len(),
        FutureRaySource::TimingClockPhase(request, _) => request.observations.len(),
    };
    let independent_errors = matches!(source, FutureRaySource::TimingClockPhase(..));
    check_coordinates(
        cas,
        parent,
        original,
        observations,
        true,
        independent_errors,
        budget,
    )?;
    let names = 2_usize
        .checked_add(if independent_errors { observations } else { 0 })
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedVertices, names as u64, AT)?;
    budget.work((names as u64).checked_mul(4).ok_or_else(invalid)?, AT)?;
    let mut keys = Vec::new();
    keys.try_reserve_exact(names)
        .map_err(|_| Fault::allocation(AT))?;
    for role in ["gamma", "z"] {
        keys.push(fresh_key(cas, parent, role, &keys, budget)?);
    }
    if independent_errors {
        for index in 0..observations {
            budget.check(BudgetKind::NameBytes, 32, AT)?;
            budget.check(BudgetKind::StagedPayloadBytes, 32, AT)?;
            budget.work(32, AT)?;
            let role = format!("w_{index}");
            keys.push(fresh_key(cas, parent, &role, &keys, budget)?);
        }
    }
    let mut declarations = Vec::new();
    declarations
        .try_reserve_exact(names)
        .map_err(|_| Fault::allocation(AT))?;
    for key in &keys {
        budget.work(key.len() as u64 + 1, AT)?;
        declarations.push(Declaration {
            key: key.clone(),
            display_name: key.clone(),
            sort: real(),
        });
    }
    declarations.sort_by(|left, right| left.key.cmp(&right.key));
    let header = cas
        .admit(
            &[Draft::Header(HeaderDraft::Extend {
                parent: Reference::Existing(parent.clone()),
                declarations,
                spaces: Vec::new(),
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let rate = redeclare(cas, &header, &original.rate, budget)?;
    let initial = redeclare(cas, &header, &original.initial, budget)?;
    let clock = Some(redeclare(
        cas,
        &header,
        original.clock.as_ref().ok_or_else(invalid)?,
        budget,
    )?);
    let offset = Some(redeclare(
        cas,
        &header,
        original.offset.as_ref().ok_or_else(invalid)?,
        budget,
    )?);
    let mut cloned_observations = Vec::new();
    cloned_observations
        .try_reserve_exact(observations)
        .map_err(|_| Fault::allocation(AT))?;
    for item in &original.observations {
        cloned_observations.push(ObservationCoordinates {
            time: None,
            error: item
                .error
                .as_ref()
                .map(|value| redeclare(cas, &header, value, budget))
                .transpose()?,
            turn: redeclare(cas, &header, &item.turn, budget)?,
        });
    }
    let future_time = redeclare(cas, &header, future_time, budget)?;
    let gamma = graph_term(
        cas,
        &header,
        Operator::Free(keys[0].clone()),
        real(),
        &[],
        budget,
    )?;
    let z = graph_term(
        cas,
        &header,
        Operator::Free(keys[1].clone()),
        real(),
        &[],
        budget,
    )?;
    let mut errors = Vec::new();
    errors
        .try_reserve_exact(names - 2)
        .map_err(|_| Fault::allocation(AT))?;
    for key in &keys[2..] {
        errors.push(graph_term(
            cas,
            &header,
            Operator::Free(key.clone()),
            real(),
            &[],
            budget,
        )?);
    }
    Ok(ExtendedFrame {
        header,
        original: Coordinates {
            rate,
            initial,
            clock,
            offset,
            observations: cloned_observations,
        },
        child: AffineCoordinates { gamma, z, errors },
        future_time,
    })
}

/// Check that child coordinates are fresh Real declarations in one graph frame.
fn check_affine_child_coordinates(
    cas: &Cas,
    header: &Handle,
    original: &Coordinates,
    child: &AffineCoordinates,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let child_count = child.errors.len().checked_add(2).ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedVertices, child_count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (child_count as u64)
            .checked_mul(size_of::<&Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(
        (child_count as u64)
            .checked_mul(child_count as u64 + 2)
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut child_variables = Vec::new();
    child_variables
        .try_reserve_exact(child_count)
        .map_err(|_| Fault::allocation(AT))?;
    child_variables.extend([&child.gamma, &child.z]);
    child_variables.extend(&child.errors);
    let child_header = cas.checked(header, budget)?;
    for (index, variable) in child_variables.iter().enumerate() {
        let expression = cas
            .state
            .expression(cas.checked(variable, budget)?, budget)?;
        let distinct = !child_variables[..index].contains(variable)
            && *variable != &original.rate
            && *variable != &original.initial
            && original.clock.as_ref() != Some(*variable)
            && original.offset.as_ref() != Some(*variable)
            && original.observations.iter().all(|item| {
                item.error.as_ref() != Some(*variable)
                    && item.time.as_ref() != Some(*variable)
                    && &item.turn != *variable
            });
        if !distinct
            || expression.header != child_header
            || expression.sort != real()
            || !matches!(expression.operator, Operator::Free(_))
        {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Build only the closed z, gamma and w map bodies. Their stored syntax is a
/// proposal until the positive-rate and scoped implication checker proves it.
pub(super) fn affine_map_bodies(
    cas: &mut Cas,
    header: &Handle,
    source: &FutureRaySource,
    original: &Coordinates,
    child: &AffineCoordinates,
    budget: &mut Budget,
) -> Result<MapBodies, Fault> {
    let (observations, independent_errors) = match source {
        FutureRaySource::Timing(..) => return Err(invalid()),
        FutureRaySource::ClockPhase(request, _) => (request.observations.len(), false),
        FutureRaySource::TimingClockPhase(request, _) => (request.observations.len(), true),
    };
    if original.observations.len() != observations
        || child.errors.len() != if independent_errors { observations } else { 0 }
    {
        return Err(invalid());
    }
    check_affine_child_coordinates(cas, header, original, child, budget)?;
    let clock = original.clock.as_ref().ok_or_else(invalid)?;
    let offset = original.offset.as_ref().ok_or_else(invalid)?;
    let rate_clock = binary(cas, header, Operator::Mul, &original.rate, clock, budget)?;
    let initial_clock = binary(
        cas,
        header,
        Operator::Add,
        &original.initial,
        &rate_clock,
        budget,
    )?;
    let gamma = binary(cas, header, Operator::Sub, &initial_clock, offset, budget)?;
    let gamma_offset = binary(cas, header, Operator::Add, &child.gamma, offset, budget)?;
    let initial = binary(cas, header, Operator::Sub, &gamma_offset, &child.z, budget)?;
    let restored_clock = binary(cas, header, Operator::Div, &child.z, &original.rate, budget)?;
    let count = 4_usize
        .checked_add(
            observations
                .checked_mul(if independent_errors { 2 } else { 1 })
                .ok_or_else(invalid)?,
        )
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedVertices, count as u64, AT)?;
    budget.work((count as u64).checked_mul(2).ok_or_else(invalid)?, AT)?;
    let mut forward = Vec::new();
    let mut lifting = Vec::new();
    forward
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    lifting
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    forward.extend([original.rate.clone(), gamma, offset.clone(), rate_clock]);
    lifting.extend([
        original.rate.clone(),
        initial,
        restored_clock,
        offset.clone(),
    ]);
    for (index, observation) in original.observations.iter().enumerate() {
        if independent_errors {
            let error = observation.error.as_ref().ok_or_else(invalid)?;
            let w = child.errors.get(index).ok_or_else(invalid)?;
            forward.push(binary(
                cas,
                header,
                Operator::Mul,
                &original.rate,
                error,
                budget,
            )?);
            lifting.push(binary(
                cas,
                header,
                Operator::Div,
                w,
                &original.rate,
                budget,
            )?);
        }
        lifting.push(observation.turn.clone());
    }
    for observation in &original.observations {
        forward.push(observation.turn.clone());
    }
    budget.check(
        BudgetKind::StagedPayloadBytes,
        size_of::<Handle>() as u64,
        AT,
    )?;
    budget.work(size_of::<Handle>() as u64 + 2, AT)?;
    let mut denominators = Vec::new();
    denominators
        .try_reserve_exact(1)
        .map_err(|_| Fault::allocation(AT))?;
    denominators.push(original.rate.clone());
    Ok(MapBodies {
        lifting,
        forward,
        denominators,
    })
}

/// Bind every rebuilt source occurrence to the independent root, retaining
/// additional original predicates as explicit residual obligations.
pub(super) fn bind_original(
    cas: &Cas,
    question: &Question,
    fibre: &Fibre,
    roles: &[u32],
    occurrences: &[[u32; 2]],
    budget: &mut Budget,
) -> Result<BoundFibre, Fault> {
    // The production caller authenticates the complete question once before
    // passing it to this private positional binder.
    let variable_count = question.variables.len();
    let constraint_count = question.constraints.len();
    let expected_occurrences = fibre.occurrences.len();
    if roles.len() != fibre.coordinates.len() || occurrences.len() != expected_occurrences {
        return Err(invalid());
    }
    let comparisons = variable_count
        .checked_mul(roles.len())
        .and_then(|value| value.checked_add(constraint_count.checked_mul(expected_occurrences)?))
        .and_then(|value| value.checked_add(variable_count.checked_add(constraint_count)?))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    let copies = expected_occurrences
        .checked_mul(2)
        .and_then(|count| roles.len().checked_add(count))
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?;
    budget.work(
        (comparisons as u64)
            .checked_add(
                (copies as u64)
                    .checked_mul(4)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
            )
            .and_then(|value| value.checked_add(1))
            .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))?,
        AT,
    )?;
    let retained = roles
        .len()
        .checked_add(expected_occurrences)
        .and_then(|value| value.checked_add(constraint_count))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedVertices, AT))?;
    budget.check(BudgetKind::StagedVertices, retained as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (copies as u64)
            .checked_mul(4)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
        AT,
    )?;
    for (index, (&position, coordinate)) in roles.iter().zip(&fibre.coordinates).enumerate() {
        if question.variables.get(position as usize) != Some(coordinate)
            || roles[..index].contains(&position)
        {
            return Err(invalid());
        }
    }
    for (index, variable) in question.variables.iter().enumerate() {
        let index = u32::try_from(index).map_err(|_| invalid())?;
        if !roles.contains(&index) {
            let expression = cas
                .state
                .expression(cas.checked(variable, budget)?, budget)?;
            if expression.sort != Sort::Value(AtomicSort::Integer) {
                return Err(invalid());
            }
        }
    }
    for (index, pair) in occurrences.iter().enumerate() {
        let source = &fibre.occurrences[index];
        let lower = pair[0] as usize;
        let upper = pair[1] as usize;
        let ordered = lower < upper && (index == 0 || occurrences[index - 1][1] < pair[0]);
        if !ordered
            || question.constraints.get(lower) != Some(&source.lower)
            || question.constraints.get(upper) != Some(&source.upper)
        {
            return Err(invalid());
        }
    }
    let mut residual_constraints = Vec::new();
    residual_constraints
        .try_reserve_exact(constraint_count)
        .map_err(|_| Fault::allocation(AT))?;
    for index in 0..constraint_count {
        let index_u32 = u32::try_from(index).map_err(|_| invalid())?;
        let source = occurrences.iter().any(|pair| pair.contains(&index_u32));
        if !source {
            residual_constraints.push(index_u32);
        }
    }
    let mut copied_roles = Vec::new();
    copied_roles
        .try_reserve_exact(roles.len())
        .map_err(|_| Fault::allocation(AT))?;
    copied_roles.extend_from_slice(roles);
    let mut copied_occurrences = Vec::new();
    copied_occurrences
        .try_reserve_exact(occurrences.len())
        .map_err(|_| Fault::allocation(AT))?;
    copied_occurrences.extend_from_slice(occurrences);
    Ok(BoundFibre {
        roles: copied_roles,
        occurrences: copied_occurrences,
        residual_constraints,
    })
}

/// Refuse a source grammar or coordinate association outside the closed class.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Real scalar graph sort used by every physical coordinate.
const fn real() -> Sort {
    Sort::Value(AtomicSort::Scalar(Field::Real))
}

/// Admit one checked graph term under its owner tariff.
fn graph_term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    sort: Sort,
    operands: &[Handle],
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    budget.work(1 + operands.len() as u64, AT)?;
    let node = Draft::Expression(ExpressionDraft {
        space: None,
        operator,
        sort,
        header: Reference::Existing(header.clone()),
        scope: Vec::new(),
        binding: None,
        operands: operands.iter().cloned().map(Reference::Existing).collect(),
    });
    cas.admit(&[node], budget)?.pop().ok_or_else(invalid)
}

/// Admit one exact rational as a Real graph scalar.
fn scalar(
    cas: &mut Cas,
    header: &Handle,
    value: &Rational,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    graph_term(
        cas,
        header,
        Operator::Rational(value.clone()),
        real(),
        &[],
        budget,
    )
}

/// Admit a binary Real operation while preserving its original operands.
fn binary(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    left: &Handle,
    right: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    graph_term(
        cas,
        header,
        operator,
        real(),
        &[left.clone(), right.clone()],
        budget,
    )
}

/// Admit a unary Boolean premise over its scalar operand.
fn predicate(
    cas: &mut Cas,
    header: &Handle,
    kind: PredicateKind,
    operand: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    graph_term(
        cas,
        header,
        Operator::Predicate(kind),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(operand),
        budget,
    )
}

/// Expand one ordered original interval into two inclusive predicates.
fn interval(
    cas: &mut Cas,
    header: &Handle,
    value: &Handle,
    bounds: &[Rational; 2],
    position: usize,
    version: u64,
    budget: &mut Budget,
) -> Result<Occurrence, Fault> {
    let lower = scalar(cas, header, &bounds[0], budget)?;
    let upper = scalar(cas, header, &bounds[1], budget)?;
    let above = binary(cas, header, Operator::Sub, value, &lower, budget)?;
    let below = binary(cas, header, Operator::Sub, &upper, value, budget)?;
    Ok(Occurrence {
        source_position: u32::try_from(position).map_err(|_| invalid())?,
        version,
        lower: predicate(cas, header, PredicateKind::NonNegative, &above, budget)?,
        upper: predicate(cas, header, PredicateKind::NonNegative, &below, budget)?,
    })
}

/// Keep the selected turn and its complete finite admissible interval as
/// separate ordered predicates after the source declaration occurrences.
fn turn_occurrence(
    cas: &mut Cas,
    header: &Handle,
    turn: &Handle,
    lift: i64,
    bounds: [i64; 2],
    position: usize,
    budget: &mut Budget,
) -> Result<Occurrence, Fault> {
    if lift < bounds[0] || lift > bounds[1] {
        return Err(invalid());
    }
    let selected = Rational::from_ratio(lift, 1, budget)?;
    let low = Rational::from_ratio(bounds[0], 1, budget)?;
    let high = Rational::from_ratio(bounds[1], 1, budget)?.add(&Rational::one(), budget)?;
    let selected = graph_term(
        cas,
        header,
        Operator::Rational(selected),
        Sort::Value(AtomicSort::Integer),
        &[],
        budget,
    )?;
    let low = graph_term(
        cas,
        header,
        Operator::Rational(low),
        Sort::Value(AtomicSort::Integer),
        &[],
        budget,
    )?;
    let high = graph_term(
        cas,
        header,
        Operator::Rational(high),
        Sort::Value(AtomicSort::Integer),
        &[],
        budget,
    )?;
    let equal = graph_term(
        cas,
        header,
        Operator::Predicate(PredicateKind::Equal),
        Sort::Value(AtomicSort::Boolean),
        &[turn.clone(), selected],
        budget,
    )?;
    let range = graph_term(
        cas,
        header,
        Operator::Predicate(PredicateKind::IntegerRange),
        Sort::Value(AtomicSort::Boolean),
        &[turn.clone(), low, high],
        budget,
    )?;
    Ok(Occurrence {
        source_position: u32::try_from(position).map_err(|_| invalid())?,
        version: 0,
        lower: equal,
        upper: range,
    })
}

/// Rebuild the measured and physical unlifted phase expressions.
fn lifted_phase(
    cas: &mut Cas,
    header: &Handle,
    coords: &Coordinates,
    time: &Handle,
    turn: &Handle,
    budget: &mut Budget,
) -> Result<(Handle, Handle), Fault> {
    let rate_time = binary(cas, header, Operator::Mul, &coords.rate, time, budget)?;
    let physical = binary(
        cas,
        header,
        Operator::Add,
        &coords.initial,
        &rate_time,
        budget,
    )?;
    let measured = if let Some(offset) = &coords.offset {
        binary(cas, header, Operator::Sub, &physical, offset, budget)?
    } else {
        physical.clone()
    };
    let two = scalar(cas, header, &Rational::from_ratio(2, 1, budget)?, budget)?;
    let pi = graph_term(
        cas,
        header,
        Operator::Constant(Constant::Pi),
        real(),
        &[],
        budget,
    )?;
    let tau = binary(cas, header, Operator::Mul, &two, &pi, budget)?;
    let turn_real = graph_term(
        cas,
        header,
        Operator::IntegerEmbed,
        real(),
        std::slice::from_ref(turn),
        budget,
    )?;
    let shift = binary(cas, header, Operator::Mul, &tau, &turn_real, budget)?;
    let unlifted = binary(cas, header, Operator::Sub, &measured, &shift, budget)?;
    let unlifted_physical = binary(cas, header, Operator::Sub, &physical, &shift, budget)?;
    Ok((unlifted, unlifted_physical))
}

/// Check the independently associated original coordinate roles and sorts.
fn check_coordinates(
    cas: &Cas,
    header: &Handle,
    coords: &Coordinates,
    observations: usize,
    clock: bool,
    error: bool,
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let expected = 2 + usize::from(clock) * 2 + observations * (1 + usize::from(error || !clock));
    budget.check(BudgetKind::StagedVertices, expected as u64, AT)?;
    budget.work(expected as u64 + 1, AT)?;
    if coords.observations.len() != observations
        || coords.clock.is_some() != clock
        || coords.offset.is_some() != clock
    {
        return Err(invalid());
    }
    let mut variables = Vec::new();
    variables
        .try_reserve_exact(expected)
        .map_err(|_| Fault::allocation(AT))?;
    variables.extend([coords.rate.clone(), coords.initial.clone()]);
    if let Some(value) = &coords.clock {
        variables.push(value.clone());
    }
    if let Some(value) = &coords.offset {
        variables.push(value.clone());
    }
    for item in &coords.observations {
        if item.time.is_some() == clock || item.error.is_some() != error {
            return Err(invalid());
        }
        if let Some(value) = &item.time {
            variables.push(value.clone());
        }
        if let Some(value) = &item.error {
            variables.push(value.clone());
        }
        variables.push(item.turn.clone());
    }
    for (index, variable) in variables.iter().enumerate() {
        budget.work(index as u64 + 1, AT)?;
        let expression = cas
            .state
            .expression(cas.checked(variable, budget)?, budget)?;
        let expected_sort = if coords
            .observations
            .iter()
            .any(|item| item.turn == *variable)
        {
            Sort::Value(AtomicSort::Integer)
        } else {
            real()
        };
        if expression.header != cas.checked(header, budget)?
            || expression.sort != expected_sort
            || !matches!(expression.operator, Operator::Free(_))
            || variables[..index].contains(variable)
        {
            return Err(invalid());
        }
    }
    Ok(variables)
}

/// Build every original declaration, preserving its separate ordered position.
/// The caller supplies only the independently expected coordinate association;
/// neither a child polygon nor a producer-selected fibre graph is used.
#[expect(
    clippy::too_many_lines,
    reason = "the three source grammars share one checked graph construction frame"
)]
pub(super) fn elaborate(
    cas: &mut Cas,
    header: &Handle,
    source: &FutureRaySource,
    form: FutureRayForm,
    coords: &Coordinates,
    future_time: &Handle,
    budget: &mut Budget,
) -> Result<Fibre, Fault> {
    let (observations, clock, error, source_count) = match source {
        FutureRaySource::Timing(request, _) => (
            request.observations.len(),
            false,
            false,
            request.source_order.len(),
        ),
        FutureRaySource::ClockPhase(request, _) => (
            request.observations.len(),
            true,
            false,
            request.source_order.len(),
        ),
        FutureRaySource::TimingClockPhase(request, _) => (
            request.observations.len(),
            true,
            true,
            request.source_order.len(),
        ),
    };
    if matches!(
        (source, form),
        (FutureRaySource::Timing(..), FutureRayForm::Narrow)
    ) {
        return Err(invalid());
    }
    budget.check(BudgetKind::StagedVertices, source_count as u64, AT)?;
    budget.work(source_count as u64 + 1, AT)?;
    let variables = check_coordinates(cas, header, coords, observations, clock, error, budget)?;
    let future = cas
        .state
        .expression(cas.checked(future_time, budget)?, budget)?;
    if future.header != cas.checked(header, budget)? || future.sort != real() {
        return Err(invalid());
    }
    let rate_positive = predicate(cas, header, PredicateKind::Positive, &coords.rate, budget)?;
    let actual_future = if form == FutureRayForm::Narrow {
        binary(
            cas,
            header,
            Operator::Add,
            future_time,
            coords.clock.as_ref().ok_or_else(invalid)?,
            budget,
        )?
    } else {
        future_time.clone()
    };
    let future_product = binary(
        cas,
        header,
        Operator::Mul,
        &coords.rate,
        &actual_future,
        budget,
    )?;
    let future_phase = binary(
        cas,
        header,
        Operator::Add,
        &coords.initial,
        &future_product,
        budget,
    )?;
    let mut phase = Vec::new();
    let mut physical_phase = Vec::new();
    phase
        .try_reserve_exact(observations)
        .map_err(|_| Fault::allocation(AT))?;
    physical_phase
        .try_reserve_exact(observations)
        .map_err(|_| Fault::allocation(AT))?;
    for (index, coordinate) in coords.observations.iter().enumerate() {
        let time = match source {
            FutureRaySource::Timing(..) => coordinate.time.clone().ok_or_else(invalid)?,
            FutureRaySource::ClockPhase(request, _) => {
                let reported = scalar(cas, header, &request.observations[index].reported, budget)?;
                binary(
                    cas,
                    header,
                    Operator::Add,
                    &reported,
                    coords.clock.as_ref().ok_or_else(invalid)?,
                    budget,
                )?
            }
            FutureRaySource::TimingClockPhase(request, _) => {
                let reported = scalar(cas, header, &request.observations[index].reported, budget)?;
                let common = binary(
                    cas,
                    header,
                    Operator::Add,
                    &reported,
                    coords.clock.as_ref().ok_or_else(invalid)?,
                    budget,
                )?;
                binary(
                    cas,
                    header,
                    Operator::Add,
                    &common,
                    coordinate.error.as_ref().ok_or_else(invalid)?,
                    budget,
                )?
            }
        };
        let (measured, physical) =
            lifted_phase(cas, header, coords, &time, &coordinate.turn, budget)?;
        phase.push(measured);
        physical_phase.push(physical);
    }
    let mut occurrences = Vec::new();
    occurrences
        .try_reserve_exact(source_count)
        .map_err(|_| Fault::allocation(AT))?;
    match source {
        FutureRaySource::Timing(request, _) => {
            for (position, slot) in request.source_order.iter().enumerate() {
                let (value, bounds) = match slot.kind {
                    TimingSourceKind::Rate => (
                        &coords.rate,
                        request.rate_declarations.get(slot.declaration),
                    ),
                    TimingSourceKind::Initial => (
                        &coords.initial,
                        request.initial_declarations.get(slot.declaration),
                    ),
                    TimingSourceKind::Time(index) => (
                        coords
                            .observations
                            .get(index)
                            .and_then(|item| item.time.as_ref())
                            .ok_or_else(invalid)?,
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.time_declarations.get(slot.declaration)),
                    ),
                    TimingSourceKind::Phase(index) => (
                        phase.get(index).ok_or_else(invalid)?,
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.phase_declarations.get(slot.declaration)),
                    ),
                };
                occurrences.push(interval(
                    cas,
                    header,
                    value,
                    bounds.ok_or_else(invalid)?,
                    position,
                    *request.source_versions.get(position).ok_or_else(invalid)?,
                    budget,
                )?);
            }
        }
        FutureRaySource::ClockPhase(request, _) => {
            for (position, slot) in request.source_order.iter().enumerate() {
                let (value, bounds) = match slot.kind {
                    ClockPhaseSourceKind::Rate => (
                        coords.rate.clone(),
                        request.rate_declarations.get(slot.declaration),
                    ),
                    ClockPhaseSourceKind::Initial => (
                        coords.initial.clone(),
                        request.initial_declarations.get(slot.declaration),
                    ),
                    ClockPhaseSourceKind::Clock => (
                        coords.clock.clone().ok_or_else(invalid)?,
                        request.clock_declarations.get(slot.declaration),
                    ),
                    ClockPhaseSourceKind::Offset => (
                        coords.offset.clone().ok_or_else(invalid)?,
                        request.offset_declarations.get(slot.declaration),
                    ),
                    ClockPhaseSourceKind::Time(index) => {
                        let observation = request.observations.get(index).ok_or_else(invalid)?;
                        let reported = scalar(cas, header, &observation.reported, budget)?;
                        (
                            binary(
                                cas,
                                header,
                                Operator::Add,
                                &reported,
                                coords.clock.as_ref().ok_or_else(invalid)?,
                                budget,
                            )?,
                            observation.time_declarations.get(slot.declaration),
                        )
                    }
                    ClockPhaseSourceKind::Measured(index) => (
                        phase.get(index).ok_or_else(invalid)?.clone(),
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.measured_declarations.get(slot.declaration)),
                    ),
                    ClockPhaseSourceKind::Physical(index) => (
                        physical_phase.get(index).ok_or_else(invalid)?.clone(),
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.physical_declarations.get(slot.declaration)),
                    ),
                };
                occurrences.push(interval(
                    cas,
                    header,
                    &value,
                    bounds.ok_or_else(invalid)?,
                    position,
                    *request.source_versions.get(position).ok_or_else(invalid)?,
                    budget,
                )?);
            }
        }
        FutureRaySource::TimingClockPhase(request, _) => {
            for (position, slot) in request.source_order.iter().enumerate() {
                let (value, bounds) = match slot.kind {
                    TimingClockPhaseSourceKind::Rate => (
                        coords.rate.clone(),
                        request.rate_declarations.get(slot.declaration),
                    ),
                    TimingClockPhaseSourceKind::Initial => (
                        coords.initial.clone(),
                        request.initial_declarations.get(slot.declaration),
                    ),
                    TimingClockPhaseSourceKind::Clock => (
                        coords.clock.clone().ok_or_else(invalid)?,
                        request.clock_declarations.get(slot.declaration),
                    ),
                    TimingClockPhaseSourceKind::Offset => (
                        coords.offset.clone().ok_or_else(invalid)?,
                        request.offset_declarations.get(slot.declaration),
                    ),
                    TimingClockPhaseSourceKind::Error(index) => (
                        coords
                            .observations
                            .get(index)
                            .and_then(|item| item.error.clone())
                            .ok_or_else(invalid)?,
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.error_declarations.get(slot.declaration)),
                    ),
                    TimingClockPhaseSourceKind::Time(index) => {
                        let observation = request.observations.get(index).ok_or_else(invalid)?;
                        let reported = scalar(cas, header, &observation.reported, budget)?;
                        let common = binary(
                            cas,
                            header,
                            Operator::Add,
                            &reported,
                            coords.clock.as_ref().ok_or_else(invalid)?,
                            budget,
                        )?;
                        (
                            binary(
                                cas,
                                header,
                                Operator::Add,
                                &common,
                                coords
                                    .observations
                                    .get(index)
                                    .and_then(|item| item.error.as_ref())
                                    .ok_or_else(invalid)?,
                                budget,
                            )?,
                            observation.time_declarations.get(slot.declaration),
                        )
                    }
                    TimingClockPhaseSourceKind::Measured(index) => (
                        phase.get(index).ok_or_else(invalid)?.clone(),
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.measured_declarations.get(slot.declaration)),
                    ),
                    TimingClockPhaseSourceKind::Physical(index) => (
                        physical_phase.get(index).ok_or_else(invalid)?.clone(),
                        request
                            .observations
                            .get(index)
                            .and_then(|item| item.physical_declarations.get(slot.declaration)),
                    ),
                };
                occurrences.push(interval(
                    cas,
                    header,
                    &value,
                    bounds.ok_or_else(invalid)?,
                    position,
                    *request.source_versions.get(position).ok_or_else(invalid)?,
                    budget,
                )?);
            }
        }
    }
    budget.check(BudgetKind::StagedVertices, observations as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (observations as u64)
            .checked_mul(std::mem::size_of::<Occurrence>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(
        (observations as u64).checked_mul(2).ok_or_else(invalid)?,
        AT,
    )?;
    occurrences
        .try_reserve_exact(observations)
        .map_err(|_| Fault::allocation(AT))?;
    for (index, coordinate) in coords.observations.iter().enumerate() {
        let (lift, bounds) = match source {
            FutureRaySource::Timing(request, _) => request
                .observations
                .get(index)
                .map(|item| (item.lift, item.lift_domain)),
            FutureRaySource::ClockPhase(request, _) => request
                .observations
                .get(index)
                .map(|item| (item.lift, item.lift_domain)),
            FutureRaySource::TimingClockPhase(request, _) => request
                .observations
                .get(index)
                .map(|item| (item.lift, item.lift_domain)),
        }
        .ok_or_else(invalid)?;
        occurrences.push(turn_occurrence(
            cas,
            header,
            &coordinate.turn,
            lift,
            bounds,
            source_count + index,
            budget,
        )?);
    }
    Ok(Fibre {
        coordinates: variables,
        occurrences,
        rate_positive,
        phase,
        physical_phase,
        future_phase,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
    use crate::enclosure::lc_affine_fibre::{
        ClockPhaseCertificate, ClockPhaseObservation, ClockPhaseRequest, ClockPhaseSourceSlot,
        TimingClockPhaseCertificate, TimingClockPhaseObservation, TimingClockPhaseRequest,
        TimingClockPhaseSourceSlot,
    };
    use crate::enclosure::lc_future_ray::future_ray_test_request;
    use crate::graph::{Draft, Reference};
    use crate::model::{Declaration, Environment};
    use crate::testing::common::TestResult;

    /// Keep direct timing controls on the same pending attachment boundary.
    fn check_timing_root(
        cas: &mut Cas,
        expected: &ExpectedAttachment<'_>,
        direction: direction::Direction,
        root_paths: &[direction::OccurrencePath<'_>],
        budget: &mut Budget,
    ) -> Result<RootTimingDirection, Fault> {
        let attachment = check_pending_attachment(cas, expected, budget)?;
        super::check_timing_root(cas, expected, attachment, direction, root_paths, budget)
    }

    /// Select only the one operand changed by a graph substitution.
    fn changed_operand_pair(
        cas: &Cas,
        source: &Handle,
        target: &Handle,
        budget: &mut Budget,
    ) -> TestResult<[Handle; 2]> {
        let (_, source_a, source_b, _) = steps::comparison(cas, source, budget)?;
        let (_, target_a, target_b, _) = steps::comparison(cas, target, budget)?;
        let pair = if source_a == target_a && source_b != target_b {
            [cas.handle(source_b), cas.handle(target_b)]
        } else if source_b == target_b && source_a != target_a {
            [cas.handle(source_a), cas.handle(target_a)]
        } else {
            return Err("substitution must change one operand".into());
        };
        Ok(pair)
    }

    /// `test:unit:lc-future-fibre-map-closed-registration`.
    #[test]
    fn closed_bridge_schema_is_registered() {
        assert!(crate::enclosure::ENCLOSURE_SCHEMAS.iter().any(|schema| {
            schema.name == "lc-future-fibre-map"
                && schema.version == 1
                && schema.label == "thm:cas:lc-future-fibre-map"
        }));
    }

    pub(super) fn budget() -> TestResult<Budget> {
        Ok(Budget::new(Limits::blind_cubic())?)
    }

    pub(super) fn fixture() -> TestResult<(Cas, Handle, Coordinates, Handle, FutureRaySource)> {
        fixture_with_selector(false)
    }

    fn fixture_with_selector(
        selector: bool,
    ) -> TestResult<(Cas, Handle, Coordinates, Handle, FutureRaySource)> {
        let mut cas = Cas::new(Limits::blind_cubic())?;
        let mut environment = Environment::default();
        let mut names = vec![
            "a", "alpha", "d", "s", "t", "delta", "k", "r", "gamma", "z", "w",
        ];
        if selector {
            names.push("selector");
        }
        for name in names {
            environment.declarations.push(Declaration {
                key: name.into(),
                display_name: name.into(),
                sort: if name == "k" || name == "selector" {
                    Sort::Value(AtomicSort::Integer)
                } else {
                    real()
                },
            });
        }
        let header = cas
            .admit(
                &[Draft::Header(crate::domain_model::HeaderDraft::Core(
                    environment,
                ))],
                &mut budget()?,
            )?
            .pop()
            .ok_or("header")?;
        let mut free = |name: &str, sort: Sort| -> TestResult<Handle> {
            Ok(cas
                .admit(
                    &[Draft::Expression(ExpressionDraft {
                        space: None,
                        operator: Operator::Free(name.into()),
                        sort,
                        header: Reference::Existing(header.clone()),
                        scope: Vec::new(),
                        binding: None,
                        operands: Vec::new(),
                    })],
                    &mut budget()?,
                )?
                .pop()
                .ok_or("free")?)
        };
        let rate = free("a", real())?;
        let initial = free("alpha", real())?;
        let clock = free("d", real())?;
        let offset = free("s", real())?;
        let time = free("t", real())?;
        let error = free("delta", real())?;
        let turn = free("k", Sort::Value(AtomicSort::Integer))?;
        let future = free("r", real())?;
        let original = future_ray_test_request(&cas)?;
        let source = original.branches[0].source.clone();
        Ok((
            cas,
            header,
            Coordinates {
                rate,
                initial,
                clock: Some(clock),
                offset: Some(offset),
                observations: vec![ObservationCoordinates {
                    time: Some(time),
                    error: Some(error),
                    turn,
                }],
            },
            future,
            source,
        ))
    }

    fn bounds() -> [Rational; 2] {
        [Rational::zero(), Rational::one()]
    }

    /// Two independent cases can test one route's exact cumulative envelope.
    struct TimingBridgeCase {
        cas: Cas,
        coordinates: Coordinates,
        future: Handle,
        question: Question,
        cell: Handle,
        roles: Vec<u32>,
        occurrences: Vec<[u32; 2]>,
        child: FutureRayRequest,
        checked: crate::graph::CheckedFutureRay,
        start: PiAffine,
    }

    fn timing_bridge_case() -> TestResult<TimingBridgeCase> {
        timing_bridge_case_with_child(None)
    }

    fn timing_bridge_case_with_child(
        child_certificate: Option<&crate::enclosure::lc_future_ray::FutureRayCertificate>,
    ) -> TestResult<TimingBridgeCase> {
        let (mut cas, header, mut coordinates, future, source) = fixture()?;
        coordinates.clock = None;
        coordinates.offset = None;
        coordinates.observations[0].error = None;
        let fibre = elaborate(
            &mut cas,
            &header,
            &source,
            FutureRayForm::Plain,
            &coordinates,
            &future,
            &mut budget()?,
        )?;
        let cell = cas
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
            .ok_or("cell")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header),
                    admissible: Reference::Existing(cell.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("context")?;
        let constraints: Vec<_> = std::iter::once(fibre.rate_positive.clone())
            .chain(
                fibre
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let occurrences: Vec<_> = (0..fibre.occurrences.len())
            .map(|index| Ok([u32::try_from(index * 2 + 1)?, u32::try_from(index * 2 + 2)?]))
            .collect::<Result<_, std::num::TryFromIntError>>()?;
        let roles = (0..fibre.coordinates.len())
            .map(u32::try_from)
            .collect::<Result<Vec<_>, _>>()?;
        let question = Question {
            context,
            variables: fibre.coordinates.clone(),
            constraints: constraints.clone(),
            predicates: constraints,
            denominators: vec![fibre.coordinates[0].clone()],
            queries: vec![fibre.future_phase],
            solve_problem: None,
            solve_domain: None,
        };
        let child = future_ray_test_request(&cas)?;
        let receipt = if let Some(certificate) = child_certificate {
            cas.check_lc_future_ray(&child, certificate, &mut budget()?)?
        } else {
            cas.construct_lc_future_ray(&child, &mut budget()?)?
        };
        let checked = cas.retain_checked_future_ray(receipt, &question.context, &mut budget()?)?;
        let start = PiAffine::rational(child.reference.clone());
        Ok(TimingBridgeCase {
            cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        })
    }

    /// ´test:unit:lc-future-bridge-child-context-matches-question´
    #[test]
    fn checked_child_context_matches_bridge_question() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked: _,
            start,
        } = timing_bridge_case()?;
        let other_context = cas
            .admit(
                &[Draft::Context(ContextDraft::Local {
                    parent: Reference::Existing(question.context.clone()),
                    region: Reference::Existing(cell.clone()),
                    hypotheses: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("local context")?;
        let receipt = cas.construct_lc_future_ray(&child, &mut budget()?)?;
        let other_child = cas.retain_checked_future_ray(receipt, &other_context, &mut budget()?)?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &other_child,
            start: &start,
        };
        assert_eq!(
            check_pending_attachment(&mut cas, &expected, &mut budget()?)
                .expect_err("child context differs from question")
                .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-child-claim-key-matches-request´
    #[test]
    fn checked_child_claim_key_matches_request() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let mut altered = child.clone();
        altered.reference = Rational::zero();
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &altered,
            checked: &checked,
            start: &start,
        };
        let fault = check_pending_attachment(&mut cas, &expected, &mut budget()?)
            .expect_err("the cited child claim differs from the independent request");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-intern-hit-binds-child´
    #[test]
    fn bridge_intern_hit_binds_checked_child() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let bridge = cas.check_lc_future_fibre_map(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        let relation = bridge.claim(&cas, &mut budget()?)?.1.clone();
        let wire = bridge.certificate(&cas, &mut budget()?)?;
        let mut alternate = child.clone();
        alternate.reference = Rational::from_ratio(2, 1, &mut budget()?)?;
        alternate.safe_reference = PiAffine::rational(alternate.reference.clone());
        let other_receipt = cas.construct_lc_future_ray(&alternate, &mut budget()?)?;
        let other_child =
            cas.retain_checked_future_ray(other_receipt, &question.context, &mut budget()?)?;
        assert_ne!(checked.handle(), other_child.handle());
        assert_eq!(
            cas.retain_lc_future_fibre_map(
                question,
                relation,
                &other_child,
                &[],
                &wire,
                &mut budget()?,
            )
            .expect_err("same bridge key cannot cite a different child")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::Reference)
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-shared-child-edges´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one shared-child fixture exercises exact bytes and every union leaf attachment guard"
    )]
    fn two_bridges_keep_one_checked_child_owner() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let source = cas.check_lc_future_fibre_map(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        let relation = source.claim(&cas, &mut budget()?)?.1.clone();
        let before = cas.lc_future_fibre_map_prior_bytes();
        let mut short_first = Budget::new(Limits {
            output_bytes: 36_962,
            ..Limits::blind_cubic()
        })?;
        let first_fault = cas
            .retain_lc_future_fibre_map(
                question.clone(),
                relation.clone(),
                &checked,
                &[],
                b"shared-child-first",
                &mut short_first,
            )
            .expect_err("one-below first shared bridge bytes");
        assert!(
            matches!(
                first_fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::OutputBytes,
                    limit: 36_962,
                    needed: 36_963,
                    ..
                }
            ),
            "{first_fault:?}"
        );
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before);
        let first = cas.retain_lc_future_fibre_map(
            question.clone(),
            relation.clone(),
            &checked,
            &[],
            b"shared-child-first",
            &mut budget()?,
        )?;
        let first_bytes = cas.lc_future_fibre_map_bytes(&first, &mut budget()?)?;
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before + first_bytes);
        let mut attachment_budget = budget()?;
        crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
            &cas,
            &question,
            &cell,
            &first,
            &checked,
            [0, 0],
            relation::Conclusion::Forward,
            &mut attachment_budget,
        )?;
        assert_eq!(attachment_budget.usage().work, 42);
        assert!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &question,
                &future,
                &first,
                &checked,
                [0, 0],
                relation::Conclusion::Forward,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut one_below_attachment = Budget::new(Limits {
            work: 41,
            ..Limits::blind_cubic()
        })?;
        assert!(matches!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &question,
                &cell,
                &first,
                &checked,
                [0, 0],
                relation::Conclusion::Forward,
                &mut one_below_attachment,
            )
            .expect_err("one-below leaf attachment Work")
            .kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::Work,
                limit: 41,
                needed: 42,
                ..
            }
        ));
        assert!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &question,
                &cell,
                &first,
                &checked,
                [0, 1],
                relation::Conclusion::Forward,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        assert!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &question,
                &cell,
                &first,
                &checked,
                [0, 0],
                relation::Conclusion::Lifting,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        assert!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &question,
                &cell,
                &first,
                &checked,
                [0, 0],
                relation::Conclusion::Invertible,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut changed_question = question.clone();
        changed_question.context = first.clone();
        assert!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &changed_question,
                &cell,
                &first,
                &checked,
                [0, 0],
                relation::Conclusion::Forward,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut short_second = Budget::new(Limits {
            output_bytes: 40_555,
            ..Limits::blind_cubic()
        })?;
        let second_fault = cas
            .retain_lc_future_fibre_map(
                question.clone(),
                relation.clone(),
                &checked,
                &[],
                b"shared-child-second",
                &mut short_second,
            )
            .expect_err("one-below second shared bridge bytes");
        assert!(matches!(
            second_fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes,
                limit: 40_555,
                needed: 40_556,
                ..
            }
        ));
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before + first_bytes);
        let second = cas.retain_lc_future_fibre_map(
            question.clone(),
            relation,
            &checked,
            &[],
            b"shared-child-second",
            &mut budget()?,
        )?;
        let second_bytes = cas.lc_future_fibre_map_bytes(&second, &mut budget()?)?;
        assert_eq!(first_bytes, 3_592);
        assert_eq!(second_bytes, 3_593);
        assert_eq!(
            cas.lc_future_fibre_map_prior_bytes(),
            before + first_bytes + second_bytes
        );
        assert_ne!(first, second);
        let mut alternate_request = child.clone();
        alternate_request.reference = Rational::from_ratio(2, 1, &mut budget()?)?;
        alternate_request.safe_reference = PiAffine::rational(alternate_request.reference.clone());
        let alternate_receipt = cas.construct_lc_future_ray(&alternate_request, &mut budget()?)?;
        let alternate_child =
            cas.retain_checked_future_ray(alternate_receipt, &question.context, &mut budget()?)?;
        assert!(
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                &question,
                &cell,
                &first,
                &alternate_child,
                [0, 0],
                relation::Conclusion::Forward,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        assert!(
            cas.lc_future_fibre_map_claim(&first, &mut budget()?)
                .is_ok()
        );
        assert!(
            cas.lc_future_fibre_map_claim(&second, &mut budget()?)
                .is_ok()
        );
        assert!(cas.checked_future_ray(&checked, &mut budget()?).is_ok());
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-child-survives-parent-rollback´
    #[test]
    fn checked_child_survives_bridge_rollback() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let before = cas.lc_future_fibre_map_prior_bytes();
        let mut discarded = None;
        let refusal = cas.transaction(&mut budget()?, |cas, budget| {
            let bridge = cas.check_lc_future_fibre_map(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                budget,
            )?;
            discarded = Some(bridge.judgment().clone());
            Err::<(), _>(invalid())
        });
        assert!(refusal.is_err());
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before);
        assert!(cas.checked_future_ray(&checked, &mut budget()?).is_ok());
        assert!(
            cas.lc_future_fibre_map_claim(&discarded.ok_or("bridge handle")?, &mut budget()?)
                .is_err()
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-cumulative-work-storage´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the cumulative Work and byte twins share one fresh fixture"
    )]
    fn bridge_route_work_and_storage() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let before_storage = cas.lc_future_fibre_map_prior_bytes();
        let mut measured = budget()?;
        let result = cas.check_lc_future_fibre_map(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut measured,
        )?;
        let work = measured.usage().work;
        let storage = cas.lc_future_fibre_map_bytes(result.judgment(), &mut budget()?)?;
        assert_eq!(work, 524_544);
        assert_eq!(storage, 20_757);
        assert_eq!(before_storage, 12_614);
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let short_prior = cas.lc_future_fibre_map_prior_bytes();
        let short = Budget::new(Limits {
            work: work - 1,
            ..Limits::blind_cubic()
        })?;
        let mut short = short;
        let fault = cas
            .check_lc_future_fibre_map(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &mut short,
            )
            .expect_err("one-below Work");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                reason: crate::error::Exhaustion::Limit,
                budget: BudgetKind::Work,
                limit: 524_543,
                needed: 524_544,
            }
        ));
        assert!(short.usage().work > 0);
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), short_prior);
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let short_bytes_prior = cas.lc_future_fibre_map_prior_bytes();
        let mut short_bytes = Budget::new(Limits {
            output_bytes: 33_370,
            ..Limits::blind_cubic()
        })?;
        let fault = cas
            .check_lc_future_fibre_map(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &mut short_bytes,
            )
            .expect_err("one-below bridge storage");
        assert!(
            matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    reason: crate::error::Exhaustion::Limit,
                    budget: BudgetKind::OutputBytes,
                    limit: 33_370,
                    needed: 33_371,
                }
            ),
            "{fault:?}"
        );
        assert_eq!(
            fault.location,
            crate::Location::new("LC future fibre map publication")
        );
        assert!(short_bytes.usage().work > 0);
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), short_bytes_prior);
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-no-partial-invertible-publication´
    #[test]
    fn invalid_lifting_leaves_no_forward_component() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let forward = check_root_direction(
            &mut cas,
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        assert!(matches!(forward, RootDirection::Timing(_)));
        let before = cas.lc_future_fibre_map_prior_bytes();
        let mut charged = budget()?;
        assert_eq!(
            cas.check_lc_future_fibre_map_invertible(&expected, &[], &[], &[], &mut charged)
                .expect_err("lifting omits the original guard census")
                .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        assert!(charged.usage().work > 0);
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before);
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-portable-replay´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the receiving-store replay checks each changed transcript field"
    )]
    fn portable_bridge_replay_checks_direction_turn_and_root() -> TestResult {
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case()?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let child_certificate = cas.checked_future_ray_certificate(&checked, &mut budget()?)?;
        let checked = cas.check_lc_future_fibre_map(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        let bytes = checked.certificate(&cas, &mut budget()?)?;
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case_with_child(Some(&child_certificate))?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let mut wrong_direction_bytes = bytes.clone();
        wrong_direction_bytes[8] = 1;
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &wrong_direction_bytes,
                &mut budget()?,
            )
            .expect_err("altered wire direction")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let mut wrong_root_bytes = bytes.clone();
        wrong_root_bytes[13] ^= 1;
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &wrong_root_bytes,
                &mut budget()?,
            )
            .expect_err("altered wire root")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let mut unknown_version = bytes.clone();
        unknown_version[7] = b'2';
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &unknown_version,
                &mut budget()?,
            )
            .expect_err("unregistered transcript version")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedVersion)
        );
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &expected,
                direction::Direction::Lifting,
                &[],
                &[],
                &bytes,
                &mut budget()?,
            )
            .expect_err("forward bytes cannot replay as lifting")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let mut wrong_question = question.clone();
        wrong_question.queries = vec![coordinates.initial.clone()];
        let wrong_root = ExpectedAttachment {
            question: &wrong_question,
            ..expected
        };
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &wrong_root,
                direction::Direction::Forward,
                &[],
                &[],
                &bytes,
                &mut budget()?,
            )
            .expect_err("different expected root")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let mut changed_turn = child.clone();
        let FutureRaySource::Timing(source, _) = &mut changed_turn.branches[0].source else {
            return Err("timing source".into());
        };
        source.observations[0].lift += 1;
        let question_scope =
            crate::enclosure::lc_joint::original_scope(&cas, &question, &mut budget()?)?;
        let source_scope = crate::enclosure::lc_future_ray::request_scope(&child, &mut budget()?)?;
        let mut wrong_source_bytes = bytes.clone();
        let source_offset = 9 + 4 + question_scope.len() + 4;
        wrong_source_bytes[source_offset + source_scope.len() - 1] ^= 1;
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &wrong_source_bytes,
                &mut budget()?,
            )
            .expect_err("altered encoded source request")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let wrong_turn = ExpectedAttachment {
            sources: &changed_turn,
            child: &changed_turn,
            ..expected
        };
        assert_eq!(
            cas.check_lc_future_fibre_map_certificate(
                &wrong_turn,
                direction::Direction::Forward,
                &[],
                &[],
                &bytes,
                &mut budget()?,
            )
            .expect_err("changed child phase turn")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let mut replay_budget = budget()?;
        let imported = cas.check_lc_future_fibre_map_certificate(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &bytes,
            &mut replay_budget,
        )?;
        assert_eq!(replay_budget.usage().work, 541_688);
        assert_eq!(
            imported.claim(&cas, &mut budget()?)?.1.direction(),
            relation::Conclusion::Forward
        );
        let TimingBridgeCase {
            mut cas,
            coordinates,
            future,
            question,
            cell,
            roles,
            occurrences,
            child,
            checked,
            start,
        } = timing_bridge_case_with_child(Some(&child_certificate))?;
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coordinates,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let before = cas.lc_future_fibre_map_prior_bytes();
        let mut short_replay = Budget::new(Limits {
            work: 541_687,
            ..Limits::blind_cubic()
        })?;
        let fault = cas
            .check_lc_future_fibre_map_certificate(
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &bytes,
                &mut short_replay,
            )
            .expect_err("one-below forward replay Work");
        assert!(
            matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    limit: 541_687,
                    needed: 541_688,
                    ..
                }
            ),
            "{fault:?}"
        );
        assert_eq!(cas.lc_future_fibre_map_prior_bytes(), before);
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-exact-affine-root-scope´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the authenticated child and both independent root controls share one constructed source"
    )]
    fn exact_affine_root_scope_keeps_the_independent_question() -> TestResult {
        let (mut cas, header, mut coords, future, _) = fixture_with_selector(true)?;
        coords.observations[0].time = None;
        let original = crate::enclosure::lc_affine_fibre::timing_clock_phase_test_request()?;
        let certificate = cas
            .construct_lc_affine_timing_clock_phase(&original, &mut budget()?)?
            .certificate(&cas, &mut budget()?)?;
        let child = FutureRayRequest {
            form: FutureRayForm::Plain,
            reference: Rational::from_ratio(3, 1, &mut budget()?)?,
            safe_reference: PiAffine::rational(Rational::from_ratio(3, 1, &mut budget()?)?),
            narrowed: false,
            epoch: original.epoch.clone(),
            branches: vec![crate::enclosure::lc_future_ray::FutureRayBranch {
                id: 0,
                shift: 0,
                source: FutureRaySource::TimingClockPhase(original, certificate),
            }],
        };
        let receipt = cas.construct_lc_future_ray(&child, &mut budget()?)?;
        let selector = graph_term(
            &mut cas,
            &header,
            Operator::Free("selector".into()),
            Sort::Value(AtomicSort::Integer),
            &[],
            &mut budget()?,
        )?;
        let zero = graph_term(
            &mut cas,
            &header,
            Operator::Rational(Rational::zero()),
            Sort::Value(AtomicSort::Integer),
            &[],
            &mut budget()?,
        )?;
        let selector_equal = crate::testing::native::predicate(
            &mut cas,
            &header,
            PredicateKind::Equal,
            &[selector.clone(), zero],
        )?;
        let fibre = elaborate(
            &mut cas,
            &header,
            &child.branches[0].source,
            child.form,
            &coords,
            &future,
            &mut budget()?,
        )?;
        let base = cas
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
            .ok_or("base")?;
        let cell = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(base.clone()),
                        predicate: Reference::Existing(selector_equal.clone()),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("cell")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(base.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("context")?;
        let constraints: Vec<_> = std::iter::once(fibre.rate_positive.clone())
            .chain(
                fibre
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let question = Question {
            context,
            variables: fibre
                .coordinates
                .iter()
                .cloned()
                .chain(std::iter::once(selector))
                .collect(),
            constraints: constraints.clone(),
            predicates: constraints,
            denominators: vec![coords.rate.clone()],
            queries: vec![fibre.future_phase.clone()],
            solve_problem: None,
            solve_domain: None,
        };
        let checked = cas.retain_checked_future_ray(receipt, &question.context, &mut budget()?)?;
        let roles: Vec<_> = (0..fibre.coordinates.len())
            .map(u32::try_from)
            .collect::<Result<_, _>>()?;
        let occurrences: Vec<_> = (0..fibre.occurrences.len())
            .map(|index| Ok([u32::try_from(index * 2 + 1)?, u32::try_from(index * 2 + 2)?]))
            .collect::<Result<_, std::num::TryFromIntError>>()?;
        let start = PiAffine::rational(child.reference.clone());
        let expected = ExpectedAttachment {
            question: &question,
            cell: &cell,
            sources: &child,
            coordinates: &coords,
            roles: &roles,
            occurrences: &occurrences,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let attachment = check_pending_attachment(&mut cas, &expected, &mut budget()?)?;
        assert!(attachment.extended_root.is_some());
        let mut cursor = attachment.extended_root.clone().ok_or("lifted root")?;
        let mut lifted_guards = 0;
        loop {
            let region = cas
                .state
                .region(cas.checked(&cursor, &mut budget()?)?, &mut budget()?)?;
            let RegionExpr::GuardTrue { base, .. } = &region.expression else {
                break;
            };
            lifted_guards += 1;
            cursor = cas.handle(*base);
        }
        assert_eq!(
            lifted_guards,
            question.constraints.len() + question.denominators.len() + 1
        );
        let frame = attachment.frame.as_ref().ok_or("frame")?;
        let child_fibre = attachment.child.as_ref().ok_or("child fibre")?;
        let lifted = lift_original_expression(
            &mut cas,
            &header,
            &frame.header,
            &fibre.occurrences[0].lower,
            &mut budget()?,
        )?;
        assert_eq!(lifted, child_fibre.original.occurrences[0].lower);
        let local = LocalDirection {
            domain: child::original_domain(&mut cas, frame, child_fibre, &mut budget()?)?,
            direction: direction::Direction::Forward,
            phase: None,
        };
        let included = authenticate_affine_root_forward(
            &mut cas,
            &expected,
            &attachment,
            &local,
            &mut budget()?,
        )?;
        assert_eq!(
            included.domain,
            *attachment.extended_root.as_ref().ok_or("lifted root")?
        );
        assert!(included.edges.len() >= question.constraints.len());
        check_affine_root_scope(&mut cas, &expected, &attachment, &local, &mut budget()?)?;
        let mut wrong = question.clone();
        wrong.queries = vec![coords.initial.clone()];
        let changed = ExpectedAttachment {
            question: &wrong,
            ..expected
        };
        assert!(
            check_affine_root_scope(&mut cas, &changed, &attachment, &local, &mut budget()?)
                .is_err_and(|fault| fault.kind
                    == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut extra = question.clone();
        extra.constraints.push(fibre.rate_positive.clone());
        extra.predicates.push(fibre.rate_positive.clone());
        let changed = ExpectedAttachment {
            question: &extra,
            ..expected
        };
        let narrowed = check_pending_attachment(&mut cas, &changed, &mut budget()?)?;
        authenticate_affine_root_forward(&mut cas, &changed, &narrowed, &local, &mut budget()?)?;
        assert!(
            check_affine_root_scope(&mut cas, &changed, &attachment, &local, &mut budget()?)
                .is_err_and(|fault| fault.kind
                    == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut no_positive = question.clone();
        no_positive.constraints.remove(0);
        no_positive.predicates.remove(0);
        let shifted: Vec<_> = occurrences
            .iter()
            .map(|pair| [pair[0] - 1, pair[1] - 1])
            .collect();
        let changed = ExpectedAttachment {
            question: &no_positive,
            occurrences: &shifted,
            ..expected
        };
        let missing = check_pending_attachment(&mut cas, &changed, &mut budget()?)?;
        assert!(
            authenticate_affine_root_forward(&mut cas, &changed, &missing, &local, &mut budget()?)
                .is_err_and(|fault| fault.kind
                    == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let map = attachment.map.as_ref().ok_or("map")?;
        let source: Vec<_> = std::iter::once(child_fibre.original.rate_positive.clone())
            .chain(
                child_fibre
                    .original
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let target: Vec<_> = std::iter::once(child_fibre.rate_positive.clone())
            .chain(
                child_fibre
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let substitutions: Vec<_> = child_fibre
            .variables
            .iter()
            .zip(&map.forward)
            .map(|(variable, body)| {
                Ok(Substitution {
                    key: free_key(&cas, variable, &mut budget()?)?,
                    replacement: body.clone(),
                })
            })
            .collect::<TestResult<_>>()?;
        let source_domain = child::original_domain(&mut cas, frame, child_fibre, &mut budget()?)?;
        let mut proofs = Vec::new();
        let mut pulled_predicates = Vec::new();
        for (index, predicate) in target.iter().enumerate() {
            let pulled = cas.substitute(predicate, &substitutions, &mut budget()?)?;
            let proof = if source[index] == pulled {
                None
            } else {
                let [left, right] =
                    changed_operand_pair(&cas, &source[index], &pulled, &mut budget()?)?;
                let witness = prove_guarded_scalar_equal(
                    &mut cas,
                    &frame.header,
                    &source_domain,
                    &source[0],
                    &frame.original.rate,
                    &left,
                    &right,
                    &mut budget()?,
                )?;
                Some(witness)
            };
            proofs.push(proof);
            pulled_predicates.push(pulled);
        }
        let mut paths = Vec::new();
        for (index, proof) in proofs.iter().enumerate() {
            let links = proof.as_ref().map_or_else(Vec::new, |witness| {
                vec![steps::Link {
                    implication: steps::Implication {
                        source: source[index].clone(),
                        target: pulled_predicates[index].clone(),
                        domain: source_domain.clone(),
                    },
                    step: steps::Step::EqualityTransport { equality: witness },
                }]
            });
            paths.push(direction::OccurrencePath {
                source: u32::try_from(index)?,
                links,
            });
        }
        let receipt = cas.check_lc_future_fibre_map(
            &expected,
            direction::Direction::Forward,
            &paths,
            &[],
            &mut budget()?,
        )?;
        assert_eq!(
            receipt.claim(&cas, &mut budget()?)?.1.direction(),
            relation::Conclusion::Forward
        );
        paths[5].source = 0;
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &expected,
                direction::Direction::Forward,
                &paths,
                &[],
                &mut budget()?
            )
            .expect_err("wrong forward source")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        paths[5].source = 5;
        let mut missing_denominator = question.clone();
        missing_denominator.denominators.clear();
        let changed = ExpectedAttachment {
            question: &missing_denominator,
            ..expected
        };
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &changed,
                direction::Direction::Forward,
                &paths,
                &[],
                &mut budget()?
            )
            .expect_err("missing original denominator")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let mut wrong_roles = roles.clone();
        wrong_roles.swap(0, 1);
        let changed = ExpectedAttachment {
            roles: &wrong_roles,
            ..expected
        };
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &changed,
                direction::Direction::Forward,
                &paths,
                &[],
                &mut budget()?
            )
            .expect_err("changed original roles")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let lifting_source: Vec<_> = std::iter::once(child_fibre.rate_positive.clone())
            .chain(
                child_fibre
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let lifting_target: Vec<_> = std::iter::once(child_fibre.original.rate_positive.clone())
            .chain(
                child_fibre
                    .original
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let lifting_domain = child::domain(&mut cas, frame, child_fibre, &mut budget()?)?;
        let lifting_substitutions: Vec<_> = child_fibre
            .original
            .coordinates
            .iter()
            .zip(&map.lifting)
            .map(|(variable, body)| {
                Ok(Substitution {
                    key: free_key(&cas, variable, &mut budget()?)?,
                    replacement: body.clone(),
                })
            })
            .collect::<TestResult<_>>()?;
        let mut lifting_proofs = Vec::new();
        let mut lifting_pulled = Vec::new();
        for (index, predicate) in lifting_target.iter().enumerate() {
            let pulled = cas.substitute(predicate, &lifting_substitutions, &mut budget()?)?;
            let proof = if lifting_source[index] == pulled {
                None
            } else {
                let [left, right] =
                    changed_operand_pair(&cas, &lifting_source[index], &pulled, &mut budget()?)?;
                Some(prove_guarded_scalar_equal(
                    &mut cas,
                    &frame.header,
                    &lifting_domain,
                    &lifting_source[0],
                    &frame.original.rate,
                    &left,
                    &right,
                    &mut budget()?,
                )?)
            };
            lifting_proofs.push(proof);
            lifting_pulled.push(pulled);
        }
        let mut lifting_paths: Vec<_> = lifting_proofs
            .iter()
            .enumerate()
            .map(|(index, proof)| {
                let links = proof.as_ref().map_or_else(Vec::new, |witness| {
                    vec![steps::Link {
                        implication: steps::Implication {
                            source: lifting_source[index].clone(),
                            target: lifting_pulled[index].clone(),
                            domain: lifting_domain.clone(),
                        },
                        step: steps::Step::EqualityTransport { equality: witness },
                    }]
                });
                Ok(direction::OccurrencePath {
                    source: u32::try_from(index)?,
                    links,
                })
            })
            .collect::<TestResult<_>>()?;
        let root = attachment.extended_root.as_ref().ok_or("extended root")?;
        let root_targets = domain::true_guard_targets(&cas, &frame.header, root, &mut budget()?)?;
        let lifted_selector = redeclare(
            &mut cas,
            &frame.header,
            question.variables.last().ok_or("selector")?,
            &mut budget()?,
        )?;
        let selector_target = root_targets.last().ok_or("selector target")?;
        let Vertex::Condition(selector_fact) = cas.state.node(
            cas.checked(selector_target, &mut budget()?)?,
            &mut budget()?,
        )?
        else {
            return Err("selector target kind".into());
        };
        assert!(
            selector_fact
                .arguments
                .contains(&lifted_selector.logical_id())
        );
        let literal_id = selector_fact.arguments[1];
        let inclusion = domain::guard_inclusion_for_targets(
            &mut cas,
            &frame.header,
            root,
            std::slice::from_ref(selector_target),
            &mut budget()?,
        )?;
        let literal = cas.handle(literal_id);
        steps::check(
            &mut cas,
            &steps::Implication {
                source: lifted_selector.clone(),
                target: literal,
                domain: root.clone(),
            },
            steps::Step::FixedInteger {
                coordinate: &lifted_selector,
                value: &Rational::zero(),
                authority: steps::FixedIntegerAuthority::GuardPath {
                    equality: selector_target,
                    inclusion: &inclusion,
                },
            },
            &mut budget()?,
        )?;
        let nonzero = super::predicate(
            &mut cas,
            &frame.header,
            PredicateKind::NonZero,
            &frame.original.rate,
            &mut budget()?,
        )?;
        let mut root_source = lifting_source.clone();
        root_source.push(nonzero);
        assert_eq!(root_targets.len(), root_source.len() + 1);
        let mut root_proofs = Vec::new();
        let mut root_pulled = Vec::new();
        for (index, target) in root_targets[..root_targets.len() - 1].iter().enumerate() {
            let source_index = root_source.len() - 1 - index;
            let pulled = cas.substitute(target, &lifting_substitutions, &mut budget()?)?;
            let proof = if root_source[source_index] == pulled {
                None
            } else {
                let [left, right] = changed_operand_pair(
                    &cas,
                    &root_source[source_index],
                    &pulled,
                    &mut budget()?,
                )?;
                Some(prove_guarded_scalar_equal(
                    &mut cas,
                    &frame.header,
                    &lifting_domain,
                    &lifting_source[0],
                    &frame.original.rate,
                    &left,
                    &right,
                    &mut budget()?,
                )?)
            };
            root_proofs.push(proof);
            root_pulled.push(pulled);
        }
        let mut root_paths: Vec<_> = root_proofs
            .iter()
            .enumerate()
            .map(|(index, proof)| {
                let source_index = root_source.len() - 1 - index;
                let links = proof.as_ref().map_or_else(Vec::new, |witness| {
                    vec![steps::Link {
                        implication: steps::Implication {
                            source: root_source[source_index].clone(),
                            target: root_pulled[index].clone(),
                            domain: lifting_domain.clone(),
                        },
                        step: steps::Step::EqualityTransport { equality: witness },
                    }]
                });
                Ok(direction::OccurrencePath {
                    source: u32::try_from(source_index)?,
                    links,
                })
            })
            .collect::<TestResult<_>>()?;
        root_paths.push(direction::OccurrencePath {
            source: 0,
            links: Vec::new(),
        });
        let lifted = cas
            .check_lc_future_fibre_map(
                &expected,
                direction::Direction::Lifting,
                &lifting_paths,
                &root_paths,
                &mut budget()?,
            )
            .expect("affine lifting on selected Integer cell");
        assert_eq!(
            lifted.claim(&cas, &mut budget()?)?.1.direction(),
            relation::Conclusion::Lifting
        );
        lifting_paths[5].source = 0;
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &expected,
                direction::Direction::Lifting,
                &lifting_paths,
                &root_paths,
                &mut budget()?
            )
            .expect_err("wrong lifting source")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        lifting_paths[5].source = 5;
        root_paths[0].source = 0;
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &expected,
                direction::Direction::Lifting,
                &lifting_paths,
                &root_paths,
                &mut budget()?
            )
            .expect_err("wrong original source")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        root_paths[0].source = u32::try_from(root_source.len() - 1)?;
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &expected,
                direction::Direction::Lifting,
                &lifting_paths,
                &root_paths[..root_paths.len() - 1],
                &mut budget()?
            )
            .expect_err("missing original guard")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let one = graph_term(
            &mut cas,
            &header,
            Operator::Rational(Rational::one()),
            Sort::Value(AtomicSort::Integer),
            &[],
            &mut budget()?,
        )?;
        let sibling_equal = crate::testing::native::predicate(
            &mut cas,
            &header,
            PredicateKind::Equal,
            &[question.variables.last().ok_or("selector")?.clone(), one],
        )?;
        let sibling = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(base.clone()),
                        predicate: Reference::Existing(sibling_equal),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("sibling")?;
        let changed = ExpectedAttachment {
            cell: &sibling,
            ..expected
        };
        let sibling_attachment = check_pending_attachment(&mut cas, &changed, &mut budget()?)?;
        assert_eq!(
            domain::root_chain(
                &mut cas,
                &question,
                &cell,
                &sibling_attachment.root_chain.domain,
                &mut budget()?
            )
            .expect_err("sibling selector cell")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let false_face = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: Reference::Existing(base),
                        predicate: Reference::Existing(selector_equal),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("false face")?;
        let changed = ExpectedAttachment {
            cell: &false_face,
            ..expected
        };
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &changed,
                direction::Direction::Lifting,
                &lifting_paths,
                &root_paths,
                &mut budget()?
            )
            .expect_err("false selector face")
            .kind,
            crate::error::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        Ok(())
    }

    fn clock_source(source: &FutureRaySource) -> TestResult<FutureRaySource> {
        let FutureRaySource::Timing(timing, _) = source else {
            return Err("timing fixture".into());
        };
        let observation = ClockPhaseObservation {
            reported: Rational::zero(),
            time_declarations: vec![bounds()],
            measured_declarations: vec![bounds()],
            physical_declarations: vec![bounds()],
            lift: 0,
            lift_domain: [0, 0],
        };
        let source_order = [
            ClockPhaseSourceKind::Rate,
            ClockPhaseSourceKind::Initial,
            ClockPhaseSourceKind::Clock,
            ClockPhaseSourceKind::Offset,
            ClockPhaseSourceKind::Time(0),
            ClockPhaseSourceKind::Measured(0),
            ClockPhaseSourceKind::Physical(0),
        ]
        .into_iter()
        .map(|kind| ClockPhaseSourceSlot {
            kind,
            declaration: 0,
        })
        .collect();
        Ok(FutureRaySource::ClockPhase(
            ClockPhaseRequest {
                rate: bounds(),
                rate_declarations: vec![bounds()],
                initial: bounds(),
                initial_declarations: vec![bounds()],
                clock: bounds(),
                clock_declarations: vec![bounds()],
                offset: bounds(),
                offset_declarations: vec![bounds()],
                observations: vec![observation],
                epoch: timing.epoch.clone(),
                source_order,
                source_versions: vec![1; 7],
                pi: timing.pi.clone(),
                revision: 1,
            },
            ClockPhaseCertificate::from_bytes(&[], &mut budget()?)?,
        ))
    }

    fn timing_clock_source(source: &FutureRaySource) -> TestResult<FutureRaySource> {
        let FutureRaySource::Timing(timing, _) = source else {
            return Err("timing fixture".into());
        };
        let observation = TimingClockPhaseObservation {
            reported: Rational::zero(),
            error: bounds(),
            error_declarations: vec![bounds()],
            time_declarations: vec![bounds()],
            measured_declarations: vec![bounds()],
            physical_declarations: vec![bounds()],
            lift: 0,
            lift_domain: [0, 0],
        };
        let source_order = [
            TimingClockPhaseSourceKind::Rate,
            TimingClockPhaseSourceKind::Initial,
            TimingClockPhaseSourceKind::Clock,
            TimingClockPhaseSourceKind::Offset,
            TimingClockPhaseSourceKind::Error(0),
            TimingClockPhaseSourceKind::Time(0),
            TimingClockPhaseSourceKind::Measured(0),
            TimingClockPhaseSourceKind::Physical(0),
        ]
        .into_iter()
        .map(|kind| TimingClockPhaseSourceSlot {
            kind,
            declaration: 0,
        })
        .collect();
        Ok(FutureRaySource::TimingClockPhase(
            TimingClockPhaseRequest {
                rate: bounds(),
                rate_declarations: vec![bounds()],
                initial: bounds(),
                initial_declarations: vec![bounds()],
                clock: bounds(),
                clock_declarations: vec![bounds()],
                offset: bounds(),
                offset_declarations: vec![bounds()],
                observations: vec![observation],
                epoch: timing.epoch.clone(),
                source_order,
                source_versions: vec![1; 8],
                pi: timing.pi.clone(),
                revision: 1,
            },
            TimingClockPhaseCertificate::from_bytes(&[], &mut budget()?)?,
        ))
    }

    /// Compare one independently composed physical and measured phase graph.
    fn assert_expected_observation_phase(
        cas: &mut Cas,
        header: &Handle,
        coords: &Coordinates,
        time: &Handle,
        fibre: &Fibre,
    ) -> TestResult {
        let rate_time = binary(
            cas,
            header,
            Operator::Mul,
            &coords.rate,
            time,
            &mut budget()?,
        )?;
        let two = scalar(
            cas,
            header,
            &Rational::from_ratio(2, 1, &mut budget()?)?,
            &mut budget()?,
        )?;
        let pi = graph_term(
            cas,
            header,
            Operator::Constant(Constant::Pi),
            real(),
            &[],
            &mut budget()?,
        )?;
        let tau = binary(cas, header, Operator::Mul, &two, &pi, &mut budget()?)?;
        let turn = graph_term(
            cas,
            header,
            Operator::IntegerEmbed,
            real(),
            std::slice::from_ref(&coords.observations[0].turn),
            &mut budget()?,
        )?;
        let shift = binary(cas, header, Operator::Mul, &tau, &turn, &mut budget()?)?;
        let physical = binary(
            cas,
            header,
            Operator::Add,
            &coords.initial,
            &rate_time,
            &mut budget()?,
        )?;
        let expected_physical = binary(
            cas,
            header,
            Operator::Sub,
            &physical,
            &shift,
            &mut budget()?,
        )?;
        let measured = if let Some(offset) = &coords.offset {
            binary(
                cas,
                header,
                Operator::Sub,
                &physical,
                offset,
                &mut budget()?,
            )?
        } else {
            physical
        };
        let expected_measured = binary(
            cas,
            header,
            Operator::Sub,
            &measured,
            &shift,
            &mut budget()?,
        )?;
        assert_eq!(fibre.physical_phase[0], expected_physical);
        assert_eq!(fibre.phase[0], expected_measured);
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-rebuild-original-fibres´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "all three source kinds and both admitted future forms share the same graph store"
    )]
    fn rebuild_original_fibres() -> TestResult {
        let (mut cas, header, mut coords, future, timing) = fixture()?;
        coords.clock = None;
        coords.offset = None;
        coords.observations[0].error = None;
        let plain = elaborate(
            &mut cas,
            &header,
            &timing,
            FutureRayForm::Plain,
            &coords,
            &future,
            &mut budget()?,
        )?;
        assert_eq!(
            plain.occurrences.len(),
            match &timing {
                FutureRaySource::Timing(request, _) =>
                    request.source_order.len() + request.observations.len(),
                _ => unreachable!(),
            }
        );
        assert_eq!(plain.phase.len(), 1);
        let expected_plain_product = binary(
            &mut cas,
            &header,
            Operator::Mul,
            &coords.rate,
            &future,
            &mut budget()?,
        )?;
        let expected_plain_future = binary(
            &mut cas,
            &header,
            Operator::Add,
            &coords.initial,
            &expected_plain_product,
            &mut budget()?,
        )?;
        assert_eq!(plain.future_phase, expected_plain_future);
        assert_expected_observation_phase(
            &mut cas,
            &header,
            &coords,
            coords.observations[0].time.as_ref().ok_or("timestamp")?,
            &plain,
        )?;
        assert!(
            elaborate(
                &mut cas,
                &header,
                &timing,
                FutureRayForm::Narrow,
                &coords,
                &future,
                &mut budget()?
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );

        let (_, _, mut coords, _, _) = fixture()?;
        // The second fixture's handles are foreign; rebuild the local roles.
        coords.clock = Some(graph_term(
            &mut cas,
            &header,
            Operator::Free("d".into()),
            real(),
            &[],
            &mut budget()?,
        )?);
        coords.offset = Some(graph_term(
            &mut cas,
            &header,
            Operator::Free("s".into()),
            real(),
            &[],
            &mut budget()?,
        )?);
        coords.observations[0].time = None;
        coords.observations[0].error = None;
        let clock = clock_source(&timing)?;
        // Reuse the same local rate, initial and turn identities.
        coords.rate = plain.coordinates[0].clone();
        coords.initial = plain.coordinates[1].clone();
        coords.observations[0].turn = plain.coordinates[3].clone();
        let checked = elaborate(
            &mut cas,
            &header,
            &clock,
            FutureRayForm::Narrow,
            &coords,
            &future,
            &mut budget()?,
        )?;
        assert_eq!(checked.occurrences.len(), 8);
        assert_ne!(checked.future_phase, plain.future_phase);
        let narrow_time = binary(
            &mut cas,
            &header,
            Operator::Add,
            &future,
            coords.clock.as_ref().ok_or("clock")?,
            &mut budget()?,
        )?;
        let narrow_product = binary(
            &mut cas,
            &header,
            Operator::Mul,
            &coords.rate,
            &narrow_time,
            &mut budget()?,
        )?;
        let expected_narrow_future = binary(
            &mut cas,
            &header,
            Operator::Add,
            &coords.initial,
            &narrow_product,
            &mut budget()?,
        )?;
        assert_eq!(checked.future_phase, expected_narrow_future);
        let FutureRaySource::ClockPhase(clock_request, _) = &clock else {
            return Err("clock source".into());
        };
        let reported = scalar(
            &mut cas,
            &header,
            &clock_request.observations[0].reported,
            &mut budget()?,
        )?;
        let clock_time = binary(
            &mut cas,
            &header,
            Operator::Add,
            &reported,
            coords.clock.as_ref().ok_or("clock")?,
            &mut budget()?,
        )?;
        assert_expected_observation_phase(&mut cas, &header, &coords, &clock_time, &checked)?;
        let clock_plain = elaborate(
            &mut cas,
            &header,
            &clock,
            FutureRayForm::Plain,
            &coords,
            &future,
            &mut budget()?,
        )?;
        assert_eq!(clock_plain.occurrences, checked.occurrences);
        assert_ne!(clock_plain.future_phase, checked.future_phase);
        assert_eq!(clock_plain.future_phase, expected_plain_future);
        coords.observations[0].error = Some(graph_term(
            &mut cas,
            &header,
            Operator::Free("delta".into()),
            real(),
            &[],
            &mut budget()?,
        )?);
        let expanded = elaborate(
            &mut cas,
            &header,
            &timing_clock_source(&timing)?,
            FutureRayForm::Narrow,
            &coords,
            &future,
            &mut budget()?,
        )?;
        assert_eq!(expanded.occurrences.len(), 9);
        assert_ne!(expanded.phase[0], checked.phase[0]);
        assert_eq!(expanded.future_phase, expected_narrow_future);
        let error_time = binary(
            &mut cas,
            &header,
            Operator::Add,
            &clock_time,
            coords.observations[0].error.as_ref().ok_or("error")?,
            &mut budget()?,
        )?;
        assert_expected_observation_phase(&mut cas, &header, &coords, &error_time, &expanded)?;
        let timing_clock_plain = elaborate(
            &mut cas,
            &header,
            &timing_clock_source(&timing)?,
            FutureRayForm::Plain,
            &coords,
            &future,
            &mut budget()?,
        )?;
        assert_eq!(timing_clock_plain.occurrences, expanded.occurrences);
        assert_ne!(timing_clock_plain.future_phase, expanded.future_phase);
        assert_eq!(timing_clock_plain.future_phase, expected_plain_future);
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-bind-independent-original-occurrences´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the same checked timing receipt tests ordered root binding and version refusal"
    )]
    fn bind_independent_original_occurrences() -> TestResult {
        let (mut cas, header, mut coords, future, timing) = fixture()?;
        coords.clock = None;
        coords.offset = None;
        coords.observations[0].error = None;
        let fibre = elaborate(
            &mut cas,
            &header,
            &timing,
            FutureRayForm::Plain,
            &coords,
            &future,
            &mut budget()?,
        )?;
        let domain = cas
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
            .ok_or("domain")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("context")?;
        let constraints: Vec<_> = std::iter::once(fibre.rate_positive.clone())
            .chain(
                fibre
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .collect();
        let positions: Vec<_> = (0..fibre.occurrences.len())
            .map(|index| Ok([u32::try_from(index * 2 + 1)?, u32::try_from(index * 2 + 2)?]))
            .collect::<Result<_, std::num::TryFromIntError>>()?;
        let roles: Vec<_> = (0..fibre.coordinates.len())
            .map(u32::try_from)
            .collect::<Result<_, _>>()?;
        let mut question = Question {
            context,
            variables: fibre.coordinates.clone(),
            constraints: constraints.clone(),
            predicates: constraints,
            denominators: vec![fibre.coordinates[0].clone()],
            queries: vec![fibre.future_phase.clone()],
            solve_problem: None,
            solve_domain: None,
        };
        let bound = bind_original(&cas, &question, &fibre, &roles, &positions, &mut budget()?)?;
        assert_eq!(bound.residual_constraints, [0]);
        let child = future_ray_test_request(&cas)?;
        let receipt = cas.construct_lc_future_ray(&child, &mut budget()?)?;
        let checked = cas.retain_checked_future_ray(receipt, &question.context, &mut budget()?)?;
        let start = PiAffine::rational(child.reference.clone());
        let attachment = check_pending_attachment(
            &mut cas,
            &ExpectedAttachment {
                question: &question,
                cell: &domain,
                sources: &child,
                coordinates: &coords,
                roles: &roles,
                occurrences: &positions,
                branch: [0, 0],
                future_time: &future,
                child: &child,
                checked: &checked,
                start: &start,
            },
            &mut budget()?,
        )?;
        assert_eq!(attachment.bound.occurrences, positions);
        let next_turn = graph_term(
            &mut cas,
            &header,
            Operator::Rational(Rational::one()),
            Sort::Value(AtomicSort::Integer),
            &[],
            &mut budget()?,
        )?;
        let wrong_turn = graph_term(
            &mut cas,
            &header,
            Operator::Predicate(PredicateKind::Equal),
            Sort::Value(AtomicSort::Boolean),
            &[coords.observations[0].turn.clone(), next_turn],
            &mut budget()?,
        )?;
        let turn_position = question.constraints.len() - 2;
        let selected_turn = question.constraints[turn_position].clone();
        question.constraints[turn_position] = wrong_turn.clone();
        question.predicates[turn_position] = wrong_turn;
        assert_eq!(
            bind_original(&cas, &question, &fibre, &roles, &positions, &mut budget()?)
                .expect_err("changed selected turn occurrence")
                .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let wrong_expected = ExpectedAttachment {
            question: &question,
            cell: &domain,
            sources: &child,
            coordinates: &coords,
            roles: &roles,
            occurrences: &positions,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        assert_eq!(
            cas.check_lc_future_fibre_map(
                &wrong_expected,
                direction::Direction::Forward,
                &[],
                &[],
                &mut budget()?,
            )
            .expect_err("a different selected turn")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        question.constraints[turn_position] = selected_turn.clone();
        question.predicates[turn_position] = selected_turn;
        assert_eq!(
            attachment.root_chain.path.len(),
            question.constraints.len() + question.denominators.len()
        );
        assert_eq!(attachment.root_chain.domain, attachment.root_domain);
        assert!(
            domain::root_chain(
                &mut cas,
                &question,
                &attachment.root_domain,
                &attachment.root_domain,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        assert_eq!(attachment.fibre.future_phase, fibre.future_phase);
        assert_ne!(attachment.root_domain, domain);
        assert!(attachment.frame.is_none() && attachment.algebra.is_none());
        assert!(attachment.phases.is_none());
        let timing_child = attachment.child.as_ref().ok_or("timing graph")?;
        assert_eq!(timing_child.original, fibre);
        assert_eq!(timing_child.variables, fibre.coordinates);
        let identity = attachment.map.as_ref().ok_or("timing identity")?;
        assert_eq!(identity.forward, fibre.coordinates);
        assert_eq!(identity.lifting, fibre.coordinates);
        assert!(matches!(identity.denominators.as_slice(), []));
        assert!(attachment.child_domain.is_some());
        assert_eq!(
            attachment.root_domain,
            *attachment.child_domain.as_ref().ok_or("domain")?
        );
        let expected = ExpectedAttachment {
            question: &question,
            cell: &domain,
            sources: &child,
            coordinates: &coords,
            roles: &roles,
            occurrences: &positions,
            branch: [0, 0],
            future_time: &future,
            child: &child,
            checked: &checked,
            start: &start,
        };
        let rooted = check_timing_root(
            &mut cas,
            &expected,
            direction::Direction::Forward,
            &[],
            &mut budget()?,
        )?;
        assert_eq!(rooted.domain, attachment.root_domain);
        assert_eq!(rooted.direction, direction::Direction::Forward);
        assert_eq!(rooted.attachment.fibre, fibre);
        assert!(
            check_timing_root(
                &mut cas,
                &expected,
                direction::Direction::Lifting,
                &[],
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let selected = check_root_direction(
            &mut cas,
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        let RootDirection::Timing(selected) = selected else {
            return Err("timing source selected affine map".into());
        };
        assert_eq!(selected.domain, rooted.domain);
        let retained = relation::from_checked(
            RootDirection::Timing(selected),
            expected.branch,
            expected.cell,
        )?;
        assert_eq!(retained.direction, relation::Conclusion::Forward);
        assert_eq!(retained.branch, expected.branch);
        assert_eq!(retained.root_domain, rooted.domain);
        assert_eq!(retained.child_domain, rooted.domain);
        assert_eq!(retained.original.coordinates, fibre.coordinates);
        assert_eq!(retained.child.original, fibre);
        assert_eq!(retained.bound.roles, roles);
        assert_eq!(retained.map.forward, retained.original.coordinates);
        assert!(retained.frame.is_none());
        assert!(retained.retained_bytes(&mut budget()?)? > 0);
        let forward_wire = wire::encode(
            &cas,
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        let published = cas.check_lc_future_fibre_map(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &mut budget()?,
        )?;
        let (published_root, published_relation) = published.claim(&cas, &mut budget()?)?;
        assert_eq!(published_root, &question);
        assert_eq!(
            published_relation.direction(),
            relation::Conclusion::Forward
        );
        let portable = published.certificate(&cas, &mut budget()?)?;
        assert_eq!(portable, forward_wire);
        let imported = cas.check_lc_future_fibre_map_certificate(
            &expected,
            direction::Direction::Forward,
            &[],
            &[],
            &portable,
            &mut budget()?,
        )?;
        assert_eq!(imported.judgment(), published.judgment());
        let nonzero = graph_term(
            &mut cas,
            &header,
            Operator::Predicate(PredicateKind::NonZero),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(&coords.rate),
            &mut budget()?,
        )?;
        let sources: Vec<_> = std::iter::once(fibre.rate_positive.clone())
            .chain(
                fibre
                    .occurrences
                    .iter()
                    .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
            )
            .chain(std::iter::once(nonzero))
            .collect();
        let targets = domain::true_guard_targets(&cas, &header, &rooted.domain, &mut budget()?)?;
        let root_paths: Vec<_> = targets
            .iter()
            .map(|target| {
                let source = sources
                    .iter()
                    .position(|item| item == target)
                    .ok_or("root target")?;
                Ok(direction::OccurrencePath {
                    source: u32::try_from(source)?,
                    links: Vec::new(),
                })
            })
            .collect::<TestResult<_>>()?;
        let rooted_lift = check_timing_root(
            &mut cas,
            &expected,
            direction::Direction::Lifting,
            &root_paths,
            &mut budget()?,
        )?;
        assert_eq!(rooted_lift.domain, rooted.domain);
        let lift_wire = wire::encode(
            &cas,
            &expected,
            direction::Direction::Lifting,
            &[],
            &root_paths,
            &mut budget()?,
        )?;
        assert_ne!(forward_wire, lift_wire);
        let isomorphism = cas.check_lc_future_fibre_map_invertible(
            &expected,
            &[],
            &[],
            &root_paths,
            &mut budget()?,
        )?;
        let (_, isomorphism_relation) = isomorphism.claim(&cas, &mut budget()?)?;
        assert_eq!(
            isomorphism_relation.direction(),
            relation::Conclusion::Invertible
        );
        for required in [
            relation::Conclusion::Forward,
            relation::Conclusion::Lifting,
            relation::Conclusion::Invertible,
        ] {
            crate::enclosure::lc_future_union::attachment::check_leaf_bridge(
                &cas,
                expected.question,
                expected.cell,
                isomorphism.judgment(),
                expected.checked,
                expected.branch,
                required,
                &mut budget()?,
            )?;
        }
        let pi = crate::pi_bounds::PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::from_ratio(74, 375, &mut budget()?)?,
                Rational::from_ratio(1, 239, &mut budget()?)?,
            ],
            lower: Rational::from_ratio(128, 41, &mut budget()?)?,
            upper: Rational::from_ratio(640, 203, &mut budget()?)?,
        }
        .check(&mut budget()?)?;
        let tail_begin = PiAffine::rational(Rational::from_ratio(10, 1, &mut budget()?)?);
        let outer_tail = crate::enclosure::lc_future_union::growth::check_outer_growth_tail(
            &cas,
            expected.child,
            expected.checked,
            &tail_begin,
            &pi,
            &mut budget()?,
        )?;
        let physical_tail = crate::enclosure::lc_future_union::growth::check_physical_growth_tail(
            &cas,
            expected.question,
            expected.cell.clone(),
            isomorphism.judgment().clone(),
            expected.branch,
            outer_tail.clone(),
            &start,
            &pi,
            &mut budget()?,
        )?;
        assert_eq!(physical_tail.begin(), &tail_begin);
        assert_eq!(physical_tail.cell(), expected.cell);
        assert_eq!(physical_tail.bridge(), isomorphism.judgment());
        let finite_end = PiAffine::rational(Rational::from_ratio(1001, 100, &mut budget()?)?);
        crate::enclosure::lc_future_union::check_single_leaf_full_ray(
            &cas,
            expected.question,
            expected.cell,
            expected.child,
            expected.checked,
            published.judgment(),
            isomorphism.judgment(),
            &tail_begin,
            &finite_end,
            &pi,
            &mut budget()?,
        )?;
        assert!(
            crate::enclosure::lc_future_union::growth::check_physical_growth_tail(
                &cas,
                expected.question,
                expected.cell.clone(),
                published.judgment().clone(),
                expected.branch,
                outer_tail.clone(),
                &start,
                &pi,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        assert!(
            crate::enclosure::lc_future_union::growth::check_physical_growth_tail(
                &cas,
                expected.question,
                expected.cell.clone(),
                isomorphism.judgment().clone(),
                [0, 1],
                outer_tail.clone(),
                &start,
                &pi,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let late_root = PiAffine::rational(Rational::from_ratio(11, 1, &mut budget()?)?);
        assert!(
            crate::enclosure::lc_future_union::growth::check_physical_growth_tail(
                &cas,
                expected.question,
                expected.cell.clone(),
                isomorphism.judgment().clone(),
                expected.branch,
                outer_tail,
                &late_root,
                &pi,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let isomorphism_bytes = isomorphism.certificate(&cas, &mut budget()?)?;
        assert!(isomorphism_bytes.starts_with(b"NRZLFBI1"));
        let mut replay_budget = budget()?;
        let imported_isomorphism = cas.check_lc_future_fibre_map_invertible_certificate(
            &expected,
            &[],
            &[],
            &root_paths,
            &forward_wire,
            &lift_wire,
            &isomorphism_bytes,
            &mut replay_budget,
        )?;
        assert_eq!(replay_budget.usage().work, 1_536_007);
        assert_eq!(imported_isomorphism.judgment(), isomorphism.judgment());
        let mut short_replay = Budget::new(Limits {
            work: 1_536_006,
            ..Limits::blind_cubic()
        })?;
        let fault = cas
            .check_lc_future_fibre_map_invertible_certificate(
                &expected,
                &[],
                &[],
                &root_paths,
                &forward_wire,
                &lift_wire,
                &isomorphism_bytes,
                &mut short_replay,
            )
            .expect_err("one-below invertible replay Work");
        assert!(
            matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    limit: 1_536_006,
                    needed: 1_536_007,
                    ..
                }
            ),
            "{fault:?}"
        );
        assert!(matches!(
            replay_root_direction(
                &mut cas,
                &expected,
                direction::Direction::Forward,
                &[],
                &[],
                &forward_wire,
                &mut budget()?,
            )?,
            RootDirection::Timing(..)
        ));
        assert!(
            replay_root_direction(
                &mut cas,
                &expected,
                direction::Direction::Lifting,
                &[],
                &[],
                &forward_wire,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let invented = direction::OccurrencePath {
            source: 0,
            links: Vec::new(),
        };
        assert!(
            check_root_direction(
                &mut cas,
                &expected,
                direction::Direction::Forward,
                &[invented],
                &[],
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut wrong_query = question.clone();
        wrong_query.queries = vec![coords.initial.clone()];
        let wrong_expected = ExpectedAttachment {
            question: &wrong_query,
            ..expected
        };
        assert!(
            check_timing_root(
                &mut cas,
                &wrong_expected,
                direction::Direction::Forward,
                &[],
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut narrower_question = question.clone();
        let one = scalar(&mut cas, &header, &Rational::one(), &mut budget()?)?;
        let above_one = binary(
            &mut cas,
            &header,
            Operator::Sub,
            &coords.rate,
            &one,
            &mut budget()?,
        )?;
        let strict = predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            &above_one,
            &mut budget()?,
        )?;
        narrower_question.constraints.push(strict.clone());
        narrower_question.predicates.push(strict);
        let narrower_expected = ExpectedAttachment {
            question: &narrower_question,
            ..expected
        };
        assert!(check_pending_attachment(&mut cas, &narrower_expected, &mut budget()?).is_ok());
        assert!(
            check_timing_root(
                &mut cas,
                &narrower_expected,
                direction::Direction::Forward,
                &[],
                &mut budget()?,
            )
            .is_ok()
        );
        let mut missing_denominator = question.clone();
        missing_denominator.denominators.clear();
        let missing_expected = ExpectedAttachment {
            question: &missing_denominator,
            ..expected
        };
        assert_eq!(
            check_timing_root(
                &mut cas,
                &missing_expected,
                direction::Direction::Forward,
                &[],
                &mut budget()?,
            )
            .expect_err("missing original rate denominator")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        assert_eq!(
            check_timing_root(
                &mut cas,
                &narrower_expected,
                direction::Direction::Lifting,
                &root_paths,
                &mut budget()?,
            )
            .expect_err("strict residual needs a lifting path")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        );
        let forward = check_local_direction(
            &mut cas,
            &attachment,
            direction::Direction::Forward,
            &[],
            &mut budget()?,
        )?;
        let lifting = check_local_direction(
            &mut cas,
            &attachment,
            direction::Direction::Lifting,
            &[],
            &mut budget()?,
        )?;
        assert_eq!(forward.direction, direction::Direction::Forward);
        assert_eq!(lifting.direction, direction::Direction::Lifting);
        assert_eq!(forward.domain, lifting.domain);
        assert!(forward.phase.is_none() && lifting.phase.is_none());
        let extra = [direction::OccurrencePath {
            source: 0,
            links: Vec::new(),
        }];
        assert!(
            check_local_direction(
                &mut cas,
                &attachment,
                direction::Direction::Forward,
                &extra,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut changed_version = child.clone();
        let FutureRaySource::Timing(changed_source, _) = &mut changed_version.branches[0].source
        else {
            return Err("timing source".into());
        };
        changed_source.source_versions[0] += 1;
        assert!(
            check_pending_attachment(
                &mut cas,
                &ExpectedAttachment {
                    question: &question,
                    cell: &domain,
                    sources: &changed_version,
                    coordinates: &coords,
                    roles: &roles,
                    occurrences: &positions,
                    branch: [0, 0],
                    future_time: &future,
                    child: &changed_version,
                    checked: &checked,
                    start: &start,
                },
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        question.constraints.swap(0, 1);
        question.predicates.swap(0, 1);
        assert!(
            bind_original(&cas, &question, &fibre, &roles, &positions, &mut budget()?)
                .is_err_and(|fault| fault.kind
                    == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-closed-affine-map-bodies´
    #[test]
    fn closed_affine_map_bodies() -> TestResult {
        let (mut cas, header, mut coords, _, timing) = fixture()?;
        coords.observations[0].time = None;
        let gamma = graph_term(
            &mut cas,
            &header,
            Operator::Free("gamma".into()),
            real(),
            &[],
            &mut budget()?,
        )?;
        let z = graph_term(
            &mut cas,
            &header,
            Operator::Free("z".into()),
            real(),
            &[],
            &mut budget()?,
        )?;
        let w = graph_term(
            &mut cas,
            &header,
            Operator::Free("w".into()),
            real(),
            &[],
            &mut budget()?,
        )?;
        let mut child = AffineCoordinates {
            gamma,
            z,
            errors: Vec::new(),
        };
        coords.observations[0].error = None;
        let clock = affine_map_bodies(
            &mut cas,
            &header,
            &clock_source(&timing)?,
            &coords,
            &child,
            &mut budget()?,
        )?;
        assert_eq!(clock.forward.len(), 5);
        assert_eq!(clock.lifting.len(), 5);
        assert_eq!(clock.denominators, vec![coords.rate.clone()]);
        let mut degenerate = child.clone();
        degenerate.z = degenerate.gamma.clone();
        assert!(
            affine_map_bodies(
                &mut cas,
                &header,
                &clock_source(&timing)?,
                &coords,
                &degenerate,
                &mut budget()?
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        child.errors.push(w);
        coords.observations[0].error = Some(graph_term(
            &mut cas,
            &header,
            Operator::Free("delta".into()),
            real(),
            &[],
            &mut budget()?,
        )?);
        let expanded = affine_map_bodies(
            &mut cas,
            &header,
            &timing_clock_source(&timing)?,
            &coords,
            &child,
            &mut budget()?,
        )?;
        assert_eq!(expanded.forward.len(), 6);
        assert_eq!(expanded.lifting.len(), 6);
        assert_eq!(expanded.forward[5], coords.observations[0].turn);
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-extended-graph-frame´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one frame fixture checks the algebra and complete child-domain reconstruction"
    )]
    fn extended_graph_frame() -> TestResult {
        let (mut cas, header, mut coords, future, timing) = fixture()?;
        coords.observations[0].time = None;
        coords.observations[0].error = None;
        let source = clock_source(&timing)?;
        let parent_fibre = elaborate(
            &mut cas,
            &header,
            &source,
            FutureRayForm::Narrow,
            &coords,
            &future,
            &mut budget()?,
        )?;
        let frame =
            extend_affine_frame(&mut cas, &header, &source, &coords, &future, &mut budget()?)?;
        let copied_rate = lift_original_expression(
            &mut cas,
            &header,
            &frame.header,
            &coords.rate,
            &mut budget()?,
        )?;
        assert_eq!(copied_rate, frame.original.rate);
        let mut one_below_leaf = Budget::new(Limits {
            staged_payload_bytes: 767,
            ..Limits::blind_cubic()
        })?;
        assert!(matches!(
            lift_original_expression(
                &mut cas,
                &header,
                &frame.header,
                &coords.rate,
                &mut one_below_leaf,
            )
            .expect_err("one below the fixed B-tree leaf allowance")
            .kind,
            crate::FaultKind::Exhausted {
                reason: crate::error::Exhaustion::Limit,
                budget: BudgetKind::StagedPayloadBytes,
                limit: 767,
                needed: 768,
            }
        ));
        assert_ne!(frame.header, header);
        assert_ne!(frame.child.gamma, frame.original.initial);
        let body = affine_map_bodies(
            &mut cas,
            &frame.header,
            &source,
            &frame.original,
            &frame.child,
            &mut budget()?,
        )?;
        assert_eq!(body.forward.len(), 5);
        let rebuilt = elaborate(
            &mut cas,
            &frame.header,
            &source,
            FutureRayForm::Narrow,
            &frame.original,
            &frame.future_time,
            &mut budget()?,
        )?;
        assert_eq!(rebuilt.occurrences.len(), 8);
        let algebra = check_affine_algebra(
            &mut cas,
            &frame,
            &source,
            FutureRayForm::Narrow,
            &body,
            &mut budget()?,
        )?;
        let child_fibre = child::rebuild(
            &mut cas,
            &frame,
            &source,
            FutureRayForm::Narrow,
            &body,
            &mut budget()?,
        )?;
        assert_eq!(child_fibre.occurrences.len(), rebuilt.occurrences.len());
        assert_eq!(child_fibre.variables.len(), body.forward.len());
        assert_ne!(child_fibre.future_phase, rebuilt.future_phase);
        check_frame_extension(
            &cas,
            &header,
            &future,
            &parent_fibre,
            &frame,
            &child_fibre,
            &mut budget()?,
        )?;
        let mut wrong_frame = child_fibre.clone();
        wrong_frame.original.coordinates[0] = frame.child.gamma.clone();
        assert!(
            check_frame_extension(
                &cas,
                &header,
                &future,
                &parent_fibre,
                &frame,
                &wrong_frame,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut wrong_occurrence = child_fibre.clone();
        wrong_occurrence.original.occurrences[0].lower =
            child_fibre.original.occurrences[0].upper.clone();
        assert!(
            check_frame_extension(
                &cas,
                &header,
                &future,
                &parent_fibre,
                &frame,
                &wrong_occurrence,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        assert_eq!(
            child_fibre.occurrences[0].version,
            rebuilt.occurrences[0].version
        );
        map::check(&cas, &frame, &child_fibre, &body, &mut budget()?)?;
        let mut future_dependent = body.clone();
        future_dependent.forward[0] = frame.future_time.clone();
        assert!(
            map::check(
                &cas,
                &frame,
                &child_fibre,
                &future_dependent,
                &mut budget()?
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut wrong_denominator = body.clone();
        wrong_denominator.denominators[0] = frame.child.z.clone();
        assert!(
            map::check(
                &cas,
                &frame,
                &child_fibre,
                &wrong_denominator,
                &mut budget()?
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let target_domain = child::domain(&mut cas, &frame, &child_fibre, &mut budget()?)?;
        assert!(matches!(
            cas.state
                .region(cas.checked(&target_domain, &mut budget()?)?, &mut budget()?)?
                .expression,
            RegionExpr::GuardTrue { .. }
        ));
        let positive_chain = domain::positive_chain(
            &mut cas,
            &frame.header,
            &target_domain,
            &frame.original.rate,
            &mut budget()?,
        )?;
        assert_eq!(positive_chain.domain, target_domain);
        assert_eq!(positive_chain.positive_region, algebra.domain);
        assert!(!positive_chain.edges.is_empty());
        let unrelated = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(frame.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("unrelated")?;
        assert!(
            domain::positive_chain(
                &mut cas,
                &frame.header,
                &unrelated,
                &frame.original.rate,
                &mut budget()?
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let context = cas.state.context(
            cas.checked(&algebra.context, &mut budget()?)?,
            &mut budget()?,
        )?;
        assert_eq!(context.admissible, algebra.domain.logical_id());
        assert!(
            matches!(cas.state.node(cas.checked(&algebra.positive_premise, &mut budget()?)?, &mut budget()?)?, crate::graph::Vertex::Condition(value) if value.kind == PredicateKind::Positive && value.arguments == [frame.original.rate.logical_id()])
        );
        assert!(algebra.original_compositions.iter().any(|item| {
            item.proof
                .as_ref()
                .is_some_and(VerifiedWitness::is_discharged)
        }));
        assert!(algebra.child_compositions.iter().any(|item| {
            item.proof
                .as_ref()
                .is_some_and(VerifiedWitness::is_discharged)
        }));
        assert_eq!(algebra.original_compositions.len(), body.lifting.len());
        assert_eq!(algebra.child_compositions.len(), body.forward.len());
        for (index, item) in algebra
            .original_compositions
            .iter()
            .chain(&algebra.child_compositions)
            .enumerate()
        {
            let expected = index % body.lifting.len();
            assert_eq!(item.index as usize, expected);
            assert!(item.composed == item.target || item.proof.is_some());
        }
        assert!(algebra.phase.is_discharged());
        assert!(algebra.reverse_phase.is_discharged());
        let plain_algebra = check_affine_algebra(
            &mut cas,
            &frame,
            &source,
            FutureRayForm::Plain,
            &body,
            &mut budget()?,
        )?;
        assert!(plain_algebra.phase.is_discharged());
        assert!(plain_algebra.reverse_phase.is_discharged());
        let forward_phase = direction::check_phase(
            &mut cas,
            &frame,
            &child_fibre,
            &body,
            &algebra,
            direction::Direction::Forward,
            &mut budget()?,
        )?;
        let lifted_phase = direction::check_phase(
            &mut cas,
            &frame,
            &child_fibre,
            &body,
            &algebra,
            direction::Direction::Lifting,
            &mut budget()?,
        )?;
        assert_eq!(forward_phase.direction, direction::Direction::Forward);
        assert_eq!(lifted_phase.direction, direction::Direction::Lifting);
        assert_eq!(forward_phase.positive.positive_region, algebra.domain);
        assert_eq!(lifted_phase.positive.positive_region, algebra.domain);
        assert_ne!(forward_phase.domain, lifted_phase.domain);
        let mut wrong_direction = algebra.clone();
        std::mem::swap(
            &mut wrong_direction.phase,
            &mut wrong_direction.reverse_phase,
        );
        assert!(
            direction::check_phase(
                &mut cas,
                &frame,
                &child_fibre,
                &body,
                &wrong_direction,
                direction::Direction::Forward,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(InvalidCode::UnsupportedCertificate))
        );
        let mut wrong = body.clone();
        let gamma_offset = binary(
            &mut cas,
            &frame.header,
            Operator::Add,
            &frame.child.gamma,
            frame.original.offset.as_ref().ok_or("offset")?,
            &mut budget()?,
        )?;
        wrong.lifting[1] = binary(
            &mut cas,
            &frame.header,
            Operator::Add,
            &gamma_offset,
            &frame.child.z,
            &mut budget()?,
        )?;
        assert_eq!(
            check_affine_algebra(
                &mut cas,
                &frame,
                &source,
                FutureRayForm::Narrow,
                &wrong,
                &mut budget()?,
            )
            .expect_err("changed affine inverse")
            .kind,
            crate::FaultKind::Invalid(InvalidCode::Rule)
        );
        Ok(())
    }
}
