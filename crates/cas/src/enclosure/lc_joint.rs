// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded structural replay of joint-relation composition records.
#![expect(
    clippy::redundant_pub_crate,
    reason = "the sibling graph owner uses these crate-private types"
)]

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::model::{AtomicSort, Field, Operator, Sort};
use crate::proof_model::{Statement, VerifiedWitness};
use crate::rule::Primitive;
use crate::solving::{SolveSchema, SolveStatement};
use crate::{Cas, Fault, FaultKind, Handle, InvalidCode, Location};

mod intake;
mod original;
mod scale;
mod service;
mod wire;

pub use original::{CheckedJointQuestion, Question};

/// Authenticate an independently supplied original question for a sibling
/// enclosure checker using the same closed inventory checks as joint replay.
pub(crate) fn authenticate_original_question(
    cas: &Cas,
    question: &Question,
    budget: &mut Budget,
) -> Result<(), Fault> {
    original::authenticate(cas, question, budget)
}

/// Canonical scope bytes for a sibling checker bound to this same independent question.
pub(crate) fn original_scope(
    cas: &Cas,
    question: &Question,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    wire::scope(cas, question, budget)
}

/// Check an arbitrary expression against the independently expected original
/// variable inventory and its recorded nonzero obligations.
pub(crate) fn authenticate_original_expression(
    cas: &Cas,
    question: &Question,
    expression: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    original::expression_support(cas, question, expression, false, &[], budget)
}

/// A checked child is supplied separately from the producer's transcript.
pub(crate) enum Authority<'a> {
    /// The registered source theorem proves its forward implication only.
    SourceSubstitution(&'a super::lc_source_substitution::Receipt),
    /// A graph-owned, checked two-way solver transport embedded in the expected root.
    SolveTransport {
        /// Checked theorem and its closed graph-owned proof.
        witness: &'a VerifiedWitness,
        /// The one implication requested from the two-way theorem.
        direction: Direction,
    },
    /// Checked universal family membership and recovery in the expected original root.
    FamilyCoverage {
        /// Checked theorem and its closed graph-owned proof.
        witness: &'a VerifiedWitness,
        /// One independently requested implication of the two-way family theorem.
        direction: Direction,
    },
    /// Checked membership of one complete original tuple over an inhabited ambient product.
    SolveMembership {
        /// Checked universal membership theorem and its closed graph-owned proof.
        witness: &'a VerifiedWitness,
        /// Independent point-existence or parameter-to-original implication.
        direction: Direction,
    },
    /// Checked coverage whose every solution branch is empty on an exact original face.
    EmptyCoverage(&'a VerifiedWitness),
    /// Checked positive-root premise and original amplitude-band predicates.
    ScaleBand {
        /// Checked positive-root, reciprocal and bracket premises.
        root: &'a super::lc_root::Receipt,
        /// Positions in the independently expected original question.
        request: &'a scale::Request,
    },
    /// Checked conditional interval and converse over one scale relation.
    ScaleInterval {
        /// Prior graph-owned scale projection.
        source: &'a service::Receipt,
        /// Additional original energy-band occurrences.
        request: &'a scale::IntervalRequest,
    },
}

/// Closed identity of the checked child theorem cited by a leaf.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Recipe {
    /// Original-source forward substitution of the registered positive-root law.
    SourceSubstitution,
    /// Closed solver equivalence, including its checked premise closure.
    SolveTransport,
    /// Universal checked family image with explicit original recovery.
    FamilyCoverage,
    /// Closed solver membership over a nonempty assumption-free ambient product.
    SolveMembership,
    /// Checked empty solution coverage of an original face.
    EmptyCoverage,
    /// Scoped positive-scale amplitude-band transport, without feasibility.
    ScaleBand,
    /// Closed conditional energy intersection and positive-branch converse.
    ScaleInterval,
}

/// One implication admitted by a checked child theorem.
struct Leaf {
    /// Closed child theorem family.
    recipe: Recipe,
    /// Canonical complete child premise transcript.
    premise: Vec<u8>,
    /// Ordered original variable positions reached by the child.
    variables: Vec<u32>,
    /// Original positions in the checked child's parameter order, including repeated slots.
    parameter_map: Vec<u32>,
    /// Ordered original constraint occurrences reached by the child.
    constraints: Vec<u32>,
    /// Exact original faces on which this child theorem holds.
    guards: Vec<Guard>,
    /// The one implication the child theorem actually proves.
    direction: Direction,
    /// Checked parameter domains of this theorem's reconstruction.
    domains: Vec<FamilyDomain>,
    /// Original coordinates rebuilt by the checked map body.
    values: Vec<ScopedValue>,
    /// Checked coordinate permutation when the reconstruction body is one.
    permutation: Option<Vec<u32>>,
    /// Closed conditional scale-band statement, only for its own recipe.
    scale: Option<Box<scale::Evidence>>,
}

/// One independent binder factor in a joined parameter family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum FamilyDomain {
    /// Universal checked member; the ambient coefficient product has a point.
    Member {
        /// Independently expected original problem.
        problem: Handle,
        /// Checked original tuple whose values are expressions in the problem's
        /// free coefficients, not separate binder slots. Joined member factors
        /// share those coefficients.
        tuple: Handle,
        /// Inhabited ambient coefficient region.
        region: Handle,
    },
    /// Checked problem, map domain and inverse recovery of one theorem.
    Checked {
        /// Parameter-side target problem for solver transport; the original
        /// problem for checked family coverage. Its predicate restricts this binder.
        problem: Handle,
        /// Checked reconstruction map from this factor to original coordinates.
        map: Handle,
        /// Ordered family coordinates and their exact sorts.
        family: Handle,
        /// Exact admissible parameter region retained by that map.
        region: Handle,
        /// Checked recovery map from original coordinates to this factor.
        recovery: Handle,
    },
    /// A root coordinate reached by neither child retains its original sort and predicates.
    Omitted {
        /// Original variable whose value is an independent binder.
        variable: Handle,
        /// Independently authenticated original admissible region.
        region: Handle,
    },
}

/// A checked map-body expression in its own binder factor, or an omitted root coordinate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ScopedValue {
    /// Position of this binder factor in the complete parameter product.
    pub(crate) family: u32,
    /// Original coordinate reconstructed by this expression.
    pub(crate) original: u32,
    /// Map-body entry under the factor's binder, or the original omitted variable.
    pub(crate) expression: Handle,
}

/// Resource fault location for checked composition metadata.
const AT: Location = Location::new("LC joint composition");

/// One implication, never interchangeable with another direction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Direction {
    /// Every original point maps into the stated cover.
    OriginalToCover,
    /// Every admitted parameter reconstructs an original point.
    ParameterToOriginal,
    /// Every original point recovers a parameter in the admitted domain.
    ReverseRecovery,
    /// The complete original branch domain is empty.
    Exclusion,
    /// A complete common original tuple or checked nonempty reconstruction exists.
    Existence,
    /// A separately scoped projection or structural assertion.
    Structural,
    /// A separately scoped conditional image statement, never feasibility.
    Projection,
}

/// One face of an original Boolean predicate.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub(crate) struct Guard {
    /// Index in the expected predicate inventory.
    pub predicate: u32,
    /// True or false face, including its endpoint ownership.
    pub positive: bool,
}

/// One child-before-parent composition node.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Form {
    /// One implication cited from a separately authenticated child theorem.
    Leaf {
        /// Position in the independently supplied checked authority inventory.
        authority: u32,
        /// Checked child recipe, independently compared with the cited authority.
        recipe: Recipe,
        /// Complete canonical child premise closure, copied from the checked receipt.
        premise: Vec<u8>,
        /// Ordered original variable indices.
        variables: Vec<u32>,
        /// Ordered original constraint indices.
        constraints: Vec<u32>,
        /// The one implication this node requests from its cited theorem.
        direction: Direction,
    },
    /// Restrict by one original predicate or its checked Boolean complement.
    Restriction {
        /// Earlier child node.
        child: u32,
        /// Exact Boolean face over the original predicate.
        guard: Guard,
        /// Whether the positive face is an original constraint occurrence.
        original_constraint: bool,
        /// The one implication transported by this restriction.
        direction: Direction,
    },
    /// A checked coordinate transport or an explicitly invertible permutation.
    ChangeOfCoordinates {
        /// Earlier child node.
        child: u32,
        /// Forward positions in the child's inventory.
        forward: Vec<u32>,
        /// Reverse positions, checked as the inverse of `forward`.
        reverse: Vec<u32>,
        /// Checked solver transport authority for a general map, absent for a permutation.
        theorem: Option<u32>,
        /// The one implication transported by this coordinate map.
        direction: Direction,
    },
    /// An exhaustive finite guard union over the same original relation.
    CoveredUnion {
        /// Earlier guarded child nodes in declared order.
        children: Vec<u32>,
        /// Checked family coverage authority for one unguarded retained branch.
        coverage: Option<u32>,
        /// The one implication proved by this complete partition.
        direction: Direction,
    },
    /// Conjoin children on the same original coordinates and retain residuals.
    Join {
        /// Earlier left child node.
        left: u32,
        /// Earlier right child node.
        right: u32,
        /// Root variables reached by neither child.
        omitted: Vec<u32>,
        /// Original predicates outside both children.
        residuals: Vec<u32>,
        /// Shared-coordinate parameter positions, one pair for each common original variable.
        shared: Vec<[u32; 2]>,
        /// The one implication proved by this join.
        direction: Direction,
    },
}

/// A checked symbolic relation in expected original indices.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Relation {
    /// Ordered original variable inventory.
    pub(crate) variables: Vec<u32>,
    /// Current parameter slots mapped to their original variable identities.
    pub(crate) parameter_map: Vec<u32>,
    /// Equal parameter positions required for each shared original coordinate.
    pub(crate) agreements: Vec<[u32; 2]>,
    /// Ordered independent parameter binders with checked domains.
    pub(crate) domains: Vec<FamilyDomain>,
    /// Checked reconstruction expressions parallel to the parameter tuple.
    pub(crate) values: Vec<ScopedValue>,
    /// Equality predicates constructed for reconstructed values under distinct binders.
    pub(crate) equalities: Vec<[ScopedValue; 2]>,
    /// Ordered original constraint occurrences.
    pub(crate) constraints: Vec<u32>,
    /// Conditional Boolean faces.
    pub(crate) guards: Vec<Guard>,
    /// Distinct covered branches, each with its own map, binder and guards.
    pub(crate) alternatives: Vec<Self>,
    /// Conditional amplitude-band terms, without a feasibility implication.
    pub(crate) scale: Option<Box<scale::Evidence>>,
    /// The one implication proved by this node.
    pub(crate) direction: Direction,
}

impl Relation {
    /// Count the boxed root and every retained vector allocation, including branches.
    pub(crate) fn retained_bytes(&self, budget: &mut Budget) -> Result<u64, Fault> {
        budget.check(
            BudgetKind::StagedPayloadBytes,
            size_of::<&Self>() as u64,
            AT,
        )?;
        budget.work(1, AT)?;
        let mut pending = Vec::new();
        pending.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        pending.push(self);
        let mut bytes = size_of::<Self>() as u64;
        while let Some(node) = pending.pop() {
            let next = pending.len().saturating_add(node.alternatives.len());
            budget.check(
                BudgetKind::StagedPayloadBytes,
                (next as u64).saturating_mul(size_of::<&Self>() as u64),
                AT,
            )?;
            budget.work((node.alternatives.len() as u64).saturating_add(1), AT)?;
            pending
                .try_reserve(node.alternatives.len())
                .map_err(|_| Fault::allocation(AT))?;
            pending.extend(node.alternatives.iter());
            let vectors = (node.variables.capacity() as u64)
                .saturating_add(node.parameter_map.capacity() as u64)
                .saturating_add(node.constraints.capacity() as u64)
                .saturating_mul(size_of::<u32>() as u64)
                .saturating_add(
                    (node.agreements.capacity() as u64)
                        .saturating_mul(size_of::<[u32; 2]>() as u64),
                )
                .saturating_add(
                    (node.domains.capacity() as u64)
                        .saturating_mul(size_of::<FamilyDomain>() as u64),
                )
                .saturating_add(
                    (node.values.capacity() as u64).saturating_mul(size_of::<ScopedValue>() as u64),
                )
                .saturating_add(
                    (node.equalities.capacity() as u64)
                        .saturating_mul(size_of::<[ScopedValue; 2]>() as u64),
                )
                .saturating_add(
                    (node.guards.capacity() as u64).saturating_mul(size_of::<Guard>() as u64),
                )
                .saturating_add(
                    (node.alternatives.capacity() as u64).saturating_mul(size_of::<Self>() as u64),
                )
                .saturating_add(
                    node.scale
                        .as_ref()
                        .map_or(0, |evidence| evidence.retained_bytes()),
                );
            bytes = bytes.saturating_add(vectors);
        }
        Ok(bytes)
    }
}

/// Refuse an incomplete or malformed structural claim.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::UnsupportedCertificate, AT)
}

/// Bound the simultaneously live proposal, checked nodes and temporary copies.
#[expect(
    clippy::too_many_lines,
    reason = "the five forms share one topological record and proposal preflight"
)]
fn preflight(
    variables: u32,
    constraints: u32,
    predicates: u32,
    leaves: &[Leaf],
    nodes: &[Form],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let overflow = || Fault::capacity(BudgetKind::StagedPayloadBytes, AT);
    let base_record = (size_of::<Relation>() as u64)
        .checked_add(u64::from(variables) * size_of::<u32>() as u64)
        .and_then(|n| n.checked_add(u64::from(constraints) * size_of::<u32>() as u64))
        .and_then(|n| n.checked_add(u64::from(predicates) * size_of::<Guard>() as u64))
        .ok_or_else(overflow)?;
    let count_bytes = (nodes.len() as u64)
        .checked_mul(size_of::<[u64; 4]>() as u64)
        .ok_or_else(overflow)?;
    budget.check(BudgetKind::StagedPayloadBytes, count_bytes, AT)?;
    budget.work((nodes.len() as u64).saturating_add(2), AT)?;
    let mut counts: Vec<[u64; 4]> = Vec::new();
    counts
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    let mut node_bytes = 0_u64;
    let mut largest_record = 0_u64;
    let mut proposal = (nodes.len() as u64).saturating_mul(size_of::<Form>() as u64);
    for form in nodes {
        visit(budget)?;
        let prior = |index: u32| counts.get(index as usize).copied().ok_or_else(invalid);
        let count = match form {
            Form::Leaf { authority, .. } => [
                leaves
                    .get(*authority as usize)
                    .ok_or_else(invalid)?
                    .parameter_map
                    .len() as u64,
                0,
                leaves
                    .get(*authority as usize)
                    .ok_or_else(invalid)?
                    .domains
                    .len() as u64,
                0,
            ],
            Form::Restriction { child, .. } | Form::ChangeOfCoordinates { child, .. } => {
                prior(*child)?
            }
            Form::CoveredUnion { children, .. } => {
                let first = prior(*children.first().ok_or_else(invalid)?)?;
                let mut total = first;
                total[3] = 0;
                for child in children {
                    visit(budget)?;
                    let branch = prior(*child)?;
                    for index in 0..3 {
                        total[index] = total[index]
                            .checked_add(branch[index])
                            .ok_or_else(overflow)?;
                    }
                    total[3] = total[3]
                        .checked_add(branch[3].max(1))
                        .ok_or_else(overflow)?;
                }
                total
            }
            Form::Join {
                left,
                right,
                omitted,
                shared,
                ..
            } => {
                let left = prior(*left)?;
                let right = prior(*right)?;
                [
                    left[0]
                        .checked_add(right[0])
                        .and_then(|n| n.checked_add(omitted.len() as u64))
                        .ok_or_else(overflow)?,
                    left[1]
                        .checked_add(right[1])
                        .and_then(|n| n.checked_add(shared.len() as u64))
                        .ok_or_else(overflow)?,
                    left[2]
                        .checked_add(right[2])
                        .and_then(|n| n.checked_add(omitted.len() as u64))
                        .ok_or_else(overflow)?,
                    left[3].checked_add(right[3]).ok_or_else(overflow)?,
                ]
            }
        };
        budget.check(BudgetKind::MatrixEntries, count[0], AT)?;
        budget.check(BudgetKind::MatrixEntries, count[1], AT)?;
        budget.check(BudgetKind::MatrixEntries, count[2], AT)?;
        budget.check(BudgetKind::MatrixEntries, count[3], AT)?;
        let record = base_record
            .checked_add(
                count[0]
                    .checked_mul(size_of::<u32>() as u64)
                    .ok_or_else(overflow)?,
            )
            .and_then(|n| {
                count[1]
                    .checked_mul(size_of::<[u32; 2]>() as u64)
                    .and_then(|bytes| n.checked_add(bytes))
            })
            .and_then(|n| {
                count[0]
                    .checked_mul(size_of::<ScopedValue>() as u64)
                    .and_then(|bytes| n.checked_add(bytes))
            })
            .and_then(|n| {
                count[1]
                    .checked_mul(size_of::<[ScopedValue; 2]>() as u64)
                    .and_then(|bytes| n.checked_add(bytes))
            })
            .and_then(|n| {
                count[2]
                    .checked_mul(size_of::<FamilyDomain>() as u64)
                    .and_then(|bytes| n.checked_add(bytes))
            })
            .and_then(|n| {
                count[3]
                    .checked_mul(size_of::<Relation>() as u64)
                    .and_then(|bytes| n.checked_add(bytes))
            })
            .ok_or_else(overflow)?;
        node_bytes = node_bytes.checked_add(record).ok_or_else(overflow)?;
        largest_record = largest_record.max(record);
        counts.push(count);
        let entries = match form {
            Form::Leaf {
                variables,
                constraints,
                premise,
                ..
            } => {
                proposal = proposal.saturating_add(premise.capacity() as u64);
                variables.capacity().saturating_add(constraints.capacity())
            }
            Form::Restriction { .. } => 0,
            Form::ChangeOfCoordinates {
                forward, reverse, ..
            } => forward.capacity().saturating_add(reverse.capacity()),
            Form::CoveredUnion { children, .. } => children.capacity(),
            Form::Join {
                omitted,
                residuals,
                shared,
                ..
            } => {
                proposal = proposal.saturating_add((shared.capacity() as u64).saturating_mul(8));
                omitted.capacity().saturating_add(residuals.capacity())
            }
        };
        proposal = proposal.saturating_add((entries as u64).saturating_mul(4));
    }
    let mut authority = (leaves.len() as u64).saturating_mul(size_of::<Leaf>() as u64);
    for leaf in leaves {
        visit(budget)?;
        authority = authority
            .saturating_add(leaf.premise.capacity() as u64)
            .saturating_add((leaf.variables.capacity() as u64).saturating_mul(4))
            .saturating_add((leaf.constraints.capacity() as u64).saturating_mul(4))
            .saturating_add(
                (leaf.guards.capacity() as u64).saturating_mul(size_of::<Guard>() as u64),
            );
        authority = authority
            .saturating_add(
                (leaf.domains.capacity() as u64).saturating_mul(size_of::<FamilyDomain>() as u64),
            )
            .saturating_add(
                (leaf.values.capacity() as u64).saturating_mul(size_of::<ScopedValue>() as u64),
            )
            .saturating_add(leaf.permutation.as_ref().map_or(0, |slots| {
                (slots.capacity() as u64).saturating_mul(size_of::<u32>() as u64)
            }));
    }
    budget.check(
        BudgetKind::StagedPayloadBytes,
        node_bytes
            .saturating_add(largest_record.saturating_mul(3))
            .saturating_add(count_bytes)
            .saturating_add(proposal)
            .saturating_add(authority),
        AT,
    )
}

/// Charge one record or edge visit on the caller ledger.
fn visit(budget: &mut Budget) -> Result<(), Fault> {
    budget.work(1, AT)
}

/// A declared fraction or quotient algebra need not specialize at every ambient point.
fn executed_coefficient_algebra(
    cas: &Cas,
    handle: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    visit(budget)?;
    let crate::solving::SolveDraft::CoefficientDomain(algebra) =
        crate::solving::graph::object(&cas.state, cas.checked(handle, budget)?, budget)?
    else {
        return Err(invalid());
    };
    if matches!(
        algebra,
        crate::solving::CoefficientDomainData::Rational
            | crate::solving::CoefficientDomainData::Gaussian
    ) {
        Ok(())
    } else {
        Err(invalid())
    }
}

/// Prepay temporary backing and each copied record before fallible acquisition.
fn copy_items<T: Copy>(source: &[T], budget: &mut Budget) -> Result<Vec<T>, Fault> {
    budget.work((source.len() as u64).saturating_add(2), AT)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(source.len())
        .map_err(|_| Fault::allocation(AT))?;
    result.extend_from_slice(source);
    Ok(result)
}

/// Copy checked retaining edges after reserving the complete destination and cleanup.
fn clone_items<T: Clone>(source: &[T], budget: &mut Budget) -> Result<Vec<T>, Fault> {
    budget.work((source.len() as u64).saturating_add(2), AT)?;
    let mut result = Vec::new();
    result
        .try_reserve_exact(source.len())
        .map_err(|_| Fault::allocation(AT))?;
    result.extend_from_slice(source);
    Ok(result)
}

/// Extend one owned tuple after paying for its copied entries and possible new backing.
fn append_items<T: Copy>(
    target: &mut Vec<T>,
    source: &[T],
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work((source.len() as u64).saturating_add(2), AT)?;
    target
        .try_reserve(source.len())
        .map_err(|_| Fault::allocation(AT))?;
    target.extend_from_slice(source);
    Ok(())
}

/// Append retaining edges after paying for the new backing and copied owners.
fn append_clones<T: Clone>(
    target: &mut Vec<T>,
    source: &[T],
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work((source.len() as u64).saturating_add(2), AT)?;
    target
        .try_reserve(source.len())
        .map_err(|_| Fault::allocation(AT))?;
    target.extend_from_slice(source);
    Ok(())
}

/// Require every child parameter slot to carry a checked original reconstruction.
fn reconstruction_complete(relation: &Relation, budget: &mut Budget) -> Result<(), Fault> {
    visit(budget)?;
    if relation.domains.is_empty() || relation.values.len() != relation.parameter_map.len() {
        return Err(invalid());
    }
    for (value, original) in relation.values.iter().zip(&relation.parameter_map) {
        visit(budget)?;
        if value.original != *original || value.family as usize >= relation.domains.len() {
            return Err(invalid());
        }
    }
    Ok(())
}

/// Extract a literal coordinate permutation only from a checked reconstruction body.
fn checked_permutation(
    cas: &Cas,
    family: &Handle,
    entries: &[Handle],
    budget: &mut Budget,
) -> Result<Option<Vec<u32>>, Fault> {
    visit(budget)?;
    let coordinates = crate::solving::elementary::proof::coordinates(cas, family, budget)?;
    if coordinates.coordinates.len() != entries.len() {
        return Ok(None);
    }
    budget.check(BudgetKind::MatrixEntries, entries.len() as u64, AT)?;
    budget.work(
        (entries.len() as u64).saturating_mul(2).saturating_add(4),
        AT,
    )?;
    let mut positions = Vec::new();
    let mut seen = Vec::new();
    positions
        .try_reserve_exact(entries.len())
        .map_err(|_| Fault::allocation(AT))?;
    seen.try_reserve_exact(entries.len())
        .map_err(|_| Fault::allocation(AT))?;
    seen.resize(entries.len(), false);
    for entry in entries {
        visit(budget)?;
        let expression = cas.state.expression(cas.checked(entry, budget)?, budget)?;
        let Operator::Bound { depth: 0, slot } = expression.operator else {
            return Ok(None);
        };
        let index = slot as usize;
        let Some(coordinate) = coordinates.coordinates.get(index) else {
            return Ok(None);
        };
        if expression.sort != Sort::Value(AtomicSort::Scalar(coordinate.field.clone())) {
            return Ok(None);
        }
        if seen[index] {
            return Ok(None);
        }
        seen[index] = true;
        positions.push(u32::try_from(index).map_err(|_| invalid())?);
    }
    Ok(Some(positions))
}

/// Read only exact original Boolean faces between a checked theorem region and root.
fn original_faces(
    cas: &Cas,
    question: &original::Question,
    region: &Handle,
    live: u64,
    budget: &mut Budget,
) -> Result<Vec<Guard>, Fault> {
    budget.check(
        BudgetKind::StagedPayloadBytes,
        live.saturating_add(
            (question.predicates.len() as u64).saturating_mul(size_of::<Guard>() as u64),
        ),
        AT,
    )?;
    budget.work(2, AT)?;
    let mut guards = Vec::new();
    guards
        .try_reserve_exact(question.predicates.len())
        .map_err(|_| Fault::allocation(AT))?;
    let root = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?
        .admissible;
    let mut current = cas.checked(region, budget)?;
    for _ in 0..=question.predicates.len() {
        visit(budget)?;
        if current == root {
            return Ok(guards);
        }
        let face = cas.state.region(current, budget)?;
        let (base, predicate, positive) = match &face.expression {
            RegionExpr::GuardTrue { base, predicate } => (*base, *predicate, true),
            RegionExpr::GuardFalse { base, predicate } => (*base, *predicate, false),
            _ => return Err(invalid()),
        };
        budget.work(question.predicates.len() as u64, AT)?;
        let index = question
            .predicates
            .iter()
            .position(|candidate| candidate.logical_id() == predicate)
            .ok_or_else(invalid)?;
        original::predicate_support(
            cas,
            question,
            u32::try_from(index).map_err(|_| invalid())?,
            budget,
        )?;
        add_guard(
            &mut guards,
            Guard {
                predicate: u32::try_from(index).map_err(|_| invalid())?,
                positive,
            },
            budget,
        )?;
        current = base;
    }
    Err(invalid())
}

/// Copy a flat branch list with prepaid records and retaining edges.
fn copy_alternatives(source: &[Relation], budget: &mut Budget) -> Result<Vec<Relation>, Fault> {
    budget.check(BudgetKind::MatrixEntries, source.len() as u64, AT)?;
    budget.work((source.len() as u64).saturating_add(2), AT)?;
    let mut copies = Vec::new();
    copies
        .try_reserve_exact(source.len())
        .map_err(|_| Fault::allocation(AT))?;
    for branch in source {
        visit(budget)?;
        if !branch.alternatives.is_empty() {
            return Err(invalid());
        }
        copies.push(copy_relation(branch, budget)?);
    }
    Ok(copies)
}

/// Copy a checked node without unmetered vector allocations or visits.
fn copy_relation(source: &Relation, budget: &mut Budget) -> Result<Relation, Fault> {
    Ok(Relation {
        variables: copy_items(&source.variables, budget)?,
        parameter_map: copy_items(&source.parameter_map, budget)?,
        agreements: copy_items(&source.agreements, budget)?,
        domains: clone_items(&source.domains, budget)?,
        values: clone_items(&source.values, budget)?,
        equalities: clone_items(&source.equalities, budget)?,
        constraints: copy_items(&source.constraints, budget)?,
        guards: copy_items(&source.guards, budget)?,
        alternatives: copy_alternatives(&source.alternatives, budget)?,
        scale: source
            .scale
            .as_ref()
            .map(|value| value.copy(budget).map(Box::new))
            .transpose()?,
        direction: source.direction,
    })
}

/// Check a complete strictly ascending index inventory.
fn ordered(values: &[u32], bound: u32, budget: &mut Budget) -> Result<(), Fault> {
    let mut previous = None;
    for &value in values {
        visit(budget)?;
        if value >= bound || previous.is_some_and(|p| value <= p) {
            return Err(invalid());
        }
        previous = Some(value);
    }
    Ok(())
}

/// Merge ordered original inventories without losing repeated child incidence.
fn merge(left: &[u32], right: &[u32], budget: &mut Budget) -> Result<Vec<u32>, Fault> {
    budget.work(2, AT)?;
    let mut output = Vec::new();
    output
        .try_reserve_exact(left.len().saturating_add(right.len()))
        .map_err(|_| Fault::allocation(AT))?;
    let (mut l, mut r) = (0, 0);
    while l < left.len() || r < right.len() {
        visit(budget)?;
        match (left.get(l), right.get(r)) {
            (Some(&a), Some(&b)) if a < b => {
                output.push(a);
                l += 1;
            }
            (Some(&a), Some(&b)) if a > b => {
                output.push(b);
                r += 1;
            }
            (Some(&a), Some(_)) => {
                output.push(a);
                l += 1;
                r += 1;
            }
            (Some(&a), None) => {
                output.push(a);
                l += 1;
            }
            (None, Some(&b)) => {
                output.push(b);
                r += 1;
            }
            (None, None) => return Err(invalid()),
        }
    }
    Ok(output)
}

/// Retain a compatible original Boolean face at its key position.
fn add_guard(guards: &mut Vec<Guard>, guard: Guard, budget: &mut Budget) -> Result<(), Fault> {
    budget.work((guards.len() as u64).saturating_add(1), AT)?;
    match guards.binary_search_by_key(&guard.predicate, |item| item.predicate) {
        Ok(position) if guards[position] == guard => Ok(()),
        Ok(_) => Err(invalid()),
        Err(position) => {
            budget.work(2, AT)?;
            guards.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
            guards.insert(position, guard);
            Ok(())
        }
    }
}

/// Verify every finite guard assignment has a covering child.
#[expect(
    clippy::too_many_lines,
    reason = "the retained branches and cited family theorem share one exhaustive coverage check"
)]
fn covered_union(
    children: &[u32],
    coverage: Option<u32>,
    leaves: &[Leaf],
    prior: &[Relation],
    direction: Direction,
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Relation, Fault> {
    if !matches!(
        direction,
        Direction::OriginalToCover
            | Direction::ParameterToOriginal
            | Direction::ReverseRecovery
            | Direction::Exclusion
    ) {
        return Err(invalid());
    }
    ordered(
        children,
        u32::try_from(prior.len()).map_err(|_| invalid())?,
        budget,
    )?;
    let first = prior.get(*children.first().ok_or_else(invalid)? as usize);
    let first = first.ok_or_else(invalid)?;
    let mut predicates = Vec::new();
    let mut alternatives = Vec::new();
    for &index in children {
        visit(budget)?;
        let child = prior.get(index as usize).ok_or_else(invalid)?;
        budget.work(
            child
                .variables
                .len()
                .saturating_add(child.constraints.len()) as u64,
            AT,
        )?;
        if child.variables != first.variables || child.constraints != first.constraints {
            return Err(invalid());
        }
        let branches = if child.alternatives.is_empty() {
            std::slice::from_ref(child)
        } else {
            child.alternatives.as_slice()
        };
        for branch in branches {
            visit(budget)?;
            let branch_direction = if coverage.is_some() {
                Direction::ParameterToOriginal
            } else {
                direction
            };
            if !branch.alternatives.is_empty() || branch.direction != branch_direction {
                return Err(invalid());
            }
            let mut retained = copy_relation(branch, budget)?;
            if !child.alternatives.is_empty() {
                for guard in &child.guards {
                    add_guard(&mut retained.guards, *guard, budget)?;
                }
            }
            for guard in &retained.guards {
                budget.work((predicates.len() as u64).saturating_add(1), AT)?;
                if predicates.contains(&guard.predicate) {
                    continue;
                }
                budget.work(2, AT)?;
                predicates
                    .try_reserve(1)
                    .map_err(|_| Fault::allocation(AT))?;
                predicates.push(guard.predicate);
            }
            budget.check(BudgetKind::MatrixEntries, alternatives.len() as u64 + 1, AT)?;
            budget.work(2, AT)?;
            alternatives
                .try_reserve(1)
                .map_err(|_| Fault::allocation(AT))?;
            alternatives.push(retained);
        }
    }
    budget.work(
        (predicates.len() as u64).saturating_mul(predicates.len() as u64),
        AT,
    )?;
    predicates.sort_unstable();
    if let Some(authority) = coverage {
        if direction != Direction::ReverseRecovery {
            return Err(invalid());
        }
        let theorem = leaves.get(authority as usize).ok_or_else(invalid)?;
        if theorem.recipe != Recipe::FamilyCoverage
            || theorem.direction != Direction::ReverseRecovery
            || theorem.variables != first.variables
            || theorem.constraints != first.constraints
            || theorem.domains.len() != 1
        {
            return Err(invalid());
        }
        let expected_original = &theorem.variables;
        let mut found = false;
        for branch in &alternatives {
            budget.work(
                (branch.guards.len() as u64)
                    .saturating_add(branch.domains.len().max(theorem.domains.len()) as u64)
                    .saturating_add(branch.values.len().max(theorem.values.len()) as u64)
                    .saturating_add(branch.parameter_map.len().max(expected_original.len()) as u64)
                    .saturating_add(1),
                AT,
            )?;
            found |= branch.guards.is_empty()
                && branch.domains == theorem.domains
                && branch.values == theorem.values
                && branch.parameter_map == *expected_original;
        }
        if !found {
            return Err(invalid());
        }
    } else if direction != Direction::ParameterToOriginal {
        let assignments = 1_u64
            .checked_shl(u32::try_from(predicates.len()).map_err(|_| invalid())?)
            .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
        if assignments > max_expansion {
            return Err(Fault::capacity(BudgetKind::MatrixEntries, AT));
        }
        for assignment in 0..assignments {
            let mut covered = false;
            for branch in &alternatives {
                visit(budget)?;
                let mut matches = true;
                for guard in &branch.guards {
                    visit(budget)?;
                    let bit = predicates
                        .binary_search(&guard.predicate)
                        .map_err(|_| invalid())?;
                    if ((assignment >> bit) & 1 == 1) != guard.positive {
                        matches = false;
                        break;
                    }
                }
                if matches {
                    covered = true;
                }
            }
            if !covered {
                return Err(invalid());
            }
        }
    }
    Ok(Relation {
        variables: copy_items(&first.variables, budget)?,
        parameter_map: Vec::new(),
        agreements: Vec::new(),
        domains: Vec::new(),
        values: Vec::new(),
        equalities: Vec::new(),
        constraints: copy_items(&first.constraints, budget)?,
        guards: Vec::new(),
        alternatives,
        scale: None,
        direction,
    })
}

/// Replay structural directions against counts fixed by the independent root.
/// This private check cannot itself mint a graph-owned theorem or a physical witness.
#[expect(
    clippy::too_many_lines,
    reason = "the five forms share one bounded child-before-parent traversal"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "independent root counts and original handles are checked separately"
)]
fn replay_relation_with_root(
    variables: u32,
    constraints: u32,
    predicates: u32,
    root: Option<(&[Handle], &Handle)>,
    leaves: &[Leaf],
    nodes: &[Form],
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Relation, Fault> {
    visit(budget)?;
    if nodes.is_empty() || constraints > predicates {
        return Err(invalid());
    }
    budget.check(BudgetKind::ProofNodes, nodes.len() as u64, AT)?;
    preflight(variables, constraints, predicates, leaves, nodes, budget)?;
    budget.work(2, AT)?;
    let mut checked: Vec<Relation> = Vec::new();
    checked
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    for form in nodes {
        visit(budget)?;
        let relation = match form {
            Form::Leaf {
                authority,
                recipe,
                premise,
                variables: inventory,
                constraints: conditions,
                direction,
            } => {
                ordered(inventory, variables, budget)?;
                ordered(conditions, constraints, budget)?;
                visit(budget)?;
                let leaf = leaves.get(*authority as usize).ok_or_else(invalid)?;
                budget.work(
                    premise
                        .len()
                        .max(leaf.premise.len())
                        .saturating_add(inventory.len())
                        .saturating_add(conditions.len()) as u64,
                    AT,
                )?;
                if leaf.variables != *inventory
                    || leaf.constraints != *conditions
                    || leaf.direction != *direction
                    || leaf.recipe != *recipe
                    || leaf.premise != *premise
                {
                    return Err(invalid());
                }
                Relation {
                    variables: copy_items(inventory, budget)?,
                    parameter_map: copy_items(&leaf.parameter_map, budget)?,
                    agreements: Vec::new(),
                    domains: clone_items(&leaf.domains, budget)?,
                    values: clone_items(&leaf.values, budget)?,
                    equalities: Vec::new(),
                    constraints: copy_items(conditions, budget)?,
                    guards: copy_items(&leaf.guards, budget)?,
                    alternatives: Vec::new(),
                    scale: leaf
                        .scale
                        .as_ref()
                        .map(|value| value.copy(budget).map(Box::new))
                        .transpose()?,
                    direction: *direction,
                }
            }
            Form::Restriction {
                child,
                guard,
                original_constraint,
                direction,
            } => {
                let mut relation =
                    copy_relation(checked.get(*child as usize).ok_or_else(invalid)?, budget)?;
                visit(budget)?;
                if guard.predicate >= predicates || relation.direction != *direction {
                    return Err(invalid());
                }
                if matches!(
                    direction,
                    Direction::Existence | Direction::Structural | Direction::Projection
                ) {
                    return Err(invalid());
                }
                if *direction != Direction::OriginalToCover && !*original_constraint {
                    if *direction != Direction::ParameterToOriginal {
                        return Err(invalid());
                    }
                    if relation.alternatives.is_empty() {
                        reconstruction_complete(&relation, budget)?;
                    } else {
                        for branch in &relation.alternatives {
                            reconstruction_complete(branch, budget)?;
                        }
                    }
                    if relation.variables.len() != variables as usize {
                        return Err(invalid());
                    }
                }
                if *original_constraint {
                    if !guard.positive || guard.predicate >= constraints {
                        return Err(invalid());
                    }
                    relation.constraints =
                        merge(&relation.constraints, &[guard.predicate], budget)?;
                }
                add_guard(&mut relation.guards, *guard, budget)?;
                relation
            }
            Form::ChangeOfCoordinates {
                child,
                forward,
                reverse,
                theorem,
                direction,
            } => {
                let mut relation =
                    copy_relation(checked.get(*child as usize).ok_or_else(invalid)?, budget)?;
                if *direction == Direction::Projection || relation.scale.is_some() {
                    return Err(invalid());
                }
                if !relation.alternatives.is_empty() {
                    return Err(invalid());
                }
                if let Some(authority) = theorem {
                    visit(budget)?;
                    let theorem = leaves.get(*authority as usize).ok_or_else(invalid)?;
                    let Some(Form::Leaf {
                        authority: child_authority,
                        ..
                    }) = nodes.get(*child as usize)
                    else {
                        return Err(invalid());
                    };
                    let child_leaf = leaves.get(*child_authority as usize).ok_or_else(invalid)?;
                    budget.work(
                        theorem
                            .premise
                            .len()
                            .max(child_leaf.premise.len())
                            .saturating_add(relation.variables.len())
                            .saturating_add(relation.constraints.len())
                            .saturating_add(relation.parameter_map.len())
                            as u64,
                        AT,
                    )?;
                    if theorem.recipe != Recipe::SolveTransport
                        || child_leaf.recipe != Recipe::SolveTransport
                        || child_leaf.premise != theorem.premise
                        || child_leaf.direction != Direction::OriginalToCover
                        || theorem.direction != *direction
                        || relation.variables != theorem.variables
                        || relation.constraints != theorem.constraints
                        || relation.parameter_map != theorem.variables
                        || !relation.guards.is_empty()
                        || !relation.agreements.is_empty()
                    {
                        return Err(invalid());
                    }
                    relation.domains = clone_items(&theorem.domains, budget)?;
                    relation.values = clone_items(&theorem.values, budget)?;
                    if !forward.is_empty() || !reverse.is_empty() {
                        let n = theorem.variables.len();
                        if theorem.permutation.as_deref() != Some(forward.as_slice())
                            || forward.len() != n
                            || reverse.len() != n
                            || theorem.values.len() != n
                        {
                            return Err(invalid());
                        }
                        budget.work((n as u64).saturating_mul(2).saturating_add(4), AT)?;
                        let mut mapped = Vec::new();
                        let mut reconstructed = Vec::new();
                        mapped
                            .try_reserve_exact(n)
                            .map_err(|_| Fault::allocation(AT))?;
                        reconstructed
                            .try_reserve_exact(n)
                            .map_err(|_| Fault::allocation(AT))?;
                        for (slot, &source) in reverse.iter().enumerate() {
                            visit(budget)?;
                            let source = source as usize;
                            if source >= n || forward[source] as usize != slot {
                                return Err(invalid());
                            }
                            mapped.push(theorem.variables[source]);
                            reconstructed.push(theorem.values[source].clone());
                        }
                        relation.parameter_map = mapped;
                        relation.values = reconstructed;
                    }
                    relation.equalities.clear();
                    relation.direction = *direction;
                    checked.push(relation);
                    continue;
                }
                if relation.direction != *direction {
                    return Err(invalid());
                }
                budget.work(forward.len() as u64, AT)?;
                if *direction != Direction::OriginalToCover
                    && forward.iter().enumerate().any(|(i, &j)| i != j as usize)
                {
                    return Err(invalid());
                }
                let n = relation.parameter_map.len();
                if forward.len() != n || reverse.len() != n {
                    return Err(invalid());
                }
                let mut seen = Vec::new();
                budget.work(2, AT)?;
                seen.try_reserve_exact(n)
                    .map_err(|_| Fault::allocation(AT))?;
                seen.resize(n, false);
                for (i, &j) in forward.iter().enumerate() {
                    visit(budget)?;
                    let j = j as usize;
                    if j >= n || seen[j] || reverse[j] as usize != i {
                        return Err(invalid());
                    }
                    seen[j] = true;
                }
                let previous = copy_items(&relation.parameter_map, budget)?;
                for (slot, &source) in forward.iter().enumerate() {
                    visit(budget)?;
                    relation.parameter_map[slot] = previous[source as usize];
                }
                for agreement in &mut relation.agreements {
                    visit(budget)?;
                    agreement[0] = reverse[agreement[0] as usize];
                    agreement[1] = reverse[agreement[1] as usize];
                    if agreement[0] > agreement[1] {
                        agreement.swap(0, 1);
                    }
                }
                relation
            }
            Form::CoveredUnion {
                children,
                coverage,
                direction,
            } => covered_union(
                children,
                *coverage,
                leaves,
                &checked,
                *direction,
                max_expansion,
                budget,
            )?,
            Form::Join {
                left,
                right,
                omitted,
                residuals,
                shared,
                direction,
            } => {
                let left_node = nodes.get(*left as usize).ok_or_else(invalid)?;
                let right_node = nodes.get(*right as usize).ok_or_else(invalid)?;
                let left = checked.get(*left as usize).ok_or_else(invalid)?;
                let right = checked.get(*right as usize).ok_or_else(invalid)?;
                if !left.alternatives.is_empty() || !right.alternatives.is_empty() {
                    return Err(invalid());
                }
                if *direction == Direction::Existence {
                    // The member theorem gives one original tuple for every
                    // admitted coefficient point. Complete reverse recovery of
                    // that same tuple places a parameter in the guarded family.
                    // Both leaf embeddings were checked against this root.
                    visit(budget)?;
                    let member = matches!(
                        left_node,
                        Form::Leaf {
                            recipe: Recipe::SolveMembership,
                            direction: Direction::Existence,
                            ..
                        }
                    );
                    let recovery = matches!(
                        right_node,
                        Form::Leaf {
                            recipe: Recipe::FamilyCoverage,
                            direction: Direction::ReverseRecovery,
                            ..
                        }
                    );
                    budget.work(
                        (left.variables.len() as u64).saturating_add(left.constraints.len() as u64),
                        AT,
                    )?;
                    let same_root = left.variables == right.variables
                        && left.constraints == right.constraints
                        && left.variables.len() == variables as usize
                        && left.constraints.len() == constraints as usize;
                    // Direct authenticated leaves have complete original indices
                    // and no face guards; these checks also reject malformed
                    // producer metadata before assigning the stronger direction.
                    let exact_children =
                        matches!(left.domains.as_slice(), [FamilyDomain::Member { .. }])
                            && matches!(right.domains.as_slice(), [FamilyDomain::Checked { .. }]);
                    let plain_join = omitted.is_empty()
                        && residuals.is_empty()
                        && shared.is_empty()
                        && left.guards.is_empty()
                        && right.guards.is_empty();
                    if !member || !recovery || !same_root || !exact_children || !plain_join {
                        return Err(invalid());
                    }
                    let mut relation = copy_relation(right, budget)?;
                    relation.direction = Direction::Existence;
                    checked.push(relation);
                    continue;
                }
                if left.direction != *direction || right.direction != *direction {
                    return Err(invalid());
                }
                let reconstructing = matches!(
                    direction,
                    Direction::ParameterToOriginal | Direction::ReverseRecovery
                );
                if *direction != Direction::OriginalToCover && !reconstructing {
                    return Err(invalid());
                }
                ordered(omitted, variables, budget)?;
                ordered(residuals, constraints, budget)?;
                let children = merge(&left.variables, &right.variables, budget)?;
                budget.work(2, AT)?;
                let mut common = Vec::new();
                common
                    .try_reserve_exact(left.variables.len().min(right.variables.len()))
                    .map_err(|_| Fault::allocation(AT))?;
                for &variable in &left.variables {
                    budget.work(right.variables.len() as u64 + 1, AT)?;
                    if right.variables.contains(&variable) {
                        common.push(variable);
                    }
                }
                if shared.len() != common.len() {
                    return Err(invalid());
                }
                for (pair, original) in shared.iter().zip(&common) {
                    visit(budget)?;
                    let left_coordinate = left.parameter_map.get(pair[0] as usize);
                    let right_coordinate = right.parameter_map.get(pair[1] as usize);
                    if left_coordinate != Some(original) || right_coordinate != Some(original) {
                        return Err(invalid());
                    }
                }
                for variable in omitted {
                    visit(budget)?;
                    if children.binary_search(variable).is_ok() {
                        return Err(invalid());
                    }
                }
                let right_offset = u32::try_from(left.parameter_map.len())
                    .map_err(|_| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
                let mut parameter_map = copy_items(&left.parameter_map, budget)?;
                append_items(&mut parameter_map, &right.parameter_map, budget)?;
                append_items(&mut parameter_map, omitted, budget)?;
                let mut agreements = copy_items(&left.agreements, budget)?;
                let additional = right.agreements.len().saturating_add(shared.len());
                budget.work((additional as u64).saturating_add(2), AT)?;
                agreements
                    .try_reserve(additional)
                    .map_err(|_| Fault::allocation(AT))?;
                for pair in &right.agreements {
                    agreements.push([
                        right_offset
                            .checked_add(pair[0])
                            .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?,
                        right_offset
                            .checked_add(pair[1])
                            .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?,
                    ]);
                }
                for pair in shared {
                    agreements.push([
                        pair[0],
                        right_offset
                            .checked_add(pair[1])
                            .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?,
                    ]);
                }
                budget.work(
                    (agreements.len() as u64).saturating_mul(agreements.len() as u64),
                    AT,
                )?;
                agreements.sort_unstable();
                agreements.dedup();
                let mut guards = copy_items(&left.guards, budget)?;
                for &guard in &right.guards {
                    add_guard(&mut guards, guard, budget)?;
                }
                for &predicate in residuals {
                    add_guard(
                        &mut guards,
                        Guard {
                            predicate,
                            positive: true,
                        },
                        budget,
                    )?;
                }
                let child_constraints = merge(&left.constraints, &right.constraints, budget)?;
                let mut domains = Vec::new();
                let mut values = Vec::new();
                let mut equalities = Vec::new();
                if reconstructing {
                    reconstruction_complete(left, budget)?;
                    reconstruction_complete(right, budget)?;
                    domains = clone_items(&left.domains, budget)?;
                    append_clones(&mut domains, &right.domains, budget)?;
                    values = clone_items(&left.values, budget)?;
                    let family_offset = u32::try_from(left.domains.len())
                        .map_err(|_| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
                    budget.work((right.values.len() as u64).saturating_add(2), AT)?;
                    values
                        .try_reserve(right.values.len())
                        .map_err(|_| Fault::allocation(AT))?;
                    for value in &right.values {
                        let mut renamed = value.clone();
                        renamed.family = renamed
                            .family
                            .checked_add(family_offset)
                            .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
                        values.push(renamed);
                    }
                    equalities = clone_items(&left.equalities, budget)?;
                    budget.work(
                        (right.equalities.len() as u64)
                            .saturating_add(shared.len() as u64)
                            .saturating_add(2),
                        AT,
                    )?;
                    equalities
                        .try_reserve(right.equalities.len().saturating_add(shared.len()))
                        .map_err(|_| Fault::allocation(AT))?;
                    for pair in &right.equalities {
                        let mut renamed = pair.clone();
                        for value in &mut renamed {
                            value.family = value
                                .family
                                .checked_add(family_offset)
                                .ok_or_else(|| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
                        }
                        equalities.push(renamed);
                    }
                    for (pair, original) in shared.iter().zip(&common) {
                        visit(budget)?;
                        let left_value = left.values.get(pair[0] as usize).ok_or_else(invalid)?;
                        let right_value = values
                            .get(left.values.len().saturating_add(pair[1] as usize))
                            .ok_or_else(invalid)?;
                        if left_value.original != *original || right_value.original != *original {
                            return Err(invalid());
                        }
                        equalities.push([left_value.clone(), right_value.clone()]);
                    }
                    budget.work(
                        (equalities.len() as u64).saturating_mul(equalities.len() as u64),
                        AT,
                    )?;
                    equalities
                        .sort_by_key(|pair| (pair[0].original, pair[0].family, pair[1].family));
                    if !omitted.is_empty() {
                        let (root_variables, root_region) = root.ok_or_else(invalid)?;
                        budget.work(
                            (omitted.len() as u64).saturating_mul(2).saturating_add(4),
                            AT,
                        )?;
                        domains
                            .try_reserve(omitted.len())
                            .map_err(|_| Fault::allocation(AT))?;
                        values
                            .try_reserve(omitted.len())
                            .map_err(|_| Fault::allocation(AT))?;
                        for original in omitted {
                            let variable = root_variables
                                .get(*original as usize)
                                .ok_or_else(invalid)?
                                .clone();
                            let family = u32::try_from(domains.len())
                                .map_err(|_| Fault::capacity(BudgetKind::MatrixEntries, AT))?;
                            domains.push(FamilyDomain::Omitted {
                                variable: variable.clone(),
                                region: root_region.clone(),
                            });
                            values.push(ScopedValue {
                                family,
                                original: *original,
                                expression: variable,
                            });
                        }
                    }
                    budget.check(BudgetKind::MatrixEntries, domains.len() as u64, AT)?;
                    budget.check(BudgetKind::MatrixEntries, values.len() as u64, AT)?;
                    budget.check(BudgetKind::MatrixEntries, equalities.len() as u64, AT)?;
                }
                Relation {
                    variables: merge(&children, omitted, budget)?,
                    parameter_map,
                    agreements,
                    domains,
                    values,
                    equalities,
                    constraints: merge(&child_constraints, residuals, budget)?,
                    guards,
                    alternatives: Vec::new(),
                    scale: None,
                    direction: *direction,
                }
            }
        };
        checked.push(relation);
    }
    let root = checked.last().ok_or_else(invalid)?;
    budget.work(root.guards.len() as u64, AT)?;
    let unresolved_guard = root.direction != Direction::ParameterToOriginal
        && root
            .guards
            .iter()
            .any(|guard| !guard.positive || guard.predicate >= constraints);
    if root.variables.len() != variables as usize
        || root.constraints.len() != constraints as usize
        || unresolved_guard
    {
        return Err(invalid());
    }
    checked.pop().ok_or_else(invalid)
}

#[cfg(test)]
/// Replay without original handles for structural controls that omit no exact root coordinate.
fn replay_relation(
    variables: u32,
    constraints: u32,
    predicates: u32,
    leaves: &[Leaf],
    nodes: &[Form],
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Relation, Fault> {
    replay_relation_with_root(
        variables,
        constraints,
        predicates,
        None,
        leaves,
        nodes,
        max_expansion,
        budget,
    )
}

/// Return only the implication after the complete symbolic relation has been checked.
#[expect(
    clippy::too_many_arguments,
    reason = "independent root counts and original handles are checked separately"
)]
fn replay_with_root(
    variables: u32,
    constraints: u32,
    predicates: u32,
    root: Option<(&[Handle], &Handle)>,
    leaves: &[Leaf],
    nodes: &[Form],
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Direction, Fault> {
    replay_relation_with_root(
        variables,
        constraints,
        predicates,
        root,
        leaves,
        nodes,
        max_expansion,
        budget,
    )
    .map(|relation| relation.direction)
}

#[cfg(test)]
/// Return one replayed direction for structural controls without exact omitted coordinates.
fn replay(
    variables: u32,
    constraints: u32,
    predicates: u32,
    leaves: &[Leaf],
    nodes: &[Form],
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Direction, Fault> {
    replay_with_root(
        variables,
        constraints,
        predicates,
        None,
        leaves,
        nodes,
        max_expansion,
        budget,
    )
}

/// Authenticate child authority against the independently supplied original question.
#[expect(
    clippy::too_many_lines,
    reason = "both checked child recipes retain their independent closure and root embedding"
)]
fn checked_leaves(
    cas: &Cas,
    question: &original::Question,
    authorities: &[Authority<'_>],
    budget: &mut Budget,
) -> Result<Vec<Leaf>, Fault> {
    visit(budget)?;
    budget.check(BudgetKind::ProofNodes, authorities.len() as u64, AT)?;
    let mut live = (authorities.len() as u64).saturating_mul(size_of::<Leaf>() as u64);
    budget.check(BudgetKind::StagedPayloadBytes, live, AT)?;
    let mut leaves = Vec::new();
    budget.work(2, AT)?;
    leaves
        .try_reserve_exact(authorities.len())
        .map_err(|_| Fault::allocation(AT))?;
    for authority in authorities {
        visit(budget)?;
        match authority {
            Authority::SourceSubstitution(receipt) => {
                budget.check(
                    BudgetKind::StagedPayloadBytes,
                    live.saturating_add(receipt.retained_bytes()),
                    AT,
                )?;
                let source = receipt.request(cas, budget)?;
                let premise = receipt.certificate(cas, budget)?.to_bytes(budget)?;
                let next_live = live
                    .saturating_add(premise.capacity() as u64)
                    .saturating_add(
                        (question.variables.len() as u64).saturating_mul(size_of::<u32>() as u64),
                    )
                    .saturating_add(
                        (source.sources.len() as u64).saturating_mul(size_of::<u32>() as u64),
                    )
                    .saturating_add(
                        (question.constraints.len() as u64).saturating_mul(size_of::<u32>() as u64),
                    );
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                let fixed = source
                    .sources
                    .len()
                    .saturating_mul(question.variables.len())
                    .saturating_add(
                        source
                            .constraints
                            .len()
                            .saturating_mul(question.constraints.len()),
                    )
                    .saturating_add(source.targets.len())
                    .saturating_add(1);
                budget.work(fixed as u64, AT)?;
                if source.context != question.context
                    || source.targets.as_slice() != question.queries
                    || source
                        .sources
                        .iter()
                        .any(|handle| !question.variables.contains(handle))
                {
                    return Err(invalid());
                }
                let mut variables = Vec::new();
                let mut parameter_map = Vec::new();
                budget.work(2, AT)?;
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                parameter_map
                    .try_reserve_exact(source.sources.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for handle in &source.sources {
                    visit(budget)?;
                    let index = question
                        .variables
                        .iter()
                        .position(|original| original == handle)
                        .ok_or_else(invalid)?;
                    parameter_map.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                for (index, handle) in question.variables.iter().enumerate() {
                    budget.work(source.sources.len() as u64 + 1, AT)?;
                    if source.sources.contains(handle) {
                        variables.push(u32::try_from(index).map_err(|_| invalid())?);
                    }
                }
                let mut constraints = Vec::new();
                budget.work(2, AT)?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                let mut next: usize = 0;
                for constraint in &source.constraints {
                    visit(budget)?;
                    let Some(offset) = question.constraints[next..]
                        .iter()
                        .position(|original| original == constraint)
                    else {
                        return Err(invalid());
                    };
                    let index = next.checked_add(offset).ok_or_else(invalid)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                    next = index.checked_add(1).ok_or_else(invalid)?;
                }
                leaves.push(Leaf {
                    recipe: Recipe::SourceSubstitution,
                    premise,
                    variables,
                    parameter_map,
                    constraints,
                    guards: Vec::new(),
                    direction: Direction::OriginalToCover,
                    domains: Vec::new(),
                    values: Vec::new(),
                    permutation: None,
                    scale: None,
                });
                live = next_live;
            }
            Authority::SolveMembership { witness, direction } => {
                if !matches!(
                    direction,
                    Direction::Existence | Direction::ParameterToOriginal
                ) || !witness.is_unconditional()
                    || witness.judgment().context != question.context
                {
                    return Err(invalid());
                }
                let context = cas
                    .state
                    .context(cas.checked(&question.context, budget)?, budget)?;
                if context.introduction.is_some()
                    || context.parent.is_some()
                    || context.restriction.is_some()
                    || !context.frame.is_empty()
                    || !context.assumptions.is_empty()
                {
                    return Err(invalid());
                }
                let application = crate::proof_view::application(
                    cas,
                    cas.checked(witness.proof(), budget)?,
                    budget,
                )?;
                if application.rule != Primitive::Solve(SolveSchema::Membership)
                    || application.judgment != *witness.judgment()
                {
                    return Err(invalid());
                }
                let Statement::Solve(statement) = &application.judgment.statement else {
                    return Err(invalid());
                };
                let SolveStatement::Member(member) = statement.as_ref() else {
                    return Err(invalid());
                };
                original::solve_embedding(cas, question, &member.problem, budget)?;
                let problem =
                    crate::solving::elementary::proof::problem(cas, &member.problem, budget)?;
                if *direction == Direction::Existence {
                    executed_coefficient_algebra(cas, &problem.coefficient_domain, budget)?;
                }
                let tuple = crate::solving::elementary::proof::tuple(cas, &member.tuple, budget)?;
                let region = cas
                    .state
                    .region(cas.checked(&member.region, budget)?, budget)?;
                let ambient_product = matches!(
                    &region.ambient,
                    crate::domain_model::AmbientDomain::Product { coordinates }
                        if coordinates == &problem.coefficients
                );
                if member.region != problem.region
                    || !region.scope.is_empty()
                    || !matches!(region.expression, crate::domain_model::RegionExpr::Ambient)
                    || !ambient_product
                    || tuple.coordinates != problem.unknowns
                    || !tuple.scope.is_empty()
                    || tuple.entries.len() != question.variables.len()
                {
                    return Err(invalid());
                }
                let coefficients = crate::solving::elementary::proof::coordinates(
                    cas,
                    &problem.coefficients,
                    budget,
                )?;
                let coefficient_count = coefficients.coordinates.len() as u64;
                budget.check(
                    BudgetKind::StagedPayloadBytes,
                    live.saturating_add(coefficient_count.saturating_mul(384)),
                    AT,
                )?;
                budget.work(coefficient_count.saturating_mul(2).saturating_add(1), AT)?;
                let mut allowed = std::collections::BTreeSet::new();
                for coordinate in &coefficients.coordinates {
                    visit(budget)?;
                    if *direction == Direction::Existence
                        && !matches!(
                            coordinate.field,
                            Field::Rational | Field::Real | Field::Complex
                        )
                    {
                        return Err(invalid());
                    }
                    allowed.insert(coordinate.key.as_str());
                }
                for expression in &tuple.entries {
                    visit(budget)?;
                    crate::solving::graph::free_keys(
                        &cas.state, expression, &allowed, true, budget,
                    )
                    .map_err(|fault| match fault.kind {
                        FaultKind::Invalid(_) => invalid(),
                        FaultKind::Exhausted { .. } => fault,
                    })?;
                }
                drop(allowed);
                let next_live =
                    live.saturating_add(witness.bytes.len() as u64)
                        .saturating_add((question.variables.len() as u64).saturating_mul(
                            (size_of::<u32>() * 2 + size_of::<ScopedValue>()) as u64,
                        ))
                        .saturating_add(
                            (question.constraints.len() as u64)
                                .saturating_mul(size_of::<u32>() as u64),
                        )
                        .saturating_add(size_of::<FamilyDomain>() as u64);
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                budget.work(8, AT)?;
                let premise = copy_items(&witness.bytes, budget)?;
                let mut variables = Vec::new();
                let mut constraints = Vec::new();
                let mut values = Vec::new();
                let mut domains = Vec::new();
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                values
                    .try_reserve_exact(tuple.entries.len())
                    .map_err(|_| Fault::allocation(AT))?;
                domains
                    .try_reserve_exact(1)
                    .map_err(|_| Fault::allocation(AT))?;
                for (index, expression) in tuple.entries.iter().enumerate() {
                    visit(budget)?;
                    let original = u32::try_from(index).map_err(|_| invalid())?;
                    variables.push(original);
                    values.push(ScopedValue {
                        family: 0,
                        original,
                        expression: expression.clone(),
                    });
                }
                for index in 0..question.constraints.len() {
                    visit(budget)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                domains.push(FamilyDomain::Member {
                    problem: member.problem.clone(),
                    tuple: member.tuple.clone(),
                    region: member.region.clone(),
                });
                leaves.push(Leaf {
                    recipe: Recipe::SolveMembership,
                    premise,
                    parameter_map: copy_items(&variables, budget)?,
                    variables,
                    constraints,
                    guards: Vec::new(),
                    direction: *direction,
                    domains,
                    values,
                    permutation: None,
                    scale: None,
                });
                live = next_live;
            }
            Authority::SolveTransport { witness, direction } => {
                if !matches!(
                    direction,
                    Direction::OriginalToCover
                        | Direction::ParameterToOriginal
                        | Direction::ReverseRecovery
                ) || !witness.is_unconditional()
                    || witness.judgment().context != question.context
                {
                    return Err(invalid());
                }
                let application = crate::proof_view::application(
                    cas,
                    cas.checked(witness.proof(), budget)?,
                    budget,
                )?;
                if application.rule != Primitive::Solve(SolveSchema::SolutionTransport)
                    || application.judgment != *witness.judgment()
                {
                    return Err(invalid());
                }
                let Statement::Solve(statement) = &application.judgment.statement else {
                    return Err(invalid());
                };
                let SolveStatement::Equivalent(equivalence) = statement.as_ref() else {
                    return Err(invalid());
                };
                original::solve_embedding(cas, question, &equivalence.source, budget)?;
                let source =
                    crate::solving::elementary::proof::problem(cas, &equivalence.source, budget)?;
                let reconstruction =
                    crate::solving::elementary::proof::family(cas, &equivalence.backward, budget)?;
                let body =
                    crate::solving::elementary::proof::tuple(cas, &reconstruction.body, budget)?;
                if reconstruction.target != source.unknowns
                    || body.coordinates != source.unknowns
                    || body.entries.len() != question.variables.len()
                {
                    return Err(invalid());
                }
                let value_count = if matches!(
                    direction,
                    Direction::ParameterToOriginal | Direction::ReverseRecovery
                ) {
                    body.entries.len()
                } else {
                    0
                };
                let next_live = live
                    .saturating_add(witness.bytes.len() as u64)
                    .saturating_add(
                        (question.variables.len() as u64).saturating_mul(size_of::<u32>() as u64),
                    )
                    .saturating_add(
                        (question.constraints.len() as u64).saturating_mul(size_of::<u32>() as u64),
                    )
                    .saturating_add(
                        (value_count as u64).saturating_mul(size_of::<ScopedValue>() as u64),
                    )
                    .saturating_add((value_count as u64).saturating_mul(size_of::<u32>() as u64))
                    .saturating_add(
                        (value_count as u64)
                            .saturating_mul((size_of::<u32>() + size_of::<bool>()) as u64),
                    )
                    .saturating_add(if value_count > 0 {
                        size_of::<FamilyDomain>() as u64
                    } else {
                        0
                    });
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                let premise = copy_items(&witness.bytes, budget)?;
                let mut variables = Vec::new();
                let mut constraints = Vec::new();
                budget.work(4, AT)?;
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for index in 0..question.variables.len() {
                    visit(budget)?;
                    variables.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                for index in 0..question.constraints.len() {
                    visit(budget)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                let mut domains = Vec::new();
                let mut values = Vec::new();
                let mut permutation = None;
                if value_count > 0 {
                    permutation =
                        checked_permutation(cas, &reconstruction.family, &body.entries, budget)?;
                    budget.work((value_count as u64).saturating_add(5), AT)?;
                    domains
                        .try_reserve_exact(1)
                        .map_err(|_| Fault::allocation(AT))?;
                    values
                        .try_reserve_exact(value_count)
                        .map_err(|_| Fault::allocation(AT))?;
                    domains.push(FamilyDomain::Checked {
                        problem: equivalence.target.clone(),
                        map: equivalence.backward.clone(),
                        family: reconstruction.family.clone(),
                        region: reconstruction.region.clone(),
                        recovery: equivalence.forward.clone(),
                    });
                    for (index, expression) in body.entries.iter().enumerate() {
                        values.push(ScopedValue {
                            family: 0,
                            original: u32::try_from(index).map_err(|_| invalid())?,
                            expression: expression.clone(),
                        });
                    }
                }
                leaves.push(Leaf {
                    recipe: Recipe::SolveTransport,
                    premise,
                    parameter_map: copy_items(&variables, budget)?,
                    variables,
                    constraints,
                    guards: Vec::new(),
                    direction: *direction,
                    domains,
                    values,
                    permutation,
                    scale: None,
                });
                live = next_live;
            }
            Authority::FamilyCoverage { witness, direction } => {
                if !matches!(
                    direction,
                    Direction::ParameterToOriginal
                        | Direction::ReverseRecovery
                        | Direction::Existence
                ) || !witness.is_unconditional()
                    || witness.judgment().context != question.context
                {
                    return Err(invalid());
                }
                let application = crate::proof_view::application(
                    cas,
                    cas.checked(witness.proof(), budget)?,
                    budget,
                )?;
                if application.rule != Primitive::Solve(SolveSchema::ParameterImageCoverage)
                    || application.judgment != *witness.judgment()
                {
                    return Err(invalid());
                }
                let Statement::Solve(statement) = &application.judgment.statement else {
                    return Err(invalid());
                };
                let SolveStatement::FamilyCoverage(coverage) = statement.as_ref() else {
                    return Err(invalid());
                };
                original::solve_embedding(cas, question, &coverage.problem, budget)?;
                let problem =
                    crate::solving::elementary::proof::problem(cas, &coverage.problem, budget)?;
                let family =
                    crate::solving::elementary::proof::family(cas, &coverage.family, budget)?;
                let body = crate::solving::elementary::proof::tuple(cas, &family.body, budget)?;
                if family.target != problem.unknowns
                    || body.coordinates != problem.unknowns
                    || body.entries.len() != question.variables.len()
                {
                    return Err(invalid());
                }
                if *direction == Direction::Existence {
                    let context = cas
                        .state
                        .context(cas.checked(&question.context, budget)?, budget)?;
                    if context.introduction.is_some()
                        || context.parent.is_some()
                        || context.restriction.is_some()
                        || !context.frame.is_empty()
                        || !context.assumptions.is_empty()
                    {
                        return Err(invalid());
                    }
                    executed_coefficient_algebra(cas, &problem.coefficient_domain, budget)?;
                    // Ambient products of executed fields are inhabited. A guarded
                    // coefficient or parameter region needs separate nonemptiness
                    // evidence before this universal family proves existence. The
                    // scope and coordinate-owner checks restate `product_region`
                    // admission for checked problems and family maps; no checked
                    // witness can reach a mismatched scope or product here.
                    for (handle, coordinates, scope) in [
                        (&problem.region, &problem.coefficients, &[][..]),
                        (&family.region, &family.family, body.scope.as_slice()),
                    ] {
                        visit(budget)?;
                        let region = cas.state.region(cas.checked(handle, budget)?, budget)?;
                        if region.scope != scope
                            || !matches!(region.expression, RegionExpr::Ambient)
                            || !matches!(
                                &region.ambient,
                                crate::domain_model::AmbientDomain::Product { coordinates: found }
                                    if found == coordinates
                            )
                        {
                            return Err(invalid());
                        }
                        let product = crate::solving::elementary::proof::coordinates(
                            cas,
                            coordinates,
                            budget,
                        )?;
                        for coordinate in &product.coordinates {
                            visit(budget)?;
                            if !matches!(
                                coordinate.field,
                                Field::Rational | Field::Real | Field::Complex
                            ) {
                                return Err(invalid());
                            }
                        }
                    }
                }
                let count = question.variables.len() as u64;
                let next_live = live
                    .saturating_add(witness.bytes.len() as u64)
                    .saturating_add(count.saturating_mul(size_of::<u32>() as u64 * 2))
                    .saturating_add(count.saturating_mul(size_of::<ScopedValue>() as u64))
                    .saturating_add(
                        count.saturating_mul((size_of::<u32>() + size_of::<bool>()) as u64),
                    )
                    .saturating_add(size_of::<FamilyDomain>() as u64);
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                let premise = copy_items(&witness.bytes, budget)?;
                let mut variables = Vec::new();
                let mut constraints = Vec::new();
                let mut values = Vec::new();
                let mut domains = Vec::new();
                budget.work(8, AT)?;
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                values
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                domains
                    .try_reserve_exact(1)
                    .map_err(|_| Fault::allocation(AT))?;
                for (index, expression) in body.entries.iter().enumerate() {
                    visit(budget)?;
                    let original = u32::try_from(index).map_err(|_| invalid())?;
                    variables.push(original);
                    values.push(ScopedValue {
                        family: 0,
                        original,
                        expression: expression.clone(),
                    });
                }
                for index in 0..question.constraints.len() {
                    visit(budget)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                domains.push(FamilyDomain::Checked {
                    problem: coverage.problem.clone(),
                    map: coverage.family.clone(),
                    family: family.family.clone(),
                    region: family.region.clone(),
                    recovery: coverage.recovery.clone(),
                });
                let permutation = checked_permutation(cas, &family.family, &body.entries, budget)?;
                leaves.push(Leaf {
                    recipe: Recipe::FamilyCoverage,
                    premise,
                    parameter_map: copy_items(&variables, budget)?,
                    variables,
                    constraints,
                    guards: Vec::new(),
                    direction: *direction,
                    domains,
                    values,
                    permutation,
                    scale: None,
                });
                live = next_live;
            }
            Authority::EmptyCoverage(witness) => {
                if !witness.is_unconditional() {
                    return Err(invalid());
                }
                let application = crate::proof_view::application(
                    cas,
                    cas.checked(witness.proof(), budget)?,
                    budget,
                )?;
                let complete_schema = matches!(
                    application.rule,
                    Primitive::Solve(
                        SolveSchema::ProductCompleteness | SolveSchema::TotalPredicateSplit
                    )
                );
                if application.judgment != *witness.judgment() || !complete_schema {
                    return Err(invalid());
                }
                // Both accepted schemas conclude complete regional Coverage; the split
                // meaning is (´thm:cas:primitive-solve-split´). `is_unconditional`
                // refuses used context hypotheses and root assumptions, while
                // `proof::region` binds the admissible region. The branch-domain check
                // below is defence in depth for split elimination, which can retain
                // branches from child coverage without inspecting their domains.
                let Statement::Solve(statement) = &application.judgment.statement else {
                    return Err(invalid());
                };
                let SolveStatement::Coverage(coverage) = statement.as_ref() else {
                    return Err(invalid());
                };
                original::solve_embedding(cas, question, &coverage.problem, budget)?;
                let guards = original_faces(cas, question, &coverage.region, live, budget)?;
                let crate::solving::SolveDraft::SolutionSet(set) = crate::solving::graph::object(
                    &cas.state,
                    cas.checked(&coverage.set, budget)?,
                    budget,
                )?
                else {
                    return Err(invalid());
                };
                if set.problem != coverage.problem || set.branches.is_empty() {
                    return Err(invalid());
                }
                for branch in &set.branches {
                    visit(budget)?;
                    let crate::solving::SolveDraft::SolutionBranch(branch) =
                        crate::solving::graph::object(
                            &cas.state,
                            cas.checked(branch, budget)?,
                            budget,
                        )?
                    else {
                        return Err(invalid());
                    };
                    if branch.problem != coverage.problem
                        || Some(&branch.domain) != question.solve_domain.as_ref()
                        || !matches!(branch.kind, crate::solving::SolutionBranchKind::Empty)
                    {
                        return Err(invalid());
                    }
                }
                let next_live = live
                    .saturating_add(witness.bytes.len() as u64)
                    .saturating_add(
                        (question
                            .variables
                            .len()
                            .saturating_add(question.constraints.len())
                            as u64)
                            .saturating_mul(size_of::<u32>() as u64),
                    )
                    .saturating_add(
                        (guards.capacity() as u64).saturating_mul(size_of::<Guard>() as u64),
                    );
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                budget.work(4, AT)?;
                let premise = copy_items(&witness.bytes, budget)?;
                let mut variables = Vec::new();
                let mut constraints = Vec::new();
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for index in 0..question.variables.len() {
                    visit(budget)?;
                    variables.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                for index in 0..question.constraints.len() {
                    visit(budget)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                leaves.push(Leaf {
                    recipe: Recipe::EmptyCoverage,
                    premise,
                    variables,
                    parameter_map: Vec::new(),
                    constraints,
                    guards,
                    direction: Direction::Exclusion,
                    domains: Vec::new(),
                    values: Vec::new(),
                    permutation: None,
                    scale: None,
                });
                live = next_live;
            }
            Authority::ScaleBand { root, request } => {
                let evidence = scale::check(cas, question, root, request, budget)?;
                let premise = scale::premise(cas, root, request, budget)?;
                let next_live = live
                    .saturating_add(evidence.retained_bytes())
                    .saturating_add(premise.capacity() as u64)
                    .saturating_add(
                        (question
                            .variables
                            .len()
                            .saturating_add(question.constraints.len())
                            as u64)
                            .saturating_mul(size_of::<u32>() as u64),
                    );
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                budget.work(4, AT)?;
                let mut variables = Vec::new();
                let mut constraints = Vec::new();
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for index in 0..question.variables.len() {
                    visit(budget)?;
                    variables.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                for index in 0..question.constraints.len() {
                    visit(budget)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                leaves.push(Leaf {
                    recipe: Recipe::ScaleBand,
                    premise,
                    variables,
                    parameter_map: Vec::new(),
                    constraints,
                    guards: Vec::new(),
                    direction: Direction::Projection,
                    domains: Vec::new(),
                    values: Vec::new(),
                    permutation: None,
                    scale: Some(Box::new(evidence)),
                });
                live = next_live;
            }
            Authority::ScaleInterval { source, request } => {
                let evidence = scale::check_interval(cas, question, source, request, budget)?;
                let premise = scale::interval_premise(cas, source, request, budget)?;
                let next_live = live
                    .saturating_add(evidence.retained_bytes())
                    .saturating_add(premise.capacity() as u64)
                    .saturating_add(
                        (question
                            .variables
                            .len()
                            .saturating_add(question.constraints.len())
                            as u64)
                            .saturating_mul(size_of::<u32>() as u64),
                    );
                budget.check(BudgetKind::StagedPayloadBytes, next_live, AT)?;
                budget.work(4, AT)?;
                let mut variables = Vec::new();
                let mut constraints = Vec::new();
                variables
                    .try_reserve_exact(question.variables.len())
                    .map_err(|_| Fault::allocation(AT))?;
                constraints
                    .try_reserve_exact(question.constraints.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for index in 0..question.variables.len() {
                    visit(budget)?;
                    variables.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                for index in 0..question.constraints.len() {
                    visit(budget)?;
                    constraints.push(u32::try_from(index).map_err(|_| invalid())?);
                }
                leaves.push(Leaf {
                    recipe: Recipe::ScaleInterval,
                    premise,
                    variables,
                    parameter_map: Vec::new(),
                    constraints,
                    guards: Vec::new(),
                    direction: Direction::Projection,
                    domains: Vec::new(),
                    values: Vec::new(),
                    permutation: None,
                    scale: Some(Box::new(evidence)),
                });
                live = next_live;
            }
        }
    }
    Ok(leaves)
}

/// Replay one claimed implication from the complete expected original and checked children.
pub(crate) fn checked_relation(
    cas: &Cas,
    question: &original::Question,
    authorities: &[Authority<'_>],
    nodes: &[Form],
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Relation, Fault> {
    original::authenticate(cas, question, budget)?;
    let leaves = checked_leaves(cas, question, authorities, budget)?;
    for form in nodes {
        visit(budget)?;
        match form {
            Form::Restriction { guard, .. } => {
                original::predicate_support(cas, question, guard.predicate, budget)?;
            }
            Form::Join {
                residuals,
                direction: Direction::ParameterToOriginal | Direction::ReverseRecovery,
                ..
            } => {
                for predicate in residuals {
                    original::predicate_support(cas, question, *predicate, budget)?;
                }
            }
            _ => {}
        }
    }
    let variables = u32::try_from(question.variables.len()).map_err(|_| invalid())?;
    let constraints = u32::try_from(question.constraints.len()).map_err(|_| invalid())?;
    let predicates = u32::try_from(question.predicates.len()).map_err(|_| invalid())?;
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    let root_region = cas.handle(context.admissible);
    replay_relation_with_root(
        variables,
        constraints,
        predicates,
        Some((&question.variables, &root_region)),
        &leaves,
        nodes,
        max_expansion,
        budget,
    )
}

#[cfg(test)]
fn check(
    cas: &Cas,
    question: &original::Question,
    authorities: &[Authority<'_>],
    nodes: &[Form],
    max_expansion: u64,
    budget: &mut Budget,
) -> Result<Direction, Fault> {
    checked_relation(cas, question, authorities, nodes, max_expansion, budget)
        .map(|relation| relation.direction)
}

#[cfg(test)]
mod tests;
