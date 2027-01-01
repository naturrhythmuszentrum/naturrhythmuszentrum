// SPDX-License-Identifier: AGPL-3.0-only
//! Independently derived domain obligations and explicit hypothesis provenance.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{LogicalId, State, Vertex, size};
use crate::model::{Operator, PredicateKind};
use crate::number::Rational;
use crate::rule_check::{BorrowedTerm, TermReader};

/// The domain atoms required by the executable identity vocabulary.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum GuardKind {
    /// The exact original subexpression has a value.
    Defined,
    /// Its value exists and differs from zero.
    NonZero,
}

impl GuardKind {
    /// Map to ordinary condition syntax without claiming truth.
    pub(crate) const fn predicate(self) -> PredicateKind {
        match self {
            Self::Defined => PredicateKind::Defined,
            Self::NonZero => PredicateKind::NonZero,
        }
    }
}

/// One graph-scoped condition reconstructed by the kernel.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct Obligation<N = LogicalId> {
    /// Exact predicate semantics.
    pub(crate) kind: GuardKind,
    /// Expression, including its checked scope signature.
    pub(crate) term: N,
}

/// Mathematical status; assumptions never masquerade as unconditional facts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConditionStatus {
    /// A closed mathematical fact was checked.
    Proven,
    /// Explicit context hypotheses were used.
    Assumed,
    /// A false condition was established.
    Refuted,
    /// The bounded checker cannot discharge it.
    Unknown,
}

/// Evidence retained by a condition derivation.
#[derive(Clone, Debug)]
pub(crate) struct Evidence<F = LogicalId> {
    /// None means unknown; false is a refutation.
    pub(crate) truth: Option<bool>,
    /// Explicit context keys used, in canonical order.
    pub(crate) hypotheses: BTreeSet<String>,
    /// Exact introducing local frames and their one-based predicate slots.
    pub(crate) qualified: BTreeSet<(F, u32)>,
}

/// Deterministic registered payload for retained evidence members.
pub(crate) fn evidence_bytes<F>(evidence: &Evidence<F>) -> u64 {
    let node = byte_count(std::mem::size_of::<usize>()).saturating_mul(4);
    let names = evidence
        .hypotheses
        .iter()
        .map(|name| named_bytes(name, node))
        .fold(0, u64::saturating_add);
    let qualified = byte_count(evidence.qualified.len())
        .saturating_mul(node.saturating_add(byte_count(std::mem::size_of::<(F, u32)>())));
    names.saturating_add(qualified)
}

/// Saturate a platform-sized payload count before it enters the byte ledger.
fn byte_count(count: usize) -> u64 {
    u64::try_from(count).unwrap_or(u64::MAX)
}

/// Registered payload of one retained assumption key.
fn named_bytes(name: &str, node: u64) -> u64 {
    node.saturating_add(byte_count(std::mem::size_of::<String>()))
        .saturating_add(byte_count(name.len()))
}

/// A checked reduction borrowed from a supplied condition source.
/// A local source supplies one only for an Unknown nonzero node with at least one
/// residual and no refuted descendant, checked when the cell is appended. Children
/// cite graph nodes without owning them.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Reduction<N = LogicalId, F = LogicalId> {
    /// Requirements visited while reducing this node, excluding its caller's root.
    pub(crate) requirements: BTreeSet<Obligation<N>>,
    /// Reduced predicates still requiring authority.
    pub(crate) residuals: BTreeSet<Obligation<N>>,
    /// Context assumptions used in the reduction.
    pub(crate) hypotheses: BTreeSet<String>,
    /// Local frame evidence used in the reduction.
    pub(crate) qualified: BTreeSet<(F, u32)>,
    /// Checked child closures addressed by their graph-owned node identities.
    pub(crate) children: Vec<N>,
}

/// Deterministic registered payload for a graph-owned reduced closure.
pub(crate) fn reduction_bytes<N, F>(reduction: &Reduction<N, F>) -> u64 {
    let node = byte_count(std::mem::size_of::<usize>()).saturating_mul(4);
    let obligations = byte_count(reduction.requirements.len())
        .saturating_add(byte_count(reduction.residuals.len()))
        .saturating_mul(node.saturating_add(byte_count(std::mem::size_of::<Obligation<N>>())));
    let names = reduction
        .hypotheses
        .iter()
        .map(|name| named_bytes(name, node))
        .fold(0, u64::saturating_add);
    let qualified = byte_count(reduction.qualified.len())
        .saturating_mul(node.saturating_add(byte_count(std::mem::size_of::<(F, u32)>())));
    obligations
        .saturating_add(names)
        .saturating_add(qualified)
        .saturating_add(
            byte_count(reduction.children.len())
                .saturating_mul(byte_count(std::mem::size_of::<N>())),
        )
}

/// Temporary checked reduction borrow, valid only under the source's store guard.
pub(crate) type ReductionResult<'a, N, F> = Result<Option<&'a Reduction<N, F>>, Fault>;

impl<F> Default for Evidence<F> {
    fn default() -> Self {
        Self {
            truth: None,
            hypotheses: BTreeSet::new(),
            qualified: BTreeSet::new(),
        }
    }
}

/// Supply a checked condition outcome for one node without fixing its storage form.
pub(crate) trait ConditionSource: TermReader {
    /// Identity of a qualified local hypothesis frame.
    type Frame: Clone + Ord;

    /// Lend the checked nonzero evidence for one node under the store guard.
    fn nonzero(
        &self,
        node: Self::Node,
        budget: &mut Budget,
    ) -> Result<Cow<'_, Evidence<Self::Frame>>, Fault>;

    /// Lend checked context evidence for a non-nonzero requirement.
    fn assumption(
        &self,
        obligation: Obligation<Self::Node>,
        budget: &mut Budget,
    ) -> Result<Cow<'_, Evidence<Self::Frame>>, Fault>;

    /// Return a checked reduction of an unknown nonzero node, when cached.
    /// A local source must lend one for every reducible Unknown node; otherwise
    /// the reducer descends through the term instead of using its cached outcome.
    fn reduction(
        &self,
        _node: Self::Node,
        _budget: &mut Budget,
    ) -> ReductionResult<'_, Self::Node, Self::Frame> {
        Ok(None)
    }
}

/// Indexed graph evidence for one fixed context.
pub(crate) struct IndexedConditions<'a> {
    /// Existing indexed graph and its checked contexts.
    pub(crate) state: &'a State,
    /// Fixed context for the indexed check.
    pub(crate) context: LogicalId,
}

impl TermReader for IndexedConditions<'_> {
    type Node = LogicalId;

    fn term(
        &self,
        id: LogicalId,
        budget: &mut Budget,
    ) -> Result<BorrowedTerm<'_, LogicalId>, Fault> {
        self.state.term(id, budget)
    }
}

impl ConditionSource for IndexedConditions<'_> {
    type Frame = LogicalId;

    fn nonzero(&self, node: LogicalId, budget: &mut Budget) -> Result<Cow<'_, Evidence>, Fault> {
        nonzero(self.state, self.context, node, budget).map(Cow::Owned)
    }

    fn assumption(
        &self,
        obligation: Obligation,
        budget: &mut Budget,
    ) -> Result<Cow<'_, Evidence>, Fault> {
        assumption(self.state, self.context, obligation, budget).map(Cow::Owned)
    }

    fn reduction(
        &self,
        _node: LogicalId,
        _budget: &mut Budget,
    ) -> ReductionResult<'_, LogicalId, LogicalId> {
        Ok(None)
    }
}

/// A proof's reconstructed hypothesis class.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Conditions<N = LogicalId, F = LogicalId> {
    /// Every primitive requirement, including discharged ones, for checked substitution.
    pub(crate) requirements: BTreeSet<Obligation<N>>,
    /// Visible undischarged domain predicates.
    pub(crate) residuals: BTreeSet<Obligation<N>>,
    /// Context assumptions used by successful derivations.
    pub(crate) hypotheses: BTreeSet<String>,
    /// Local provenance uses the existing qualified-hypothesis model.
    pub(crate) qualified: BTreeSet<(F, u32)>,
}

impl<N, F> Default for Conditions<N, F> {
    fn default() -> Self {
        Self {
            requirements: BTreeSet::new(),
            residuals: BTreeSet::new(),
            hypotheses: BTreeSet::new(),
            qualified: BTreeSet::new(),
        }
    }
}

/// A checked flat delta plus graph-owned reductions that have not been materialized.
/// Its complete flat view is available only through charged materialization.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ConditionClosure<N = LogicalId, F = LogicalId> {
    /// Requirements and evidence already checked without referenced ancestry.
    flat: Conditions<N, F>,
    /// Deduplicated identities of graph-owned reduced residual closures.
    references: BTreeSet<N>,
}

impl<N, F> ConditionClosure<N, F> {
    /// Deterministic registered payload for the closure's owned set members.
    pub(crate) fn retained_bytes(&self) -> u64 {
        let node = byte_count(std::mem::size_of::<usize>()).saturating_mul(4);
        let obligations = byte_count(self.flat.requirements.len())
            .saturating_add(byte_count(self.flat.residuals.len()))
            .saturating_mul(node.saturating_add(byte_count(std::mem::size_of::<Obligation<N>>())));
        let names = self
            .flat
            .hypotheses
            .iter()
            .map(|name| named_bytes(name, node))
            .fold(0, u64::saturating_add);
        let qualified = byte_count(self.flat.qualified.len())
            .saturating_mul(node.saturating_add(byte_count(std::mem::size_of::<(F, u32)>())));
        let references = byte_count(self.references.len())
            .saturating_mul(node.saturating_add(byte_count(std::mem::size_of::<N>())));
        obligations
            .saturating_add(names)
            .saturating_add(qualified)
            .saturating_add(references)
    }
}

impl<N, F> Default for ConditionClosure<N, F> {
    fn default() -> Self {
        Self {
            flat: Conditions::default(),
            references: BTreeSet::new(),
        }
    }
}

/// Location shared by condition derivation failures.
const AT: Location = Location::new("proof conditions");

/// Bound set operations before allocating or comparing keys.
fn charge(count: usize, budget: &mut Budget) -> Result<(), Fault> {
    let count = size(count, AT)?
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::ConditionAtoms, AT))?;
    budget.check(BudgetKind::ConditionAtoms, count, AT)?;
    let work = count
        .checked_mul(
            budget
                .limits()
                .name_bytes
                .checked_add(32)
                .ok_or_else(|| Fault::capacity(BudgetKind::ConditionSteps, AT))?,
        )
        .ok_or_else(|| Fault::capacity(BudgetKind::ConditionSteps, AT))?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        work.checked_mul(8)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?,
        AT,
    )?;
    budget.condition(work, AT)
}

impl<N: Clone + Ord, F: Clone + Ord> Conditions<N, F> {
    /// Only a checked premise with no remaining guard can supply totality.
    pub(crate) fn settles(
        &self,
        guard: &Obligation<N>,
        budget: &mut Budget,
    ) -> Result<bool, Fault> {
        charge(self.requirements.len(), budget)?;
        Ok(self.requirements.contains(guard) && !self.residuals.contains(guard))
    }

    /// Record totality after the unary checker validated the operand and its guard.
    pub(crate) fn retain_total(&mut self, term: N, budget: &mut Budget) -> Result<(), Fault> {
        charge(self.requirements.len(), budget)?;
        self.requirements.insert(Obligation {
            kind: GuardKind::Defined,
            term,
        });
        Ok(())
    }

    /// Preserve every premise's conditions during proof composition.
    pub(crate) fn extend(&mut self, other: &Self, budget: &mut Budget) -> Result<(), Fault> {
        for requirement in &other.requirements {
            charge(self.requirements.len(), budget)?;
            self.requirements.insert(requirement.clone());
        }
        for residual in &other.residuals {
            charge(self.residuals.len(), budget)?;
            self.residuals.insert(residual.clone());
        }
        for key in &other.hypotheses {
            charge(self.hypotheses.len(), budget)?;
            self.hypotheses.insert(key.clone());
        }
        for reference in &other.qualified {
            charge(self.qualified.len(), budget)?;
            self.qualified.insert(reference.clone());
        }
        Ok(())
    }

    /// Derive the complete domain of one endpoint, retaining opaque scoped predicates.
    pub(crate) fn endpoint_with<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        root: N,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        self.endpoint_impl(source, root, &|_, _| Ok(false), None, budget)
    }

    /// Walk endpoints while recording cached reductions only for a closure owner.
    pub(crate) fn endpoint_impl<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        root: N,
        settled: &impl Fn(&Obligation<N>, &mut Budget) -> Result<bool, Fault>,
        mut references: Option<&mut BTreeSet<N>>,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            let mut visited = BTreeSet::new();
            let mut pending = vec![root];
            while let Some(id) = pending.pop() {
                budget.condition_lazy(
                    || {
                        size(visited.len(), AT)?
                            .checked_add(1)
                            .ok_or_else(|| Fault::capacity(BudgetKind::ConditionSteps, AT))
                    },
                    AT,
                )?;
                if !visited.insert(id.clone()) {
                    continue;
                }
                let term = source.term(id.clone(), budget)?;
                pending
                    .try_reserve(term.operands.len())
                    .map_err(|_| Fault::allocation(AT))?;
                pending.extend(term.operands.iter().rev().cloned());
                self.endpoint_layer_with(
                    source,
                    id,
                    &term,
                    settled,
                    references.as_deref_mut(),
                    budget,
                )?;
            }
            Ok(())
        })
    }

    /// Check only a new expression layer; callers retain their children's closures.
    fn endpoint_layer_with<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        id: N,
        term: &BorrowedTerm<'_, N>,
        settled: &impl Fn(&Obligation<N>, &mut Budget) -> Result<bool, Fault>,
        references: Option<&mut BTreeSet<N>>,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let required = match term.operator {
            Operator::Rational(value) => {
                value.check(budget, AT)?;
                None
            }
            Operator::IntegerPower(exponent) if *exponent <= 0 => Some(Obligation {
                kind: GuardKind::NonZero,
                term: term
                    .operands
                    .first()
                    .cloned()
                    .ok_or_else(|| Fault::invalid(InvalidCode::Rule, AT))?,
            }),
            Operator::Free(_)
            | Operator::Bound { .. }
            | Operator::Constant(_)
            | Operator::Neg
            | Operator::Add
            | Operator::Sub
            | Operator::Mul
            | Operator::Matrix { .. }
            | Operator::MatrixMultiply
            | Operator::MatrixMap(crate::model::MatrixOperation::Determinant)
            | Operator::Select(_)
            | Operator::AffineReading(_)
            | Operator::IntegerPower(_) => None,
            Operator::Div => Some(Obligation {
                kind: GuardKind::NonZero,
                term: term
                    .operands
                    .get(1)
                    .cloned()
                    .ok_or_else(|| Fault::invalid(InvalidCode::Rule, AT))?,
            }),
            _ => Some(Obligation {
                kind: GuardKind::Defined,
                term: id,
            }),
        };
        if let Some(required) = required {
            // The positive projection settles the exact reciprocal before
            // factor reduction. Only unary steps consult checked derivatives
            // here, avoiding extra premise scans on unrelated scalar rules.
            if required.kind == GuardKind::NonZero && settled(&required, budget)? {
                charge(self.requirements.len(), budget)?;
                self.requirements.insert(required);
                return Ok(());
            }
            let chain = matches!(
                term.operator,
                Operator::Call(_)
                    | Operator::Derivative(_)
                    | Operator::Sine
                    | Operator::Cosine
                    | Operator::Exponential
                    | Operator::NaturalLog
                    | Operator::Sigmoid
                    | Operator::Tanh
            ) && settled(&required, budget)?;
            self.require_impl(source, required, chain, references, budget)?;
        }
        Ok(())
    }

    /// Turn only an unknown fact into a residual; a refutation blocks the proof.
    pub(crate) fn require_with<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        obligation: Obligation<N>,
        budget: &mut Budget,
    ) -> Result<ConditionStatus, Fault> {
        self.require_impl(source, obligation, false, None, budget)
    }

    /// Decide a requirement while an optional closure owner retains cited nodes.
    fn require_impl<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        obligation: Obligation<N>,
        chain_endpoint: bool,
        mut references: Option<&mut BTreeSet<N>>,
        budget: &mut Budget,
    ) -> Result<ConditionStatus, Fault> {
        let mut pending = vec![obligation];
        let mut visited = BTreeSet::new();
        let mut status = ConditionStatus::Proven;
        while let Some(required) = pending.pop() {
            charge(visited.len(), budget)?;
            if !visited.insert(required.clone()) {
                continue;
            }
            charge(self.requirements.len(), budget)?;
            let inherited = !self.requirements.insert(required.clone());
            if chain_endpoint && inherited && required.kind == GuardKind::Defined {
                charge(self.residuals.len(), budget)?;
                if !self.residuals.contains(&required) {
                    continue;
                }
            }
            let evidence = if required.kind == GuardKind::NonZero {
                source.nonzero(required.term.clone(), budget)?
            } else {
                source.assumption(required.clone(), budget)?
            };
            match evidence.truth {
                Some(false) => return Err(Fault::invalid(InvalidCode::RefutedDomain, AT)),
                None => {
                    if required.kind == GuardKind::NonZero {
                        if let Some(reduction) = source.reduction(required.term.clone(), budget)? {
                            let term = source.term(required.term.clone(), budget)?;
                            if !matches!(
                                term.operator,
                                Operator::Neg
                                    | Operator::Mul
                                    | Operator::Div
                                    | Operator::IntegerPower(_)
                            ) {
                                return Err(Fault::invalid(InvalidCode::Rule, AT));
                            }
                            if reduction.residuals.is_empty() {
                                return Err(Fault::invalid(InvalidCode::Rule, AT));
                            }
                            let Some(refs) = references.as_deref_mut() else {
                                return Err(Fault::invalid(InvalidCode::Rule, AT));
                            };
                            charge(refs.len(), budget)?;
                            refs.insert(required.term);
                            status = ConditionStatus::Unknown;
                            continue;
                        }
                        let term = source.term(required.term.clone(), budget)?;
                        if matches!(
                            term.operator,
                            Operator::Neg
                                | Operator::Mul
                                | Operator::Div
                                | Operator::IntegerPower(_)
                        ) {
                            pending
                                .try_reserve(term.operands.len())
                                .map_err(|_| Fault::allocation(AT))?;
                            pending.extend(term.operands.iter().rev().map(|term| Obligation {
                                kind: GuardKind::NonZero,
                                term: term.clone(),
                            }));
                            continue;
                        }
                    }
                    charge(self.residuals.len(), budget)?;
                    self.residuals.insert(required);
                    status = ConditionStatus::Unknown;
                }
                Some(true) => {
                    if (!evidence.hypotheses.is_empty() || !evidence.qualified.is_empty())
                        && status != ConditionStatus::Unknown
                    {
                        status = ConditionStatus::Assumed;
                    }
                    for key in &evidence.hypotheses {
                        charge(self.hypotheses.len(), budget)?;
                        self.hypotheses.insert(key.clone());
                    }
                    for reference in &evidence.qualified {
                        charge(self.qualified.len(), budget)?;
                        self.qualified.insert(reference.clone());
                    }
                }
            }
        }
        Ok(status)
    }
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the full-walk parity entry is test-only")
)]
impl<N: Clone + Ord, F: Clone + Ord> ConditionClosure<N, F> {
    /// Retain another closure's flat delta and cited nodes with charged deduplication.
    pub(crate) fn extend(&mut self, other: &Self, budget: &mut Budget) -> Result<(), Fault> {
        self.flat.extend(&other.flat, budget)?;
        for node in &other.references {
            charge(self.references.len(), budget)?;
            self.references.insert(node.clone());
        }
        Ok(())
    }

    /// Walk a complete endpoint for parity with the indexed checker.
    /// Local append checks a fresh one-layer delta through `layer_with`.
    pub(crate) fn endpoint_with<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        root: N,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        self.flat.endpoint_impl(
            source,
            root,
            &|_, _| Ok(false),
            Some(&mut self.references),
            budget,
        )
    }

    /// Check one new expression layer while child closures stay in their own cells.
    pub(crate) fn layer_with<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        id: N,
        term: &BorrowedTerm<'_, N>,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        self.flat.endpoint_layer_with(
            source,
            id,
            term,
            &|_, _| Ok(false),
            Some(&mut self.references),
            budget,
        )
    }

    /// Decide a requirement while keeping cached reductions as graph node references.
    pub(crate) fn require_with<S: ConditionSource<Node = N, Frame = F>>(
        &mut self,
        source: &S,
        obligation: Obligation<N>,
        budget: &mut Budget,
    ) -> Result<ConditionStatus, Fault> {
        self.flat.require_impl(
            source,
            obligation,
            false,
            Some(&mut self.references),
            budget,
        )
    }

    /// Construct the only complete flat view, charging each distinct referenced node.
    pub(crate) fn materialized<S: ConditionSource<Node = N, Frame = F>>(
        &self,
        source: &S,
        budget: &mut Budget,
    ) -> Result<Conditions<N, F>, Fault> {
        let mut result = Conditions::default();
        result.extend(&self.flat, budget)?;
        let mut pending = Vec::new();
        pending
            .try_reserve_exact(self.references.len())
            .map_err(|_| Fault::allocation(AT))?;
        pending.extend(self.references.iter().cloned());
        let mut visited = BTreeSet::new();
        while let Some(node) = pending.pop() {
            charge(visited.len(), budget)?;
            if !visited.insert(node.clone()) {
                continue;
            }
            let reduction = source
                .reduction(node, budget)?
                .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?;
            if reduction.residuals.is_empty() {
                return Err(Fault::invalid(InvalidCode::Rule, AT));
            }
            for requirement in &reduction.requirements {
                charge(result.requirements.len(), budget)?;
                result.requirements.insert(requirement.clone());
            }
            for residual in &reduction.residuals {
                charge(result.residuals.len(), budget)?;
                result.residuals.insert(residual.clone());
            }
            for key in &reduction.hypotheses {
                charge(result.hypotheses.len(), budget)?;
                result.hypotheses.insert(key.clone());
            }
            for reference in &reduction.qualified {
                charge(result.qualified.len(), budget)?;
                result.qualified.insert(reference.clone());
            }
            pending
                .try_reserve(reduction.children.len())
                .map_err(|_| Fault::allocation(AT))?;
            pending.extend(reduction.children.iter().cloned());
        }
        Ok(result)
    }
}

impl Conditions {
    /// Compute indexed endpoint outcomes through the shared reducer.
    pub(crate) fn endpoint(
        &mut self,
        state: &State,
        context: LogicalId,
        root: LogicalId,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        self.endpoint_with(&IndexedConditions { state, context }, root, budget)
    }

    /// Compute indexed requirement evidence before the shared decision logic.
    pub(crate) fn require(
        &mut self,
        state: &State,
        context: LogicalId,
        obligation: Obligation,
        budget: &mut Budget,
    ) -> Result<ConditionStatus, Fault> {
        self.require_with(&IndexedConditions { state, context }, obligation, budget)
    }
}

/// Find exact assumptions, conjunction projections and positivity implications.
fn assumption(
    state: &State,
    context: LogicalId,
    obligation: Obligation,
    budget: &mut Budget,
) -> Result<Evidence, Fault> {
    for (key, id) in &state.context(context, budget)?.assumptions {
        let Vertex::Condition(condition) = state.node(*id, budget)? else {
            return Err(Fault::invalid(InvalidCode::Reference, AT));
        };
        if obligation.kind == GuardKind::Defined
            && condition.kind == PredicateKind::Differentiable
            && crate::opaque::defined(state, context, condition, obligation.term, budget)?
        {
            charge(0, budget)?;
            return Ok(Evidence {
                truth: Some(true),
                hypotheses: BTreeSet::from([key.clone()]),
                qualified: BTreeSet::new(),
            });
        }
        let mut pending = vec![(&condition.kind, condition.arguments.as_slice(), false)];
        while let Some((kind, arguments, negative)) = pending.pop() {
            budget.condition(1, AT)?;
            if *kind == PredicateKind::And && !negative {
                pending
                    .try_reserve(arguments.len())
                    .map_err(|_| Fault::allocation(AT))?;
                for argument in arguments.iter().rev() {
                    let term = state.expression(*argument, budget)?;
                    if let Operator::Predicate(kind) = &term.operator {
                        pending.push((kind, &term.operands, false));
                    }
                }
            } else if *kind == PredicateKind::Not {
                if let Some(id) = arguments.first() {
                    let term = state.expression(*id, budget)?;
                    if let Operator::Predicate(kind) = &term.operator {
                        pending.push((kind, &term.operands, !negative));
                    }
                }
            } else if arguments == [obligation.term]
                && (*kind == obligation.kind.predicate()
                    || (!negative
                        && obligation.kind == GuardKind::NonZero
                        && *kind == PredicateKind::Positive))
            {
                charge(0, budget)?;
                return Ok(Evidence {
                    truth: Some(!negative),
                    hypotheses: BTreeSet::from([key.clone()]),
                    qualified: BTreeSet::new(),
                });
            }
        }
    }
    local_assumption(state, context, obligation, budget)
}

/// Only an exact retained predicate in the current ancestry supplies local authority.
fn local_assumption(
    state: &State,
    context: LogicalId,
    obligation: Obligation,
    budget: &mut Budget,
) -> Result<Evidence, Fault> {
    let header = state.context(context, budget)?.header_id;
    let mut current = context;
    while let Some(parent) = state.context(current, budget)?.parent {
        budget.condition(1, AT)?;
        let frame = state.context(current, budget)?;
        budget.check(BudgetKind::HypothesisDepth, frame.depth, AT)?;
        for (index, (_, id)) in frame.frame.iter().enumerate() {
            budget.condition(1, AT)?;
            let Vertex::Condition(predicate) = state.node(*id, budget)? else {
                return Err(Fault::invalid(InvalidCode::Reference, AT));
            };
            if predicate.header == header
                && predicate.kind == obligation.kind.predicate()
                && predicate.arguments == [obligation.term]
            {
                let slot = u32::try_from(index)
                    .ok()
                    .and_then(|slot| slot.checked_add(1))
                    .ok_or_else(|| Fault::capacity(BudgetKind::ConditionAtoms, AT))?;
                charge(0, budget)?;
                return Ok(Evidence {
                    truth: Some(true),
                    hypotheses: BTreeSet::new(),
                    qualified: BTreeSet::from([(current, slot)]),
                });
            }
        }
        current = parent;
    }
    Ok(Evidence::default())
}

/// Reconstruct nonzero facts on an explicit postorder stack.
fn nonzero(
    state: &State,
    context: LogicalId,
    root: LogicalId,
    budget: &mut Budget,
) -> Result<Evidence, Fault> {
    let mut facts = BTreeMap::new();
    let mut numbers = BTreeMap::new();
    let mut retained = 0_u64;
    let mut pending = vec![(root, false)];
    while let Some((id, expanded)) = pending.pop() {
        budget.condition_lazy(
            || {
                size(facts.len(), AT)?
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::ConditionSteps, AT))
            },
            AT,
        )?;
        if facts.contains_key(&id) {
            continue;
        }
        let term = state.expression(id, budget)?;
        if !expanded {
            pending
                .try_reserve(
                    term.operands
                        .len()
                        .checked_add(1)
                        .ok_or_else(|| Fault::capacity(BudgetKind::Vertices, AT))?,
                )
                .map_err(|_| Fault::allocation(AT))?;
            pending.push((id, true));
            pending.extend(term.operands.iter().rev().map(|child| (*child, false)));
            continue;
        }
        let numerical = numerical_value(&term.operator, &term.operands, &numbers, budget)?;
        let intrinsic = if let Some(value) = numerical {
            let evidence = Evidence {
                truth: Some(!value.is_zero()),
                hypotheses: BTreeSet::new(),
                qualified: BTreeSet::new(),
            };
            let (numerator, denominator) = value.component_bits();
            retained = retained
                .checked_add(numerator)
                .and_then(|n| n.checked_add(denominator))
                .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
            budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
            numbers.insert(id, value);
            evidence
        } else {
            intrinsic_nonzero(&term.operator, &term.operands, &facts, budget)?
        };
        let result = if intrinsic.truth.is_some() {
            intrinsic
        } else {
            assumption(
                state,
                context,
                Obligation {
                    kind: GuardKind::NonZero,
                    term: id,
                },
                budget,
            )?
        };
        let bytes = size(
            result
                .hypotheses
                .len()
                .saturating_add(result.qualified.len()),
            AT,
        )?
        .checked_mul(budget.limits().name_bytes)
        .and_then(|n| n.checked_add(256))
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        retained = retained
            .checked_add(bytes)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
        budget.work(bytes, AT)?;
        facts.insert(id, result);
    }
    facts
        .remove(&root)
        .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))
}

/// Recompute a fully rational subexpression; symbolic constants and variables remain opaque.
pub(crate) fn numerical_value<N: Ord>(
    operator: &Operator,
    operands: &[N],
    numbers: &BTreeMap<N, Rational>,
    budget: &mut Budget,
) -> Result<Option<Rational>, Fault> {
    if let Operator::Rational(value) = operator {
        value.check(budget, AT)?;
        let (numerator, denominator) = value.component_bits();
        budget.work_lazy(
            || {
                numerator
                    .checked_add(denominator)
                    .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
            },
            AT,
        )?;
        return Ok(Some(value.clone()));
    }
    let Some(first) = operands.first().and_then(|id| numbers.get(id)) else {
        return Ok(None);
    };
    let result = match operator {
        Operator::Neg => first.negated(budget),
        Operator::IntegerPower(exponent) => first.pow(*exponent, budget),
        Operator::Add | Operator::Sub | Operator::Mul | Operator::Div => {
            let Some(second) = operands.get(1).and_then(|id| numbers.get(id)) else {
                return Ok(None);
            };
            match operator {
                Operator::Add => first.add(second, budget),
                Operator::Sub => first.sub(second, budget),
                Operator::Mul => first.mul(second, budget),
                Operator::Div => first.div(second, budget),
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    result.map(Some).map_err(|fault| {
        if matches!(
            fault.kind,
            crate::error::FaultKind::Invalid(
                InvalidCode::ZeroDenominator | InvalidCode::UndefinedPower
            )
        ) {
            Fault::invalid(InvalidCode::RefutedDomain, AT)
        } else {
            fault
        }
    })
}

/// Closed nonzero rules; unknown operations remain unknown.
pub(crate) fn intrinsic_nonzero<N: Ord, F: Clone + Ord>(
    operator: &Operator,
    operands: &[N],
    facts: &BTreeMap<N, Evidence<F>>,
    budget: &mut Budget,
) -> Result<Evidence<F>, Fault> {
    let child = |position: usize| {
        operands
            .get(position)
            .and_then(|id| facts.get(id))
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))
    };
    let mut result = Evidence::default();
    match operator {
        Operator::Rational(value) => {
            value.check(budget, AT)?;
            result.truth = Some(!value.is_zero());
        }
        Operator::Constant(_) => result.truth = Some(true),
        Operator::Neg | Operator::IntegerPower(_) => {
            let base = child(0)?;
            if base.truth == Some(true) {
                if !base.qualified.is_empty() {
                    charge(base.qualified.len(), budget)?;
                }
                result = base.clone();
            } else if matches!(operator, Operator::Neg | Operator::IntegerPower(1..)) {
                result.truth = base.truth;
            }
        }
        Operator::Mul | Operator::Div => {
            let a = child(0)?;
            let b = child(1)?;
            if a.truth == Some(true) && b.truth == Some(true) {
                result.truth = Some(true);
                for key in a.hypotheses.iter().chain(&b.hypotheses) {
                    charge(result.hypotheses.len(), budget)?;
                    result.hypotheses.insert(key.clone());
                }
                for reference in a.qualified.iter().chain(&b.qualified) {
                    charge(result.qualified.len(), budget)?;
                    result.qualified.insert(reference.clone());
                }
            } else if a.truth == Some(false)
                || (matches!(operator, Operator::Mul) && b.truth == Some(false))
            {
                result.truth = Some(false);
            }
        }
        _ => {}
    }
    Ok(result)
}
