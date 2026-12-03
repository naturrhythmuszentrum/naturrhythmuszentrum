// SPDX-License-Identifier: AGPL-3.0-only
//! Finite component identities use exact regional premises and existing selection constraints.

use super::super::proof::{AT, invalid};
use super::super::value::Value;
use super::{Components, Parts};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::error::Fault;
use crate::graph::LogicalId;
use crate::model::PredicateKind;
use crate::proof_model::{DomainContract, Statement};
use crate::solving::SolveStatement;
use crate::solving::coefficients::forms::Form;
use crate::solving::coefficients::proof::fault;
use crate::solving::coefficients::storage::{reserve, vector};

/// A completed visit is reusable only at the evidence state in which it began.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Stamp([usize; 5]);

/// A completed original node with the evidence version at entry.
#[derive(Clone, Copy)]
struct Completed {
    /// Original graph identity.
    id: LogicalId,
    /// Evidence version captured before expansion.
    stamp: Stamp,
}

/// A scheduled original visit or its completion marker.
#[derive(Clone, Copy)]
enum WalkVisit {
    /// Examine one original identity at the current evidence version.
    Enter(LogicalId),
    /// Publish completion after all ordered children finish.
    Finish(Completed),
}

/// Request-local completed rows and the ordered pending stack.
struct Walk {
    /// One call fixes the interpretation and remaining Depth for every completed row.
    remaining: u64,
    /// Guard traversal retains its predicate memo until the guard walk finishes.
    peer_bytes: u64,
    /// Completed rows stay in `LogicalId` key order.
    completed: Vec<Completed>,
    /// Original visits and their completion markers.
    pending: Vec<WalkVisit>,
    /// The backing remains live after a slot is popped.
    pending_slots: usize,
}

impl Walk {
    /// Start a walk at the fixed remaining depth of its caller.
    const fn new(remaining: u64) -> Self {
        Self {
            remaining,
            peer_bytes: 0,
            completed: Vec::new(),
            pending: Vec::new(),
            pending_slots: 0,
        }
    }

    /// Charge and schedule one original root.
    fn seed(&mut self, root: LogicalId, budget: &mut Budget) -> Result<(), Fault> {
        budget.work(1, AT)?;
        self.push(WalkVisit::Enter(root), budget)
    }

    /// Project the retained row and pending-slot backing.
    fn own_bytes_for(rows: usize, slots: usize) -> Result<u64, Fault> {
        let row_bytes = crate::graph::size(rows, AT)?
            .checked_mul(crate::graph::size(std::mem::size_of::<Completed>(), AT)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let slot_bytes = crate::graph::size(slots, AT)?
            .checked_mul(crate::graph::size(std::mem::size_of::<WalkVisit>(), AT)?)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        row_bytes
            .checked_add(slot_bytes)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
    }

    /// Project this walk's retained backing at its current high-water mark.
    fn own_bytes(&self) -> Result<u64, Fault> {
        Self::own_bytes_for(self.completed.len(), self.pending_slots)
    }

    /// Include the other live walk's backing when checking a new reservation.
    fn bytes(&self, rows: usize, slots: usize) -> Result<u64, Fault> {
        Self::own_bytes_for(rows, slots)?
            .checked_add(self.peer_bytes)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))
    }

    /// Reserve one pending slot before publishing its visit.
    fn push(&mut self, visit: WalkVisit, budget: &Budget) -> Result<(), Fault> {
        let slots = self
            .pending
            .len()
            .checked_add(1)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        let slots = slots.max(self.pending_slots);
        budget.check(
            BudgetKind::StagedPayloadBytes,
            self.bytes(self.completed.len(), slots)?,
            AT,
        )?;
        self.pending
            .try_reserve_exact(1)
            .map_err(|_| Fault::allocation(AT))?;
        self.pending.push(visit);
        self.pending_slots = slots;
        Ok(())
    }

    /// Insert or update a completed row in original identity order.
    fn complete(&mut self, row: Completed, budget: &Budget) -> Result<(), Fault> {
        match self
            .completed
            .binary_search_by_key(&row.id, |entry| entry.id)
        {
            Ok(position) => self.completed[position] = row,
            Err(position) => {
                let rows = self
                    .completed
                    .len()
                    .checked_add(1)
                    .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
                budget.check(
                    BudgetKind::StagedPayloadBytes,
                    self.bytes(rows, self.pending_slots)?,
                    AT,
                )?;
                self.completed
                    .try_reserve_exact(1)
                    .map_err(|_| Fault::allocation(AT))?;
                self.completed.insert(position, row);
            }
        }
        Ok(())
    }

    /// Reuse only a completed row from the same evidence version.
    fn reusable(&self, id: LogicalId, stamp: Stamp) -> bool {
        self.completed
            .binary_search_by_key(&id, |entry| entry.id)
            .is_ok_and(|position| self.completed[position].stamp == stamp)
    }
}

impl Components<'_, '_> {
    /// Capture every component inventory read by a later evidence interpretation.
    const fn stamp(&self) -> Stamp {
        Stamp([
            self.equations.len(),
            self.nonzero.len(),
            self.positive.len(),
            self.atoms.len(),
            self.selections.len(),
        ])
    }

    /// Charge one lookup and return an expansion only for a changed state.
    fn enter(
        &self,
        walk: &Walk,
        id: LogicalId,
        budget: &mut Budget,
    ) -> Result<Option<Completed>, Fault> {
        budget.work(3, AT)?;
        let stamp = self.stamp();
        let remaining = budget.limits().depth.saturating_sub(self.depth);
        if walk.remaining == remaining && walk.reusable(id, stamp) {
            return Ok(None);
        }
        budget.work(1, AT)?;
        Ok(Some(Completed { id, stamp }))
    }
}

impl Components<'_, '_> {
    /// Import each explicitly referenced exact regional fact once for the whole component interpretation.
    pub(crate) fn premises(&mut self, slots: &[u32], budget: &mut Budget) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            for slot in slots {
                budget.work(crate::graph::size(self.imported.len(), AT)?.max(1), AT)?;
                if self.imported.contains(slot) {
                    continue;
                }
                let premise = super::super::proof::premise(self.evaluation.premises, *slot)?;
                reserve(&mut self.imported, 1, budget)?;
                self.imported.push(*slot);
                if let Some(subject) = super::super::exclusion::subject(
                    self.evaluation.cas,
                    self.evaluation.region,
                    &premise.judgment.statement,
                    budget,
                )? {
                    self.empty_leaves = true;
                    self.import_empty(subject, budget)?;
                }
                match &premise.judgment.statement {
                    Statement::Solve(statement) => match statement.as_ref() {
                        SolveStatement::RealValues(fact)
                            if &fact.region == self.evaluation.region =>
                        {
                            for handle in &fact.values {
                                let parts = self.expression(handle.logical_id(), &[], budget)?;
                                reserve(&mut self.equations, 1, budget)?;
                                self.equations.push(parts.imaginary.numerator);
                            }
                        }
                        SolveStatement::CoefficientEquality(fact)
                            if &fact.region == self.evaluation.region
                                && fact.left.logical_id().kind
                                    == crate::graph::VertexKind::Expression
                                && fact.right.logical_id().kind
                                    == crate::graph::VertexKind::Expression =>
                        {
                            self.endpoints(
                                fact.left.logical_id(),
                                fact.right.logical_id(),
                                &[],
                                budget,
                            )?;
                        }
                        _ => {}
                    },
                    Statement::Equality {
                        left,
                        right,
                        domain,
                        domain_contract: DomainContract::DefinedAndEqual,
                    } if domain == self.evaluation.region => {
                        self.endpoints(left.logical_id(), right.logical_id(), &[], budget)?;
                    }
                    Statement::PredicateFact { predicate, region }
                        if region == self.evaluation.region =>
                    {
                        if matches!(
                            super::super::evidence::predicate(
                                self.evaluation.cas,
                                predicate.logical_id(),
                                budget,
                            )?,
                            (PredicateKind::Positive | PredicateKind::NonZero, [_])
                        ) {
                            self.empty_leaves = self
                                .evaluation
                                .cas
                                .state
                                .region(self.evaluation.region.logical_id(), budget)?
                                .lies_over
                                .is_some();
                        }
                        self.record_predicate(predicate.logical_id(), &[], budget)?;
                    }
                    _ => {}
                }
            }
            Ok(())
        })
    }

    /// Reuse an identical defined fact or interpret one independently checked empty zero set.
    fn import_empty(&mut self, subject: LogicalId, budget: &mut Budget) -> Result<(), Fault> {
        budget.work(crate::graph::size(self.nonzero.len(), AT)?, AT)?;
        if self
            .nonzero
            .iter()
            .any(|(source, _)| *source == Some(subject))
        {
            return Ok(());
        }
        let parts = self.expression(subject, &[], budget)?;
        self.zero(&parts.imaginary, budget)?;
        reserve(&mut self.nonzero, 1, budget)?;
        self.nonzero.push((Some(subject), parts.real));
        Ok(())
    }

    /// True guards retain their exact region ancestry; unrelated strata contribute no facts.
    pub(crate) fn guards(&mut self, budget: &mut Budget) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            let remaining = budget.limits().depth.saturating_sub(self.depth);
            let mut walk = Walk::new(remaining);
            let mut predicates = Walk::new(remaining);
            walk.seed(self.evaluation.region.logical_id(), budget)?;
            while let Some(visit) = walk.pending.pop() {
                let id = match visit {
                    WalkVisit::Enter(id) => id,
                    WalkVisit::Finish(row) => {
                        walk.complete(row, budget)?;
                        continue;
                    }
                };
                let Some(row) = self.enter(&walk, id, budget)? else {
                    continue;
                };
                match &self.evaluation.cas.state.region(id, budget)?.expression {
                    RegionExpr::GuardTrue { base, predicate } => {
                        budget.with_retained_payload(walk.own_bytes()?, AT, |budget| {
                            self.record_with_walk(*predicate, &[], &mut predicates, budget)
                        })?;
                        walk.peer_bytes = predicates.own_bytes()?;
                        walk.push(WalkVisit::Finish(row), budget)?;
                        budget.work(1, AT)?;
                        walk.push(WalkVisit::Enter(*base), budget)?;
                    }
                    RegionExpr::GuardFalse { base, .. } => {
                        walk.push(WalkVisit::Finish(row), budget)?;
                        budget.work(1, AT)?;
                        walk.push(WalkVisit::Enter(*base), budget)?;
                    }
                    RegionExpr::Meet(members) => {
                        walk.push(WalkVisit::Finish(row), budget)?;
                        for member in members {
                            budget.work(1, AT)?;
                            walk.push(WalkVisit::Enter(*member), budget)?;
                        }
                    }
                    _ => walk.complete(row, budget)?,
                }
            }
            Ok(())
        })
    }

    /// An equality contributes both real and imaginary equations without any orientation guess.
    fn endpoints(
        &mut self,
        left: LogicalId,
        right: LogicalId,
        bound: &[Parts],
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let original = self.expression(left, bound, budget)?;
        let expected = self.expression(right, bound, budget)?;
        self.equation(
            &original.sum(&expected, true, self.evaluation, budget)?,
            budget,
        )
    }

    /// Clearing already checked denominators preserves zero equations.
    pub(crate) fn equation(&mut self, value: &Parts, budget: &mut Budget) -> Result<(), Fault> {
        reserve(&mut self.equations, 2, budget)?;
        let real = self.reduced(&value.real.numerator, budget)?;
        self.equations.push(self.monic(&real, budget)?);
        let imaginary = self.reduced(&value.imaginary.numerator, budget)?;
        self.equations.push(self.monic(&imaginary, budget)?);
        Ok(())
    }

    /// Normalize proved zero equations by a nonzero rational scalar to bound repeated reduction sizes.
    fn monic(&self, form: &Form, budget: &mut Budget) -> Result<Form, Fault> {
        let engine = &self.evaluation.engine;
        let Some(leading) = form.terms.first() else {
            return form.copy(engine, budget).map_err(|error| fault(&error));
        };
        let Some(coefficient) = super::selection::scalar(&leading.coefficient, budget)? else {
            return form.copy(engine, budget).map_err(|error| fault(&error));
        };
        let one = crate::number::Rational::from_ratio(1, 1, budget)?;
        let inverse = one.div(&coefficient, budget)?;
        let value = engine
            .rational(&inverse, budget)
            .map_err(|error| fault(&error))?;
        let scalar = Form::constant(value, engine, budget).map_err(|error| fault(&error))?;
        form.mul(&scalar, engine, budget)
            .map_err(|error| fault(&error))
    }

    /// Existence of this exact selection makes its full predicate available for these same slots.
    pub(crate) fn record_predicate(
        &mut self,
        root: LogicalId,
        bound: &[Parts],
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        let remaining = budget.limits().depth.saturating_sub(self.depth);
        self.record_with_walk(root, bound, &mut Walk::new(remaining), budget)
    }

    /// Record one predicate with a memo shared across its guarded request.
    fn record_with_walk(
        &mut self,
        root: LogicalId,
        bound: &[Parts],
        walk: &mut Walk,
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            walk.seed(root, budget)?;
            while let Some(visit) = walk.pending.pop() {
                let id = match visit {
                    WalkVisit::Enter(id) => id,
                    WalkVisit::Finish(row) => {
                        walk.complete(row, budget)?;
                        continue;
                    }
                };
                let Some(row) = self.enter(walk, id, budget)? else {
                    continue;
                };
                let (kind, arguments) =
                    super::super::evidence::predicate(self.evaluation.cas, id, budget)?;
                if *kind == PredicateKind::And {
                    walk.push(WalkVisit::Finish(row), budget)?;
                    for argument in arguments {
                        budget.work(1, AT)?;
                        walk.push(WalkVisit::Enter(*argument), budget)?;
                    }
                    continue;
                }
                budget.with_retained_payload(walk.own_bytes()?, AT, |budget| {
                    match (kind, arguments) {
                        (PredicateKind::Equal, [left, right]) => {
                            self.endpoints(*left, *right, bound, budget)?;
                        }
                        (PredicateKind::Positive | PredicateKind::NonZero, [argument]) => {
                            let parts = self.expression(*argument, bound, budget)?;
                            let nonzero = if *kind == PredicateKind::Positive {
                                reserve(&mut self.positive, 1, budget)?;
                                self.positive
                                    .push(parts.real.copy(&self.evaluation.engine, budget)?);
                                parts.real
                            } else {
                                parts
                                    .real
                                    .mul(&parts.real, &self.evaluation.engine, budget)?
                                    .add(
                                        &parts.imaginary.mul(
                                            &parts.imaginary,
                                            &self.evaluation.engine,
                                            budget,
                                        )?,
                                        &self.evaluation.engine,
                                        budget,
                                    )?
                            };
                            reserve(&mut self.nonzero, 1, budget)?;
                            self.nonzero
                                .push((bound.is_empty().then_some(*argument), nonzero));
                        }
                        _ => {}
                    }
                    Ok::<(), Fault>(())
                })?;
                walk.complete(row, budget)?;
            }
            Ok(())
        })
    }

    /// Pseudo-reduction multiplies only by proved ground units, so preserves zero and nonzero.
    fn reduced(&self, form: &Form, budget: &mut Budget) -> Result<Form, Fault> {
        crate::work_observation::observe!(budget, AT, {
            let engine = &self.evaluation.engine;
            let mut remainder = form.copy(engine, budget).map_err(|error| fault(&error))?;
            let mut result = Form {
                terms: vector(0, budget)?,
            };
            while !remainder.terms.is_empty() {
                let mut changed = false;
                for equation in &self.equations {
                    if let Some(scale) =
                        super::super::reduction::reduce(&mut remainder, equation, engine, budget)?
                    {
                        if scale == super::super::reduction::Scale::Leading {
                            let coefficient = engine
                                .copy(
                                    &equation.terms.first().ok_or_else(invalid)?.coefficient,
                                    budget,
                                )
                                .map_err(|error| fault(&error))?;
                            let scalar = Form::constant(coefficient, engine, budget)
                                .map_err(|error| fault(&error))?;
                            result = result
                                .mul(&scalar, engine, budget)
                                .map_err(|error| fault(&error))?;
                        }
                        changed = true;
                        break;
                    }
                }
                if !changed {
                    budget.work(crate::graph::size(remainder.terms.len(), AT)?, AT)?;
                    let leading = remainder.terms.remove(0);
                    let mut terms = vector(1, budget)?;
                    terms.push(leading);
                    result = result
                        .add(&Form { terms }, engine, budget)
                        .map_err(|error| fault(&error))?;
                }
            }
            Ok(result)
        })
    }

    /// Zero is a finite consequence of component equations, never of coefficient spelling.
    pub(crate) fn zero(&self, value: &Value, budget: &mut Budget) -> Result<(), Fault> {
        if self.reduced(&value.numerator, budget)?.terms.is_empty() {
            Ok(())
        } else {
            Err(invalid())
        }
    }

    /// Nonzero squares and exact regional nonzero facts are independent of conjugate orientation.
    pub(crate) fn nonzero(&self, value: &Value, budget: &mut Budget) -> Result<(), Fault> {
        let _attribution = crate::work_observation::Scope::phase("exclusion.component-nonzero");
        crate::work_observation::observe!(budget, crate::error::Location::new(""), {
            if super::super::exclusion::enabled() && self.excluded(value, budget)? {
                return Ok(());
            }
            self.nonzero_oracle(value, budget)
        })
    }

    /// The retained complete search is independent of the empty-set lemma route.
    fn nonzero_oracle(&self, value: &Value, budget: &mut Budget) -> Result<(), Fault> {
        let engine = &self.evaluation.engine;
        for candidate in [
            value.copy(engine, budget)?,
            value.mul(value, engine, budget)?,
        ] {
            let reduced =
                Value::polynomial(self.reduced(&candidate.numerator, budget)?, engine, budget)?;
            if super::super::product::decides(self.evaluation.nonzero(&reduced, budget))? {
                return Ok(());
            }
            for (_, fact) in &self.nonzero {
                if super::super::product::decides(
                    self.zero(&candidate.sub(fact, engine, budget)?, budget),
                )? || super::super::product::decides(
                    self.zero(&candidate.add(fact, engine, budget)?, budget),
                )? {
                    return Ok(());
                }
            }
        }
        Err(invalid())
    }

    /// Inline sign leaves and shared monomial factors exclude the reduced zero locus.
    fn excluded(&self, value: &Value, budget: &mut Budget) -> Result<bool, Fault> {
        if !self.empty_leaves || self.nonzero.is_empty() {
            return Ok(false);
        }
        if super::super::evidence::ground_nonzero(&value.numerator, budget)? {
            return Ok(true);
        }
        if super::super::exclusion::monomial(
            &value.numerator,
            &self.nonzero.iter().map(|(_, value)| value),
            budget,
        )? {
            return Ok(true);
        }
        let reduced = self.reduced(&value.numerator, budget)?;
        for (_, fact) in &self.nonzero {
            if super::super::exclusion::same_form(&reduced, &fact.numerator, budget)? {
                return Ok(true);
            }
        }
        super::super::exclusion::monomial(
            &reduced,
            &self.nonzero.iter().map(|(_, value)| value),
            budget,
        )
    }

    /// Constructive refinement verifies constraints before selected-root predicates may be assumed.
    pub(crate) fn verify_predicate(
        &mut self,
        root: LogicalId,
        bound: &[Parts],
        budget: &mut Budget,
    ) -> Result<(), Fault> {
        crate::work_observation::observe!(budget, AT, {
            let remaining = budget.limits().depth.saturating_sub(self.depth);
            let mut walk = Walk::new(remaining);
            walk.seed(root, budget)?;
            while let Some(visit) = walk.pending.pop() {
                let id = match visit {
                    WalkVisit::Enter(id) => id,
                    WalkVisit::Finish(row) => {
                        walk.complete(row, budget)?;
                        continue;
                    }
                };
                let Some(row) = self.enter(&walk, id, budget)? else {
                    continue;
                };
                let (kind, arguments) =
                    super::super::evidence::predicate(self.evaluation.cas, id, budget)?;
                if *kind == PredicateKind::And {
                    walk.push(WalkVisit::Finish(row), budget)?;
                    for argument in arguments {
                        budget.work(1, AT)?;
                        walk.push(WalkVisit::Enter(*argument), budget)?;
                    }
                    continue;
                }
                budget.with_retained_payload(walk.own_bytes()?, AT, |budget| {
                    match (kind, arguments) {
                        (PredicateKind::Equal, [left, right]) => {
                            let original = self.expression(*left, bound, budget)?;
                            let expected = self.expression(*right, bound, budget)?;
                            let difference =
                                original.sum(&expected, true, self.evaluation, budget)?;
                            self.zero(&difference.real, budget)?;
                            self.zero(&difference.imaginary, budget)?;
                        }
                        (PredicateKind::Positive | PredicateKind::NonNegative, [argument]) => {
                            let value = self.expression(*argument, bound, budget)?;
                            self.zero(&value.imaginary, budget)?;
                            self.sign(&value.real, *kind == PredicateKind::Positive, budget)?;
                        }
                        (PredicateKind::NonZero, [argument]) => {
                            let value = self.expression(*argument, bound, budget)?;
                            if !super::super::product::decides(self.nonzero(&value.real, budget))? {
                                self.nonzero(&value.imaginary, budget)?;
                            }
                        }
                        _ => return Err(invalid()),
                    }
                    Ok::<(), Fault>(())
                })?;
                walk.complete(row, budget)?;
            }
            Ok(())
        })
    }

    /// Sign claims use a rational value or an identical earlier positive regional fact.
    fn sign(&self, value: &Value, strict: bool, budget: &mut Budget) -> Result<(), Fault> {
        let _attribution = crate::work_observation::Scope::phase("exclusion.component-sign");
        crate::work_observation::observe!(budget, crate::error::Location::new(""), {
            if let Some(sign) = super::selection::sign(value, budget)?
                && (sign == std::cmp::Ordering::Greater
                    || (!strict && sign == std::cmp::Ordering::Equal))
            {
                return Ok(());
            }
            for fact in &self.positive {
                if super::super::product::decides(
                    self.zero(&value.sub(fact, &self.evaluation.engine, budget)?, budget),
                )? {
                    return Ok(());
                }
            }
            Err(invalid())
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Components;
    use crate::budget::{Budget, BudgetKind};
    use crate::error::FaultKind;
    use crate::limits::Limits;
    use crate::solving::coefficients::{
        arithmetic::Engine,
        forms::{Form, Variable},
    };
    use crate::solving::elementary::evaluate::Evaluation;
    use crate::test_api::domain::{
        AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::test_api::solving::{
        CoefficientDomainData, Coordinate, CoordinateRole, CoordinateSpaceData, SolveDraft,
    };
    use crate::test_api::syntax::{
        AtomicSort, Branch, Declaration, Draft, Environment, ExpressionDraft, Field, Operator,
        PredicateKind, Sort,
    };
    use crate::test_api::{Cas, Handle, Rational, Reference};

    struct Fixture {
        cas: Cas,
        header: Handle,
        coefficients: Handle,
        region: Handle,
        algebra: Handle,
    }

    fn admit(cas: &mut Cas, draft: &Draft) -> Result<Handle, Box<dyn std::error::Error>> {
        Ok(cas
            .admit(
                std::slice::from_ref(draft),
                &mut Budget::new(Limits::blind_cubic())?,
            )?
            .into_iter()
            .next()
            .ok_or("missing admission")?)
    }

    impl Fixture {
        fn in_field(field: &Field) -> Result<Self, Box<dyn std::error::Error>> {
            let mut cas = Cas::new(Limits::blind_cubic())?;
            let declarations = ["a", "b", "c", "t", "x", "y"]
                .into_iter()
                .map(|key| Declaration {
                    key: key.into(),
                    display_name: key.into(),
                    sort: Sort::Value(AtomicSort::Scalar(field.clone())),
                })
                .collect();
            let header = admit(
                &mut cas,
                &Draft::Header(HeaderDraft::Core(Environment {
                    field: field.clone(),
                    branch: Branch::PrincipalComplex,
                    declarations,
                })),
            )?;
            let coefficients = admit(
                &mut cas,
                &Draft::Solve(SolveDraft::CoordinateSpace(CoordinateSpaceData {
                    scalar_spaces: Vec::new(),
                    header: Reference::Existing(header.clone()),
                    coordinates: ["a", "b", "c"]
                        .into_iter()
                        .map(|key| Coordinate {
                            key: key.into(),
                            field: field.clone(),
                            role: CoordinateRole::Coefficient,
                        })
                        .collect(),
                })),
            )?;
            let region = admit(
                &mut cas,
                &Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Product {
                        coordinates: coefficients.clone(),
                    },
                    expression: RegionExpr::Ambient,
                }),
            )?;
            let _context = admit(
                &mut cas,
                &Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(region.clone()),
                    assumptions: Vec::new(),
                }),
            )?;
            let algebra = admit(
                &mut cas,
                &Draft::Solve(SolveDraft::CoefficientDomain(
                    CoefficientDomainData::Rational,
                )),
            )?;
            Ok(Self {
                cas,
                header,
                coefficients,
                region,
                algebra,
            })
        }

        fn integer(
            &mut self,
            value: i64,
            _bound: bool,
        ) -> Result<Handle, Box<dyn std::error::Error>> {
            let value = Rational::from_ratio(value, 1, &mut Budget::new(Limits::blind_cubic())?)?;
            admit(
                &mut self.cas,
                &Draft::Expression(ExpressionDraft {
                    header: Reference::Existing(self.header.clone()),
                    scope: Vec::new(),
                    operator: Operator::Rational(value),
                    sort: Sort::Value(AtomicSort::Scalar(Field::Complex)),
                    operands: Vec::new(),
                    space: None,
                    binding: None,
                }),
            )
        }

        fn equation(
            &mut self,
            left: &Handle,
            right: &Handle,
        ) -> Result<Handle, Box<dyn std::error::Error>> {
            admit(
                &mut self.cas,
                &Draft::Expression(ExpressionDraft {
                    header: Reference::Existing(self.header.clone()),
                    scope: Vec::new(),
                    operator: Operator::Predicate(PredicateKind::Equal),
                    sort: Sort::Value(AtomicSort::Boolean),
                    operands: vec![
                        Reference::Existing(left.clone()),
                        Reference::Existing(right.clone()),
                    ],
                    space: None,
                    binding: None,
                }),
            )
        }
    }

    fn conjunction(
        fixture: &mut Fixture,
        children: &[crate::graph::Handle],
    ) -> Result<crate::graph::Handle, Box<dyn std::error::Error>> {
        admit(
            &mut fixture.cas,
            &Draft::Expression(ExpressionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                operator: Operator::Predicate(PredicateKind::And),
                sort: Sort::Value(AtomicSort::Boolean),
                operands: children.iter().cloned().map(Reference::Existing).collect(),
                space: None,
                binding: None,
            }),
        )
    }

    fn record(
        fixture: &Fixture,
        predicate: &crate::graph::Handle,
        work: u64,
    ) -> Result<(u64, usize), crate::error::Fault> {
        record_at_depth(fixture, predicate, work, Limits::blind_cubic().depth)
    }

    fn record_at_depth(
        fixture: &Fixture,
        predicate: &crate::graph::Handle,
        work: u64,
        depth: u64,
    ) -> Result<(u64, usize), crate::error::Fault> {
        record_with_limits(
            fixture,
            predicate,
            Limits {
                depth,
                work,
                ..Limits::blind_cubic()
            },
        )
    }

    fn record_with_limits(
        fixture: &Fixture,
        predicate: &crate::graph::Handle,
        limits: Limits,
    ) -> Result<(u64, usize), crate::error::Fault> {
        let mut budget = Budget::new(limits)?;
        budget.work(7, super::AT)?;
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.algebra,
            },
            region: &fixture.region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let mut components = Components::new(&evaluation, &mut budget)?;
        components.record_predicate(predicate.logical_id(), &[], &mut budget)?;
        Ok((budget.usage().work, components.equations.len()))
    }

    fn verify(
        fixture: &Fixture,
        predicate: &crate::graph::Handle,
        work: u64,
    ) -> Result<u64, crate::error::Fault> {
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::blind_cubic()
        })?;
        budget.work(7, super::AT)?;
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.algebra,
            },
            region: &fixture.region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let mut components = Components::new(&evaluation, &mut budget)?;
        components.verify_predicate(predicate.logical_id(), &[], &mut budget)?;
        Ok(budget.usage().work)
    }

    /// An empty shared diamond has bounded expansion, including repeated child slots.
    /// ´test:unit:component-evidence-shared-diamond´
    #[test]
    fn component_evidence_shared_diamond() -> Result<(), Box<dyn std::error::Error>> {
        let mut fixture = Fixture::in_field(&Field::Complex)?;
        let mut node = conjunction(&mut fixture, &[])?;
        for _ in 0..14 {
            node = conjunction(&mut fixture, &[node.clone(), node])?;
        }
        let (exact, equations) = record(&fixture, &node, Limits::blind_cubic().work)?;
        assert_eq!(equations, 0);
        // Seven prior units, five for base guards, then J+3L+A+P = 1+87+15+28.
        assert_eq!(exact, 143);
        assert_eq!(record(&fixture, &node, exact)?.0, exact);
        let fault = record(&fixture, &node, exact - 1)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(std::mem::size_of::<super::Completed>(), 56);
        let staged = 15 * std::mem::size_of::<super::Completed>()
            + 29 * std::mem::size_of::<super::WalkVisit>();
        for (limit, success) in [(staged, true), (staged - 1, false)] {
            let result = record_with_limits(
                &fixture,
                &node,
                Limits {
                    staged_payload_bytes: u64::try_from(limit)?,
                    ..Limits::blind_cubic()
                },
            );
            if success {
                assert!(result.is_ok());
            } else {
                let fault = result.err().ok_or("expected refusal")?;
                assert!(matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::StagedPayloadBytes,
                        ..
                    }
                ));
            }
        }
        let verified = verify(&fixture, &node, Limits::blind_cubic().work)?;
        assert_eq!(verified, 143);
        assert_eq!(verify(&fixture, &node, verified)?, verified);
        let fault = verify(&fixture, &node, verified - 1)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        Ok(())
    }

    /// Two distinct false guards per level share the same base without recording facts.
    /// ´test:unit:component-guard-shared-diamond´
    #[test]
    fn component_guard_shared_diamond() -> Result<(), Box<dyn std::error::Error>> {
        let mut fixture = Fixture::in_field(&Field::Complex)?;
        let zero = fixture.integer(0, false)?;
        let one = fixture.integer(1, false)?;
        let predicates = [
            fixture.equation(&zero, &zero)?,
            fixture.equation(&one, &one)?,
        ];
        let mut region = fixture.region.clone();
        for _ in 0..14 {
            let mut guards = Vec::new();
            for predicate in &predicates {
                guards.push(admit(
                    &mut fixture.cas,
                    &Draft::Region(RegionDraft {
                        header: Reference::Existing(fixture.header.clone()),
                        scope: Vec::new(),
                        ambient: AmbientDomain::Product {
                            coordinates: fixture.coefficients.clone(),
                        },
                        expression: RegionExpr::GuardFalse {
                            base: Reference::Existing(region.clone()),
                            predicate: Reference::Existing(predicate.clone()),
                        },
                    }),
                )?);
            }
            region = admit(
                &mut fixture.cas,
                &Draft::Region(RegionDraft {
                    header: Reference::Existing(fixture.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Product {
                        coordinates: fixture.coefficients.clone(),
                    },
                    expression: RegionExpr::Meet(vec![
                        Reference::Existing(guards[0].clone()),
                        Reference::Existing(guards[1].clone()),
                    ]),
                }),
            )?;
        }
        let check = |work, staged_payload_bytes| -> Result<u64, crate::error::Fault> {
            let mut budget = Budget::new(Limits {
                staged_payload_bytes,
                work,
                ..Limits::blind_cubic()
            })?;
            budget.work(7, super::AT)?;
            let evaluation = Evaluation {
                exclusions: &[],
                cas: &fixture.cas,
                engine: Engine {
                    state: &fixture.cas.state,
                    domain: &fixture.algebra,
                },
                region: &region,
                premises: &[],
                free: &[],
                bound: &[],
            };
            let components = Components::new(&evaluation, &mut budget)?;
            assert!(components.equations.is_empty());
            Ok(budget.usage().work)
        };
        let exact = check(
            Limits::blind_cubic().work,
            Limits::blind_cubic().staged_payload_bytes,
        )?;
        // Seven prior units plus J+3L+A+P = 1+171+43+56.
        assert_eq!(exact, 278);
        assert_eq!(
            check(exact, Limits::blind_cubic().staged_payload_bytes)?,
            exact
        );
        let fault = check(exact - 1, Limits::blind_cubic().staged_payload_bytes)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        let staged = 43 * std::mem::size_of::<super::Completed>()
            + 43 * std::mem::size_of::<super::WalkVisit>();
        assert_eq!(check(exact, u64::try_from(staged)?)?, exact);
        let fault = check(exact, u64::try_from(staged - 1)?)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        Ok(())
    }

    /// Reentering a guarded region after its fact grew the basis keeps both occurrences.
    /// ´test:unit:component-guard-repeated-fact´
    #[test]
    fn component_guard_repeated_fact() -> Result<(), Box<dyn std::error::Error>> {
        let mut fixture = Fixture::in_field(&Field::Complex)?;
        let zero = fixture.integer(0, false)?;
        let equation = fixture.equation(&zero, &zero)?;
        let guard = admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(fixture.region.clone()),
                    predicate: Reference::Existing(equation.clone()),
                },
            }),
        )?;
        let other_base = admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::Meet(vec![Reference::Existing(fixture.region.clone())]),
            }),
        )?;
        let other_guard = admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(other_base),
                    predicate: Reference::Existing(equation),
                },
            }),
        )?;
        let region = admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::Meet(vec![
                    Reference::Existing(guard),
                    Reference::Existing(other_guard),
                ]),
            }),
        )?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &fixture.cas,
            engine: Engine {
                state: &fixture.cas.state,
                domain: &fixture.algebra,
            },
            region: &region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        assert_eq!(
            Components::new(&evaluation, &mut budget)?.equations.len(),
            4
        );
        Ok(())
    }

    /// Guard and predicate memos remain reserved together across nested recording.
    /// ´test:unit:component-guard-nested-scratch´
    #[test]
    fn component_guard_nested_scratch() -> Result<(), Box<dyn std::error::Error>> {
        let mut fixture = Fixture::in_field(&Field::Complex)?;
        let empty = conjunction(&mut fixture, &[])?;
        let region = admit(
            &mut fixture.cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(fixture.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Product {
                    coordinates: fixture.coefficients.clone(),
                },
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(fixture.region.clone()),
                    predicate: Reference::Existing(empty),
                },
            }),
        )?;
        let check = |work, staged_payload_bytes| -> Result<u64, crate::error::Fault> {
            let mut budget = Budget::new(Limits {
                staged_payload_bytes,
                work,
                ..Limits::blind_cubic()
            })?;
            budget.work(7, super::AT)?;
            let evaluation = Evaluation {
                exclusions: &[],
                cas: &fixture.cas,
                engine: Engine {
                    state: &fixture.cas.state,
                    domain: &fixture.algebra,
                },
                region: &region,
                premises: &[],
                free: &[],
                bound: &[],
            };
            let _components = Components::new(&evaluation, &mut budget)?;
            Ok(budget.usage().work)
        };
        let row = std::mem::size_of::<super::Completed>();
        let slot = std::mem::size_of::<super::WalkVisit>();
        let staged = 3 * row + 3 * slot;
        assert_eq!(check(22, u64::try_from(staged)?)?, 22);
        let fault = check(21, u64::try_from(staged)?)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        let fault = check(22, u64::try_from(staged - 1)?)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        Ok(())
    }

    /// A zero equation grows the stamp, so its repeated original occurrence remains recorded.
    /// ´test:unit:component-evidence-repeated-zero´
    #[test]
    fn component_evidence_repeated_zero() -> Result<(), Box<dyn std::error::Error>> {
        let mut fixture = Fixture::in_field(&Field::Complex)?;
        let zero = fixture.integer(0, false)?;
        let equation = fixture.equation(&zero, &zero)?;
        let repeated = conjunction(&mut fixture, &[equation.clone(), equation])?;
        assert_eq!(
            record(&fixture, &repeated, Limits::blind_cubic().work)?.1,
            4
        );
        let fault = record_at_depth(&fixture, &repeated, Limits::blind_cubic().work, 0)
            .err()
            .ok_or("expected refusal")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Depth,
                ..
            }
        ));
        assert_eq!(
            record_at_depth(&fixture, &repeated, Limits::blind_cubic().work, 1)?.1,
            4
        );
        Ok(())
    }

    /// Field reduction preserves a previously retained term instead of applying a pseudo-scale.
    /// ´test:unit:component-field-reduction-scale´
    #[test]
    fn component_field_reduction_scale() -> Result<(), Box<dyn std::error::Error>> {
        for parameter in [false, true] {
            let (fixture, _) = if parameter {
                crate::testing::solve_blind::symbolic(&["p"])?
            } else {
                crate::testing::solve_blind::gaussian_polynomial(&[(0, 0), (1, 0)])?
            };
            let mut budget = Budget::new(Limits::blind_cubic())?;
            let evaluation = Evaluation {
                exclusions: &[],
                cas: &fixture.cas,
                engine: Engine {
                    state: &fixture.cas.state,
                    domain: &fixture.algebra,
                },
                region: &fixture.region,
                premises: &[],
                free: &[],
                bound: &[],
            };
            scale_case(&evaluation, &mut budget)?;
        }
        Ok(())
    }
    /// The independent expected remainder of x³+y² modulo 2y²-2 is x³+1.
    fn scale_case(
        evaluation: &Evaluation<'_>,
        budget: &mut Budget,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let engine = &evaluation.engine;
        let leading = Form::variable(Variable::Slot(0), engine, budget)?.pow(3, engine, budget)?;
        let square = Form::variable(Variable::Slot(1), engine, budget)?.pow(2, engine, budget)?;
        let one = Form::constant(engine.constant(true, budget)?, engine, budget)?;
        let two = one.add(&one, engine, budget)?;
        let relation = square
            .add(&one.neg(engine, budget)?, engine, budget)?
            .mul(&two, engine, budget)?;
        let original = leading.add(&square, engine, budget)?;
        let expected = leading.add(&one, engine, budget)?;
        let mut components = Components::new(evaluation, budget)?;
        components.equations.push(relation);
        let actual = components.reduced(&original, budget)?;
        assert_eq!(actual.terms.len(), expected.terms.len());
        for (actual, expected) in actual.terms.iter().zip(&expected.terms) {
            assert_eq!(actual.powers, expected.powers);
            assert!(engine.formal_equal(&actual.coefficient, &expected.coefficient, budget)?);
        }
        Ok(())
    }
}
