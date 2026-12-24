// SPDX-License-Identifier: AGPL-3.0-only
//! An exact same-time phase gap excludes every cycle alias of the original relation.

use super::{AT, LcCertainty, LcDeterminacy, LcQuantity, LcRelation, LcRelationError, storage};
use crate::{Budget, ExactConstant, LcInterval};
use nrz_cas::{
    Rational,
    limits::BudgetUsage,
    pi_bounds::{CheckedPiBounds, PiBoundCertificate},
    syntax::Constant,
};
use std::cmp::Ordering;

/// Certified emptiness retains the original question and its complete all-alias contradiction.
#[derive(Clone, Debug)]
pub struct LcImpossible {
    /// Every original constraint remains present; a conflicting subset proves the whole set empty.
    relation: LcRelation,
    /// Original ordered pair indices with the same exact timestamp.
    observations: [usize; 2],
    /// Checked integer lifts used only to express a strict gap between consecutive full turns.
    cycles: [Rational; 2],
    /// Exact positive phase-difference support strictly below one full turn.
    gap: [Rational; 2],
    /// Independently checked pi evidence proving every other integer lift is excluded.
    pi: CheckedPiBounds,
    /// Before/after exact checking snapshots on the original caller ledger.
    usage: [BudgetUsage; 2],
    /// Conservative retained contradiction metadata, excluding the shared original relation.
    bytes: u64,
}

impl LcRelation {
    /// Check that two exact same-time phase supports cannot agree modulo any full turn.
    ///
    /// The proposed lifts must put the entire phase difference strictly between zero
    /// and `2*pi`; thus no integer difference of original cycle indices can satisfy it.
    /// # Errors
    /// Refuses malformed indices, absent/exactly unequal times, unresolved gaps,
    /// false pi evidence and exhausted resources. A failed proposal is not impossibility.
    pub fn impossible_pair(
        &self,
        observations: [usize; 2],
        cycles: [Rational; 2],
        pi: &PiBoundCertificate,
        budget: &mut Budget,
    ) -> Result<LcImpossible, LcRelationError> {
        let before = budget.usage();
        budget.work(1, AT)?;
        if observations[0] == observations[1]
            || observations.iter().any(|i| *i >= self.observations())
        {
            return Err(LcRelationError::Observation);
        }
        let left = exact_time(self, observations[0], budget)?;
        let right = exact_time(self, observations[1], budget)?;
        if left != right {
            return Err(LcRelationError::Projection);
        }
        let pi = pi.check(budget)?;
        let first = lift(self, observations[0], &cycles[0], budget)?;
        let second = lift(self, observations[1], &cycles[1], budget)?;
        let gap = [
            second[0].sub(&first[1], budget)?,
            second[1].sub(&first[0], budget)?,
        ];
        let turn_lower = pi
            .contract()
            .lower
            .mul(&Rational::from_ratio(2, 1, budget)?, budget)?;
        let positive = gap[0].compare(&Rational::zero(), budget)? == Ordering::Greater;
        let below_turn = gap[1].compare(&turn_lower, budget)? == Ordering::Less;
        if !positive || !below_turn {
            return Err(LcRelationError::CycleCover);
        }
        let bytes = cycles
            .iter()
            .chain(&gap)
            .fold(pi.retained_bytes().saturating_add(1_024), |bytes, value| {
                bytes.saturating_add(storage::rational(value))
            });
        storage::retained(bytes.saturating_add(self.retained_payload_bytes()), budget)?;
        Ok(LcImpossible {
            relation: self.clone(),
            observations,
            cycles,
            gap,
            pi,
            usage: [before, budget.usage()],
            bytes,
        })
    }
}

impl LcImpossible {
    /// Original complete relation to which the emptiness certificate applies.
    #[must_use]
    pub const fn relation(&self) -> &LcRelation {
        &self.relation
    }

    /// Structural impossibility is independent of numerical endpoint materialization.
    #[must_use]
    pub const fn determinacy(&self) -> LcDeterminacy {
        LcDeterminacy::Impossible
    }

    /// The exact strict gap excludes every cycle alias, with no unresolved feasibility branch.
    #[must_use]
    pub const fn certainty(&self) -> LcCertainty {
        LcCertainty::Certified
    }

    /// Conflicting original observation positions.
    #[must_use]
    pub const fn observations(&self) -> [usize; 2] {
        self.observations
    }

    /// Original proposed integer lifts, retained with the gap derivation.
    #[must_use]
    pub const fn cycles(&self) -> &[Rational; 2] {
        &self.cycles
    }

    /// Exact forbidden difference interval, strictly inside a full-turn lattice gap.
    #[must_use]
    pub const fn gap(&self) -> &[Rational; 2] {
        &self.gap
    }

    /// Independent exact pi evidence for the strict next-turn comparison.
    #[must_use]
    pub const fn pi_bounds(&self) -> &CheckedPiBounds {
        &self.pi
    }

    /// Cumulative before/after exact checking snapshots.
    #[must_use]
    pub const fn usage(&self) -> [BudgetUsage; 2] {
        self.usage
    }

    /// Conservative new exact metadata ownership.
    #[must_use]
    pub const fn retained_payload_bytes(&self) -> u64 {
        self.bytes
    }
}

/// Any original constraint in a contradictory subset suffices; all others stay in the relation.
fn input(
    relation: &LcRelation,
    quantity: LcQuantity,
    budget: &mut Budget,
) -> Result<LcInterval, LcRelationError> {
    let tariff = storage::size(relation.inputs().len())?
        .checked_add(1)
        .ok_or(LcRelationError::Capacity)?;
    budget.work(tariff, AT)?;
    for input in relation.inputs() {
        tracing::event!(
            name: "nrz.layout",
            target: "nrz::work",
            tracing::Level::TRACE,
            family = "bindings.lc_relation",
            operation = "lc relation input lookup",
            tariff_revision = 1_u64,
            phase = "lookup",
            action = "quantity-comparison",
            count = 1_u64,
            unit = "comparisons",
            outcome = "visited",
            complete = true,
            loss = false
        );
        if input.quantity() == quantity {
            return Ok(input.interval().clone());
        }
    }
    Err(LcRelationError::Projection)
}

/// Equal exact timestamps are a premise, never inferred from overlapping time boxes.
fn exact_time(
    relation: &LcRelation,
    index: usize,
    budget: &mut Budget,
) -> Result<Rational, LcRelationError> {
    budget.work(1, AT)?;
    let interval = input(relation, LcQuantity::Time(index), budget)?;
    let lower = interval
        .lower()
        .and_then(ExactConstant::as_rational)
        .ok_or(LcRelationError::Projection)?;
    let upper = interval
        .upper()
        .and_then(ExactConstant::as_rational)
        .ok_or(LcRelationError::Projection)?;
    lower.check(budget, AT)?;
    upper.check(budget, AT)?;
    if lower != upper {
        return Err(LcRelationError::Projection);
    }
    Ok(lower.clone())
}

/// A proposed full-turn translation is checked integrally and applied to both exact endpoints.
fn lift(
    relation: &LcRelation,
    index: usize,
    cycle: &Rational,
    budget: &mut Budget,
) -> Result<[Rational; 2], LcRelationError> {
    budget.work(1, AT)?;
    cycle.check(budget, AT)?;
    if !cycle.is_integer() {
        return Err(LcRelationError::Cycle);
    }
    let turn = ExactConstant::named(Constant::Pi, budget)?
        .mul(&Rational::from_ratio(2, 1, budget)?.into(), budget)?;
    let shift = turn.mul(&cycle.clone().into(), budget)?;
    let interval = input(relation, LcQuantity::Phase(index), budget)?;
    let lower = interval
        .lower()
        .ok_or(LcRelationError::Projection)?
        .add(&shift, budget)?;
    let upper = interval
        .upper()
        .ok_or(LcRelationError::Projection)?
        .add(&shift, budget)?;
    Ok([
        lower
            .as_rational()
            .cloned()
            .ok_or(LcRelationError::Projection)?,
        upper
            .as_rational()
            .cloned()
            .ok_or(LcRelationError::Projection)?,
    ])
}

#[cfg(test)]
mod tests {
    use super::{AT, LcRelation, input};
    use crate::{Budget, LcInput, LcInterval, LcQuantity, Limits, LimitsOverride};

    const FIRST: usize = 0;
    const SECOND: usize = 1;

    /// A one-input lookup prepays two units and an earlier refusal reaches no lookup.
    /// ´test:unit:lc-relation-input-lookup-tariff´
    #[test]
    fn input_lookup_tariff() -> Result<(), Box<dyn std::error::Error>> {
        let mut construction = Budget::new(Limits::default())?;
        let quantity = LcQuantity::Time(FIRST);
        let entry = LcInput::new(
            quantity,
            &quantity.descriptor()?,
            LcInterval::unbounded(),
            &mut construction,
        )?;
        let relation = LcRelation::new("lookup epoch".into(), 1, vec![entry], &mut construction)?;
        for (limit, success) in [(18, false), (19, true)] {
            let limits = Limits::default().resolve(&LimitsOverride {
                work: Some(limit),
                ..LimitsOverride::default()
            })?;
            let mut budget = Budget::new(limits)?;
            budget.work(17, AT)?;
            let result = input(&relation, quantity, &mut budget);
            assert_eq!(result.is_ok(), success);
            assert_eq!(budget.usage().work, if success { 19 } else { 17 });
        }
        let mut construction = Budget::new(Limits::default())?;
        let entries = [
            LcQuantity::Rate,
            LcQuantity::Time(FIRST),
            LcQuantity::Phase(FIRST),
        ]
        .into_iter()
        .map(|kind| {
            LcInput::new(
                kind,
                &kind.descriptor()?,
                LcInterval::unbounded(),
                &mut construction,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
        let relation = LcRelation::new("lookup epoch".into(), 2, entries, &mut construction)?;
        for (kind, found) in [
            (LcQuantity::Rate, true),
            (LcQuantity::Phase(FIRST), true),
            (LcQuantity::Time(SECOND), false),
        ] {
            let mut budget = Budget::new(Limits::default())?;
            assert_eq!(input(&relation, kind, &mut budget).is_ok(), found);
            assert_eq!(budget.usage().work, 4);
        }
        Ok(())
    }

    #[derive(Clone, Default)]
    struct Observer(std::sync::Arc<std::sync::Mutex<Vec<String>>>);

    struct Operation(Option<String>);

    impl tracing::field::Visit for Operation {
        fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
            if field.name() == "operation" {
                self.0 = Some(format!("{value:?}"));
            }
        }
    }

    impl tracing::Subscriber for Observer {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            if event.metadata().name() == "nrz.layout" {
                let mut operation = Operation(None);
                event.record(&mut operation);
                if let (Some(operation), Ok(mut seen)) = (operation.0, self.0.lock()) {
                    seen.push(operation);
                }
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }

    /// Layout observation changes neither the caller ledger nor retained evidence bytes.
    /// ´test:unit:lc-relation-core-observation-equivalence´
    #[test]
    fn core_observation_equivalence() -> Result<(), Box<dyn std::error::Error>> {
        let mut construction = Budget::new(Limits::default())?;
        let quantity = LcQuantity::Time(FIRST);
        let entry = LcInput::new(
            quantity,
            &quantity.descriptor()?,
            LcInterval::unbounded(),
            &mut construction,
        )?;
        let relation = LcRelation::new("lookup epoch".into(), 1, vec![entry], &mut construction)?;
        let run = || -> Result<_, Box<dyn std::error::Error>> {
            let mut budget = Budget::new(Limits::default())?;
            let proof = relation.refinement_inputs(&relation, &mut budget)?;
            input(&relation, quantity, &mut budget)?;
            Ok((budget.usage(), proof.retained_payload_bytes()))
        };
        let observer = Observer::default();
        let enabled = tracing::subscriber::with_default(observer.clone(), || {
            tracing::callsite::rebuild_interest_cache();
            run()
        })?;
        let disabled =
            tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::new(), run)?;
        assert_eq!(enabled, disabled);
        let seen = observer.0.lock().map_err(|_| "observer lock")?;
        assert!(
            seen.iter()
                .any(|name| name == "\"lc relation input refinement\"")
        );
        assert!(
            seen.iter()
                .any(|name| name == "\"lc relation input lookup\"")
        );
        drop(seen);
        Ok(())
    }
}
