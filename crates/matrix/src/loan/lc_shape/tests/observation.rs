// SPDX-License-Identifier: AGPL-3.0-only
//! Binding spans expose their own immutable original-ledger Work deltas.

use super::{fixture, source};
use fixture::{TestResult, request, setup};
use std::{
    ops::{Deref, DerefMut},
    sync::{Arc, Mutex},
};
use tracing::{
    Event, Metadata, Subscriber,
    field::{Field, Visit},
    span::{Attributes, Id, Record},
};

/// One record is indexed by its tracing span identifier.
#[derive(Default)]
struct Phase {
    /// Stable native phase name.
    operation: String,
    /// First cumulative ledger snapshot.
    first: Option<u64>,
    /// Most recent cumulative ledger snapshot.
    last: u64,
    ledger: u64,
    before: u64,
    after: u64,
}
impl Visit for Phase {
    fn record_str(&mut self, field: &Field, value: &str) {
        if field.name() == "operation" {
            self.operation = value.to_owned();
        }
    }
    fn record_u64(&mut self, field: &Field, value: u64) {
        match field.name() {
            "work" => {
                self.first.get_or_insert(value);
                self.last = value;
            }
            "ledger" => self.ledger = value,
            _ => {}
        }
    }
    fn record_debug(&mut self, _field: &Field, _value: &dyn std::fmt::Debug) {}
}
/// Each test owns one synchronous subscriber and its completed receipts.
#[derive(Default)]
struct State {
    phases: Vec<Phase>,
    active: Vec<usize>,
    lost: bool,
}
impl Deref for State {
    type Target = Vec<Phase>;
    fn deref(&self) -> &Self::Target {
        &self.phases
    }
}
impl DerefMut for State {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.phases
    }
}
struct Observer(Arc<Mutex<State>>);
impl Subscriber for Observer {
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        metadata.target() == "nrz::work"
    }
    fn new_span(&self, attributes: &Attributes<'_>) -> Id {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let mut phase = Phase::default();
        attributes.record(&mut phase);
        if state.phases.len() >= 65_536 {
            state.lost = true;
            return Id::from_u64(65_537);
        }
        state.phases.push(phase);
        Id::from_u64(u64::try_from(state.phases.len()).unwrap_or(65_537))
    }
    fn record(&self, id: &Id, values: &Record<'_>) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = usize::try_from(id.into_u64())
            .unwrap_or(0)
            .saturating_sub(1);
        if let Some(phase) = state.phases.get_mut(index) {
            values.record(phase);
        } else {
            state.lost = true;
        }
    }
    fn record_follows_from(&self, _id: &Id, _follows: &Id) {}
    fn event(&self, _event: &Event<'_>) {}
    fn enter(&self, id: &Id) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX);
        if let Some(phase) = state.phases.get_mut(index) {
            phase.before = phase.last;
            state.active.push(index);
        } else {
            state.lost = true;
        }
    }
    fn exit(&self, id: &Id) {
        let mut state = self
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let index = usize::try_from(id.into_u64() - 1).unwrap_or(usize::MAX);
        if state.active.pop() != Some(index) {
            state.lost = true;
        }
        if let Some(phase) = state.phases.get_mut(index) {
            phase.after = phase.last;
        } else {
            state.lost = true;
        }
    }
}

/// Schema, role and application Work phases remain separately visible.
/// ´test:unit:loan-lc-shape-work-phase-receipts´
#[test]
fn loan_lc_shape_work_phase_receipts() -> TestResult {
    phases::<f32>()?;
    phases::<f64>()
}
fn phases<P: nrz_scalar::Scalar + 'static>() -> TestResult {
    let (mut heap, mut account, schema, axes) = setup::<P>()?;
    let input = source(&schema, &axes, &mut heap, &mut account, 0)?;
    let candidate = request(
        &schema,
        &axes,
        input.into_pin(),
        &[0, 3, 5],
        &mut heap,
        &mut account,
    )?;
    let phases = Arc::new(Mutex::new(State::default()));
    let before = account.usage().work;
    crate::observer_dispatch::with_observer(Observer(Arc::clone(&phases)), || {
        assert!(matches!(
            crate::LcInputShape::<P>::declare(
                schema.question().clone(),
                4,
                [2, 3, 2],
                &mut account
            ),
            Err(crate::LcShapeError::Loan(
                crate::LoanError::UnsupportedContract
            ))
        ));
        schema.check(&heap, &axes, &candidate, &mut account)
    })?;
    let observed_work = account.usage().work - before;
    assert_eq!(observed_work, 6 + 7 + 9);
    let before = account.usage().work;
    tracing::subscriber::with_default(
        tracing::subscriber::NoSubscriber::default(),
        || -> TestResult {
            assert!(matches!(
                crate::LcInputShape::<P>::declare(
                    schema.question().clone(),
                    4,
                    [2, 3, 2],
                    &mut account
                ),
                Err(crate::LcShapeError::Loan(
                    crate::LoanError::UnsupportedContract
                ))
            ));
            schema.check(&heap, &axes, &candidate, &mut account)?;
            Ok(())
        },
    )?;
    assert_eq!(account.usage().work - before, observed_work);
    let phases = phases
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    assert!(!phases.lost);
    assert_eq!(phases.active, [] as [usize; 0]);
    let mut ledger = None;
    for (name, work) in [
        ("LC shape schema", 6),
        ("LC shape roles", 7),
        ("LC shape application", 9),
    ] {
        let phase = phases
            .iter()
            .find(|phase| phase.operation == name)
            .ok_or("phase")?;
        assert_ne!(phase.ledger, 0);
        if let Some(previous) = ledger {
            assert_eq!(phase.ledger, previous);
        }
        ledger = Some(phase.ledger);
        assert_eq!(phase.last - phase.first.ok_or("initial work")?, work);
        assert_eq!(phase.after - phase.before, work);
    }
    drop(phases);
    let demand = candidate.demand;
    drop(candidate);
    fixture::retire(&mut heap, &mut account, demand)
}

/// The inventory preflight checks each original role before declarations.
/// Per-member role and application spans remain individually visible with the original tariffs.
/// ´test:unit:loan-lc-input-inventory-phase-receipts´
#[test]
fn loan_lc_input_inventory_phase_receipts() -> TestResult {
    inventory_phases::<f32>()?;
    inventory_phases::<f64>()
}
fn inventory_phases<P: nrz_scalar::Scalar + 'static>() -> TestResult {
    let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let question = fixture::inventory_question(true, true, &mut budget)?;
    let mut account = crate::ExecutionAccount::new(budget)?;
    let phases = Arc::new(Mutex::new(State::default()));
    let before = account.usage().work;
    let inventory = crate::observer_dispatch::with_observer(Observer(Arc::clone(&phases)), || {
        crate::LcInputInventory::<P, 5>::declare(&question, [2, 3, 2], &mut account)
    })?;
    let observed_work = account.usage().work - before;
    let mut disabled_budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let disabled_question = fixture::inventory_question(true, true, &mut disabled_budget)?;
    let mut disabled_account = crate::ExecutionAccount::new(disabled_budget)?;
    let before = disabled_account.usage().work;
    let disabled_inventory =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), || {
            crate::LcInputInventory::<P, 5>::declare(
                &disabled_question,
                [2, 3, 2],
                &mut disabled_account,
            )
        })?;
    assert_eq!(disabled_account.usage().work - before, observed_work);
    for index in 0..question.relation().inputs().len() {
        assert_eq!(
            inventory.input(index).map(crate::LcInputShape::input_index),
            disabled_inventory
                .input(index)
                .map(crate::LcInputShape::input_index)
        );
    }
    let inventory_phases = phases
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    assert!(!inventory_phases.lost);
    assert_eq!(inventory_phases.active, [] as [usize; 0]);
    inventory_receipts(&inventory_phases, question.relation().inputs().len())?;
    drop(inventory_phases);

    let mut heap = crate::Heap::new(crate::HeapLimits::default())?;
    let axes = fixture::axes(&heap, &mut account)?;
    for index in 0..5 {
        let schema = inventory.input(index).ok_or("original input")?;
        let input = source(schema, &axes, &mut heap, &mut account, 0)?;
        let candidate = request(
            schema,
            &axes,
            input.into_pin(),
            &[0, 3, 5],
            &mut heap,
            &mut account,
        )?;
        phases
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .phases
            .clear();
        let before = account.usage().work;
        crate::observer_dispatch::with_observer(Observer(Arc::clone(&phases)), || {
            schema.check(&heap, &axes, &candidate, &mut account)
        })?;
        let observed_work = account.usage().work - before;
        assert_eq!(observed_work, 7 + 9);
        let before = account.usage().work;
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), || {
            schema.check(&heap, &axes, &candidate, &mut account)
        })?;
        assert_eq!(account.usage().work - before, observed_work);
        let demand = {
            let phases = phases
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            assert!(!phases.lost);
            assert_eq!(phases.active, [] as [usize; 0]);
            let mut ledger = None;
            for (name, work) in [("LC shape roles", 7), ("LC shape application", 9)] {
                let phase = phases
                    .iter()
                    .find(|phase| phase.operation == name)
                    .ok_or("phase")?;
                assert_ne!(phase.ledger, 0);
                if let Some(previous) = ledger {
                    assert_eq!(phase.ledger, previous);
                }
                ledger = Some(phase.ledger);
                assert_eq!(phase.last - phase.first.ok_or("initial work")?, work);
                assert_eq!(phase.after - phase.before, work);
            }
            drop(phases);
            candidate.demand
        };
        drop(candidate);
        fixture::retire(&mut heap, &mut account, demand)?;
    }
    Ok(())
}

/// Declaration spans begin in order; merely counting them does not establish preflight ordering.
fn inventory_receipts(phases: &[Phase], original_members: usize) -> TestResult {
    let position = phases
        .iter()
        .position(|phase| phase.operation == "LC input inventory")
        .ok_or("inventory span")?;
    let schemas: Vec<_> = phases
        .iter()
        .enumerate()
        .filter(|(_, phase)| phase.operation == "LC shape schema")
        .collect();
    assert_eq!(
        phases
            .iter()
            .filter(|phase| phase.operation == "LC input inventory")
            .count(),
        1
    );
    assert_eq!(schemas.len(), original_members);
    assert!(position < schemas[0].0);
    let inventory = &phases[position];
    assert_ne!(inventory.ledger, 0);
    for (_, schema) in &schemas {
        assert_eq!(schema.ledger, inventory.ledger);
    }
    assert_eq!(inventory.last - inventory.first.ok_or("initial work")?, 6);
    Ok(())
}

/// A fixed 30,000-Work remainder exercises public construction after at least one member
/// completes. This is a refusal fixture, not an asserted symbolic-declaration tariff.
/// Ordered schema spans prove partial construction; the public result exposes no inventory.
/// ´test:unit:loan-lc-input-inventory-partial-construction-refusal´
#[test]
fn loan_lc_input_inventory_partial_construction_refusal() -> TestResult {
    partial_construction::<f32>()?;
    partial_construction::<f64>()
}
fn partial_construction<P: nrz_scalar::Scalar>() -> TestResult {
    let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let question = fixture::inventory_question(true, true, &mut budget)?;
    let mut account = crate::ExecutionAccount::new(budget)?;
    let spend = account.limits().work - account.usage().work - 30_000;
    account.ledger.work(spend, crate::loan::AT)?;
    let phases = Arc::new(Mutex::new(State::default()));
    crate::loan::fault::reset_reads();
    let injection = crate::loan::fault::Injection::after(0);
    let before = account.usage().work;
    let result = crate::observer_dispatch::with_observer(Observer(Arc::clone(&phases)), || {
        crate::LcInputInventory::<P, 5>::declare(&question, [2, 3, 2], &mut account)
    });
    let observed_work = account.usage().work - before;
    assert!(matches!(
        result,
        Err(crate::LcShapeError::Declaration(
            nrz_bindings::AdmissionError::Algebra(_)
        ))
    ));
    let mut disabled_budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let disabled_question = fixture::inventory_question(true, true, &mut disabled_budget)?;
    let mut disabled_account = crate::ExecutionAccount::new(disabled_budget)?;
    disabled_account.ledger.work(spend, crate::loan::AT)?;
    let before = disabled_account.usage().work;
    let disabled_result =
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), || {
            crate::LcInputInventory::<P, 5>::declare(
                &disabled_question,
                [2, 3, 2],
                &mut disabled_account,
            )
        });
    assert!(matches!(
        disabled_result,
        Err(crate::LcShapeError::Declaration(
            nrz_bindings::AdmissionError::Algebra(_)
        ))
    ));
    assert_eq!(disabled_account.usage().work - before, observed_work);
    let phases = phases
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    assert!(!phases.lost);
    assert_eq!(phases.active, [] as [usize; 0]);
    let schemas: Vec<_> = phases
        .iter()
        .filter(|phase| phase.operation == "LC shape schema")
        .collect();
    assert!(schemas.len() > 1);
    assert!(schemas.len() < question.relation().inputs().len());
    assert!(schemas[0].last <= schemas[1].first.ok_or("second schema start")?);
    drop(phases);
    assert_eq!(
        [
            crate::loan::fault::reads(),
            crate::loan::fault::Injection::attempts()
        ],
        [0; 2]
    );
    drop(injection);
    Ok(())
}

/// Return completed span receipts without exposing the observer's lock or deriving an oracle.
pub(super) fn recorded<T>(action: impl FnOnce() -> T) -> TestResult<(T, Vec<(String, u64)>)> {
    let phases = Arc::new(Mutex::new(State::default()));
    let result = crate::observer_dispatch::with_observer(Observer(Arc::clone(&phases)), action);
    let receipts = {
        let phases = phases
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        assert!(!phases.lost);
        assert_eq!(phases.active, [] as [usize; 0]);
        phases
            .iter()
            .map(|phase| {
                Ok((
                    phase.operation.clone(),
                    phase.last - phase.first.ok_or("initial work")?,
                ))
            })
            .collect::<TestResult<Vec<_>>>()?
    };
    Ok((result, receipts))
}
