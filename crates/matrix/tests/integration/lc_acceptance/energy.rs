// SPDX-License-Identifier: AGPL-3.0-only
//! Original uncertain source-free energy composes native operations without floating re-imports.

mod recipe;

use crate::reading_testing::{TestResult, ledger};
use crate::reciprocal_testing::oracle::Rational;
use crate::spectral_testing::Fixture;
use nrz_bindings::{
    Budget, Limits,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_matrix::{
    Binding, BlockDraft, CheckedOperation, Coverage, DependencyPolicy, Elementwise, EntryDraft,
    ExecutionLimits, ForwardChain, ForwardInput, ForwardOperation, ForwardRestore, Heap,
    HeapLimits, OperationDraft, Outcome, PublishedBundle, ShapeDraft, ShapeLimits, StructureScope,
    ValueBinding,
};
use nrz_scalar::{ArithmeticContext, Scalar};

type Evaluation = Outcome<Vec<PublishedBundle<f64>>>;

const WORK: [usize; 6] = [12, 12, 32, 32, 8, 25];
const ADMISSION: [usize; 6] = [12, 12, 32, 32, 12, 25];

/// All sixteen independent exact box corners are covered by the original source-free energy.
/// ´test:integration:lc-energy-restored-native-box-oracle´
#[test]
fn lc_energy_restored_native_box_oracle() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) =
        fixture.import([[0.25_f64, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]])?;
    let plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import(&plan, &mut heap, DependencyPolicy::Entries)?;
    let components = select(&mut heap, &plan, state.bindings())?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let evaluated = evaluate(&mut heap, &operations, &components, &elements)?;
    let output = crate::kernel_testing::output(evaluated.last().ok_or("energy result")?)?;
    oracle(&heap, output)?;
    drop(state);
    heap.compact()?;
    for result in evaluated {
        assert!(heap.operation_record(result.record()).is_ok());
    }
    for component in components {
        assert!(heap.coordinate_origin(&component).is_ok());
    }
    Ok(())
}

/// Bind every native edge before restoration and attach only its named earlier result.
/// ´test:integration:lc-energy-forward-chain-both-formats´
#[test]
fn lc_energy_forward_chain_both_formats() -> TestResult {
    forward_chain_oracle::<f32>()?;
    forward_chain_oracle::<f64>()?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "the complete energy chain and its resource twins share one fixture"
)]
fn forward_chain_oracle<P: Scalar + 'static>() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut ledger()?,
    )?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let mut projection = Budget::new(Limits::default())?;
    heap.declare_restored_selection(
        &state.bindings()[0],
        &state.bindings()[1],
        &state_plan.contract,
        operations[0].inputs()[0].shape(),
        &mut projection,
    )?;
    assert_eq!(projection.usage().work, 13_630);
    let mut below_projection = Budget::new(Limits {
        work: 13_629,
        ..Limits::default()
    })?;
    let refusal = heap.declare_restored_selection(
        &state.bindings()[0],
        &state.bindings()[1],
        &state_plan.contract,
        operations[0].inputs()[0].shape(),
        &mut below_projection,
    );
    assert!(matches!(
        refusal,
        Err(nrz_matrix::CoordinateError::Live(
            nrz_matrix::LiveBindingError::Adapter(
                nrz_matrix::ReadingAdapterError::Resources(fault)
            )
        ))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 13_630, ..
            })
    ));
    assert_eq!(below_projection.usage().work, 13_629);
    let mut budget = ledger()?;
    let selections = state.bindings()[1..]
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            heap.declare_restored_selection(
                &state.bindings()[0],
                selected,
                &state_plan.contract,
                operations[index].inputs()[0].shape(),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let bytes = u64::try_from(
        size_of::<nrz_matrix::RestoredSelectionDeclaration<P>>()
            + size_of::<Option<ValueBinding<P>>>(),
    )?;
    let mut exact_bytes = Budget::new(Limits {
        output_bytes: bytes,
        ..Limits::default()
    })?;
    ForwardRestore::new(vec![selections[0].clone()], &mut exact_bytes)?;
    let mut below_bytes = Budget::new(Limits {
        output_bytes: bytes - 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        ForwardRestore::new(vec![selections[0].clone()], &mut below_bytes),
        Err(nrz_matrix::ForwardError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed, ..
            } if needed == bytes)
    ));
    assert_eq!(below_bytes.usage().work, 1);
    let mut exact = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    ForwardRestore::new(vec![selections[0].clone()], &mut exact)?;
    assert_eq!(exact.usage().work, 2);
    let mut below = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        ForwardRestore::new(vec![selections[0].clone()], &mut below),
        Err(nrz_matrix::ForwardError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 2, ..
            })
    ));
    assert_eq!(below.usage().work, 1);
    let restore = ForwardRestore::new(selections, &mut budget)?;
    let requests = forward_requests(&operations, &elements, &sources);
    let mut exact_declare = Budget::new(Limits {
        work: 52_445,
        ..Limits::default()
    })?;
    ForwardChain::declare(&heap, restore.clone(), requests.clone(), &mut exact_declare)?;
    assert_eq!(exact_declare.usage().work, 52_445);
    let mut below_declare = Budget::new(Limits {
        work: 52_444,
        ..Limits::default()
    })?;
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), requests.clone(), &mut below_declare),
        Err(nrz_matrix::ForwardError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 52_445, ..
            })
    ));
    assert_eq!(below_declare.usage().work, 52_444);
    let mut chain = ForwardChain::declare(&heap, restore, requests, &mut budget)?;
    assert_eq!(chain.attempted(), 0);
    let mut final_result = None;
    for _ in 0..6 {
        final_result = chain.advance(&mut heap, &ArithmeticContext::new()?, &mut budget)?;
    }
    let result = final_result.ok_or("energy result")?;
    oracle(&heap, crate::kernel_testing::output(&result)?)?;
    assert_eq!(chain.attempted(), 6);
    assert_eq!(chain.restore_status(), nrz_matrix::ForwardStatus::Published);
    for index in 0..2 {
        assert_eq!(
            chain.selection_status(index),
            Some(nrz_matrix::ForwardStatus::Published)
        );
    }
    for step in 0..6 {
        assert_eq!(
            chain.operation_status(step),
            Some(nrz_matrix::ForwardStatus::Published)
        );
        assert!(chain.output(step, 0).is_some());
    }
    assert!(
        chain
            .advance(&mut heap, &ArithmeticContext::new()?, &mut budget)?
            .is_none()
    );
    Ok(())
}

fn forward_requests<P: Scalar>(
    operations: &[CheckedOperation],
    elements: &[ValueBinding<P>],
    sources: &[nrz_matrix::ReadingBinding<P>; 2],
) -> Vec<ForwardOperation<P>> {
    let roles = [
        vec![ForwardInput::Restored(0)],
        vec![ForwardInput::Restored(1)],
        vec![
            ForwardInput::ExistingReading {
                binding: elements[1].clone(),
                reading: sources[1].clone(),
            },
            ForwardInput::Produced { step: 0, output: 0 },
        ],
        vec![
            ForwardInput::ExistingReading {
                binding: elements[0].clone(),
                reading: sources[0].clone(),
            },
            ForwardInput::Produced { step: 1, output: 0 },
        ],
        vec![
            ForwardInput::Produced { step: 2, output: 0 },
            ForwardInput::Produced { step: 3, output: 0 },
        ],
        vec![ForwardInput::Produced { step: 4, output: 0 }],
    ];
    operations
        .iter()
        .cloned()
        .zip(roles)
        .zip(ADMISSION)
        .map(|((operation, inputs), limit)| {
            ForwardOperation::new(operation, inputs, ExecutionLimits::new(4096, limit, limit))
        })
        .collect()
}

/// Wrong projected scope, later producer and execution limit refuse before restoration in both formats.
/// ´test:integration:lc-energy-forward-bind-barrier´
#[test]
fn lc_energy_forward_bind_barrier() -> TestResult {
    bind_barrier::<f32>()?;
    bind_barrier::<f64>()?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "one bind barrier checks every malformed native edge before execution"
)]
fn bind_barrier<P: Scalar + 'static>() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let (owner, operations) = recipe::operations_with_owner(&fixture)?;
    let (mut heap, sources) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut ledger()?,
    )?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let mut budget = ledger()?;
    let selections = state.bindings()[1..]
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            heap.declare_restored_selection(
                &state.bindings()[0],
                selected,
                &state_plan.contract,
                operations[index].inputs()[0].shape(),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let restore = ForwardRestore::new(selections, &mut budget)?;
    let alternate = recipe::operations(&fixture)?;
    let alternate_requests = forward_requests(&alternate, &elements, &sources);
    let mut exact_owner = Budget::new(Limits {
        work: 11,
        ..Limits::default()
    })?;
    assert!(matches!(
        ForwardChain::declare(
            &heap,
            restore.clone(),
            alternate_requests.clone(),
            &mut exact_owner
        ),
        Err(nrz_matrix::ForwardError::WrongOperand)
    ));
    assert_eq!(exact_owner.usage().work, 11);
    let mut below_owner = Budget::new(Limits {
        work: 10,
        ..Limits::default()
    })?;
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), alternate_requests, &mut below_owner),
        Err(nrz_matrix::ForwardError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 11, ..
            })
    ));
    let first = operations[0].inputs()[0].shape();
    let changed_scope = ShapeDraft::new(
        first.domain().clone(),
        first.codomain().clone(),
        vec![BlockDraft::new(
            0..1,
            0..1,
            vec![EntryDraft::Declared(
                first.entries()[0]
                    .scalar_descriptor()
                    .ok_or("first energy entry has no scalar meaning")?
                    .clone(),
            )],
        )],
        StructureScope::CenterOnly,
    )
    .check(std::rc::Rc::clone(&owner), ShapeLimits::default())?;
    let changed_first = OperationDraft::map_elementwise(
        changed_scope,
        operations[0].outputs()[0].shape().clone(),
        Elementwise::Square,
    )?
    .check(ExecutionLimits::default())?;
    let mut wrong_scope = forward_requests(&operations, &elements, &sources);
    wrong_scope[0] = ForwardOperation::new(
        changed_first,
        vec![ForwardInput::Restored(0)],
        ExecutionLimits::new(4096, ADMISSION[0], ADMISSION[0]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), wrong_scope, &mut budget),
        Err(nrz_matrix::ForwardError::WrongOperand)
    ));
    let zero = ShapeDraft::new(
        first.domain().clone(),
        first.codomain().clone(),
        vec![BlockDraft::new(
            0..1,
            0..1,
            vec![EntryDraft::Zero(
                first.entries()[0]
                    .scalar_descriptor()
                    .ok_or("first energy entry has no scalar meaning")?
                    .clone(),
            )],
        )],
        StructureScope::WholeFamily,
    )
    .check(owner, ShapeLimits::default())?;
    let zero_first = OperationDraft::map_elementwise(
        zero,
        operations[0].outputs()[0].shape().clone(),
        Elementwise::Square,
    )?
    .check(ExecutionLimits::default())?;
    let mut wrong_support = forward_requests(&operations, &elements, &sources);
    wrong_support[0] = ForwardOperation::new(
        zero_first,
        vec![ForwardInput::Restored(0)],
        ExecutionLimits::new(4096, ADMISSION[0], ADMISSION[0]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), wrong_support, &mut budget),
        Err(nrz_matrix::ForwardError::WrongOperand)
    ));
    let mut wrong_shape = forward_requests(&operations, &elements, &sources);
    wrong_shape[5] = ForwardOperation::new(
        operations[5].clone(),
        vec![ForwardInput::Produced { step: 0, output: 0 }],
        ExecutionLimits::new(4096, ADMISSION[5], ADMISSION[5]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), wrong_shape, &mut budget),
        Err(nrz_matrix::ForwardError::WrongOperand)
    ));
    let mut missing = forward_requests(&operations, &elements, &sources);
    missing[5] = ForwardOperation::new(
        operations[5].clone(),
        vec![ForwardInput::Produced { step: 6, output: 0 }],
        ExecutionLimits::new(4096, ADMISSION[5], ADMISSION[5]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), missing, &mut budget),
        Err(nrz_matrix::ForwardError::MissingProducer)
    ));
    let mut wrong_category = forward_requests(&operations, &elements, &sources);
    wrong_category[5] = ForwardOperation::new(
        operations[5].clone(),
        vec![ForwardInput::Existing(elements[0].clone())],
        ExecutionLimits::new(4096, ADMISSION[5], ADMISSION[5]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), wrong_category, &mut budget),
        Err(nrz_matrix::ForwardError::Operation(
            nrz_matrix::OperationError::InputMismatch { slot: 0 }
        ))
    ));
    let mut wrong_reading = forward_requests(&operations, &elements, &sources);
    wrong_reading[2] = ForwardOperation::new(
        operations[2].clone(),
        vec![
            ForwardInput::ExistingReading {
                binding: elements[1].clone(),
                reading: sources[0].clone(),
            },
            ForwardInput::Produced { step: 0, output: 0 },
        ],
        ExecutionLimits::new(4096, ADMISSION[2], ADMISSION[2]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), wrong_reading, &mut budget),
        Err(nrz_matrix::ForwardError::WrongProducer)
    ));
    let mut short_limit = forward_requests(&operations, &elements, &sources);
    short_limit[5] = ForwardOperation::new(
        operations[5].clone(),
        vec![ForwardInput::Produced { step: 4, output: 0 }],
        ExecutionLimits::new(4096, WORK[5] - 1, ADMISSION[5]),
    );
    assert!(matches!(
        ForwardChain::declare(&heap, restore.clone(), short_limit, &mut budget),
        Err(nrz_matrix::ForwardError::Operation(
            nrz_matrix::OperationError::ResourceLimit
        ))
    ));
    let requests = forward_requests(&operations, &elements, &sources);
    let mut chain = ForwardChain::declare(&heap, restore, requests, &mut budget)?;
    let mut zero = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    let context = ArithmeticContext::new()?;
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut zero),
        Err(nrz_matrix::ForwardError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 1, ..
            })
    ));
    assert_eq!(chain.attempted(), 1);
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut zero),
        Err(nrz_matrix::ForwardError::Blocked)
    ));
    assert_eq!(chain.attempted(), 1);
    Ok(())
}

/// A separate graph isolates the chain's descendant rule from coarse graph invalidation.
/// ´test:integration:lc-energy-forward-source-retirement´
#[test]
fn lc_energy_forward_source_retirement() -> TestResult {
    for state_write in [false, true] {
        forward_retirement::<f32>(state_write, false)?;
        forward_retirement::<f64>(state_write, false)?;
    }
    Ok(())
}

/// A same-graph element write retires both independent products on their own stale operands.
/// ´test:integration:lc-energy-forward-same-graph-retirement´
#[test]
fn lc_energy_forward_same_graph_retirement() -> TestResult {
    forward_retirement::<f32>(false, true)?;
    forward_retirement::<f64>(false, true)?;
    Ok(())
}

#[expect(
    clippy::too_many_lines,
    reason = "the retirement fixture follows the whole declared dependency chain"
)]
fn forward_retirement<P: Scalar + 'static>(state_write: bool, same_graph: bool) -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let sources = if same_graph {
        sources
    } else {
        let separate_fixture = Fixture::new(["5", "1/10", "1/2000"])?;
        let separate = separate_fixture.import_into(
            &mut heap,
            [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
                .map(|row| row.map(P::from_f64_nearest)),
            &mut ledger()?,
        )?;
        [sources[0].clone(), separate[1].clone()]
    };
    let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut ledger()?,
    )?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let mut budget = ledger()?;
    let selections = state.bindings()[1..]
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            heap.declare_restored_selection(
                &state.bindings()[0],
                selected,
                &state_plan.contract,
                operations[index].inputs()[0].shape(),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let restore = ForwardRestore::new(selections, &mut budget)?;
    let requests = forward_requests(&operations, &elements, &sources);
    let mut chain = ForwardChain::declare(&heap, restore, requests, &mut budget)?;
    for _ in 0..2 {
        assert!(
            chain
                .advance(&mut heap, &ArithmeticContext::new()?, &mut budget)?
                .is_some()
        );
    }
    if state_write {
        heap.replace_reading_entries(
            &state.bindings()[0],
            &[P::from_f64_nearest(3.0), P::from_f64_nearest(0.25)],
            &mut ledger()?,
        )?;
    } else {
        heap.replace_reading_entries(&sources[1], &[P::from_f64_nearest(0.0625)], &mut ledger()?)?;
    }
    assert!(
        chain
            .advance(&mut heap, &ArithmeticContext::new()?, &mut budget)
            .is_err()
    );
    assert_eq!(chain.attempted(), 3);
    assert!(chain.output(0, 0).is_some());
    assert!(chain.output(1, 0).is_some());
    assert!(chain.output(2, 0).is_none());
    if !state_write && !same_graph {
        assert!(
            heap.value_by_symbol(elements[0].symbol(), &elements[0])
                .is_ok(),
            "first element retired"
        );
        let earlier = chain.output(1, 0).ok_or("missing second square")?;
        assert!(
            heap.value_by_symbol(earlier.symbol(), earlier).is_ok(),
            "second square retired"
        );
    }
    let independent = chain.advance(&mut heap, &ArithmeticContext::new()?, &mut budget);
    if state_write || same_graph {
        assert!(matches!(
            independent,
            Err(nrz_matrix::ForwardError::Operation(_))
        ));
        assert!(chain.output(3, 0).is_none());
    } else {
        assert!(independent?.is_some());
        assert!(chain.output(3, 0).is_some());
    }
    assert!(matches!(
        chain.advance(&mut heap, &ArithmeticContext::new()?, &mut budget),
        Err(nrz_matrix::ForwardError::BlockedBy(2))
    ));
    assert!(matches!(
        chain.advance(&mut heap, &ArithmeticContext::new()?, &mut budget),
        Err(nrz_matrix::ForwardError::BlockedBy(4))
    ));
    assert_eq!(chain.attempted(), 6);
    Ok(())
}

/// A pre-attempt same-value state write blocks only the descendants of restoration.
/// ´test:integration:lc-energy-forward-restore-refusal´
#[test]
fn lc_energy_forward_restore_refusal() -> TestResult {
    restore_refusal::<f32>()?;
    restore_refusal::<f64>()?;
    Ok(())
}

fn restore_refusal<P: Scalar + 'static>() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut ledger()?,
    )?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let mut budget = ledger()?;
    let selections = state.bindings()[1..]
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            heap.declare_restored_selection(
                &state.bindings()[0],
                selected,
                &state_plan.contract,
                operations[index].inputs()[0].shape(),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let restore = ForwardRestore::new(selections, &mut budget)?;
    let requests = forward_requests(&operations, &elements, &sources);
    let mut chain = ForwardChain::declare(&heap, restore, requests, &mut budget)?;
    heap.replace_reading_entries(
        &state.bindings()[0],
        &[P::from_f64_nearest(3.0), P::from_f64_nearest(0.25)],
        &mut ledger()?,
    )?;
    let context = ArithmeticContext::new()?;
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut budget),
        Err(nrz_matrix::ForwardError::Coordinate(_))
    ));
    assert!(matches!(
        chain.restore_status(),
        nrz_matrix::ForwardStatus::Refused {
            producer: nrz_matrix::ForwardProducer::Restore,
            class: nrz_matrix::ForwardRefusalClass::Coordinate,
        }
    ));
    assert_eq!(
        chain.selection_status(0),
        Some(nrz_matrix::ForwardStatus::BlockedBy(
            nrz_matrix::ForwardProducer::Restore
        ))
    );
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut budget),
        Err(nrz_matrix::ForwardError::BlockedByRestore)
    ));
    for (step, producer) in [(2, 0), (3, 1), (4, 2), (5, 4)] {
        assert!(
            matches!(
                chain.advance(&mut heap, &context, &mut budget),
                Err(nrz_matrix::ForwardError::BlockedBy(actual)) if actual == producer
            ),
            "step {step}"
        );
    }
    assert_eq!(chain.attempted(), 6);
    Ok(())
}

/// Exhaustion in the second restored selection keeps its cause and stops the suffix.
/// ´test:integration:lc-energy-restored-selection-exhaustion-stops-suffix´
#[test]
fn lc_energy_restored_selection_exhaustion_stops_suffix() -> TestResult {
    restored_selection_exhaustion::<f32>()?;
    restored_selection_exhaustion::<f64>()
}

fn restored_selection_exhaustion<P: Scalar + 'static>() -> TestResult {
    let (mut heap, mut chain, mut budget) = restored_selection_chain::<P>(108_971)?;
    let context = ArithmeticContext::new()?;
    let refusal = chain.advance(&mut heap, &context, &mut budget);
    assert!(matches!(
        refusal,
        Err(nrz_matrix::ForwardError::Coordinate(nrz_matrix::CoordinateError::Exact(fault)))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 108_972, ..
            }) && fault.location.operation == "restored coordinate selection"
    ));
    assert_eq!(budget.usage().work, 108_971);
    assert!(chain.restored_output(0).is_some());
    assert_eq!(chain.restore_status(), nrz_matrix::ForwardStatus::Published);
    assert_eq!(
        chain.selection_status(0),
        Some(nrz_matrix::ForwardStatus::Published)
    );
    assert!(matches!(
        chain.selection_status(1),
        Some(nrz_matrix::ForwardStatus::Refused {
            producer: nrz_matrix::ForwardProducer::Selection(1),
            class: nrz_matrix::ForwardRefusalClass::Exhausted,
        })
    ));
    assert_eq!(
        chain.operation_status(0),
        Some(nrz_matrix::ForwardStatus::BlockedBy(
            nrz_matrix::ForwardProducer::Selection(1)
        ))
    );
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut budget),
        Err(nrz_matrix::ForwardError::Blocked)
    ));
    assert_eq!(chain.attempted(), 1);
    assert_eq!(
        chain.operation_status(1),
        Some(nrz_matrix::ForwardStatus::BlockedBy(
            nrz_matrix::ForwardProducer::Selection(1)
        ))
    );
    let (mut exact_heap, mut exact_chain, mut exact) = restored_selection_chain::<P>(108_972)?;
    assert!(matches!(
        exact_chain.advance(&mut exact_heap, &context, &mut exact),
        Err(nrz_matrix::ForwardError::Coordinate(nrz_matrix::CoordinateError::Exact(fault)))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed, ..
            } if needed > 108_972)
    ));
    assert_eq!(exact.usage().work, 108_972);
    assert!(exact_chain.restored_output(0).is_some());
    assert!(exact_chain.restored_output(1).is_none());
    assert_eq!(
        exact_chain.selection_status(0),
        Some(nrz_matrix::ForwardStatus::Published)
    );
    Ok(())
}

fn restored_selection_chain<P: Scalar + 'static>(
    work: u64,
) -> TestResult<(Heap, ForwardChain<P>, Budget)> {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut ledger()?,
    )?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let mut budget = Budget::new(Limits {
        work,
        ..Limits::default()
    })?;
    let selections = state.bindings()[1..]
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            heap.declare_restored_selection(
                &state.bindings()[0],
                selected,
                &state_plan.contract,
                operations[index].inputs()[0].shape(),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let restore = ForwardRestore::new(selections, &mut budget)?;
    let requests = forward_requests(&operations, &elements, &sources);
    let requests = vec![requests[1].clone(), requests[0].clone()];
    let chain = ForwardChain::declare(&heap, restore, requests, &mut budget)?;
    Ok((heap, chain, budget))
}

/// A refused sibling selection cannot consume a producer that reads the successful selection.
/// ´test:integration:lc-energy-restored-selection-isolates-independent-operation´
#[test]
fn lc_energy_restored_selection_isolates_independent_operation() -> TestResult {
    fn run<P: Scalar + 'static>() -> TestResult {
        let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
        let operations = recipe::operations(&fixture)?;
        let mut heap = Heap::new(HeapLimits::new(16, 1_048_576, 4096))?;
        let sources = fixture.import_into(
            &mut heap,
            [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
                .map(|row| row.map(P::from_f64_nearest)),
            &mut ledger()?,
        )?;
        let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
        let state = super::state_fixture::import_as::<P>(
            &state_plan,
            &mut heap,
            DependencyPolicy::Entries,
            &mut ledger()?,
        )?;
        let elements = super::invariants::selections(&mut heap, &sources)?;
        let mut fillers = Vec::new();
        for _ in 0..5 {
            let filler = heap.import_represented(
                nrz_matrix::Extent::new(1, 1)?,
                &nrz_bindings::Descriptor::ratio(),
                &[P::ONE],
            )?;
            fillers.push(filler.value());
        }
        let mut budget = ledger()?;
        let selections = state.bindings()[1..]
            .iter()
            .enumerate()
            .map(|(index, selected)| {
                heap.declare_restored_selection(
                    &state.bindings()[0],
                    selected,
                    &state_plan.contract,
                    operations[index].inputs()[0].shape(),
                    &mut budget,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        let restore = ForwardRestore::new(selections, &mut budget)?;
        let requests = forward_requests(&operations, &elements, &sources);
        let mut chain = ForwardChain::declare(&heap, restore, requests[..2].to_vec(), &mut budget)?;
        let context = ArithmeticContext::new()?;
        assert!(matches!(
            chain.advance(&mut heap, &context, &mut budget),
            Err(nrz_matrix::ForwardError::Coordinate(_))
        ));
        assert_eq!(
            chain.attempted(),
            0,
            "selection statuses: {:?} {:?}",
            chain.selection_status(0),
            chain.selection_status(1)
        );
        assert_eq!(
            chain.operation_status(0),
            Some(nrz_matrix::ForwardStatus::Pending)
        );
        for filler in fillers {
            heap.retire(filler)?;
        }
        assert!(chain.advance(&mut heap, &context, &mut budget)?.is_some());
        assert!(matches!(
            chain.advance(&mut heap, &context, &mut budget),
            Err(nrz_matrix::ForwardError::BlockedBySelection(1))
        ));
        Ok(())
    }
    run::<f32>()?;
    run::<f64>()
}

fn wrapped_chain<P: Scalar + 'static>() -> TestResult<(Heap, ForwardChain<P>)> {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) = fixture.import::<P>(
        [[0.25, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]]
            .map(|row| row.map(P::from_f64_nearest)),
    )?;
    let state_plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import_as::<P>(
        &state_plan,
        &mut heap,
        DependencyPolicy::Entries,
        &mut ledger()?,
    )?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let mut budget = ledger()?;
    let selections = state.bindings()[1..]
        .iter()
        .enumerate()
        .map(|(index, selected)| {
            heap.declare_restored_selection(
                &state.bindings()[0],
                selected,
                &state_plan.contract,
                operations[index].inputs()[0].shape(),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let restore = ForwardRestore::new(selections, &mut budget)?;
    let requests = forward_requests(&operations, &elements, &sources);
    let chain = ForwardChain::declare(&heap, restore, requests[..2].to_vec(), &mut budget)?;
    Ok((heap, chain))
}

/// A refused first entry publishes nothing and records the original exhausted producer.
/// ´test:integration:lc-energy-forward-before-first-publication-refusal´
#[test]
fn lc_energy_forward_before_first_publication_refusal() -> TestResult {
    before_first_publication::<f32>()?;
    before_first_publication::<f64>()
}

fn before_first_publication<P: Scalar + 'static>() -> TestResult {
    let (mut heap, mut chain) = wrapped_chain::<P>()?;
    let mut budget = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        chain.advance(&mut heap, &ArithmeticContext::new()?, &mut budget),
        Err(nrz_matrix::ForwardError::Exact(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 1, ..
            })
    ));
    assert_eq!(chain.restore_status(), nrz_matrix::ForwardStatus::Pending);
    assert_eq!(
        chain.selection_status(0),
        Some(nrz_matrix::ForwardStatus::Pending)
    );
    assert!(chain.restored_output(0).is_none());
    assert!(chain.output(0, 0).is_none());
    assert_eq!(
        chain.operation_status(0),
        Some(nrz_matrix::ForwardStatus::Refused {
            producer: nrz_matrix::ForwardProducer::Operation(0),
            class: nrz_matrix::ForwardRefusalClass::Exhausted,
        })
    );
    assert!(matches!(
        chain.advance(&mut heap, &ArithmeticContext::new()?, &mut ledger()?),
        Err(nrz_matrix::ForwardError::Blocked)
    ));
    Ok(())
}

/// A wrapped normalization input check consumes the caller allowance and stops the suffix.
/// ´test:integration:lc-energy-forward-normalization-exhaustion´
#[test]
fn lc_energy_forward_normalization_exhaustion() -> TestResult {
    normalization_exhaustion::<f32>()?;
    normalization_exhaustion::<f64>()
}

fn normalization_exhaustion<P: Scalar + 'static>() -> TestResult {
    let (mut heap, mut chain) = wrapped_chain::<P>()?;
    let mut budget = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    })?;
    let context = ArithmeticContext::new()?;
    let refusal = chain.advance(&mut heap, &context, &mut budget);
    assert!(matches!(
        refusal,
        Err(nrz_matrix::ForwardError::Coordinate(
            nrz_matrix::CoordinateError::Reading(nrz_bindings::readings::ReadingError::Algebra(
                fault
            ))
        )) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, needed: 4, ..
        }) && fault.location.operation == "physical reading"
    ));
    assert_eq!(
        chain.restore_status(),
        nrz_matrix::ForwardStatus::Refused {
            producer: nrz_matrix::ForwardProducer::Restore,
            class: nrz_matrix::ForwardRefusalClass::Exhausted,
        }
    );
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut budget),
        Err(nrz_matrix::ForwardError::BlockedByRestore)
    ));
    let (mut heap, mut chain) = wrapped_chain::<P>()?;
    let mut at = Budget::new(Limits {
        work: 4,
        ..Limits::default()
    })?;
    let next = chain.advance(&mut heap, &context, &mut at);
    assert!(matches!(
        next,
        Err(nrz_matrix::ForwardError::Coordinate(
            nrz_matrix::CoordinateError::Reading(nrz_bindings::readings::ReadingError::Algebra(
                fault
            ))
        )) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, needed: 5, ..
        }) && fault.location.operation == "physical reading"
    ));
    assert_eq!(at.usage().work, 4);
    Ok(())
}

/// A wrapped native attachment fault consumes the caller allowance and stops the suffix.
/// ´test:integration:lc-energy-forward-attachment-exhaustion´
#[test]
fn lc_energy_forward_attachment_exhaustion() -> TestResult {
    attachment_exhaustion::<f32>()?;
    attachment_exhaustion::<f64>()
}

fn attachment_exhaustion<P: Scalar + 'static>() -> TestResult {
    let (mut heap, mut chain) = wrapped_chain::<P>()?;
    let context = ArithmeticContext::new()?;
    assert!(
        chain
            .advance(&mut heap, &context, &mut ledger()?)?
            .is_some()
    );
    let mut budget = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    let refusal = chain.advance(&mut heap, &context, &mut budget);
    assert!(matches!(
        refusal,
        Err(nrz_matrix::ForwardError::Exact(fault)) if matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, needed: 2, ..
        })
    ));
    assert!(matches!(
        chain.advance(&mut heap, &context, &mut budget),
        Err(nrz_matrix::ForwardError::Blocked)
    ));
    let (mut heap, mut chain) = wrapped_chain::<P>()?;
    assert!(
        chain
            .advance(&mut heap, &context, &mut ledger()?)?
            .is_some()
    );
    let mut at = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    assert!(chain.advance(&mut heap, &context, &mut at)?.is_some());
    assert_eq!(at.usage().work, 2);
    Ok(())
}

/// Original state and both source or radius writes invalidate every dependent energy operation.
/// ´test:integration:lc-energy-invalidates-original-inputs´
#[test]
fn lc_energy_invalidates_original_inputs() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let plan = super::state_fixture::plan(fixture.law.state().entries())?;
    for change in 0..9 {
        let (mut heap, sources) =
            fixture.import([[0.25_f64, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]])?;
        let state = super::state_fixture::import(&plan, &mut heap, DependencyPolicy::Entries)?;
        let components = select(&mut heap, &plan, state.bindings())?;
        let elements = super::invariants::selections(&mut heap, &sources)?;
        let evaluated = evaluate(&mut heap, &operations, &components, &elements)?;
        match change.cmp(&6) {
            std::cmp::Ordering::Less => {
                super::invariants::mutate(&mut heap, &sources, change)?;
            }
            std::cmp::Ordering::Equal => {
                heap.replace_reading_entries(&state.bindings()[0], &[3.0, 0.25], &mut ledger()?)?;
            }
            std::cmp::Ordering::Greater => {
                let index = change - 7;
                let values = heap.reading_companion_entries(&state.bindings()[0], index)?;
                heap.replace_reading_companion_entries(
                    &state.bindings()[0],
                    index,
                    &values,
                    &mut ledger()?,
                )?;
            }
        }
        let result = evaluated.last().ok_or("energy result")?;
        assert!(heap.operation_record(result.record()).is_err());
        assert!(
            heap.value(crate::kernel_testing::output(result)?.value())
                .is_err()
        );
        for component in &components {
            assert_eq!(heap.coordinate_origin(component).is_ok(), change < 6);
        }
    }
    Ok(())
}

/// Source-free energy and the separately declared driven equation have disjoint experiment inputs.
/// ´test:integration:lc-energy-is-independent-of-driven-experiment´
#[test]
fn lc_energy_is_independent_of_driven_experiment() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let plan = super::state_fixture::plan(fixture.law.state().entries())?;
    for state_write in [false, true] {
        let (mut heap, sources) =
            fixture.import([[0.25_f64, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]])?;
        let state = super::state_fixture::import(&plan, &mut heap, DependencyPolicy::Entries)?;
        let components = select(&mut heap, &plan, state.bindings())?;
        let elements = super::invariants::selections(&mut heap, &sources)?;
        let evaluated = evaluate(&mut heap, &operations, &components, &elements)?;
        let mut resources = crate::phasor_solve_testing::resources::fresh_budget()?;
        let mut driven =
            crate::phasor_solve_testing::case_in_heap(-75.0_f64, 0.0, false, heap, &mut resources)?;
        let publication = driven.publication(&mut resources)?;
        let current = driven.heap.publish_phasor_solve(
            &publication,
            &ArithmeticContext::new()?,
            &mut resources,
        )?;
        let target = if state_write {
            &state.bindings()[0]
        } else {
            &driven.bindings[5]
        };
        let values = driven.heap.reading_entries(target)?;
        driven
            .heap
            .replace_reading_entries(target, &values, &mut ledger()?)?;
        for result in &evaluated {
            assert_eq!(
                driven.heap.operation_record(result.record()).is_ok(),
                !state_write
            );
        }
        assert_eq!(
            driven
                .heap
                .reading_entries(&current.readings().bindings()[0])
                .is_ok(),
            state_write
        );
        for component in &components {
            assert_eq!(
                driven.heap.coordinate_origin(component).is_ok(),
                !state_write
            );
        }
    }
    Ok(())
}

/// Select the restored original state projections, including both radii and fixed references.
fn select(
    heap: &mut Heap,
    plan: &super::state_fixture::Plan,
    state: &[nrz_matrix::ReadingBinding<f64>],
) -> TestResult<Vec<ValueBinding<f64>>> {
    let context = ArithmeticContext::new()?;
    let mut budget = ledger()?;
    let normalized = heap.normalize_reading(&state[0], &plan.contract, &context, &mut budget)?;
    let restored = heap.restore_reading(&normalized, &context, &mut budget)?;
    state[1..]
        .iter()
        .map(|component| {
            Ok(heap.select_restored_reading(&restored, component, &context, &mut budget)?)
        })
        .collect()
}

/// Every intermediate is consumed as its actual native result binding.
fn evaluate(
    heap: &mut Heap,
    operations: &[CheckedOperation],
    components: &[ValueBinding<f64>],
    elements: &[ValueBinding<f64>],
) -> TestResult<Vec<Evaluation>> {
    execute(heap, operations, components, elements, false)
}

/// Resource checks use the actual restored input closure before every native result is published.
fn execute(
    heap: &mut Heap,
    operations: &[CheckedOperation],
    components: &[ValueBinding<f64>],
    elements: &[ValueBinding<f64>],
    boundaries: bool,
) -> TestResult<Vec<Evaluation>> {
    let mut results = Vec::new();
    let mut values: Vec<ValueBinding<f64>> = Vec::new();
    for (index, operation) in operations.iter().enumerate() {
        let inputs = operands(index, components, elements, &values);
        if boundaries {
            native_boundaries(heap, operation, &inputs, ADMISSION[index])?;
            if index == 4 {
                addition_kernel_boundaries(operation)?;
            }
        }
        let limits = ExecutionLimits::new(4096, ADMISSION[index], ADMISSION[index]);
        let bound = Binding::from_symbols(operation.clone(), inputs, limits).validate(heap)?;
        let planned = bound.result_bindings()[0].clone();
        let candidate = bound.evaluate(bound.normalized_inputs()?)?;
        results.push(bound.publish(candidate)?);
        values.push(planned);
    }
    Ok(results)
}

/// The oracle uses exact original dyadic endpoints and never the executor's restored floats.
fn oracle<P: nrz_scalar::Scalar + 'static>(heap: &Heap, output: PublishedBundle<P>) -> TestResult {
    let (center, total, error) = crate::kernel_testing::entry(heap, output, 0)?;
    assert_eq!(
        heap.value(output.value())?.coverage(),
        Coverage::DeclaredBounds
    );
    assert!(Rational::new(37, 128)?.covered(center, error)?);
    for inductance in [15, 17] {
        for capacitance in [15, 17] {
            for voltage in [5, 7] {
                for current in [3, 5] {
                    let voltage = Rational::new(voltage, 2)?;
                    let current = Rational::new(current, 16)?;
                    let electric =
                        Rational::new(capacitance, 256)?.multiply(&voltage.multiply(&voltage)?)?;
                    let magnetic =
                        Rational::new(inductance, 64)?.multiply(&current.multiply(&current)?)?;
                    let target = electric.add(&magnetic)?.divide(&Rational::new(2, 1)?)?;
                    assert!(target.covered(center, total)?);
                }
            }
        }
    }
    Ok(())
}

/// Native Work and registry metadata have literal boundaries, separate from uncovered kernel arrays.
/// ´test:integration:lc-energy-native-owner-costs-and-boundaries´
#[test]
fn lc_energy_native_owner_costs_and_boundaries() -> TestResult {
    let fixture = Fixture::new(["5", "1/10", "1/2000"])?;
    let operations = recipe::operations(&fixture)?;
    let (mut heap, sources) =
        fixture.import([[0.25_f64, 0.015_625, 0.0], [0.0625, 0.003_906_25, 0.0]])?;
    let plan = super::state_fixture::plan(fixture.law.state().entries())?;
    let state = super::state_fixture::import(&plan, &mut heap, DependencyPolicy::Entries)?;
    let components = select(&mut heap, &plan, state.bindings())?;
    let elements = super::invariants::selections(&mut heap, &sources)?;
    let results = execute(&mut heap, &operations, &components, &elements, true)?;
    let mut profiles = Vec::new();
    for result in results {
        let record = heap.operation_record(result.record())?;
        let Some(nrz_matrix::RecipeEvidence::Kernel(evidence)) = record.evidence().first() else {
            return Err("kernel evidence".into());
        };
        let inventory = heap.execution_inventory(result.record())?;
        profiles.push([
            evidence.work(),
            inventory.observed_allocations(),
            inventory.cumulative_payload_bytes(),
            inventory.peak_payload_bytes(),
            inventory.metadata_bytes(),
            inventory.backend_allowance_bytes(),
        ]);
    }
    assert_eq!(profiles, WORK.map(|work| [work, 0, 0, 0, 176, 0]));
    Ok(())
}

/// Metadata and both numerical limits refuse independently before an incomplete result escapes.
fn native_boundaries(
    heap: &mut Heap,
    operation: &CheckedOperation,
    inputs: &[ValueBinding<f64>],
    work: usize,
) -> TestResult {
    for limits in [
        ExecutionLimits::new(4096, work - 1, work),
        ExecutionLimits::new(4096, work, work - 1),
    ] {
        assert!(
            Binding::from_symbols(operation.clone(), inputs.to_vec(), limits)
                .validate(heap)
                .is_err()
        );
    }
    for kind in [1, 2] {
        for (limit, success) in [(176, true), (175, false)] {
            let resources = super::costs::policy(kind, limit, 0)?;
            assert_eq!(
                Binding::from_symbols(
                    operation.clone(),
                    inputs.to_vec(),
                    ExecutionLimits::default()
                )
                .validate_with_resource_budget(heap, &resources)
                .is_ok(),
                success
            );
        }
    }
    Ok(())
}

/// Preserve the exact result bindings between successive native recipe operations.
fn operands(
    index: usize,
    components: &[ValueBinding<f64>],
    elements: &[ValueBinding<f64>],
    values: &[ValueBinding<f64>],
) -> Vec<ValueBinding<f64>> {
    match index {
        0 | 1 => vec![components[index].clone()],
        2 => vec![elements[1].clone(), values[0].clone()],
        3 => vec![elements[0].clone(), values[1].clone()],
        4 => vec![values[2].clone(), values[3].clone()],
        _ => vec![values[4].clone()],
    }
}

/// Addition's eight kernel units are independent of its twelve carried input coordinates.
fn addition_kernel_boundaries(operation: &CheckedOperation) -> TestResult {
    for (work, scratch, success) in [(8, 8, true), (7, 8, false), (8, 7, false)] {
        let draft = nrz_matrix::OperationDraft::add(
            operation.inputs()[0].shape().clone(),
            operation.inputs()[1].shape().clone(),
            nrz_matrix::ShapeLimits::default(),
        )?;
        assert_eq!(
            draft
                .check(ExecutionLimits::new(4096, work, scratch))
                .is_ok(),
            success
        );
    }
    Ok(())
}
