// SPDX-License-Identifier: AGPL-3.0-only
//! Independently enumerated one-input storage includes sixty-three vacant native/core slots.

use super::super::{
    admission::Refusal,
    gate::Gate,
    node::Node,
    owner::{Backing, Capacities, Owner},
};
use super::fixture::TestResult;
use crate::heap::identity::Key;
use crate::heap::resources::{ResourcePlan, ResourcePolicy};
use crate::loan::graph::{
    sink,
    walk::{Error, Kind},
};
use crate::loan::lc_shape::tests::output::{Setup, setup};
use crate::{ExecutionAccount, Extent, Heap, LoanError, ValueId, ValueStamp, ValueVersion};
use nrz_bindings::{
    BindingSymbols, Budget, Descriptor, Limits,
    readings::algebra::{FaultKind, limits::BudgetKind},
};
use nrz_scalar::Scalar;
use std::rc::Rc;

/// The proposed input has one attempt; the vacant pool does not create extra sink records.
const CAPACITY: Capacities = Capacities {
    nodes: 64,
    edges: 0,
    scopes: 0,
    drive: 100,
    records: 3,
    words: 19,
    witnesses: 0,
};

/// Known O ABI: shared376 + nodes64*136 + ready8 + stack64*16 + marks64*8 = 10,624.
/// Known K ABI: shared144 + records3*88 + evidence19*8 + account registration24 = 584.
/// Adapter header: two vector headers48, six pointer/identity/size words48, two pointers16, cleanup32.
/// Its gate contains graph8, persistent overlap8, ceilings16, optional exact byte record32, three bools and alignment padding5.
pub(super) fn inventory<P: Scalar>() -> (usize, usize) {
    assert_eq!(size_of::<Backing<'_, P, 5>>(), 144);
    assert_eq!(size_of::<Gate>(), 72);
    assert_eq!(size_of::<Kind>(), 1);
    assert_eq!(size_of::<sink::admission::Node>(), 48);
    // Native variants have their actual owning-layer ABI; they occupy one inline slot, not extra buffers.
    let native = size_of::<Node<'_, P, 5>>();
    let retained = 10_624 + 584 + 144 + 16 + 72 + 64 * (native + 8);
    // Caller proposal buffer, private kind buffer, and private destination buffer coexist.
    (retained, native + 1 + 48)
}

/// The native baseline is observed through its pre-existing owning interface, not the adapter planner.
pub(super) fn run<P: Scalar + 'static>() -> TestResult {
    let mut case = setup::<P>(Limits::default(), [2, 3, 2])?;
    let work = case.heap.resource_work()?;
    install_fixed_cover::<P>(&mut case.heap)?;
    assert_eq!(case.heap.resource_work()?, work);
    let native = case.heap.resource_bytes()?;
    assert_eq!(native, 1_848);
    assert_eq!(case.heap.symbols.residence()?.direct, 456);
    for short in [false, true] {
        let ceiling = u64::try_from(native)? - u64::from(short);
        let account = ExecutionAccount::new(Budget::new(Limits {
            payload_bytes: ceiling,
            staged_payload_bytes: ceiling,
            ..Limits::default()
        })?)?;
        let gate = Rc::new(Gate::new(&account));
        let mut account = account;
        let result =
            super::super::gate::run(&gate, (0, 0), &mut case.heap, &mut account, |heap, _| {
                heap.preflight_resources_scoped(
                    ResourcePlan::default(),
                    ResourcePolicy::compatibility(),
                    Some(0),
                )
            });
        if short {
            assert_eq!(ceiling, 1_847);
            assert!(result.is_err());
        } else {
            result??;
        }
    }
    drop(case);
    let (owned, temporary) = inventory::<P>();
    let retained = u64::try_from(native + owned)?;
    let staged = u64::try_from(native + owned + temporary)?;
    for (dimension, bound) in [
        (BudgetKind::PayloadBytes, retained),
        (BudgetKind::StagedPayloadBytes, staged),
    ] {
        for short in [false, true] {
            boundary::<P>(dimension, bound, short, native)?;
        }
    }
    let mut vacant = setup::<P>(Limits::default(), [2, 3, 2])?;
    let work = vacant.heap.resource_work()?;
    let symbols = BindingSymbols::declare(
        &Descriptor::ratio(),
        [1, 1],
        [false, false],
        &mut Budget::new(Limits::default())?,
    )?;
    let cover = vacant.heap.symbols.prepare(
        Key {
            slot: 3,
            generation: 1,
        },
        ValueStamp {
            id: ValueId(1),
            version: ValueVersion(1),
        },
        symbols.value(),
        4,
    )?;
    drop(cover);
    assert!(vacant.heap.symbols.residence()?.direct > 0);
    assert_eq!(vacant.heap.resource_work()?, work);
    cover_replacement_boundary::<P>()?;
    cover_replacement_with_graph_owner::<P>()?;
    Ok(())
}

/// A borrowed adapter owner supplies actual graph evidence beside the old native cover table.
fn cover_replacement_with_graph_owner<P: Scalar + 'static>() -> TestResult {
    let Setup {
        mut heap,
        mut account,
        inventory,
        axes,
        registry,
        ..
    } = setup::<P>(Limits::default(), [2, 3, 2])?;
    let declaration = inventory
        .input(0)
        .ok_or("original source")?
        .source(&axes, &mut account)?;
    install_fixed_cover::<P>(&mut heap)?;
    for _ in 0..16 {
        let end = heap.descriptors.slots.planned_cover_end(1)?;
        if heap
            .symbols
            .cover_table_growth(end, heap.limits.descriptors)?
            .0
            != 0
        {
            break;
        }
        install_fixed_cover::<P>(&mut heap)?;
    }
    let end = heap.descriptors.slots.planned_cover_end(1)?;
    let (growth, old) = heap
        .symbols
        .cover_table_growth(end, heap.limits.descriptors)?;
    assert!(growth > 0 && old > 0);
    let proposal = vec![Node::input(declaration)];
    let owner = Owner::admit(
        proposal,
        &[1],
        CAPACITY,
        &inventory,
        &registry,
        &[],
        &heap,
        &mut account,
    )
    .map_err(|refusal| refusal.error)?;
    let graph = owner.graph_bytes(&[], &mut account)?;
    assert!(graph > 0);
    let plan = ResourcePlan {
        retained: growth,
        scratch: old.checked_mul(2).ok_or(crate::HeapError::Capacity)?,
        ..ResourcePlan::default()
    };
    let result = super::super::gate::run(
        &owner.backing.gate,
        (graph, 0),
        &mut heap,
        &mut account,
        |heap, _| heap.preflight_resources_scoped(plan, ResourcePolicy::compatibility(), Some(old)),
    )?;
    result?;
    Ok(())
}

/// An existing graph row and the old binding table coexist with the replacement.
fn cover_replacement_boundary<P: Scalar + 'static>() -> TestResult {
    let mut heap = Heap::new(crate::HeapLimits::default())?;
    for _ in 0..4 {
        install_fixed_cover::<P>(&mut heap)?;
    }
    let old_work = heap.resource_work()?;
    let native = heap.resource_bytes()?;
    let end = heap.descriptors.slots.planned_cover_end(1)?;
    let (growth, old) = heap
        .symbols
        .cover_table_growth(end, heap.limits.descriptors)?;
    assert_eq!((growth, old), (448, 448));
    let graph = 16_usize;
    let retained = native + graph + growth;
    let staged = retained + old;
    let plan = ResourcePlan {
        retained: growth,
        scratch: 2 * old,
        ..ResourcePlan::default()
    };
    for (staged_fault, exact) in [(false, retained), (true, staged)] {
        for short in [false, true] {
            let account = ExecutionAccount::new(Budget::new(Limits {
                payload_bytes: u64::try_from(if staged_fault { retained } else { exact })?
                    - u64::from(short && !staged_fault),
                staged_payload_bytes: u64::try_from(if staged_fault { exact } else { staged })?
                    - u64::from(short && staged_fault),
                ..Limits::default()
            })?)?;
            let gate = Rc::new(Gate::new(&account));
            let mut account = account;
            let result =
                super::super::gate::run(&gate, (graph, 0), &mut heap, &mut account, |heap, _| {
                    heap.preflight_resources_scoped(
                        plan,
                        ResourcePolicy {
                            output: u64::MAX,
                            staged: u64::MAX,
                        },
                        Some(old),
                    )
                });
            assert_eq!(result.is_ok_and(|inner| inner.is_ok()), !short);
            assert_eq!(heap.resource_work()?, old_work);
        }
    }
    let account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
    let gate = Rc::new(Gate::new(&account));
    let mut account = account;
    let missing =
        super::super::gate::run(&gate, (graph, 0), &mut heap, &mut account, |heap, _| {
            heap.preflight_resources_scoped(
                plan,
                ResourcePolicy {
                    output: u64::MAX,
                    staged: u64::MAX,
                },
                None,
            )
        })?;
    assert!(matches!(missing, Err(crate::HeapError::Capacity)));
    assert_eq!(heap.symbols.table_capacities().0, 4);
    Ok(())
}

fn install_fixed_cover<P: Scalar + 'static>(heap: &mut Heap) -> TestResult {
    let _ = heap.import_represented(Extent::new(1, 1)?, &Descriptor::ratio(), &[P::ONE])?;
    Ok(())
}

/// Every boundary starts a new immutable original ledger and completes setup under that ceiling.
fn boundary<P: Scalar + 'static>(
    dimension: BudgetKind,
    bound: u64,
    short: bool,
    native: usize,
) -> TestResult {
    let mut limits = Limits::default();
    if dimension == BudgetKind::PayloadBytes {
        limits.payload_bytes = bound - u64::from(short);
    } else {
        limits.staged_payload_bytes = bound - u64::from(short);
    }
    let Setup {
        mut heap,
        mut account,
        inventory,
        axes,
        registry,
        ..
    } = setup::<P>(limits, [2, 3, 2])?;
    install_fixed_cover::<P>(&mut heap)?;
    let declaration = inventory
        .input(0)
        .ok_or("original source")?
        .source(&axes, &mut account)?;
    assert_eq!(heap.resource_bytes()?, native);
    crate::loan::charge(&mut account.ledger, 13)?;
    let before = account.usage().work;
    let proposal = vec![Node::input(declaration)];
    let original = proposal.as_ptr();
    let result = Owner::admit(
        proposal,
        &[1],
        CAPACITY,
        &inventory,
        &registry,
        &[],
        &heap,
        &mut account,
    );
    if short {
        let Err(Refusal {
            nodes,
            error: Error::Native(LoanError::Budget(error)),
        }) = result
        else {
            return Err("adapter byte boundary".into());
        };
        assert_eq!(nodes.as_ptr(), original);
        let FaultKind::Exhausted {
            budget,
            needed,
            limit,
            ..
        } = error.kind
        else {
            return Err("original exhausted byte dimension".into());
        };
        assert_eq!(budget, dimension);
        assert_eq!((needed, limit), (bound, bound - 1));
        assert_eq!(sink::live_bytes(&account)?, 0);
    } else {
        let owner = result.map_err(|Refusal { error, .. }| error)?;
        assert_eq!(owner.backing.nodes.capacity(), 64);
        assert_eq!(owner.backing.nodes.len(), 1);
        assert_eq!(owner.backing.boundaries.capacity(), 64);
        assert_eq!(owner.backing.core.reservation.backing.nodes.len(), 64);
        drop(owner);
    }
    assert!(account.usage().work > before);
    Ok(())
}
