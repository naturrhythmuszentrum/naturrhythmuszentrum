// SPDX-License-Identifier: AGPL-3.0-only
//! Independent original-cell sets determine transport between compacted occupations.
//!
//! # Test index
//!
//! | Test | Level | Purpose |
//! |------|-------|---------|
//! | [`mask_gather_transport_independent_sets`] | unit | Original-cell sets across dense and compacted layouts. |
//! | [`mask_gather_transport_nested_and_stale`] | unit | Nested, stale and unrelated association refusals. |
//! | [`mask_gather_transport_literal_work_boundary`] | unit | Complete exact and one-below Work. |
//! | [`mask_gather_transport_entry_and_remainder`] | unit | Atomic entry and remainder with prior spend. |
//! | [`mask_gather_transport_hit_positions`] | unit | Hit position and source population do not choose the tariff. |
//! | [`mask_gather_transport_absent_and_empty_gathers`] | unit | Absent and empty source gathers add no lookup Work. |
//! | [`mask_gather_transport_observation_equivalence`] | unit | Observation leaves results and Work unchanged. |

use super::{TestResult, assert_mask, fixture, pattern, publish};
use crate::{HeapError, MaskError};
use nrz_bindings::{Budget, Limits};
use std::collections::BTreeSet;

/// Dense, compacted and sibling layouts agree through original associations, including empty sets.
/// ´test:unit:mask-gather-transport-independent-sets´
#[test]
fn mask_gather_transport_independent_sets() -> TestResult {
    for source_kind in 0..5 {
        for target_kind in 0..5 {
            let (mut heap, root, identity, mut budget) = fixture(65)?;
            let source_set = pattern(65, source_kind);
            let target_set = pattern(65, target_kind);
            let source = publish(&mut heap, root, &source_set, &mut budget)?;
            let target = publish(&mut heap, root, &target_set, &mut budget)?;
            let source_capacity = if source_set.is_empty() { 0 } else { 65 };
            let target_capacity = if target_set.is_empty() { 0 } else { 65 };
            let compact_source =
                heap.compact_mask(identity, source, source_capacity, 65, &mut budget)?;
            let compact_target =
                heap.compact_mask(identity, target, target_capacity, 65, &mut budget)?;
            let expected = target_set
                .iter()
                .enumerate()
                .filter_map(|(position, original)| {
                    source_set.contains(original).then_some(position)
                })
                .collect::<BTreeSet<_>>();
            for input in [source, compact_source] {
                let moved =
                    heap.transport_gather_mask(input, compact_target.layout(), &mut budget)?;
                assert_mask(&heap, moved, &expected)?;
            }
            let restored = heap.transport_gather_mask(compact_source, root, &mut budget)?;
            assert_mask(&heap, restored, &source_set)?;
            // Root retirement cannot erase original-index metadata retained by both compacted layouts.
            heap.retire_cell_layout(root, &mut budget)?;
            let moved =
                heap.transport_gather_mask(compact_source, compact_target.layout(), &mut budget)?;
            assert_mask(&heap, moved, &expected)?;
        }
    }
    Ok(())
}

/// Nested compaction retains original cells rather than interpreting intermediate row numbers.
/// ´test:unit:mask-gather-transport-nested-and-stale´
#[test]
fn mask_gather_transport_nested_and_stale() -> TestResult {
    let (mut heap, root, identity, mut budget) = fixture(65)?;
    let source = heap.create_mask(root, &[1, 7, 64], &mut budget)?;
    let compact = heap.compact_mask(identity, source, 4, 3, &mut budget)?;
    let subset = heap.create_mask(compact.layout(), &[1, 2], &mut budget)?;
    let compact_identity =
        heap.mask_correspondence(compact.layout(), compact.layout(), &mut budget)?;
    let nested = heap.compact_mask(compact_identity, subset, 3, 2, &mut budget)?;
    let restored = heap.transport_gather_mask(nested, root, &mut budget)?;
    assert_mask(&heap, restored, &[7, 64].into_iter().collect())?;
    let (foreign, foreign_layout, _, _) = fixture(65)?;
    drop(foreign);
    assert!(matches!(
        heap.transport_gather_mask(nested, foreign_layout, &mut budget),
        Err(MaskError::Heap(HeapError::ForeignHandle))
    ));
    heap.retire_mask(nested, &mut budget)?;
    assert!(matches!(
        heap.transport_gather_mask(nested, root, &mut budget),
        Err(MaskError::Heap(HeapError::StaleHandle))
    ));
    let axis = heap.create_cell_axis(65, &mut budget)?;
    let unrelated = heap.create_cell_layout(
        axis,
        crate::Layout::contiguous(crate::Extent::new(65, 1)?)?,
        &mut budget,
    )?;
    assert!(matches!(
        heap.transport_gather_mask(compact, unrelated, &mut budget),
        Err(MaskError::LayoutMismatch)
    ));
    Ok(())
}

/// Two entry units, six prepaid target/source units, one inventory unit, one initialized
/// word and one publication-scan unit total eleven.
/// ´test:unit:mask-gather-transport-literal-work-boundary´
#[test]
fn mask_gather_transport_literal_work_boundary() -> TestResult {
    for (work, succeeds) in [(10, false), (11, true)] {
        let (mut heap, root, identity, mut preparation) = fixture(4)?;
        let source = heap.create_mask(root, &[1, 3], &mut preparation)?;
        let compact = heap.compact_mask(identity, source, 4, 2, &mut preparation)?;
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        let before = heap.mask_storage_bytes(&mut preparation)?;
        let result = heap.transport_gather_mask(compact, root, &mut budget);
        assert_eq!(result.is_ok(), succeeds);
        if succeeds {
            assert_eq!(budget.usage().work, 11);
            assert_mask(&heap, result?, &[1, 3].into_iter().collect())?;
        } else {
            assert!(matches!(result, Err(MaskError::Budget(_))));
            assert_eq!(heap.mask_storage_bytes(&mut preparation)?, before);
        }
    }
    Ok(())
}

/// Entry and remainder refusals preserve a caller's prior Work and publish no mask.
/// ´test:unit:mask-gather-transport-entry-and-remainder´
#[test]
fn mask_gather_transport_entry_and_remainder() -> TestResult {
    for (allowance, spent) in [(0, 0), (1, 0), (2, 2), (7, 2), (8, 8)] {
        let (mut heap, root, identity, mut preparation) = fixture(4)?;
        let source = heap.create_mask(root, &[1, 3], &mut preparation)?;
        let compact = heap.compact_mask(identity, source, 4, 2, &mut preparation)?;
        let mut budget = Budget::new(Limits {
            work: 7 + allowance,
            ..Limits::default()
        })?;
        budget.work(7, super::super::AT)?;
        let before = heap.masks.masks.iter().count();
        let result = heap.transport_gather_mask(compact, root, &mut budget);
        assert!(matches!(result, Err(MaskError::Budget(_))));
        assert_eq!(budget.usage().work, 7 + spent);
        assert_eq!(heap.masks.masks.iter().count(), before);
    }
    let (mut heap, root, identity, mut preparation) = fixture(4)?;
    let source = heap.create_mask(root, &[1, 3], &mut preparation)?;
    let compact = heap.compact_mask(identity, source, 4, 2, &mut preparation)?;
    let mut budget = Budget::new(Limits::default())?;
    budget.work(7, super::super::AT)?;
    let (foreign, foreign_layout, _, _) = fixture(4)?;
    drop(foreign);
    assert!(matches!(
        heap.transport_gather_mask(compact, foreign_layout, &mut budget),
        Err(MaskError::Heap(HeapError::ForeignHandle))
    ));
    assert_eq!(budget.usage().work, 9);
    let axis = heap.create_cell_axis(4, &mut preparation)?;
    let unrelated = heap.create_cell_layout(
        axis,
        crate::Layout::contiguous(crate::Extent::new(4, 1)?)?,
        &mut preparation,
    )?;
    let mut budget = Budget::new(Limits::default())?;
    budget.work(7, super::super::AT)?;
    assert!(matches!(
        heap.transport_gather_mask(compact, unrelated, &mut budget),
        Err(MaskError::LayoutMismatch)
    ));
    assert_eq!(budget.usage().work, 9);
    let limits = Limits {
        output_bytes: 0,
        ..Limits::default()
    };
    let mut budget = Budget::new(limits)?;
    budget.work(7, super::super::AT)?;
    let before = heap.masks.masks.iter().count();
    let refusal = heap.transport_gather_mask(compact, root, &mut budget);
    assert!(matches!(refusal, Err(MaskError::Budget(_))));
    assert_eq!(budget.usage().work, 16);
    assert_eq!(heap.masks.masks.iter().count(), before);
    Ok(())
}

/// One target prepays the same source population for early, late and missed lookups.
/// ´test:unit:mask-gather-transport-hit-positions´
#[test]
fn mask_gather_transport_hit_positions() -> TestResult {
    let mut totals = Vec::new();
    for target_cell in [0, 7, 15, 16] {
        let (mut heap, root, identity, mut preparation) = fixture(17)?;
        let source = heap.create_mask(root, &(0..16).collect::<Vec<_>>(), &mut preparation)?;
        let compact_source = heap.compact_mask(identity, source, 16, 16, &mut preparation)?;
        let target = heap.create_mask(root, &[target_cell], &mut preparation)?;
        let compact_target = heap.compact_mask(identity, target, 1, 1, &mut preparation)?;
        let mut budget = Budget::new(Limits::default())?;
        let moved =
            heap.transport_gather_mask(compact_source, compact_target.layout(), &mut budget)?;
        let expected = if target_cell == 16 {
            BTreeSet::new()
        } else {
            std::iter::once(0).collect()
        };
        assert_mask(&heap, moved, &expected)?;
        totals.push(budget.usage().work);
    }
    assert!(totals.iter().all(|&work| work == totals[0]));
    assert_eq!(totals[0], 22);
    // At most five comparisons were reached, so N=16 raises this complete receipt.
    let former_maximum = 2 + 1 + 5 + 3;
    assert!(totals[0] > former_maximum);
    Ok(())
}

/// Absent and empty source gathers add nothing to the target association count.
/// ´test:unit:mask-gather-transport-absent-and-empty-gathers´
#[test]
fn mask_gather_transport_absent_and_empty_gathers() -> TestResult {
    let (mut heap, root, identity, mut preparation) = fixture(4)?;
    let dense = heap.create_mask(root, &[1, 3], &mut preparation)?;
    let none = heap.create_mask(root, &[], &mut preparation)?;
    let empty = heap.compact_mask(identity, none, 0, 4, &mut preparation)?;
    for (source, expected) in [(dense, vec![1, 3]), (empty, Vec::new())] {
        let mut budget = Budget::new(Limits::default())?;
        let moved = heap.transport_gather_mask(source, root, &mut budget)?;
        // Entry 2, T=4, N=0, then inventory, one word and publication.
        assert_eq!(budget.usage().work, 9);
        assert_mask(&heap, moved, &expected.into_iter().collect())?;
    }
    Ok(())
}

/// A subscriber changes neither the gathered set nor its caller Work.
/// ´test:unit:mask-gather-transport-observation-equivalence´
#[test]
fn mask_gather_transport_observation_equivalence() -> TestResult {
    #[derive(Clone)]
    struct Enabled(std::sync::Arc<std::sync::atomic::AtomicBool>);
    struct Operation(bool);
    impl tracing::field::Visit for Operation {
        fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
            self.0 |=
                field.name() == "operation" && format!("{value:?}") == "\"mask gather transport\"";
        }
    }
    impl tracing::Subscriber for Enabled {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            let mut operation = Operation(false);
            event.record(&mut operation);
            if event.metadata().name() == "nrz.layout" && operation.0 {
                self.0.store(true, std::sync::atomic::Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }
    let run = || -> TestResult<(u64, Vec<usize>)> {
        let (mut heap, root, identity, mut preparation) = fixture(4)?;
        let source = heap.create_mask(root, &[1, 3], &mut preparation)?;
        let compact = heap.compact_mask(identity, source, 4, 2, &mut preparation)?;
        let mut budget = Budget::new(Limits::default())?;
        let moved = heap.transport_gather_mask(compact, root, &mut budget)?;
        let view = heap.mask(moved, moved.layout())?;
        let mut cells = Vec::new();
        for cell in 0..4 {
            if view.contains(cell)? {
                cells.push(cell);
            }
        }
        Ok((budget.usage().work, cells))
    };
    let seen = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let enabled = crate::observer_dispatch::with_observer(Enabled(seen.clone()), || {
        tracing::callsite::rebuild_interest_cache();
        run()
    })?;
    assert!(seen.load(std::sync::atomic::Ordering::Relaxed));
    let disabled =
        crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::default(), run)?;
    assert_eq!(enabled, disabled);
    Ok(())
}
