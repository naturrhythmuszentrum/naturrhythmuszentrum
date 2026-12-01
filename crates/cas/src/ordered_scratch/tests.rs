// SPDX-License-Identifier: AGPL-3.0-only
//! Independent small tariffs exercise ordering, replacement and exhaustion before mutation.

use super::{Map, seed_pending};
use crate::budget::{Budget, BudgetKind, Limits};
use crate::error::{Exhaustion, Fault, FaultKind, Location};
use crate::testing::common::TestResult;

/// Stable location for ordered scratch controls.
const AT: Location = Location::new("ordered scratch control");

/// Initial pending storage is checked before allocation without adding Work.
/// ´test:crate:ordered-scratch-seed-pending-staged-boundary´
#[test]
fn seed_pending_staged_boundary() -> TestResult {
    for (bytes, admitted) in [(7, false), (8, true)] {
        let budget = Budget::new(Limits {
            staged_payload_bytes: bytes,
            ..Limits::default()
        })?;
        let result = seed_pending(42_u64, &budget, AT);
        assert_eq!(result.is_ok(), admitted);
        if admitted {
            assert_eq!(result?, vec![42]);
        }
        assert_eq!(budget.usage().work, 0);
    }
    Ok(())
}

/// Three out-of-order keys exercise both search directions and movement.
fn numeric(budget: &mut Budget) -> Result<(), Fault> {
    let mut map = Map::new();
    map.reserve(3, budget, AT)?;
    map.insert(30_u64, 3, budget, AT)?;
    map.insert(10, 1, budget, AT)?;
    map.insert(20, 2, budget, AT)?;
    assert_eq!(map.keys().copied().collect::<Vec<_>>(), [10, 20, 30]);
    assert_eq!(map.get(&20, budget, AT)?, Some(&2));
    assert_eq!(map.insert(20, 4, budget, AT)?, Some(2));
    assert_eq!(map.remove(&10, budget, AT)?, Some(1));
    assert_eq!(map.get(&40, budget, AT)?, None);
    Ok(())
}

/// ´test:crate:ordered-scratch-numeric-work-boundary´
#[test]
fn numeric_work_boundary() -> TestResult {
    // Three inserts, one lookup, one replacement, one removal and one miss: 7*2.
    for prior in [0, 37] {
        for short in [0, 1] {
            let mut budget = Budget::new(Limits {
                work: prior + 14 - short,
                ..Limits::default()
            })?;
            budget.work(prior, AT)?;
            let result = numeric(&mut budget);
            if short == 0 {
                result?;
                assert_eq!(budget.usage().work, prior + 14);
            } else {
                assert!(
                    matches!(result, Err(Fault { kind: FaultKind::Exhausted { budget: BudgetKind::Work, needed, .. }, .. }) if needed == prior + 14)
                );
            }
        }
    }
    Ok(())
}

/// Each logical event pays its query tariff at either serial rank and insertion extreme.
/// ´test:crate:ordered-scratch-serial-rank-events´
#[test]
fn serial_rank_events() -> TestResult {
    type NumericEvent<'a> = dyn FnMut(&mut Map<u64, u64>, &mut Budget) -> Result<(), Fault> + 'a;
    fn run(keys: [u64; 3]) -> TestResult<Vec<u64>> {
        let mut map = Map::new();
        let mut budget = Budget::new(Limits::default())?;
        let mut deltas = Vec::new();
        let mut event = |op: &mut NumericEvent<'_>| {
            let before = budget.usage().work;
            op(&mut map, &mut budget)?;
            deltas.push(budget.usage().work - before);
            Ok::<(), Fault>(())
        };
        event(&mut |m, b| m.insert(keys[0], 1, b, AT).map(|_| ()))?;
        event(&mut |m, b| m.insert(keys[1], 2, b, AT).map(|_| ()))?;
        event(&mut |m, b| m.insert(keys[2], 3, b, AT).map(|_| ()))?;
        event(&mut |m, b| m.get(&keys[0], b, AT).map(|_| ()))?;
        event(&mut |m, b| m.insert(keys[0], 4, b, AT).map(|_| ()))?;
        event(&mut |m, b| m.remove(&keys[1], b, AT).map(|_| ()))?;
        event(&mut |m, b| m.get(&99, b, AT).map(|_| ()))?;
        assert_eq!(map.len(), 2);
        Ok(deltas)
    }
    for keys in [[10, 20, 30], [30, 20, 10], [20, 10, 30]] {
        assert_eq!(run(keys)?, [2; 7]);
    }
    Ok(())
}

/// ´test:crate:ordered-scratch-string-refusal-preserves-entries´
#[test]
fn string_refusal_preserves_entries() -> TestResult {
    let mut budget = Budget::new(Limits {
        work: 13,
        ..Limits::default()
    })?;
    let mut map = Map::new();
    map.reserve(2, &budget, AT)?;
    map.insert("aaaa1", 1, &mut budget, AT)?;
    // A five-byte query prepays seven Work before the second search or insertion.
    let failure = map.insert("aaaa0", 0, &mut budget, AT);
    assert!(matches!(
        failure,
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: BudgetKind::Work,
                needed: 14,
                ..
            },
            ..
        })
    ));
    assert_eq!(budget.usage().work, 7);
    assert_eq!(map.iter().copied().collect::<Vec<_>>(), [("aaaa1", 1)]);
    let mut exact = Budget::new(Limits {
        work: 7,
        ..Limits::default()
    })?;
    map.insert("aaaa0", 0, &mut exact, AT)?;
    assert_eq!(exact.usage().work, 7);
    assert_eq!(map.keys().copied().collect::<Vec<_>>(), ["aaaa0", "aaaa1"]);
    Ok(())
}

/// ´test:crate:ordered-scratch-explicit-growth-work-boundary´
#[test]
fn explicit_growth_work_boundary() -> TestResult {
    // Each fixed-width insertion prepays two Work, independent of spare capacity.
    for physical_spare in [0, 16] {
        for short in [0, 1] {
            let mut map = Map::new();
            map.entries.try_reserve_exact(physical_spare)?;
            let mut budget = Budget::new(Limits {
                work: 10 - short,
                ..Limits::default()
            })?;
            for key in 1_u64..=4 {
                map.insert(key, (), &mut budget, AT)?;
            }
            let result = map.insert(5, (), &mut budget, AT);
            if short == 0 {
                result?;
                assert_eq!(budget.usage().work, 10);
                assert_eq!(map.keys().copied().collect::<Vec<_>>(), [1, 2, 3, 4, 5]);
            } else {
                assert!(matches!(
                    result,
                    Err(Fault {
                        kind: FaultKind::Exhausted {
                            budget: BudgetKind::Work,
                            needed: 10,
                            ..
                        },
                        ..
                    })
                ));
                assert_eq!(budget.usage().work, 8);
                assert_eq!(map.keys().copied().collect::<Vec<_>>(), [1, 2, 3, 4]);
            }
        }
    }
    Ok(())
}

/// ´test:crate:ordered-scratch-large-reservation-work-boundary´
#[test]
fn large_reservation_work_boundary() -> TestResult {
    let mut map = Map::new();
    let mut setup = Budget::new(Limits::default())?;
    map.insert(1_u64, (), &mut setup, AT)?;
    map.insert(2, (), &mut setup, AT)?;
    let budget = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    // Required count 12 exceeds both twice the old target (8) and the floor (4).
    map.reserve(10, &budget, AT)?;
    assert_eq!(map.reserved, 12);
    assert_eq!(budget.usage().work, 0);
    assert_eq!(map.keys().copied().collect::<Vec<_>>(), [1, 2]);
    Ok(())
}

/// ´test:crate:ordered-scratch-second-doubling-work-boundary´
#[test]
fn second_doubling_work_boundary() -> TestResult {
    for physical_spare in [0, 32] {
        for short in [0, 1] {
            let mut map = Map::new();
            map.entries.try_reserve_exact(physical_spare)?;
            let mut budget = Budget::new(Limits {
                work: 18 - short,
                ..Limits::default()
            })?;
            // Eight fixed-width insertions cost sixteen, across logical doubling.
            for key in 1_u64..=8 {
                map.insert(key, (), &mut budget, AT)?;
            }
            assert_eq!(map.reserved, 8);
            assert_eq!(budget.usage().work, 16);
            // The ninth still costs two across the next logical doubling.
            let result = map.insert(9, (), &mut budget, AT);
            if short == 0 {
                result?;
                assert_eq!(map.reserved, 16);
                assert_eq!(budget.usage().work, 18);
                assert_eq!(
                    map.keys().copied().collect::<Vec<_>>(),
                    (1..=9).collect::<Vec<_>>()
                );
            } else {
                assert!(matches!(
                    result,
                    Err(Fault {
                        kind: FaultKind::Exhausted {
                            budget: BudgetKind::Work,
                            needed: 18,
                            ..
                        },
                        ..
                    })
                ));
                assert_eq!(map.reserved, 8);
                assert_eq!(budget.usage().work, 16);
                assert_eq!(
                    map.keys().copied().collect::<Vec<_>>(),
                    (1..=8).collect::<Vec<_>>()
                );
            }
        }
    }
    Ok(())
}

/// ´test:crate:ordered-scratch-full-target-byte-boundary´
#[test]
fn full_target_byte_boundary() -> TestResult {
    // Full target bytes are 32, 64, 128 and 96, even with spare capacity.
    for (live, additional, target) in [(0_u64, 1, 4), (4, 1, 8), (8, 1, 16), (2, 10, 12)] {
        let bytes = u64::try_from(target * std::mem::size_of::<(u64, ())>())?;
        for short in [0, 1] {
            let mut map = Map::new();
            let mut setup = Budget::new(Limits::default())?;
            for key in 1..=live {
                map.insert(key, (), &mut setup, AT)?;
            }
            let previous_target = map.reserved;
            let budget = Budget::new(Limits {
                staged_payload_bytes: bytes - short,
                ..Limits::default()
            })?;
            let result = map.reserve(additional, &budget, AT);
            if short == 0 {
                result?;
                assert_eq!(map.reserved, target);
                assert_eq!(budget.usage().work, 0);
                // A subsequent fitting request still checks the complete retained target.
                let lower = Budget::new(Limits {
                    staged_payload_bytes: bytes - 1,
                    ..Limits::default()
                })?;
                let fault = map
                    .reserve(0, &lower, AT)
                    .expect_err("full retained target");
                assert_eq!(fault.location, AT);
                assert!(matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes, needed, ..
                } if needed == bytes));
                assert_eq!(lower.usage().work, 0);
            } else {
                let fault = result.expect_err("full target one below");
                assert_eq!(fault.location, AT);
                assert!(matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes, needed, ..
                } if needed == bytes));
                assert_eq!(map.reserved, previous_target);
                assert_eq!(budget.usage().work, 0);
            }
            assert_eq!(
                map.keys().copied().collect::<Vec<_>>(),
                (1..=live).collect::<Vec<_>>()
            );
        }
    }
    Ok(())
}

/// ´test:crate:ordered-scratch-allocation-refusal-preserves-target´
#[test]
fn allocation_refusal_retry_preserves_target() -> TestResult {
    let mut map = Map::new();
    let mut setup = Budget::new(Limits::default())?;
    for key in 1_u64..=4 {
        map.insert(key, (), &mut setup, AT)?;
    }
    let capacity = map.entries.capacity();
    // Vec rejects byte sizes above isize::MAX before attempting a physical allocation.
    // The product still fits u64 on the supported platform, so the byte check succeeds.
    let count = (usize::MAX / 2) / std::mem::size_of::<(u64, ())>() + 1;
    let budget = Budget::new(Limits {
        staged_payload_bytes: u64::MAX,
        work: 12,
        ..Limits::default()
    })?;
    for _attempt in 1..=2 {
        assert!(matches!(
            map.reserve(count - map.len(), &budget, AT),
            Err(Fault {
                kind: FaultKind::Exhausted {
                    reason: Exhaustion::Allocation,
                    ..
                },
                ..
            })
        ));
        assert_eq!(budget.usage().work, 0);
        assert_eq!(map.reserved, 4);
        assert_eq!(map.entries.capacity(), capacity);
        assert_eq!(map.keys().copied().collect::<Vec<_>>(), [1, 2, 3, 4]);
    }
    // Neither failed attempt advances the logical target.
    map.reserve(1, &budget, AT)?;
    assert_eq!(map.reserved, 8);
    assert_eq!(budget.usage().work, 0);
    assert_eq!(map.keys().copied().collect::<Vec<_>>(), [1, 2, 3, 4]);
    Ok(())
}
