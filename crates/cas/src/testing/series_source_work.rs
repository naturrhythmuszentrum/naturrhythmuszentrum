// SPDX-License-Identifier: AGPL-3.0-only
//! Complete source operations retain caller spend, simultaneous buffers and exact rollback.

use super::common::{TestResult, default_budget};
use super::series_boundaries::KINDS;
use super::series_source::{Fixture, lifted, setup, statement};
use crate::test_api::limits::{Budget, BudgetKind};
use crate::test_api::{FaultKind, InvalidCode, Location};

/// Four direct laws/seeds and eight original-operator lifted applications.
fn fixture(kind: usize, reordered: bool, output: bool) -> TestResult<Fixture> {
    if kind < 4 {
        setup(kind, 6, reordered, output)
    } else {
        lifted(kind - 4, reordered)
    }
}

/// Every retry starts from identical syntax, earlier facts, reuse state and prior caller usage.
#[expect(
    clippy::too_many_lines,
    reason = "The complete source attempt keeps its route and caller-scope control together"
)]
pub(crate) fn attempt(
    mode: usize,
    kind: usize,
    dimension: BudgetKind,
    amount: u64,
) -> TestResult<(bool, u64)> {
    let mut limits = super::half_pi_limits::ceiling(dimension, amount);
    match dimension {
        BudgetKind::JetOrder => limits.jet_order = amount,
        BudgetKind::JetEntries => limits.jet_entries = amount,
        _ => {}
    }
    if matches!(
        dimension,
        BudgetKind::ComponentBits | BudgetKind::IntermediateBits
    ) && amount == 0
    {
        assert_eq!(
            Budget::new(limits).expect_err("positive bit policy").kind,
            FaultKind::Invalid(InvalidCode::Policy)
        );
        return Ok((false, 0));
    }
    let mut budget = Budget::new(limits)?;
    let at = Location::new("complete source boundary");
    budget.work(37, at)?;
    let mut f = fixture(kind, false, !matches!(mode, 1 | 2))?;
    let prior = if mode >= 2 {
        Some(
            f.base
                .cas
                .expand_series_source(&f.request, &f.proofs, &mut default_budget()?)?,
        )
    } else {
        None
    };
    if mode == 4 {
        let bytes = f
            .base
            .cas
            .export_witness(prior.as_ref().ok_or("prior")?, &mut default_budget()?)?;
        f = super::series_source::receiver(kind, 6, true)?;
        let before = f.base.cas.canonical_snapshot(&mut default_budget()?)?;
        let result = budget.with_retained_payload(113, at, |budget| {
            f.base
                .cas
                .replay(
                    &bytes,
                    f.expected
                        .as_ref()
                        .ok_or_else(|| crate::test_api::Fault::invalid(InvalidCode::Rule, at))?,
                    budget,
                )
                .map(|_| ())
        });
        return Ok(result_row(
            result,
            before == f.base.cas.canonical_snapshot(&mut default_budget()?)?,
            &budget,
            mode,
            kind,
            dimension,
            amount,
        ));
    }
    let before = f.base.cas.canonical_snapshot(&mut default_budget()?)?;
    let expected = f.expected.as_ref().map(statement).transpose()?;
    let result = budget.with_retained_payload(113, at, |budget| {
        let caller_scope = budget.limits().staged_payload_bytes;
        let result = match mode {
            0 => f
                .base
                .cas
                .check_series_source(
                    expected
                        .ok_or_else(|| crate::test_api::Fault::invalid(InvalidCode::Rule, at))?,
                    &f.certificate,
                    &f.proofs,
                    budget,
                )
                .map(|_| ()),
            1 | 2 => f
                .base
                .cas
                .expand_series_source(&f.request, &f.proofs, budget)
                .map(|_| ()),
            3 => f
                .base
                .cas
                .export_witness(
                    prior
                        .as_ref()
                        .ok_or_else(|| crate::test_api::Fault::invalid(InvalidCode::Rule, at))?,
                    budget,
                )
                .map(|_| ()),
            _ => Err(crate::test_api::Fault::invalid(InvalidCode::Rule, at)),
        };
        if mode == 0 {
            assert_eq!(budget.limits().staged_payload_bytes, caller_scope);
        }
        result
    });
    Ok(result_row(
        result,
        before == f.base.cas.canonical_snapshot(&mut default_budget()?)?,
        &budget,
        mode,
        kind,
        dimension,
        amount,
    ))
}

/// Resource exhaustion retains earlier canonical state and never refunds caller Work.
fn result_row(
    result: Result<(), crate::test_api::Fault>,
    unchanged: bool,
    budget: &Budget,
    mode: usize,
    kind: usize,
    dimension: BudgetKind,
    amount: u64,
) -> (bool, u64) {
    match result {
        Ok(()) => {
            if kind == 3 && dimension == BudgetKind::StagedPayloadBytes {
                let registered = match mode {
                    0 | 1 | 4 => 919 + 128,
                    2 => 2 * 919 + 128,
                    // Export reads the existing owner without registering it
                    // in this request ledger.
                    3 => 0,
                    _ => unreachable!("source route"),
                };
                assert_eq!(budget.registered_judgment_bytes(), registered);
            }
            (true, budget.usage().work)
        }
        Err(fault) => {
            if kind == 3 && dimension == BudgetKind::StagedPayloadBytes {
                // The refusing transaction returns its provisional owner to the
                // original ledger; the next attempt begins without that debit.
                assert_eq!(budget.registered_judgment_bytes(), 0);
                let exact = match (mode, amount) {
                    // 2,961 temporary + 45,184 scratch + 919 judgment + 128 slot.
                    (0, 49_191) => Some((46_230, 46_231, "typed witness DAG")),
                    // 61,913 temporary + 25,430 scratch + 128 new slot.
                    (1, 87_470) => Some((25_557, 25_558, "vertex admission")),
                    // Retained production reuses the prior judgment and adds
                    // one new owner slot at the transaction boundary.
                    (2, 88_835) => Some((26_858, 26_859, "transaction")),
                    // Export has no new owner registration.
                    (3, 1_830) => Some((1_717, 1_718, "typed proof admission")),
                    // Replay checks the received judgment and its owner slot.
                    (4, 59_068) => Some((57_595, 57_596, "typed witness DAG")),
                    _ => None,
                };
                if let Some((limit, needed, operation)) = exact {
                    assert_eq!(
                        fault,
                        crate::test_api::Fault::exhausted(
                            BudgetKind::StagedPayloadBytes,
                            limit,
                            needed,
                            Location::new(operation),
                        )
                    );
                }
            }
            assert!(
                matches!(fault.kind,FaultKind::Exhausted { budget: actual,.. } if actual == dimension || (dimension == BudgetKind::IntermediateBits && actual == BudgetKind::ComponentBits)),
                "source {mode}/{kind} {dimension:?} {amount}: {fault:?}"
            );
            assert!(unchanged, "source refusal rollback");
            (false, budget.usage().work)
        }
    }
}

/// Search complete successful ceilings and independently execute every one-unit-short refusal.
pub(crate) fn measure(mode: usize, kind: usize) -> TestResult<([u64; 18], [u64; 18])> {
    let mut ceilings = [0; 18];
    let mut prefixes = [0; 18];
    for (index, dimension) in KINDS.into_iter().enumerate() {
        let mut low = if dimension == BudgetKind::Work { 37 } else { 0 };
        let mut high = default_budget()?.limits().get(dimension);
        assert!(attempt(mode, kind, dimension, high)?.0);
        while low < high {
            let middle = low + (high - low) / 2;
            if attempt(mode, kind, dimension, middle)?.0 {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        ceilings[index] = low;
        if low > 0 {
            prefixes[index] = attempt(mode, kind, dimension, low - 1)?.1;
        }
    }
    Ok((ceilings, prefixes))
}
