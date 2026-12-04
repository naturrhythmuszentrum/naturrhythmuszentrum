// SPDX-License-Identifier: AGPL-3.0-only
//! Complete scalar endpoint closure boundaries retain caller usage and rollback.

use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::{FaultKind, Location};

use crate::testing::budgets::proof_budget as budget;
use crate::testing::common::TestResult;
use crate::testing::endpoint_hypotheses::chain;

fn attempt(consume: bool, amount: u64) -> TestResult<(bool, u64)> {
    let mut f = chain(false, consume)?;
    let before = f.fixture.cas.canonical_snapshot(&mut budget()?)?;
    let mut limits = budget()?.limits().clone();
    limits.work = amount;
    let mut ledger = Budget::new(limits)?;
    ledger.work(37, Location::new("prior endpoint Work"))?;
    let result =
        ledger.with_retained_payload(19, Location::new("prior endpoint payload"), |ledger| {
            f.fixture
                .cas
                .check_proof(&f.fixture.context, &f.steps, ledger)
        });
    if let Err(fault) = &result {
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(f.fixture.cas.canonical_snapshot(&mut budget()?)?, before);
    }
    Ok((result.is_ok(), ledger.usage().work))
}

/// The complete close runs at N and refuses at N minus one after its measured consumed prefix.
/// ´test:integration:endpoint-closure-work-boundaries´
#[test]
fn endpoint_closure_work_boundaries() -> TestResult {
    // The three- or four-draft batch prepays its complete Work after 37 prior
    // units and retains 19 caller payload bytes throughout.
    for (consume, total, prefix) in [(false, 40, 37), (true, 41, 37)] {
        assert_eq!(attempt(consume, total)?, (true, total));
        assert_eq!(attempt(consume, total - 1)?, (false, prefix));
    }
    Ok(())
}
