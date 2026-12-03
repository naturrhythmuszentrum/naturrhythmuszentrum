// SPDX-License-Identifier: AGPL-3.0-only
//! Every component of a complete reading statement participates in its request key.

use crate::domain_model::{ContextDraft, Layer};
use crate::graph::{Draft, Reference};
use crate::proof_model::{DomainContract, Judgment, Statement};
use crate::reading_memo::key;
use crate::testing::common::{TestResult, default_budget as ledger};
use crate::testing::native::{Fixture, admit};
use std::collections::BTreeSet;

/// A graph-local canonical statement retains complete declaration and domain references.
fn judgment(fixture: &Fixture) -> Judgment {
    Judgment {
        context: fixture.context.clone(),
        layer: Layer::Pointwise,
        space: None,
        statement: Statement::Equality {
            left: fixture.x.clone(),
            right: fixture.x.clone(),
            domain: fixture.domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        },
        residuals: Vec::new(),
    }
}

/// Altering context, stratum, premise, representation or revision cannot hit the original key.
/// ´test:crate:reading-memo-separates-every-statement-component´
#[test]
fn reading_memo_separates_every_statement_component() -> TestResult {
    let mut fixture = Fixture::new()?;
    let claim = judgment(&fixture);
    let original = key(&claim, &[], b"representation", 1, &mut ledger()?)?;
    let retained = BTreeSet::from([original]);
    let child = admit(
        &mut fixture.cas,
        Draft::Context(ContextDraft::Local {
            parent: Reference::Existing(fixture.context.clone()),
            region: Reference::Existing(fixture.domain.clone()),
            hypotheses: Vec::new(),
        }),
    )?;
    let mut context = claim.clone();
    context.context = child;
    let mut layer = claim.clone();
    layer.layer = Layer::Logic;
    let changed = [
        key(&context, &[], b"representation", 1, &mut ledger()?)?,
        key(&layer, &[], b"representation", 1, &mut ledger()?)?,
        key(
            &claim,
            &[fixture.x.logical_id()],
            b"representation",
            1,
            &mut ledger()?,
        )?,
        key(&claim, &[], b"other representation", 1, &mut ledger()?)?,
        key(&claim, &[], b"representation", 2, &mut ledger()?)?,
    ];
    for candidate in changed {
        assert!(!retained.contains(&candidate));
    }
    assert!(retained.contains(&key(&claim, &[], b"representation", 1, &mut ledger()?)?));
    Ok(())
}

/// Rolled-back checked proofs cannot be cited after a different theorem is admitted.
/// ´test:crate:reading-memo-invalidates-rolled-back-proof´
#[test]
fn reading_memo_invalidates_rolled_back_proof() -> TestResult {
    let mut fixture = Fixture::new()?;
    let selected = fixture.cas.define_reading(
        &fixture.x,
        &fixture.x,
        &crate::readings::AffineMap::identity(1, &mut ledger()?)?,
        &mut ledger()?,
    )?;
    let mut budget = ledger()?;
    let mut former = None;
    let refusal: Result<(), crate::Fault> = fixture.cas.transaction(&mut budget, |cas, budget| {
        let witness = cas.prove_reading_equality(&fixture.context, &selected, &selected, budget)?;
        former = Some(witness.proof().logical_id());
        Err(crate::Fault::invalid(
            crate::InvalidCode::Rule,
            crate::Location::new("memo rollback"),
        ))
    });
    assert!(refusal.is_err());
    let replacement = fixture.cas.check_proof(
        &fixture.context,
        &[crate::proof_model::ApplicationDraft {
            rule: crate::rule::Primitive::Reflexivity,
            context: fixture.context.clone(),
            conclusion: Statement::Equality {
                left: fixture.one.clone(),
                right: fixture.one.clone(),
                domain: fixture.domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: crate::proof_model::Certificate::None,
        }],
        &mut ledger()?,
    )?;
    assert!(replacement.proof().logical_id().serial > former.ok_or("original proof")?.serial);
    let actual =
        fixture
            .cas
            .prove_reading_equality(&fixture.context, &selected, &selected, &mut budget)?;
    assert_ne!(actual.judgment(), replacement.judgment());
    assert_ne!(actual.proof(), replacement.proof());
    Ok(())
}

/// A stricter source-depth ceiling misses the citation and retains no duplicate memo allowance.
/// ´test:crate:reading-memo-respects-tighter-policy´
#[test]
fn reading_memo_respects_tighter_policy() -> TestResult {
    let mut fixture = Fixture::new()?;
    let selected = fixture.cas.define_reading(
        &fixture.x,
        &fixture.x,
        &crate::readings::AffineMap::identity(1, &mut ledger()?)?,
        &mut ledger()?,
    )?;
    let mut budget = ledger()?;
    let original =
        fixture
            .cas
            .prove_reading_equality(&fixture.context, &selected, &selected, &mut budget)?;
    let retained = budget.reading_proofs.bytes;
    let before = fixture.cas.counts();
    let strict = crate::limits::Limits {
        depth: 1,
        ..budget.limits().clone()
    };
    let previous = budget.restrict_storage(&strict);
    assert!(
        fixture
            .cas
            .prove_reading_equality(&fixture.context, &selected, &selected, &mut budget)
            .is_err()
    );
    assert_eq!(fixture.cas.counts(), before);
    assert_eq!(budget.reading_proofs.bytes, retained);
    budget.restore_limits(previous);
    let repeated =
        fixture
            .cas
            .prove_reading_equality(&fixture.context, &selected, &selected, &mut budget)?;
    assert_eq!(repeated.judgment(), original.judgment());
    Ok(())
}

/// Reading proofs disable typed witness retention even after an inventory used the same ledger.
/// ´test:crate:reading-proof-memo-mode-is-operation-local´
#[test]
fn reading_proof_memo_mode_is_operation_local() -> TestResult {
    let mut fixture = Fixture::new()?;
    let selected = fixture.cas.define_reading(
        &fixture.x,
        &fixture.x,
        &crate::readings::AffineMap::identity(1, &mut ledger()?)?,
        &mut ledger()?,
    )?;
    let mut plain = ledger()?;
    let first =
        fixture
            .cas
            .prove_reading_equality(&fixture.context, &selected, &selected, &mut plain)?;
    let cold_work = plain.usage().work;
    assert_eq!(cold_work, 20_423);
    assert_eq!(plain.witness_records.bytes, 0);
    assert!(!plain.witness_records.enabled);
    let before_warm = plain.usage().work;
    let clean_warm =
        fixture
            .cas
            .prove_reading_equality(&fixture.context, &selected, &selected, &mut plain)?;
    assert_eq!(clean_warm.judgment(), first.judgment());
    let warm_work = plain.usage().work - before_warm;
    assert_eq!(warm_work, 13_665);
    assert_eq!(plain.witness_records.bytes, 0);
    let mut populated = ledger()?;
    fixture
        .cas
        .reading_dependencies(&selected, &mut populated)?;
    assert!(!populated.witness_records.enabled);
    assert!(populated.witness_records.bytes > 0);
    let retained = populated.witness_records.bytes;
    assert_eq!(retained, 5_104);
    let first_with_history = fixture.cas.prove_reading_equality(
        &fixture.context,
        &selected,
        &selected,
        &mut populated,
    )?;
    assert_eq!(first_with_history.judgment(), first.judgment());
    assert_eq!(populated.witness_records.bytes, retained);
    let before_warm = populated.usage().work;
    let repeated = fixture.cas.prove_reading_equality(
        &fixture.context,
        &selected,
        &selected,
        &mut populated,
    )?;
    assert_eq!(repeated.judgment(), first.judgment());
    assert_eq!(populated.usage().work - before_warm, warm_work);
    assert_eq!(populated.witness_records.bytes, retained);
    assert!(!populated.witness_records.enabled);
    assert!(cold_work > 0);
    fixture.cas.witness_dependencies(&first, &mut populated)?;
    assert!(!populated.witness_records.enabled);
    Ok(())
}

/// A reading inventory does not change an unrelated export's Work or staged footprint.
/// ´test:crate:reading-inventory-unrelated-witness-export´
#[test]
fn reading_inventory_unrelated_witness_export() -> TestResult {
    let mut fixture = Fixture::new()?;
    let selected = fixture.cas.define_reading(
        &fixture.x,
        &fixture.x,
        &crate::readings::AffineMap::identity(1, &mut ledger()?)?,
        &mut ledger()?,
    )?;
    let unrelated = fixture.cas.check_proof(
        &fixture.context,
        &[crate::proof_model::ApplicationDraft {
            rule: crate::rule::Primitive::Reflexivity,
            context: fixture.context.clone(),
            conclusion: Statement::Equality {
                left: fixture.one.clone(),
                right: fixture.one.clone(),
                domain: fixture.domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: crate::proof_model::Certificate::None,
        }],
        &mut ledger()?,
    )?;
    let mut plain = crate::budget::Budget::new(crate::budget::Limits {
        work: 100_000_000,
        ..crate::budget::Limits::default()
    })?;
    let expected = fixture.cas.export_witness(&unrelated, &mut plain)?;
    let plain_work = plain.usage().work;
    let mut history = crate::budget::Budget::new(crate::budget::Limits {
        work: 100_000_000,
        ..crate::budget::Limits::default()
    })?;
    fixture.cas.reading_dependencies(&selected, &mut history)?;
    assert!(!history.witness_records.enabled);
    assert!(history.witness_records.bytes > 0);
    let retained = history.witness_records.bytes;
    let before = history.usage().work;
    assert_eq!(
        fixture.cas.export_witness(&unrelated, &mut history)?,
        expected
    );
    assert_eq!(history.usage().work - before, plain_work);
    assert_eq!(history.witness_records.bytes, retained);
    assert!(!history.witness_records.enabled);

    let threshold = |budget: &mut crate::budget::Budget| -> TestResult<u64> {
        let mut low = 0_u64;
        let mut high = 200_000_u64;
        while low + 1 < high {
            let middle = low.midpoint(high);
            let prior = budget.restrict_storage(&crate::budget::Limits {
                staged_payload_bytes: middle,
                ..crate::budget::Limits::default()
            });
            let result = fixture.cas.export_witness(&unrelated, budget);
            budget.restore_limits(prior);
            if result.is_ok() {
                high = middle;
            } else {
                low = middle;
            }
        }
        for (limit, accepted) in [(high, true), (high - 1, false)] {
            let prior = budget.restrict_storage(&crate::budget::Limits {
                staged_payload_bytes: limit,
                ..crate::budget::Limits::default()
            });
            let result = fixture.cas.export_witness(&unrelated, budget);
            budget.restore_limits(prior);
            if accepted {
                assert_eq!(result?, expected);
            } else {
                assert!(matches!(
                    result,
                    Err(crate::Fault {
                        kind: crate::FaultKind::Exhausted {
                            budget: crate::limits::BudgetKind::StagedPayloadBytes,
                            ..
                        },
                        ..
                    })
                ));
            }
        }
        Ok(high)
    };
    let plain_staged = threshold(&mut plain)?;
    let history_staged = threshold(&mut history)?;
    assert_eq!(history_staged, plain_staged + retained);
    Ok(())
}

/// A reading proof keeps prior Work, exact completion and an atomic one-below refusal.
/// ´test:crate:reading-proof-memo-work-boundaries´
#[test]
fn reading_proof_memo_work_boundaries() -> TestResult {
    for warm in [false, true] {
        let required = if warm {
            17 + 20_423 + 13_665
        } else {
            17 + 20_423
        };
        for accepted in [true, false] {
            let mut fixture = Fixture::new()?;
            let selected = fixture.cas.define_reading(
                &fixture.x,
                &fixture.x,
                &crate::readings::AffineMap::identity(1, &mut ledger()?)?,
                &mut ledger()?,
            )?;
            let limit = required - u64::from(!accepted);
            let mut budget = crate::limits::Budget::new(crate::limits::Limits {
                work: limit,
                ..crate::limits::Limits::default()
            })?;
            budget.work(17, crate::Location::new("reading boundary prior"))?;
            if warm {
                fixture.cas.prove_reading_equality(
                    &fixture.context,
                    &selected,
                    &selected,
                    &mut budget,
                )?;
            }
            let before = fixture.cas.counts();
            let result = fixture.cas.prove_reading_equality(
                &fixture.context,
                &selected,
                &selected,
                &mut budget,
            );
            if accepted {
                assert!(result.is_ok());
                assert_eq!(budget.usage().work, required);
            } else {
                let fault = result.expect_err("one-below proof Work must refuse");
                assert!(matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted {
                        budget: crate::limits::BudgetKind::Work,
                        ..
                    }
                ));
                assert!(budget.usage().work >= 17);
                assert_eq!(fixture.cas.counts(), before);
            }
            assert!(!budget.witness_records.enabled);
            assert_eq!(budget.witness_records.bytes, 0);
        }
    }
    Ok(())
}

/// A proof restores an enabled caller mode after completion and Work refusal.
/// ´test:crate:reading-proof-restores-enabled-mode´
#[test]
fn reading_proof_restores_enabled_mode() -> TestResult {
    for accepted in [true, false] {
        let mut fixture = Fixture::new()?;
        let selected = fixture.cas.define_reading(
            &fixture.x,
            &fixture.x,
            &crate::readings::AffineMap::identity(1, &mut ledger()?)?,
            &mut ledger()?,
        )?;
        let mut budget = crate::limits::Budget::new(crate::limits::Limits {
            work: 20_423 - u64::from(!accepted),
            ..crate::limits::Limits::default()
        })?;
        budget.with_witness_memo_mode(true, |budget| {
            let before = fixture.cas.counts();
            let result =
                fixture
                    .cas
                    .prove_reading_equality(&fixture.context, &selected, &selected, budget);
            if accepted {
                assert!(result.is_ok());
                assert_eq!(budget.usage().work, 20_423);
            } else {
                let fault = result.expect_err("one-below proof Work must refuse");
                assert!(matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted {
                        budget: crate::limits::BudgetKind::Work,
                        ..
                    }
                ));
                assert_eq!(fixture.cas.counts(), before);
            }
            assert!(budget.witness_records.enabled);
            assert_eq!(budget.witness_records.bytes, 0);
            Ok(())
        })?;
        assert!(!budget.witness_records.enabled);
    }
    Ok(())
}
