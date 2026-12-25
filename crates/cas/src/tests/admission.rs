// SPDX-License-Identifier: AGPL-3.0-only
//! Crate-level locality and complete transaction restoration.

use crate::limits::{Budget, BudgetKind, Limits};
use crate::syntax::Draft;
use crate::testing::admission::Fixture;
use crate::testing::common::{TestResult, default_budget};
use crate::{FaultKind, InvalidCode};

/// Visiting requested records ignores unrelated retained storage.
/// ´test:crate:walk-locality-and-selected-record-price´
#[test]
fn walk_locality_and_selected_record_price() -> TestResult {
    let small = Fixture::new(0)?;
    let large = Fixture::new(100_000)?;
    let mut baseline = default_budget()?;
    let mut padded = default_budget()?;
    small.cas.walk_original(&small.root, &mut baseline)?;
    large.cas.walk_original(&large.root, &mut padded)?;
    assert_eq!(baseline.usage().work, padded.usage().work);
    assert!(large.cas.counts().payload_bytes > small.cas.counts().payload_bytes + 300_000);
    Ok(())
}

/// A retained checked judgment does not enter an original occurrence walk.
/// ´test:crate:walk-ignores-retained-evidence´
#[test]
fn walk_ignores_retained_evidence() -> TestResult {
    use crate::domain_model::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
    use crate::graph::{Edge, Reference};
    use crate::traversal::WalkEvent;

    let mut fixture = Fixture::new(0)?;
    let mut before = default_budget()?;
    let original = fixture.cas.walk_original(&fixture.root, &mut before)?;
    let Some(WalkEvent::Visit(visit)) = original.events.last() else {
        return Err("walked literal".into());
    };
    let literal = visit.expression.clone();
    let header = fixture
        .cas
        .expression_header(&literal, &mut default_budget()?)?;
    let context = fixture
        .cas
        .admit(
            &[
                Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header),
                    admissible: Reference::Local(0),
                    assumptions: Vec::new(),
                }),
            ],
            &mut default_budget()?,
        )?
        .pop()
        .ok_or("evidence context")?;
    fixture
        .cas
        .prepare_constant(&context, &literal, &mut default_budget()?)?;
    let index = fixture
        .cas
        .state
        .index(literal.logical_id(), &mut default_budget()?)?;
    assert!(
        fixture
            .cas
            .state
            .graph
            .edges(index)
            .any(|edge| matches!(edge.weight(), Edge::CheckedEvidence))
    );
    let mut after = default_budget()?;
    let retained = fixture.cas.walk_original(&fixture.root, &mut after)?;
    assert_eq!(before.usage().work, after.usage().work);
    assert_eq!(original.events.len(), retained.events.len());
    let amount = before.usage().work;
    let mut exact = Budget::new(Limits {
        work: amount + 7,
        ..Limits::default()
    })?;
    exact.work(7, crate::error::Location::new("prior walk spend"))?;
    fixture.cas.walk_original(&fixture.root, &mut exact)?;
    assert_eq!(exact.usage().work, amount + 7);
    let mut short = Budget::new(Limits {
        work: amount + 6,
        ..Limits::default()
    })?;
    short.work(7, crate::error::Location::new("prior walk spend"))?;
    let refused = fixture
        .cas
        .walk_original(&fixture.root, &mut short)
        .err()
        .ok_or("accepted one-below walk")?;
    assert!(matches!(
        refused.fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    ));
    Ok(())
}

/// A new batch charges its own payload and probes, without charging unrelated records.
/// ´test:crate:admission-work-locality´
#[test]
fn admission_work_locality() -> TestResult {
    let mut small = Fixture::new(0)?;
    let mut large = Fixture::new(100_000)?;
    let mut baseline = default_budget()?;
    let mut padded = default_budget()?;
    let first = small.batch();
    let second = large.batch();
    small.cas.admit(&first, &mut baseline)?;
    large.cas.admit(&second, &mut padded)?;
    assert_eq!(baseline.usage().work, padded.usage().work);
    Ok(())
}

/// An invalid middle draft restores every retained map and count as well as graph bytes.
/// ´test:crate:journal-invalid-middle-draft´
#[test]
fn journal_invalid_middle_draft() -> TestResult {
    let (mut fixture, witness) = Fixture::with_witness()?;
    let bytes = fixture
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let mut drafts = fixture.batch();
    drafts.insert(
        4,
        Draft::Source {
            key: "input".into(),
            text: "conflict".into(),
        },
    );
    let before = format!("{:?}", fixture.cas.state);
    let counts = fixture.cas.counts();
    let snapshot = fixture.cas.canonical_snapshot(&mut default_budget()?)?;
    let mut control = fixture.cas.full_copy_for_test();
    let error = fixture
        .cas
        .admit(&drafts, &mut default_budget()?)
        .err()
        .ok_or("accepted conflict")?;
    assert_eq!(error.kind, FaultKind::Invalid(InvalidCode::SourceConflict));
    assert_eq!(format!("{:?}", fixture.cas.state), before);
    assert_eq!(fixture.cas.counts(), counts);
    assert_eq!(
        fixture
            .cas
            .export_witness(&witness, &mut default_budget()?)?,
        bytes
    );
    assert_eq!(
        fixture.cas.canonical_snapshot(&mut default_budget()?)?,
        snapshot
    );
    let valid = fixture.batch();
    let actual = fixture.cas.admit(&valid, &mut default_budget()?)?;
    let expected = control.admit(&valid, &mut default_budget()?)?;
    same_results(&fixture.cas, &actual, &control, &expected)?;
    Ok(())
}

/// Exhaustion after earlier drafts mutate all indexes restores exactly the original state.
/// ´test:crate:journal-work-middle-draft´
#[test]
fn journal_work_middle_draft() -> TestResult {
    let (mut fixture, witness) = Fixture::with_witness()?;
    let bytes = fixture
        .cas
        .export_witness(&witness, &mut default_budget()?)?;
    let drafts = fixture.batch();
    let mut control = fixture.cas.full_copy_for_test();
    let mut measured = default_budget()?;
    let expected = control.admit(&drafts, &mut measured)?;
    let before = format!("{:?}", fixture.cas.state);
    let counts = fixture.cas.counts();
    // The final empty source needs fewer than 256 units; refusal is in the large source before it.
    let work = measured
        .usage()
        .work
        .checked_sub(256)
        .ok_or("fixture too small")?;
    let mut limited = Budget::new(Limits {
        work,
        ..Limits::default()
    })?;
    let error = fixture
        .cas
        .admit(&drafts, &mut limited)
        .err()
        .ok_or("accepted exhausted batch")?;
    assert!(matches!(
        error.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            ..
        }
    ));
    assert_eq!(format!("{:?}", fixture.cas.state), before);
    assert_eq!(fixture.cas.counts(), counts);
    assert_eq!(
        fixture
            .cas
            .export_witness(&witness, &mut default_budget()?)?,
        bytes
    );
    let actual = fixture.cas.admit(&drafts, &mut default_budget()?)?;
    same_results(&fixture.cas, &actual, &control, &expected)?;
    Ok(())
}

/// All observable and private state, including physical adjacency and counters, must agree.
fn same_store(actual: &crate::Cas, expected: &crate::Cas) -> TestResult {
    assert_eq!(actual.counts(), expected.counts());
    assert_eq!(
        format!("{:?}", actual.state),
        format!("{:?}", expected.state)
    );
    assert_eq!(
        actual.canonical_snapshot(&mut default_budget()?)?,
        expected.canonical_snapshot(&mut default_budget()?)?
    );
    Ok(())
}

/// Retried records keep their contents and occupancy while copied stores allocate distinct IDs.
fn same_results(
    actual: &crate::Cas,
    actual_handles: &[crate::Handle],
    expected: &crate::Cas,
    expected_handles: &[crate::Handle],
) -> TestResult {
    let mut budget = crate::testing::common::default_budget()?;
    use crate::graph::{Vertex, vertex_key};
    assert_eq!(actual.counts(), expected.counts());
    assert_eq!(actual_handles.len(), expected_handles.len());
    for (left, right) in actual_handles.iter().zip(expected_handles) {
        let left_id = actual.checked(left, &mut budget)?;
        let right_id = expected.checked(right, &mut budget)?;
        assert_eq!(left_id.kind, right_id.kind);
        match (
            actual.state.node(left_id, &mut budget)?,
            expected.state.node(right_id, &mut budget)?,
        ) {
            (Vertex::Source(_), Vertex::Source(_)) => {
                assert_eq!(
                    actual.source(left, &mut budget)?,
                    expected.source(right, &mut budget)?
                );
            }
            (Vertex::Occurrence(left), Vertex::Occurrence(right)) => {
                assert_eq!(left.span, right.span);
                assert_eq!(left.binder_names, right.binder_names);
                assert_eq!(left.children.len(), right.children.len());
                assert_eq!(left.provenance, right.provenance);
                assert_eq!(
                    left.source
                        .map(|id| actual
                            .source(&actual.handle(id), &mut budget)
                            .map(|(key, text)| (key.to_owned(), text.to_owned())))
                        .transpose()?,
                    right
                        .source
                        .map(|id| expected
                            .source(&expected.handle(id), &mut budget)
                            .map(|(key, text)| (key.to_owned(), text.to_owned())))
                        .transpose()?
                );
                assert_eq!(
                    crate::wire_build::syntax_key(actual, left.expression, &mut default_budget()?)?,
                    crate::wire_build::syntax_key(
                        expected,
                        right.expression,
                        &mut default_budget()?
                    )?
                );
            }
            (left @ Vertex::Policy(_), right @ Vertex::Policy(_)) => {
                assert_eq!(
                    vertex_key(left, &actual.state, &mut default_budget()?)?,
                    vertex_key(right, &expected.state, &mut default_budget()?)?
                );
            }
            _ => {
                assert_eq!(
                    crate::wire_build::syntax_key(actual, left_id, &mut default_budget()?)?,
                    crate::wire_build::syntax_key(expected, right_id, &mut default_budget()?)?
                );
            }
        }
    }
    Ok(())
}

/// A native theorem exercises publication independently of the scalar proof path.
fn region_step(
    cas: &crate::Cas,
    context: &crate::Handle,
) -> Result<crate::proof::ApplicationDraft, crate::Fault> {
    let mut budget = crate::testing::common::default_budget()?;
    let region = cas.admissible_region(context, &mut budget)?;
    Ok(crate::proof::ApplicationDraft {
        rule: crate::proof::Primitive::RegionConstruct,
        context: context.clone(),
        conclusion: crate::proof::Statement::Subset {
            subset: region.clone(),
            superset: region,
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: crate::proof::Certificate::None,
    })
}

/// Exercise sources, parents, interning, policies, generated syntax and proof records together.
fn transaction_edits(
    cas: &mut crate::Cas,
    drafts: &[Draft],
    context: &crate::Handle,
    ledger: &mut Budget,
) -> Result<Vec<crate::Handle>, crate::Fault> {
    let mut handles = cas.admit(drafts, ledger)?;
    let policy = cas.pin_policy(&crate::cost::CostPolicy::default(), ledger)?;
    handles.push(cas.handle(policy));
    let number = crate::Rational::from_ratio(7, 1, ledger)?;
    let expression = cas.generated(
        context.logical_id(),
        crate::syntax::Operator::Rational(number),
        crate::testing::common::real(),
        &[],
        ledger,
    )?;
    handles.push(cas.handle(expression));
    let step = region_step(cas, context)?;
    handles.push(cas.check_proof(context, &[step], ledger)?.proof().clone());
    Ok(handles)
}

/// Deliberate refusal after successful graph edits.
const fn transaction_refusal() -> crate::Fault {
    crate::Fault::invalid(
        InvalidCode::Rule,
        crate::error::Location::new("transaction test"),
    )
}

/// Inner success keeps its undo records until the outermost decision.
/// ´test:crate:journal-outer-rollback-includes-inner-commit´
#[test]
fn journal_outer_rollback_includes_inner_commit() -> TestResult {
    let (mut fixture, witness) = Fixture::with_witness()?;
    let mut control = fixture.cas.full_copy_for_test();
    let prefix: Vec<_> = control.state.indices.keys().copied().collect();
    let drafts = fixture.batch();
    let context = &witness.judgment().context;
    let mut ledger = default_budget()?;
    let result: Result<(), crate::Fault> = fixture.cas.transaction(&mut ledger, |cas, ledger| {
        cas.transaction(ledger, |cas, ledger| {
            transaction_edits(cas, &drafts, context, ledger)
        })?;
        Err(transaction_refusal())
    });
    assert_eq!(result, Err(transaction_refusal()));
    assert!(ledger.usage().work > 512);
    same_store(&fixture.cas, &control)?;
    let actual = transaction_edits(&mut fixture.cas, &drafts, context, &mut default_budget()?)?;
    let expected = transaction_edits(&mut control, &drafts, context, &mut default_budget()?)?;
    let normalized = crate::graph::retry_comparison::normalized(
        &prefix,
        &fixture.cas,
        &actual,
        &control,
        &expected,
    )?;
    same_store(&normalized, &control)
}

/// An inner refusal drops only its edits; the outer transaction can continue and commit.
/// ´test:crate:journal-inner-rollback-outer-commit´
#[test]
fn journal_inner_rollback_outer_commit() -> TestResult {
    let (mut fixture, witness) = Fixture::with_witness()?;
    let mut control = fixture.cas.full_copy_for_test();
    let prefix: Vec<_> = control.state.indices.keys().copied().collect();
    let drafts = fixture.batch();
    let context = &witness.judgment().context;
    let outer = Draft::Source {
        key: "outer".into(),
        text: "kept".into(),
    };
    let mut ledger = default_budget()?;
    fixture.cas.transaction(&mut ledger, |cas, ledger| {
        cas.admit(std::slice::from_ref(&outer), ledger)?;
        let spent = ledger.usage().work;
        let result: Result<(), crate::Fault> = cas.transaction(ledger, |cas, ledger| {
            transaction_edits(cas, &drafts, context, ledger)?;
            Err(transaction_refusal())
        });
        assert_eq!(result, Err(transaction_refusal()));
        assert!(ledger.usage().work > spent);
        Ok(())
    })?;
    let mut expected = control.admit(std::slice::from_ref(&outer), &mut default_budget()?)?;
    let mut actual = fixture.cas.admit(&[outer], &mut default_budget()?)?;
    same_results(&fixture.cas, &actual, &control, &expected)?;
    actual.extend(transaction_edits(
        &mut fixture.cas,
        &drafts,
        context,
        &mut default_budget()?,
    )?);
    expected.extend(transaction_edits(
        &mut control,
        &drafts,
        context,
        &mut default_budget()?,
    )?);
    let normalized = crate::graph::retry_comparison::normalized(
        &prefix,
        &fixture.cas,
        &actual,
        &control,
        &expected,
    )?;
    same_store(&normalized, &control)
}

/// A real admission failure propagates through several nested checkpoints without losing a log.
/// ´test:crate:journal-deep-failure-restores-all-indexes´
#[test]
fn journal_deep_failure_restores_all_indexes() -> TestResult {
    let (mut fixture, witness) = Fixture::with_witness()?;
    let mut control = fixture.cas.full_copy_for_test();
    let prefix: Vec<_> = control.state.indices.keys().copied().collect();
    let drafts = fixture.batch();
    let context = &witness.judgment().context;
    let mut ledger = default_budget()?;
    let result = fixture.cas.transaction(&mut ledger, |cas, ledger| {
        transaction_edits(cas, &drafts, context, ledger)?;
        cas.transaction(ledger, |cas, ledger| {
            cas.transaction(ledger, |cas, ledger| {
                cas.admit(
                    &[Draft::Source {
                        key: "deep".into(),
                        text: "discarded".into(),
                    }],
                    ledger,
                )?;
                cas.admit(
                    &[Draft::Source {
                        key: "input".into(),
                        text: "conflict".into(),
                    }],
                    ledger,
                )
            })
        })
    });
    assert_eq!(
        result.err().ok_or("accepted conflict")?.kind,
        FaultKind::Invalid(InvalidCode::SourceConflict)
    );
    assert!(ledger.usage().work > 768);
    same_store(&fixture.cas, &control)?;
    let actual = transaction_edits(&mut fixture.cas, &drafts, context, &mut default_budget()?)?;
    let expected = transaction_edits(&mut control, &drafts, context, &mut default_budget()?)?;
    let normalized = crate::graph::retry_comparison::normalized(
        &prefix,
        &fixture.cas,
        &actual,
        &control,
        &expected,
    )?;
    same_store(&normalized, &control)
}

/// Swapped equal-syntax children escape the content comparison but not full normalization.
/// ´test:crate:journal-retry-comparison-rejects-swapped-children´
#[test]
fn journal_retry_comparison_rejects_swapped_children() -> TestResult {
    let (mut fixture, witness) = Fixture::with_witness()?;
    let mut control = fixture.cas.full_copy_for_test();
    let prefix: Vec<_> = control.state.indices.keys().copied().collect();
    let drafts = fixture.batch();
    let context = &witness.judgment().context;
    let result: Result<(), crate::Fault> =
        fixture
            .cas
            .transaction(&mut default_budget()?, |cas, ledger| {
                cas.transaction(ledger, |cas, ledger| {
                    transaction_edits(cas, &drafts, context, ledger)
                })?;
                Err(transaction_refusal())
            });
    assert_eq!(result, Err(transaction_refusal()));
    same_store(&fixture.cas, &control)?;
    let mut swapped = fixture.batch();
    let Some(Draft::Occurrence(parent)) = swapped.get_mut(3) else {
        return Err("missing parent occurrence".into());
    };
    assert_eq!(
        parent.children,
        [
            crate::Reference::Existing(fixture.root.clone()),
            crate::Reference::Local(2)
        ]
    );
    parent.children.reverse();
    let actual = transaction_edits(&mut fixture.cas, &swapped, context, &mut default_budget()?)?;
    let expected = transaction_edits(&mut control, &drafts, context, &mut default_budget()?)?;
    same_results(&fixture.cas, &actual, &control, &expected)?;
    let normalized = crate::graph::retry_comparison::normalized(
        &prefix,
        &fixture.cas,
        &actual,
        &control,
        &expected,
    )?;
    assert_ne!(
        format!("{:?}", normalized.state),
        format!("{:?}", control.state)
    );
    assert_ne!(
        normalized.canonical_snapshot(&mut default_budget()?)?,
        control.canonical_snapshot(&mut default_budget()?)?
    );
    Ok(())
}

/// A refusal after native proof insertion restores retained state without recycling proof identities.
/// ´test:crate:journal-proof-publication-refusal´
#[test]
fn journal_proof_publication_refusal() -> TestResult {
    let mut budget = crate::testing::common::default_budget()?;
    let (mut fixture, witness) = Fixture::with_witness()?;
    let mut control = fixture.cas.full_copy_for_test();
    let context = &witness.judgment().context;
    let step = region_step(&fixture.cas, context)?;
    let mut ledger = Budget::new(Limits {
        proof_nodes: 1,
        ..Limits::default()
    })?;
    let fault = fixture
        .cas
        .check_proof(context, std::slice::from_ref(&step), &mut ledger)
        .err()
        .ok_or("accepted second proof")?;
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::ProofNodes,
            ..
        }
    ));
    same_store(&fixture.cas, &control)?;
    let actual =
        fixture
            .cas
            .check_proof(context, std::slice::from_ref(&step), &mut default_budget()?)?;
    let expected = control.check_proof(context, &[step], &mut default_budget()?)?;
    assert_ne!(actual.proof(), expected.proof());
    assert_eq!(actual.bytes, expected.bytes);
    assert_eq!(fixture.cas.state.proof_count(&mut budget)?, 2);
    assert_eq!(fixture.cas.counts(), control.counts());
    Ok(())
}
