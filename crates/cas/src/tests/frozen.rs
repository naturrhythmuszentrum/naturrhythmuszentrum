// SPDX-License-Identifier: AGPL-3.0-only
//! Synthetic frozen graph paths, work boundaries and invalid edge costs.

use crate::frozen::{Arc, dijkstra};
use crate::limits::{Budget, BudgetKind, Limits};
use crate::testing::common::default_budget;
use crate::testing::frozen::node;
use crate::{Fault, FaultKind};

/// Every three-vertex directed graph agrees with enumeration of all simple target paths.
/// ´test:crate:frozen-path-enumeration´
#[test]
fn frozen_path_enumeration() -> Result<(), Fault> {
    let candidates = [
        (0, 1, 2),
        (0, 2, 5),
        (1, 0, 3),
        (1, 2, 1),
        (2, 0, 4),
        (2, 1, 2),
    ];
    for mask in 0_u8..64 {
        let mut arcs = Vec::new();
        for ((left, right, cost), bit) in candidates.into_iter().zip([1, 2, 4, 8, 16, 32]) {
            if mask & bit != 0 {
                arcs.push(Arc {
                    left: node(left),
                    right: node(right),
                    cost,
                });
            }
        }
        let direct = (mask & 2 != 0).then_some(5);
        let via_middle = (mask & 1 != 0 && mask & 8 != 0).then_some(3);
        let expected = direct.into_iter().chain(via_middle).min();
        let mut budget = default_budget()?;
        assert_eq!(dijkstra(&arcs, node(0), node(2), &mut budget)?.0, expected);
    }
    Ok(())
}

/// Exact work capacity succeeds, one unit less refuses, and no partial result is certified.
/// ´test:crate:frozen-work-boundary´
#[test]
fn frozen_work_boundary() -> Result<(), Fault> {
    let arcs = [
        Arc {
            left: node(0),
            right: node(1),
            cost: 2,
        },
        Arc {
            left: node(1),
            right: node(2),
            cost: 3,
        },
    ];
    let mut measured = default_budget()?;
    assert_eq!(
        dijkstra(&arcs, node(0), node(2), &mut measured)?,
        (Some(5), 3)
    );
    let needed = measured.usage().work;
    let mut exact = Budget::new(Limits {
        work: needed,
        ..Limits::default()
    })?;
    assert_eq!(dijkstra(&arcs, node(0), node(2), &mut exact)?, (Some(5), 3));
    let smaller = needed.checked_sub(1).ok_or_else(|| {
        Fault::capacity(
            BudgetKind::Work,
            crate::Location::new("independent fixture"),
        )
    })?;
    let mut narrow = Budget::new(Limits {
        work: smaller,
        ..Limits::default()
    })?;
    assert!(matches!(
        dijkstra(&arcs, node(0), node(2), &mut narrow),
        Err(Fault {
            kind: FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    Ok(())
}

/// Cost addition cannot wrap and zero-weight input cannot satisfy positive-edge assumptions.
/// ´test:crate:frozen-cost-refusals´
#[test]
fn frozen_cost_refusals() -> Result<(), Fault> {
    for first in [0, u64::MAX] {
        let arcs = [
            Arc {
                left: node(0),
                right: node(1),
                cost: first,
            },
            Arc {
                left: node(1),
                right: node(2),
                cost: 1,
            },
        ];
        assert!(
            dijkstra(
                &arcs,
                node(0),
                node(2),
                &mut Budget::new(Limits::default())?,
            )
            .is_err()
        );
    }
    Ok(())
}

mod discovery_tests {
    use crate::budget::{Budget, BudgetKind};
    use crate::cost::CostPolicy;
    use crate::frozen::{Arc, snapshot};
    use crate::graph::Draft;
    use crate::model::Operator;
    use crate::proof_model::{ApplicationDraft, Certificate, DomainContract, Statement};
    use crate::rule::Primitive;
    use crate::scalar_model::{Claim, Relation};
    use crate::testing::common::TestResult;
    use crate::testing::native::{Fixture, admit, fresh_budget, term};

    const AT: crate::error::Location = crate::error::Location::new("frozen cost certification");

    /// Source-only residents leave an empty matching graph and its manifest unchanged.
    /// ´test:crate:frozen-empty-locality´
    #[test]
    fn frozen_empty_locality() -> TestResult {
        let mut fixture = Fixture::new()?;
        let claim = Claim {
            context: fixture.context.clone(),
            relation: Relation::EqualOnDomain,
            left: fixture.one.clone(),
            right: fixture.one.clone(),
            residuals: Vec::new(),
        };
        let policy = CostPolicy::default();
        let mut small = fresh_budget()?;
        let (before_arcs, before_manifest) = snapshot(&fixture.cas, &claim, &policy, &mut small)?;
        assert!(before_arcs.is_empty());
        for index in 0..32 {
            admit(
                &mut fixture.cas,
                Draft::Source {
                    key: format!("frozen-empty-unrelated-{index}"),
                    text: "unrelated".into(),
                },
            )?;
        }
        let mut large = fresh_budget()?;
        let (after_arcs, after_manifest) = snapshot(&fixture.cas, &claim, &policy, &mut large)?;
        assert!(after_arcs.is_empty());
        assert_eq!(before_manifest, after_manifest);
        assert_eq!(small.usage().work, large.usage().work);
        Ok(())
    }

    /// A rejected same-context candidate changes neither selected arcs nor discovery Work.
    /// ´test:crate:frozen-discovery-request-work´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "one fixed claim covers the adjacent refusal boundaries"
    )]
    fn frozen_discovery_request_work() -> TestResult {
        let empty = Fixture::new()?;
        let empty_claim = Claim {
            context: empty.context.clone(),
            relation: Relation::EqualOnDomain,
            left: empty.one.clone(),
            right: empty.one.clone(),
            residuals: Vec::new(),
        };
        let mut empty_ledger = fresh_budget()?;
        let (empty_arcs, empty_manifest) = snapshot(
            &empty.cas,
            &empty_claim,
            &CostPolicy::default(),
            &mut empty_ledger,
        )?;
        assert!(empty_arcs.is_empty());
        let mut prefix = fresh_budget()?;
        let requested_key = crate::wire::claim_key(&empty.cas, &empty_claim, &mut prefix)?;
        crate::frozen::validate_domain(&empty.cas, &empty_claim, &mut prefix)?;
        let prefix_work = prefix.usage().work;
        let discovery = crate::graph::size(requested_key.len(), AT)? + 1;
        assert_eq!(
            empty_ledger.usage().work,
            prefix_work + discovery + crate::graph::size(empty_manifest.len(), AT)?
        );
        for short in [0, 1] {
            let mut limits = fresh_budget()?.limits().clone();
            limits.work = 7 + prefix_work + discovery - short;
            let mut ledger = Budget::new(limits)?;
            ledger.work(7, AT)?;
            let fault = snapshot(
                &empty.cas,
                &empty_claim,
                &CostPolicy::default(),
                &mut ledger,
            )
            .err()
            .ok_or("entry boundary did not refuse final encoding")?;
            assert!(matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(
                ledger.usage().work,
                7 + prefix_work + discovery - short * discovery
            );
        }

        let mut fixture = Fixture::new()?;
        let selected = fixture.cas.check_proof(
            &fixture.context,
            &[ApplicationDraft {
                rule: Primitive::Reflexivity,
                context: fixture.context.clone(),
                conclusion: Statement::Equality {
                    left: fixture.one.clone(),
                    right: fixture.one.clone(),
                    domain: fixture.domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut fresh_budget()?,
        )?;
        let claim = crate::proof_view::scalar_claim(
            &fixture.cas,
            selected.judgment(),
            &mut fresh_budget()?,
        )?;
        let policy = CostPolicy::default();
        let mut small = fresh_budget()?;
        let (before_arcs, before_manifest) = snapshot(&fixture.cas, &claim, &policy, &mut small)?;
        assert_eq!(before_arcs.len(), 1);
        let before_route = crate::frozen::dijkstra(
            &before_arcs,
            claim.left.logical_id(),
            claim.right.logical_id(),
            &mut fresh_budget()?,
        )?;

        let mut lower = 0;
        let mut upper = fresh_budget()?.limits().staged_payload_bytes;
        while lower < upper {
            let middle = lower + (upper - lower) / 2;
            let mut limits = fresh_budget()?.limits().clone();
            limits.staged_payload_bytes = middle;
            if snapshot(&fixture.cas, &claim, &policy, &mut Budget::new(limits)?).is_ok() {
                upper = middle;
            } else {
                lower = middle + 1;
            }
        }
        let staged_exact = upper;
        let mut payload_lower = 0;
        let mut payload_upper = fresh_budget()?.limits().payload_bytes;
        while payload_lower < payload_upper {
            let middle = payload_lower + (payload_upper - payload_lower) / 2;
            let mut limits = fresh_budget()?.limits().clone();
            limits.payload_bytes = middle;
            if snapshot(&fixture.cas, &claim, &policy, &mut Budget::new(limits)?).is_ok() {
                payload_upper = middle;
            } else {
                payload_lower = middle + 1;
            }
        }
        let payload_exact = payload_upper;
        let mut exact_limits = fresh_budget()?.limits().clone();
        exact_limits.staged_payload_bytes = staged_exact;
        assert!(
            snapshot(
                &fixture.cas,
                &claim,
                &policy,
                &mut Budget::new(exact_limits)?
            )
            .is_ok()
        );
        let mut short_limits = fresh_budget()?.limits().clone();
        short_limits.staged_payload_bytes = staged_exact - 1;
        let short_fault = snapshot(
            &fixture.cas,
            &claim,
            &policy,
            &mut Budget::new(short_limits)?,
        )
        .err()
        .ok_or("one-below staged boundary accepted")?;
        assert!(matches!(
            short_fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));

        let mut numerator = fixture.one.clone();
        for _ in 0..8 {
            numerator = term(
                &mut fixture.cas,
                &fixture.header,
                Operator::Add,
                &[numerator, fixture.one.clone()],
            )?;
        }
        let mut quotient = numerator;
        let mut denominator = fixture.x.clone();
        for _ in 0..80 {
            denominator = term(
                &mut fixture.cas,
                &fixture.header,
                Operator::Add,
                &[denominator, fixture.one.clone()],
            )?;
            quotient = term(
                &mut fixture.cas,
                &fixture.header,
                Operator::Div,
                &[quotient, denominator.clone()],
            )?;
        }
        let unrelated = fixture.cas.check_proof(
            &fixture.context,
            &[ApplicationDraft {
                rule: Primitive::Reflexivity,
                context: fixture.context.clone(),
                conclusion: Statement::Equality {
                    left: quotient.clone(),
                    right: quotient,
                    domain: fixture.domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut fresh_budget()?,
        )?;
        let mut unrelated_claim = crate::proof_view::scalar_claim(
            &fixture.cas,
            unrelated.judgment(),
            &mut fresh_budget()?,
        )?;
        unrelated_claim.left = claim.left.clone();
        unrelated_claim.right = claim.right.clone();
        let unrelated_key =
            crate::wire::claim_key(&fixture.cas, &unrelated_claim, &mut fresh_budget()?)?;
        assert!(unrelated_key.len() > usize::try_from(staged_exact)?);
        assert!(unrelated_key.len() > usize::try_from(payload_exact)?);
        for index in 0..32 {
            admit(
                &mut fixture.cas,
                Draft::Source {
                    key: format!("frozen-unrelated-{index}"),
                    text: "unrelated".into(),
                },
            )?;
        }
        let mut large = fresh_budget()?;
        let (after_arcs, after_manifest) = snapshot(&fixture.cas, &claim, &policy, &mut large)?;
        assert_eq!(small.usage().work, large.usage().work);
        assert_eq!(before_manifest, after_manifest);
        let after_route = crate::frozen::dijkstra(
            &after_arcs,
            claim.left.logical_id(),
            claim.right.logical_id(),
            &mut fresh_budget()?,
        )?;
        assert_eq!(before_route, after_route);
        let fields = |arcs: Vec<Arc>| {
            arcs.into_iter()
                .map(|arc| (arc.left, arc.right, arc.cost))
                .collect::<Vec<_>>()
        };
        assert_eq!(fields(before_arcs), fields(after_arcs.clone()));

        let mut tight_limits = fresh_budget()?.limits().clone();
        tight_limits.staged_payload_bytes = staged_exact;
        let (tight_arcs, tight_manifest) = snapshot(
            &fixture.cas,
            &claim,
            &policy,
            &mut Budget::new(tight_limits)?,
        )?;
        assert_eq!(tight_manifest, before_manifest);
        assert_eq!(fields(tight_arcs), fields(after_arcs.clone()));
        let mut payload_limits = fresh_budget()?.limits().clone();
        payload_limits.payload_bytes = payload_exact;
        let (payload_arcs, payload_manifest) = snapshot(
            &fixture.cas,
            &claim,
            &policy,
            &mut Budget::new(payload_limits)?,
        )?;
        assert_eq!(payload_manifest, before_manifest);
        assert_eq!(fields(payload_arcs), fields(after_arcs));

        let need = large.usage().work;
        for short in [0, 1] {
            let mut limits = fresh_budget()?.limits().clone();
            limits.work = need + 7 - short;
            let mut ledger = Budget::new(limits)?;
            ledger.work(7, AT)?;
            let result = snapshot(&fixture.cas, &claim, &policy, &mut ledger);
            if short == 0 {
                assert_eq!(result?.1, after_manifest);
                assert_eq!(ledger.usage().work, need + 7);
            } else {
                assert!(matches!(
                    result,
                    Err(crate::Fault {
                        kind: crate::FaultKind::Exhausted {
                            budget: BudgetKind::Work,
                            ..
                        },
                        ..
                    })
                ));
            }
        }
        let mut output_limits = fresh_budget()?.limits().clone();
        output_limits.output_bytes = 0;
        let mut output_ledger = Budget::new(output_limits.clone())?;
        let output_fault = snapshot(&fixture.cas, &claim, &policy, &mut output_ledger)
            .err()
            .ok_or("late output refusal missing")?;
        assert!(matches!(
            output_fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes,
                ..
            }
        ));
        assert!(output_ledger.usage().work > 0);
        let before_counts = fixture.cas.counts();
        let publication_fault = fixture
            .cas
            .certify_scalar_frozen_cost(&claim, &policy, &mut Budget::new(output_limits)?)
            .err()
            .ok_or("failed certificate published")?;
        assert!(matches!(
            publication_fault.kind,
            crate::FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes,
                ..
            }
        ));
        assert_eq!(fixture.cas.counts(), before_counts);
        let mut unsupported = claim;
        unsupported.relation = Relation::Derivative {
            variable: "x".into(),
        };
        let fault = snapshot(&fixture.cas, &unsupported, &policy, &mut fresh_budget()?)
            .err()
            .ok_or("unsupported relation accepted")?;
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedFragment)
        ));
        Ok(())
    }

    /// Equal residual sets survive ordering; a changed final guard is rejected.
    /// ´test:crate:frozen-residual-neighbours´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "checked equal and unequal residual neighbours share one fixture"
    )]
    fn frozen_residual_neighbours() -> TestResult {
        let mut fixture = Fixture::new()?;
        let plus_one = term(
            &mut fixture.cas,
            &fixture.header,
            Operator::Add,
            &[fixture.x.clone(), fixture.one.clone()],
        )?;
        let plus_two = term(
            &mut fixture.cas,
            &fixture.header,
            Operator::Add,
            &[plus_one.clone(), fixture.one.clone()],
        )?;
        let first = term(
            &mut fixture.cas,
            &fixture.header,
            Operator::Div,
            &[fixture.one.clone(), fixture.x.clone()],
        )?;
        let selected = term(
            &mut fixture.cas,
            &fixture.header,
            Operator::Div,
            &[first.clone(), plus_one],
        )?;
        let changed = term(
            &mut fixture.cas,
            &fixture.header,
            Operator::Div,
            &[first, plus_two],
        )?;
        let context = fixture.context.clone();
        let domain = fixture.domain.clone();
        let step = |value: &crate::graph::Handle| ApplicationDraft {
            rule: Primitive::Reflexivity,
            context: context.clone(),
            conclusion: Statement::Equality {
                left: value.clone(),
                right: value.clone(),
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        };
        let original =
            fixture
                .cas
                .check_proof(&fixture.context, &[step(&selected)], &mut fresh_budget()?)?;
        let neighbour =
            fixture
                .cas
                .check_proof(&fixture.context, &[step(&changed)], &mut fresh_budget()?)?;
        let requested = crate::proof_view::scalar_claim(
            &fixture.cas,
            original.judgment(),
            &mut fresh_budget()?,
        )?;
        let original_step = crate::proof_storage::application(
            &fixture.cas,
            original.proof().logical_id(),
            &mut fresh_budget()?,
        )?;
        let changed_step = crate::proof_storage::application(
            &fixture.cas,
            neighbour.proof().logical_id(),
            &mut fresh_budget()?,
        )?;
        assert_eq!(original_step.conditions.residuals.len(), 2);
        assert_eq!(changed_step.conditions.residuals.len(), 2);
        assert_eq!(
            original_step
                .conditions
                .residuals
                .intersection(&changed_step.conditions.residuals)
                .count(),
            1
        );
        assert!(crate::frozen::same_residual_class(
            original_step,
            &requested
        ));
        assert!(!crate::frozen::same_residual_class(
            changed_step,
            &requested
        ));
        let mut reversed = requested.clone();
        reversed.residuals.reverse();
        assert!(crate::frozen::same_residual_class(original_step, &reversed));
        assert_eq!(
            crate::wire::claim_key(&fixture.cas, &requested, &mut fresh_budget()?)?,
            crate::wire::claim_key(&fixture.cas, &reversed, &mut fresh_budget()?)?
        );
        let mut changed_claim = crate::proof_check::claim_with_charge(
            &fixture.cas,
            changed_step,
            &mut fresh_budget()?,
            false,
        )?;
        changed_claim.left = requested.left.clone();
        changed_claim.right = requested.right.clone();
        assert_ne!(
            crate::wire::claim_key(&fixture.cas, &requested, &mut fresh_budget()?)?,
            crate::wire::claim_key(&fixture.cas, &changed_claim, &mut fresh_budget()?)?
        );
        Ok(())
    }
}
