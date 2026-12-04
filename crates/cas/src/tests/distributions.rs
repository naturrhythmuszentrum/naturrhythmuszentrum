// SPDX-License-Identifier: AGPL-3.0-only
//! Adversarial distribution evidence and native typed cost projections.

use crate::distribution_model::{DistributionCertificate, DistributionStatement};
use crate::domain_model::Layer;
use crate::model::Operator;
use crate::proof_model::{Certificate, GuardedObligation, Statement};
use crate::search::SearchPolicy;
use crate::task::Task;
use crate::testing::common::TestResult;
use crate::testing::distribution_native::{Fixture, evidence};
use crate::testing::native::fresh_budget;

fn alternate_space(fixture: &mut Fixture) -> TestResult<crate::graph::Handle> {
    let predicate = crate::testing::native::predicate(
        &mut fixture.base.cas,
        &fixture.base.header,
        crate::model::PredicateKind::Positive,
        std::slice::from_ref(&fixture.base.x),
    )?;
    let region = crate::testing::native::admit(
        &mut fixture.base.cas,
        crate::graph::Draft::Region(crate::domain_model::RegionDraft {
            header: crate::graph::Reference::Existing(fixture.base.header.clone()),
            scope: Vec::new(),
            ambient: crate::domain_model::AmbientDomain::Real("x".into()),
            expression: crate::domain_model::RegionExpr::GuardTrue {
                base: crate::graph::Reference::Existing(fixture.base.domain.clone()),
                predicate: crate::graph::Reference::Existing(predicate),
            },
        }),
    )?;
    crate::testing::native::admit(
        &mut fixture.base.cas,
        crate::graph::Draft::Space(crate::domain_model::SpaceDraft {
            header: crate::graph::Reference::Existing(fixture.base.header.clone()),
            domain: crate::graph::Reference::Existing(region),
            coordinate: "x".into(),
            field: crate::model::Field::Real,
            test_family: "CompactSmooth".into(),
        }),
    )
}

/// Both explicitly selected producers prove the hand-specified second derivative of absolute value.
/// ´test:crate:distribution-both-derivative-routes´
#[test]
fn distribution_both_derivative_routes() -> TestResult {
    for named in [false, true] {
        let mut fixture = Fixture::new()?;
        let input = fixture.absolute()?;
        let task = Task::Differentiate {
            coordinate: "x".into(),
            domain: fixture.base.domain.clone(),
            layer: Layer::Distribution,
            order: 2,
        };
        let result = fixture.route(task, &[input], named)?;
        let delta = fixture.node(Operator::Delta { order: 0 }, &[fixture.base.zero.clone()])?;
        let two = crate::testing::native::term(
            &mut fixture.base.cas,
            &fixture.base.header,
            Operator::Rational(crate::number::Rational::from_ratio(
                2,
                1,
                &mut fresh_budget()?,
            )?),
            &[],
        )?;
        let expected = fixture.node(Operator::DistributionScale, &[two, delta])?;
        let Statement::Distribution(value) = &result.witness.judgment().statement else {
            return Err("distribution derivative".into());
        };
        assert!(
            matches!(value.as_ref(), DistributionStatement::Derivative { derivative, order: 2, .. }
            if *derivative == expected)
        );
    }
    Ok(())
}

/// An omitted region or changed coefficient cannot retain a finite regularity certificate.
/// ´test:crate:distribution-regularity-certificate-tampering´
#[test]
fn distribution_regularity_certificate_tampering() -> TestResult {
    let mut fixture = Fixture::new()?;
    let result = fixture.route(
        Task::EmbedRegular {
            space: fixture.space.clone(),
        },
        &[fixture.base.x.clone()],
        false,
    )?;
    let (_, premises) = evidence(&fixture, result.witness.proof())?;
    let regular = premises.first().ok_or("regularity premise")?;
    let mut draft = crate::proof_model::ApplicationDraft {
        context: regular.judgment.context.clone(),
        rule: regular.rule,
        conclusion: regular.judgment.statement.clone(),
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: regular.certificate.clone(),
    };
    crate::scoped_check::check_application(
        &mut fixture.base.cas,
        &draft,
        &[],
        &mut fresh_budget()?,
    )?;
    let original = draft.certificate.clone();
    for mode in [false, true] {
        draft.certificate.clone_from(&original);
        let Certificate::Distribution(value) = &mut draft.certificate else {
            return Err("certificate".into());
        };
        let DistributionCertificate::Regular(value) = value.as_mut() else {
            return Err("regular".into());
        };
        if mode {
            value.regions.clear();
        } else {
            value.polynomials = vec![Some(vec![crate::number::Rational::one()])];
        }
        assert!(
            crate::scoped_check::check_application(
                &mut fixture.base.cas,
                &draft,
                &[],
                &mut fresh_budget()?
            )
            .is_err()
        );
    }
    Ok(())
}

/// The signed delta action independently rejects the opposite result and a changed premise layer.
/// ´test:crate:distribution-delta-action-tampering´
#[test]
fn distribution_delta_action_tampering() -> TestResult {
    let mut fixture = Fixture::new()?;
    let delta = fixture.node(Operator::Delta { order: 1 }, &[fixture.base.zero.clone()])?;
    let result = fixture.route(
        Task::Pair {
            space: fixture.space.clone(),
            action_mode: crate::task::ActionMode::NearSupport {
                neighborhood: fixture.base.domain.clone(),
            },
        },
        &[delta, fixture.base.x.clone()],
        false,
    )?;
    let (mut draft, mut premises) = evidence(&fixture, result.witness.proof())?;
    crate::scoped_check::check_application(
        &mut fixture.base.cas,
        &draft,
        &premises,
        &mut fresh_budget()?,
    )?;
    let original = draft.conclusion.clone();
    let Statement::Distribution(value) = &mut draft.conclusion else {
        return Err("pairing".into());
    };
    let DistributionStatement::Pairing { value, .. } = value.as_mut() else {
        return Err("action".into());
    };
    value.clone_from(&fixture.base.one);
    assert!(
        crate::scoped_check::check_application(
            &mut fixture.base.cas,
            &draft,
            &premises,
            &mut fresh_budget()?
        )
        .is_err()
    );
    draft.conclusion = original;
    premises.first_mut().ok_or("support")?.judgment.layer = Layer::Pointwise;
    assert!(
        crate::scoped_check::check_application(
            &mut fixture.base.cas,
            &draft,
            &premises,
            &mut fresh_budget()?
        )
        .is_err()
    );
    Ok(())
}

/// Native shortcuts keep exact spaces, strict older costs and replayable primitive expansions.
/// ´test:crate:distribution-native-shortcut-snapshot´
#[test]
fn distribution_native_shortcut_snapshot() -> TestResult {
    let mut fixture = Fixture::new()?;
    let input = fixture.absolute()?;
    let formal = fixture.node(Operator::DistributionDerivative { order: 2 }, &[input])?;
    let result = fixture.route(Task::Simplify, std::slice::from_ref(&formal), false)?;
    let expected = result.witness.judgment().clone();
    let policy = SearchPolicy::default();
    let before =
        fixture
            .base
            .cas
            .certify_frozen_cost(&expected, &policy.costs, &mut fresh_budget()?)?;
    assert_eq!(before.shortest_cost(), Some(2));
    fixture
        .base
        .cas
        .register_derived(&result.witness, &expected, 1, &mut fresh_budget()?)?;
    let after =
        fixture
            .base
            .cas
            .certify_frozen_cost(&expected, &policy.costs, &mut fresh_budget()?)?;
    assert_eq!(after.shortest_cost(), Some(1));
    assert_ne!(before.manifest(), after.manifest());
    assert!(
        fixture
            .base
            .cas
            .register_derived(&result.witness, &expected, 1, &mut fresh_budget()?)
            .is_err()
    );
    let request = fixture.request(Task::Simplify);
    let execution = crate::distribution_schedule::execute(
        &mut fixture.base.cas,
        &request,
        &[formal.logical_id()],
        &policy,
        &mut fresh_budget()?,
        &mut fresh_budget()?,
    )?;
    let reused = execution.result.ok_or("scheduled reuse")?;
    assert!(execution.fault.is_none());
    assert!(reused.cost < result.cost);
    assert!(reused.primitive_steps > reused.statistics.transitions);
    assert!(
        crate::proof_view::scalar_claim(
            &fixture.base.cas,
            reused.witness.judgment(),
            &mut fresh_budget()?
        )
        .is_err()
    );
    crate::case_producer::replay(&fixture.base.cas, &reused.witness, &mut fresh_budget()?)?;
    Ok(())
}

/// A retained distribution equality in the request context is absent when its root rule is omitted.
/// ´test:crate:distribution-omitted-root-snapshot´
#[test]
fn distribution_omitted_root_snapshot() -> TestResult {
    let mut fixture = Fixture::new()?;
    let input = fixture.absolute()?;
    let formal = fixture.node(Operator::DistributionDerivative { order: 2 }, &[input])?;
    let result = fixture.route(Task::Simplify, &[formal], false)?;
    let proof = result.witness.proof().logical_id();
    let root = crate::proof_view::application(&fixture.base.cas, proof, &mut fresh_budget()?)?.rule;
    let full = crate::distribution_known::snapshot(
        &fixture.base.cas,
        fixture.base.context.logical_id(),
        &crate::cost::CostPolicy::default(),
        &mut fresh_budget()?,
    )?;
    assert!(full.iter().any(|known| known.proof == proof));
    let rules: Vec<_> = crate::cost::CostPolicy::default()
        .rules()
        .iter()
        .copied()
        .filter(|rule| rule.primitive != root)
        .collect();
    let policy = fixture.base.cas.admit_cost_policy(
        "distribution-without-root".into(),
        1,
        &rules,
        &mut fresh_budget()?,
    )?;
    let filtered = crate::distribution_known::snapshot(
        &fixture.base.cas,
        fixture.base.context.logical_id(),
        &policy,
        &mut fresh_budget()?,
    )?;
    assert!(!filtered.iter().any(|known| known.proof == proof));
    assert!(filtered.iter().all(|known| known.rule != root));
    let certificate = fixture.base.cas.certify_frozen_cost(
        result.witness.judgment(),
        &policy,
        &mut fresh_budget()?,
    )?;
    assert_eq!(certificate.shortest_cost(), None);
    Ok(())
}

/// A typed projection retains complete bytes while unrelated identities add no Work.
/// ´test:crate:distribution-known-discovery-entry-work´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one locality fixture holds the fixed proof projection"
)]
fn distribution_known_discovery_entry_work() -> TestResult {
    let empty = Fixture::new()?;
    let mut empty_ledger = fresh_budget()?;
    assert!(
        crate::distribution_known::snapshot(
            &empty.base.cas,
            empty.base.context.logical_id(),
            &crate::cost::CostPolicy::default(),
            &mut empty_ledger,
        )?
        .is_empty()
    );
    assert_eq!(empty_ledger.usage().work, 1);

    let mut fixture = Fixture::new()?;
    let input = fixture.absolute()?;
    let formal = fixture.node(Operator::DistributionDerivative { order: 2 }, &[input])?;
    let selected = fixture.route(Task::Simplify, &[formal], false)?;
    let context = fixture.base.context.logical_id();
    let policy = crate::cost::CostPolicy::default();
    let mut small = fresh_budget()?;
    let before =
        crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut small)?;
    assert!(!before.is_empty());
    assert_eq!(small.usage().work, 1);
    let alternate_policy = fixture.base.cas.admit_cost_policy(
        "distribution-discovery-alternate".into(),
        1,
        crate::cost::CostPolicy::default().rules(),
        &mut fresh_budget()?,
    )?;
    fixture.base.cas.register_derived_with_policy(
        &selected.witness,
        selected.witness.judgment(),
        &alternate_policy,
        1,
        &mut fresh_budget()?,
    )?;
    let mut alternate_small = fresh_budget()?;
    let alternate_before = crate::distribution_known::snapshot(
        &fixture.base.cas,
        context,
        &alternate_policy,
        &mut alternate_small,
    )?;
    assert_eq!(alternate_small.usage().work, 1);

    let quotient = crate::testing::native::term(
        &mut fixture.base.cas,
        &fixture.base.header,
        Operator::Div,
        &[fixture.base.one.clone(), fixture.base.x.clone()],
    )?;
    fixture.base.cas.check_proof(
        &fixture.base.context,
        &[crate::proof_model::ApplicationDraft {
            rule: crate::rule::Primitive::Reflexivity,
            context: fixture.base.context.clone(),
            conclusion: Statement::Equality {
                left: quotient.clone(),
                right: quotient.clone(),
                domain: fixture.base.domain.clone(),
                domain_contract: crate::proof_model::DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut fresh_budget()?,
    )?;
    let mut scalar_probe = fresh_budget()?;
    crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut scalar_probe)?;
    assert_eq!(scalar_probe.usage().work, 1);
    let predicate = crate::testing::native::predicate(
        &mut fixture.base.cas,
        &fixture.base.header,
        crate::model::PredicateKind::NonZero,
        std::slice::from_ref(&fixture.base.x),
    )?;
    let frame = crate::testing::native::admit(
        &mut fixture.base.cas,
        crate::graph::Draft::Context(crate::domain_model::ContextDraft::Local {
            parent: crate::graph::Reference::Existing(fixture.base.context.clone()),
            region: crate::graph::Reference::Existing(fixture.base.domain.clone()),
            hypotheses: vec![crate::graph::AssumptionDraft {
                key: "qualified-nonzero".into(),
                condition: crate::graph::Reference::Existing(predicate),
            }],
        }),
    )?;
    let frame_domain = fixture
        .base
        .cas
        .admissible_region(&frame, &mut fresh_budget()?)?;
    let qualified = fixture.base.cas.check_proof(
        &frame,
        &[crate::proof_model::ApplicationDraft {
            rule: crate::rule::Primitive::Reflexivity,
            context: frame.clone(),
            conclusion: Statement::Equality {
                left: quotient.clone(),
                right: quotient,
                domain: frame_domain,
                domain_contract: crate::proof_model::DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut fresh_budget()?,
    )?;
    let scalar = crate::proof_storage::application(
        &fixture.base.cas,
        qualified.proof().logical_id(),
        &mut fresh_budget()?,
    )?;
    assert!(!scalar.conditions.qualified.is_empty());
    let mut qualified_probe = fresh_budget()?;
    crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut qualified_probe)?;
    assert_eq!(qualified_probe.usage().work, 1);
    fixture.route(
        Task::EmbedRegular {
            space: fixture.space.clone(),
        },
        &[fixture.base.x.clone()],
        false,
    )?;
    let mut native_probe = fresh_budget()?;
    crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut native_probe)?;
    assert_eq!(native_probe.usage().work, 1);
    let original_space = fixture.space.clone();
    fixture.space = alternate_space(&mut fixture)?;
    fixture.route(
        Task::EmbedRegular {
            space: fixture.space.clone(),
        },
        &[fixture.base.x.clone()],
        false,
    )?;
    fixture.space = original_space;

    for index in 0..32 {
        crate::testing::native::admit(
            &mut fixture.base.cas,
            crate::graph::Draft::Source {
                key: format!("distribution-unrelated-{index}"),
                text: "unrelated".into(),
            },
        )?;
    }
    let mut large = fresh_budget()?;
    let after =
        crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut large)?;
    assert_eq!(large.usage().work, 1);
    let mut alternate_large = fresh_budget()?;
    let alternate_after = crate::distribution_known::snapshot(
        &fixture.base.cas,
        context,
        &alternate_policy,
        &mut alternate_large,
    )?;
    assert_eq!(alternate_large.usage().work, 1);
    assert_eq!(alternate_before.len(), alternate_after.len());
    for (first, second) in alternate_before.iter().zip(&alternate_after) {
        assert_eq!(first.proof, second.proof);
        assert_eq!(first.judgment, second.judgment);
        assert_eq!(first.encoding, second.encoding);
    }
    assert_eq!(before.len(), after.len());
    for (first, second) in before.iter().zip(&after) {
        assert_eq!(first.proof, second.proof);
        assert_eq!(first.judgment, second.judgment);
        assert_eq!(first.encoding, second.encoding);
    }

    let mut encoding_limits = fresh_budget()?.limits().clone();
    encoding_limits.witness_bytes = 0;
    let mut encoding_ledger = crate::budget::Budget::new(encoding_limits)?;
    let encoding_fault = crate::distribution_known::snapshot(
        &fixture.base.cas,
        context,
        &policy,
        &mut encoding_ledger,
    )
    .err()
    .ok_or("candidate encoding bypassed witness capacity")?;
    assert!(matches!(
        encoding_fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::WitnessBytes,
            ..
        }
    ));
    assert_eq!(encoding_ledger.usage().work, 1);

    let mut storage_limits = fresh_budget()?.limits().clone();
    storage_limits.transitions = 0;
    let mut storage_ledger = crate::budget::Budget::new(storage_limits)?;
    let storage_fault = crate::distribution_known::snapshot(
        &fixture.base.cas,
        context,
        &policy,
        &mut storage_ledger,
    )
    .err()
    .ok_or("candidate storage bypassed transition capacity")?;
    assert!(matches!(
        storage_fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Transitions,
            ..
        }
    ));
    assert_eq!(storage_ledger.usage().work, 1);

    let at = crate::error::Location::new("typed snapshot control");
    for short in [0, 1] {
        let mut limits = fresh_budget()?.limits().clone();
        limits.work = 8 - short;
        let mut ledger = crate::budget::Budget::new(limits)?;
        ledger.work(7, at)?;
        let result =
            crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut ledger);
        if short == 0 {
            assert_eq!(result?.len(), before.len());
            assert_eq!(ledger.usage().work, 8);
        } else {
            assert!(matches!(
                result,
                Err(crate::Fault {
                    kind: crate::FaultKind::Exhausted {
                        budget: crate::budget::BudgetKind::Work,
                        needed: 8,
                        ..
                    },
                    ..
                })
            ));
            assert_eq!(ledger.usage().work, 7);
        }
    }
    Ok(())
}

/// Candidate views cannot spend the requested projection's byte or condition allowances.
/// ´test:crate:distribution-candidate-view-locality´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "each resource boundary is checked for both typed discovery routes"
)]
fn distribution_candidate_view_locality() -> TestResult {
    use crate::budget::{Budget, BudgetKind};

    let mut fixture = Fixture::new()?;
    let input = fixture.node(Operator::RegularEmbed, &[fixture.base.x.clone()])?;
    fixture.route(Task::Simplify, &[input], false)?;
    let candidates = crate::distribution_known::snapshot(
        &fixture.base.cas,
        fixture.base.context.logical_id(),
        &crate::cost::CostPolicy::default(),
        &mut fresh_budget()?,
    )?;
    let request = candidates
        .iter()
        .min_by_key(|value| value.encoding.len())
        .ok_or("missing typed equality")?
        .judgment
        .clone();
    let context = request.context.logical_id();
    let policy = crate::cost::CostPolicy::default();
    let mut known_before_budget = fresh_budget()?;
    let known_before = crate::distribution_known::snapshot(
        &fixture.base.cas,
        context,
        &policy,
        &mut known_before_budget,
    )?;
    let mut frozen_before_budget = fresh_budget()?;
    let (frozen_before, manifest_before) = crate::frozen::typed_snapshot(
        &fixture.base.cas,
        &request,
        &policy,
        &mut frozen_before_budget,
    )?;

    let mut exact = Vec::new();
    for frozen in [false, true] {
        for kind in [
            BudgetKind::PayloadBytes,
            BudgetKind::StagedPayloadBytes,
            BudgetKind::ConditionSteps,
        ] {
            let mut lower = 0;
            let mut upper = match kind {
                BudgetKind::PayloadBytes => fresh_budget()?.limits().payload_bytes,
                BudgetKind::StagedPayloadBytes => fresh_budget()?.limits().staged_payload_bytes,
                BudgetKind::ConditionSteps => fresh_budget()?.limits().condition_steps,
                _ => unreachable!(),
            };
            while lower < upper {
                let middle = lower + (upper - lower) / 2;
                let mut limits = fresh_budget()?.limits().clone();
                match kind {
                    BudgetKind::PayloadBytes => limits.payload_bytes = middle,
                    BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = middle,
                    BudgetKind::ConditionSteps => limits.condition_steps = middle,
                    _ => unreachable!(),
                }
                let mut budget = Budget::new(limits)?;
                let succeeds = if frozen {
                    crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut budget)
                        .is_ok()
                } else {
                    crate::distribution_known::snapshot(
                        &fixture.base.cas,
                        context,
                        &policy,
                        &mut budget,
                    )
                    .is_ok()
                };
                if succeeds {
                    upper = middle;
                } else {
                    lower = middle + 1;
                }
            }
            exact.push((frozen, kind, upper));
        }
    }

    let mut hypotheses = Vec::new();
    let mut terms = Vec::new();
    for index in 1..=150 {
        let constant = crate::testing::native::term(
            &mut fixture.base.cas,
            &fixture.base.header,
            Operator::Rational(crate::number::Rational::from_ratio(
                index,
                1,
                &mut fresh_budget()?,
            )?),
            &[],
        )?;
        let denominator = crate::testing::native::term(
            &mut fixture.base.cas,
            &fixture.base.header,
            Operator::Add,
            &[fixture.base.x.clone(), constant],
        )?;
        let predicate = crate::testing::native::predicate(
            &mut fixture.base.cas,
            &fixture.base.header,
            crate::model::PredicateKind::NonZero,
            std::slice::from_ref(&denominator),
        )?;
        hypotheses.push(crate::graph::AssumptionDraft {
            key: format!("scalar-guard-{index}"),
            condition: crate::graph::Reference::Existing(predicate),
        });
        let quotient = crate::testing::native::term(
            &mut fixture.base.cas,
            &fixture.base.header,
            Operator::Div,
            &[fixture.base.one.clone(), denominator],
        )?;
        terms.push(quotient);
    }
    while terms.len() > 1 {
        let mut next = Vec::new();
        for pair in terms.chunks(2) {
            if let [left, right] = pair {
                next.push(crate::testing::native::term(
                    &mut fixture.base.cas,
                    &fixture.base.header,
                    Operator::Add,
                    &[left.clone(), right.clone()],
                )?);
            } else {
                next.push(pair[0].clone());
            }
        }
        terms = next;
    }
    let sum = terms.pop().ok_or("missing scalar expression")?;
    let frame = crate::testing::native::admit(
        &mut fixture.base.cas,
        crate::graph::Draft::Context(crate::domain_model::ContextDraft::Local {
            parent: crate::graph::Reference::Existing(fixture.base.context.clone()),
            region: crate::graph::Reference::Existing(fixture.base.domain.clone()),
            hypotheses,
        }),
    )?;
    let domain = fixture
        .base
        .cas
        .admissible_region(&frame, &mut fresh_budget()?)?;
    let scalar = fixture.base.cas.check_proof(
        &frame,
        &[crate::proof_model::ApplicationDraft {
            rule: crate::rule::Primitive::Reflexivity,
            context: frame.clone(),
            conclusion: Statement::Equality {
                left: sum.clone(),
                right: sum,
                domain,
                domain_contract: crate::proof_model::DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        }],
        &mut fresh_budget()?,
    )?;
    let checked = crate::proof_storage::application(
        &fixture.base.cas,
        scalar.proof().logical_id(),
        &mut fresh_budget()?,
    )?;
    assert!(!checked.conditions.qualified.is_empty());

    for &(_, kind, boundary) in &exact {
        let mut limits = fresh_budget()?.limits().clone();
        match kind {
            BudgetKind::PayloadBytes => limits.payload_bytes = boundary,
            BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = boundary,
            BudgetKind::ConditionSteps => limits.condition_steps = boundary,
            _ => unreachable!(),
        }
        let mut view_budget = Budget::new(limits)?;
        let view = crate::proof_view::application_with_charge(
            &fixture.base.cas,
            scalar.proof().logical_id(),
            &mut view_budget,
            false,
        );
        assert!(view.is_err(), "{kind:?} at {boundary} fits the scalar view");
        let refusal = view.err().ok_or("unrelated scalar view admitted")?;
        assert!(
            matches!(refusal.kind, crate::FaultKind::Exhausted { budget, .. } if budget == kind),
            "{kind:?} at {boundary}: {refusal:?}"
        );
    }

    for (frozen, kind, boundary) in exact {
        let mut limits = fresh_budget()?.limits().clone();
        match kind {
            BudgetKind::PayloadBytes => limits.payload_bytes = boundary,
            BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = boundary,
            BudgetKind::ConditionSteps => limits.condition_steps = boundary,
            _ => unreachable!(),
        }
        let mut budget = Budget::new(limits.clone())?;
        if frozen {
            let (arcs, manifest) =
                crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut budget)?;
            assert_eq!(manifest, manifest_before);
            let fields = |values: Vec<crate::frozen::Arc>| {
                values
                    .into_iter()
                    .map(|arc| (arc.left, arc.right, arc.cost))
                    .collect::<Vec<_>>()
            };
            assert_eq!(fields(arcs), fields(frozen_before.clone()));
            assert_eq!(budget.usage().work, frozen_before_budget.usage().work);
        } else {
            let known = crate::distribution_known::snapshot(
                &fixture.base.cas,
                context,
                &policy,
                &mut budget,
            )?;
            assert_eq!(known.len(), known_before.len());
            for (actual, expected) in known.iter().zip(&known_before) {
                assert_eq!(actual.proof, expected.proof);
                assert_eq!(actual.encoding, expected.encoding);
            }
            assert_eq!(budget.usage().work, known_before_budget.usage().work);
        }
        if boundary > 0 {
            match kind {
                BudgetKind::PayloadBytes => limits.payload_bytes -= 1,
                BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes -= 1,
                BudgetKind::ConditionSteps => limits.condition_steps -= 1,
                _ => unreachable!(),
            }
            let mut short = Budget::new(limits)?;
            let refusal = if frozen {
                crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut short)
                    .err()
            } else {
                crate::distribution_known::snapshot(&fixture.base.cas, context, &policy, &mut short)
                    .err()
            }
            .ok_or("one-below resource limit admitted")?;
            assert!(matches!(
                refusal.kind,
                crate::FaultKind::Exhausted { budget, .. } if budget == kind
            ));
        }
    }
    Ok(())
}

/// A typed frozen projection rejects a later native equality in another space after enumeration.
/// ´test:crate:distribution-frozen-candidate-class-locality´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "both exact resource boundaries use the same selected theorem"
)]
fn distribution_frozen_candidate_class_locality() -> TestResult {
    let mut fixture = Fixture::new()?;
    let input = fixture.absolute()?;
    let formal = fixture.node(Operator::DistributionDerivative { order: 2 }, &[input])?;
    let selected = fixture.route(Task::Simplify, std::slice::from_ref(&formal), false)?;
    let request = selected.witness.judgment().clone();
    let policy = crate::cost::CostPolicy::default();
    let mut small = fresh_budget()?;
    let (before_arcs, before_manifest) =
        crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut small)?;
    assert!(!before_arcs.is_empty());

    let mut payload_lower = 0;
    let mut payload_upper = fresh_budget()?.limits().payload_bytes;
    while payload_lower < payload_upper {
        let middle = payload_lower + (payload_upper - payload_lower) / 2;
        let mut limits = fresh_budget()?.limits().clone();
        limits.payload_bytes = middle;
        if crate::frozen::typed_snapshot(
            &fixture.base.cas,
            &request,
            &policy,
            &mut crate::budget::Budget::new(limits)?,
        )
        .is_ok()
        {
            payload_upper = middle;
        } else {
            payload_lower = middle + 1;
        }
    }
    let mut staged_lower = 0;
    let mut staged_upper = fresh_budget()?.limits().staged_payload_bytes;
    while staged_lower < staged_upper {
        let middle = staged_lower + (staged_upper - staged_lower) / 2;
        let mut limits = fresh_budget()?.limits().clone();
        limits.staged_payload_bytes = middle;
        if crate::frozen::typed_snapshot(
            &fixture.base.cas,
            &request,
            &policy,
            &mut crate::budget::Budget::new(limits)?,
        )
        .is_ok()
        {
            staged_upper = middle;
        } else {
            staged_lower = middle + 1;
        }
    }
    let mut transition_lower = 0;
    let mut transition_upper = fresh_budget()?.limits().transitions;
    while transition_lower < transition_upper {
        let middle = transition_lower + (transition_upper - transition_lower) / 2;
        let mut limits = fresh_budget()?.limits().clone();
        limits.transitions = middle;
        if crate::frozen::typed_snapshot(
            &fixture.base.cas,
            &request,
            &policy,
            &mut crate::budget::Budget::new(limits)?,
        )
        .is_ok()
        {
            transition_upper = middle;
        } else {
            transition_lower = middle + 1;
        }
    }

    fixture.space = alternate_space(&mut fixture)?;
    let other_input = fixture.absolute()?;
    let other_formal = fixture.node(
        Operator::DistributionDerivative { order: 2 },
        &[other_input],
    )?;
    let other = fixture.route(Task::Simplify, &[other_formal], false)?;
    let other_judgment = other.witness.judgment();
    assert_ne!(request, *other_judgment);
    for order in 1..=48 {
        if order == 2 {
            continue;
        }
        let input = fixture.absolute()?;
        let formal = fixture.node(Operator::DistributionDerivative { order }, &[input])?;
        let neighbour = fixture.route(Task::Simplify, &[formal], false)?;
        assert_ne!(request, *neighbour.witness.judgment());
    }
    let unfiltered = crate::distribution_known::snapshot(
        &fixture.base.cas,
        request.context.logical_id(),
        &policy,
        &mut fresh_budget()?,
    )?;
    let at = crate::error::Location::new("typed frozen population");
    assert!(crate::graph::size(unfiltered.len(), at)? > transition_upper);
    let retained = unfiltered
        .iter()
        .map(|value| value.encoding.len() + 256)
        .sum::<usize>();
    assert!(crate::graph::size(retained, at)? > staged_upper);
    let mut desired_key = None;
    assert!(!crate::distribution_known::same_class(
        &fixture.base.cas,
        other_judgment,
        &request,
        &mut desired_key,
        &mut fresh_budget()?,
    )?);
    let mut large = fresh_budget()?;
    let (after_arcs, after_manifest) =
        crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut large)?;
    let mut payload_limits = fresh_budget()?.limits().clone();
    payload_limits.payload_bytes = payload_upper;
    let mut payload_ledger = crate::budget::Budget::new(payload_limits)?;
    let (payload_arcs, payload_manifest) =
        crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut payload_ledger)?;
    let mut staged_limits = fresh_budget()?.limits().clone();
    staged_limits.staged_payload_bytes = staged_upper;
    let mut staged_ledger = crate::budget::Budget::new(staged_limits)?;
    let (staged_arcs, staged_manifest) =
        crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut staged_ledger)?;
    let mut transition_limits = fresh_budget()?.limits().clone();
    transition_limits.transitions = transition_upper;
    let mut transition_ledger = crate::budget::Budget::new(transition_limits.clone())?;
    let (transition_arcs, transition_manifest) = crate::frozen::typed_snapshot(
        &fixture.base.cas,
        &request,
        &policy,
        &mut transition_ledger,
    )?;
    assert_eq!(transition_ledger.usage().work, small.usage().work);
    assert_eq!(transition_manifest, before_manifest);
    transition_limits.transitions -= 1;
    assert!(matches!(
        crate::frozen::typed_snapshot(
            &fixture.base.cas,
            &request,
            &policy,
            &mut crate::budget::Budget::new(transition_limits)?,
        ),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Transitions,
                ..
            },
            ..
        })
    ));
    let mut short_staged_limits = fresh_budget()?.limits().clone();
    short_staged_limits.staged_payload_bytes = staged_upper - 1;
    assert!(matches!(
        crate::frozen::typed_snapshot(
            &fixture.base.cas,
            &request,
            &policy,
            &mut crate::budget::Budget::new(short_staged_limits)?,
        ),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            },
            ..
        })
    ));
    assert_eq!(payload_ledger.usage().work, small.usage().work);
    assert_eq!(staged_ledger.usage().work, small.usage().work);
    assert_eq!(payload_manifest, before_manifest);
    assert_eq!(staged_manifest, before_manifest);
    assert_eq!(small.usage().work, large.usage().work);
    assert_eq!(before_manifest, after_manifest);
    let arc_fields = |arcs: Vec<crate::frozen::Arc>| {
        arcs.into_iter()
            .map(|arc| (arc.left, arc.right, arc.cost))
            .collect::<Vec<_>>()
    };
    let expected_arcs = arc_fields(before_arcs);
    assert_eq!(expected_arcs, arc_fields(after_arcs));
    assert_eq!(expected_arcs, arc_fields(payload_arcs));
    assert_eq!(expected_arcs, arc_fields(staged_arcs));
    assert_eq!(expected_arcs, arc_fields(transition_arcs));
    let needed = large.usage().work;
    let at = crate::error::Location::new("typed frozen control");
    for short in [0, 1] {
        let mut limits = fresh_budget()?.limits().clone();
        limits.work = needed + 7 - short;
        let mut ledger = crate::budget::Budget::new(limits)?;
        ledger.work(7, at)?;
        let result =
            crate::frozen::typed_snapshot(&fixture.base.cas, &request, &policy, &mut ledger);
        if short == 0 {
            assert_eq!(result?.1, after_manifest);
            assert_eq!(ledger.usage().work, needed + 7);
        } else {
            assert!(matches!(
                result,
                Err(crate::Fault {
                    kind: crate::FaultKind::Exhausted {
                        budget: crate::budget::BudgetKind::Work,
                        ..
                    },
                    ..
                })
            ));
            assert!(ledger.usage().work >= 8);
        }
    }
    Ok(())
}

/// A large rejected class avoids candidate key scratch; a final guard change stays unequal.
/// ´test:crate:distribution-frozen-comparison-precheck´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the tight key and final-field neighbours share one typed request"
)]
fn distribution_frozen_comparison_precheck() -> TestResult {
    let mut fixture = Fixture::new()?;
    let input = fixture.absolute()?;
    let formal = fixture.node(
        Operator::DistributionDerivative { order: 2 },
        std::slice::from_ref(&input),
    )?;
    let selected = fixture.route(Task::Simplify, &[formal], false)?;
    let request = selected.witness.judgment().clone();
    let neighbour_formal = fixture.node(Operator::DistributionDerivative { order: 1 }, &[input])?;
    let neighbour = fixture.route(Task::Simplify, &[neighbour_formal], false)?;
    assert_ne!(neighbour.witness.judgment(), &request);
    let mut neighbour_key = None;
    assert!(crate::distribution_known::same_class(
        &fixture.base.cas,
        neighbour.witness.judgment(),
        &request,
        &mut neighbour_key,
        &mut fresh_budget()?,
    )?);
    let request_key =
        crate::wire_build::judgment_key(&fixture.base.cas, &request, &mut fresh_budget()?)?;
    fixture.space = alternate_space(&mut fixture)?;
    let other_input = fixture.absolute()?;
    let other_formal = fixture.node(
        Operator::DistributionDerivative { order: 2 },
        &[other_input],
    )?;
    let other = fixture.route(Task::Simplify, &[other_formal], false)?;
    let mut candidate = other.witness.judgment().clone();
    let (Statement::Distribution(candidate_value), Statement::Distribution(request_value)) =
        (&mut candidate.statement, &request.statement)
    else {
        return Err("distribution equality expected".into());
    };
    let (
        DistributionStatement::Equality { left, right, .. },
        DistributionStatement::Equality {
            left: target_left,
            right: target_right,
            ..
        },
    ) = (candidate_value.as_mut(), request_value.as_ref())
    else {
        return Err("distribution equality expected".into());
    };
    left.clone_from(target_left);
    right.clone_from(target_right);
    let candidate_key = crate::wire_build::judgment_key_discovery(
        &fixture.base.cas,
        &candidate,
        &mut fresh_budget()?,
    )?;
    assert!(candidate_key.len() > request_key.len());
    let mut lower = 0;
    let mut upper = fresh_budget()?.limits().staged_payload_bytes;
    while lower < upper {
        let middle = lower + (upper - lower) / 2;
        let mut limits = fresh_budget()?.limits().clone();
        limits.staged_payload_bytes = middle;
        if crate::wire_build::judgment_key(
            &fixture.base.cas,
            &request,
            &mut crate::budget::Budget::new(limits)?,
        )
        .is_ok()
        {
            upper = middle;
        } else {
            lower = middle + 1;
        }
    }
    let staged_exact = upper;
    let mut stage_limits = fresh_budget()?.limits().clone();
    stage_limits.staged_payload_bytes = staged_exact;
    let mut stage_key = None;
    assert!(!crate::distribution_known::same_class(
        &fixture.base.cas,
        other.witness.judgment(),
        &request,
        &mut stage_key,
        &mut crate::budget::Budget::new(stage_limits.clone())?,
    )?);
    assert!(matches!(
        crate::wire_build::judgment_key_discovery(
            &fixture.base.cas,
            &candidate,
            &mut crate::budget::Budget::new(stage_limits)?,
        ),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            },
            ..
        })
    ));
    let mut limits = fresh_budget()?.limits().clone();
    limits.payload_bytes = crate::graph::size(
        request_key.len(),
        crate::error::Location::new("typed frozen precheck"),
    )?;
    let mut desired_key = None;
    assert!(!crate::distribution_known::same_class(
        &fixture.base.cas,
        other.witness.judgment(),
        &request,
        &mut desired_key,
        &mut crate::budget::Budget::new(limits)?,
    )?);
    assert!(desired_key.is_none());

    let left_predicate = crate::testing::native::predicate(
        &mut fixture.base.cas,
        &fixture.base.header,
        crate::model::PredicateKind::NonZero,
        std::slice::from_ref(&fixture.base.x),
    )?;
    let right_predicate = crate::testing::native::predicate(
        &mut fixture.base.cas,
        &fixture.base.header,
        crate::model::PredicateKind::NonZero,
        std::slice::from_ref(&fixture.base.one),
    )?;
    let mut equal = request.clone();
    equal.residuals.push(GuardedObligation {
        home: request.context.clone(),
        scope: Vec::new(),
        layer: Layer::Pointwise,
        space: None,
        region: fixture.base.domain.clone(),
        predicate: left_predicate,
    });
    let mut changed_last = equal.clone();
    changed_last.residuals[0].predicate = right_predicate;
    let mut key = None;
    assert!(crate::distribution_known::same_class(
        &fixture.base.cas,
        &equal,
        &equal,
        &mut key,
        &mut fresh_budget()?,
    )?);
    assert!(!crate::distribution_known::same_class(
        &fixture.base.cas,
        &changed_last,
        &equal,
        &mut key,
        &mut fresh_budget()?,
    )?);
    assert_ne!(
        crate::wire_build::judgment_key(&fixture.base.cas, &equal, &mut fresh_budget()?)?,
        crate::wire_build::judgment_key(&fixture.base.cas, &changed_last, &mut fresh_budget()?)?
    );
    Ok(())
}

/// Reversing a reconstructed value jump cannot turn a valid first derivative into another theorem.
/// ´test:crate:distribution-jump-sign-tampering´
#[test]
fn distribution_jump_sign_tampering() -> TestResult {
    let mut fixture = Fixture::new()?;
    let function = fixture.base.cas.named_case(
        &fixture.base.domain,
        &crate::boundary_model::NamedCase {
            name: crate::boundary_model::CaseName::Step,
            coordinate: "x".into(),
            parameter: Some(crate::number::Rational::zero()),
        },
        &mut fresh_budget()?,
    )?;
    let embedded = fixture.node(Operator::RegularEmbed, &[function])?;
    let result = fixture.route(
        Task::Differentiate {
            coordinate: "x".into(),
            domain: fixture.base.domain.clone(),
            layer: Layer::Distribution,
            order: 1,
        },
        &[embedded],
        false,
    )?;
    let (mut draft, premises) = evidence(&fixture, result.witness.proof())?;
    let delta = fixture.node(Operator::Delta { order: 0 }, &[fixture.base.zero.clone()])?;
    let negative = crate::testing::native::term(
        &mut fixture.base.cas,
        &fixture.base.header,
        Operator::Rational(crate::number::Rational::from_ratio(
            -1,
            1,
            &mut fresh_budget()?,
        )?),
        &[],
    )?;
    let wrong = fixture.node(Operator::DistributionScale, &[negative, delta])?;
    let Statement::Distribution(value) = &mut draft.conclusion else {
        return Err("distribution".into());
    };
    let DistributionStatement::Derivative { derivative, .. } = value.as_mut() else {
        return Err("derivative".into());
    };
    *derivative = wrong;
    assert!(
        crate::scoped_check::check_application(
            &mut fixture.base.cas,
            &draft,
            &premises,
            &mut fresh_budget()?
        )
        .is_err()
    );
    Ok(())
}
