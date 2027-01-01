// SPDX-License-Identifier: AGPL-3.0-only
//! Supplied applications bypass producer selection.

use super::{AmbientDomain, Deriver, Draft, Operator, Reference, RegionDraft, RegionExpr};
use super::{TestResult, default_budget, fixture, term};
use crate::proof_model::Statement;

pub(super) fn forgeries() -> TestResult {
    let (mut f, call, _) = fixture(&["x-declaration"])?;
    let mut budget = default_budget()?;
    let mut deriver = Deriver::default();
    deriver.derive(
        &mut f.cas,
        f.context.logical_id(),
        call.logical_id(),
        "x",
        &mut budget,
    )?;
    let drafts = deriver.plan.lower(&mut f.cas, &f.context, &mut budget)?;
    f.cas.check_proof(&f.context, &drafts, &mut budget)?;
    let x = term(&mut f.cas, &f.header, Operator::Free("x".into()), &[])?;
    let y = term(&mut f.cas, &f.header, Operator::Free("y".into()), &[])?;
    let square = term(
        &mut f.cas,
        &f.header,
        Operator::Mul,
        &[x.clone(), x.clone()],
    )?;
    let polynomial = term(&mut f.cas, &f.header, Operator::Add, &[square, y.clone()])?;
    let reverse = term(
        &mut f.cas,
        &f.header,
        Operator::Call("F".into()),
        &[y.clone(), x.clone()],
    )?;
    let other = Draft::Region(RegionDraft {
        header: Reference::Existing(f.header.clone()),
        scope: Vec::new(),
        ambient: AmbientDomain::Assignments,
        expression: RegionExpr::Empty,
    });
    let empty = f.cas.admit(&[other], &mut budget)?.pop().ok_or("region")?;
    let replacement = term(
        &mut f.cas,
        &f.header,
        Operator::Call("G".into()),
        &[x.clone(), y],
    )?;
    for subject in [polynomial, reverse, replacement] {
        let mut altered = drafts.clone();
        let partial = altered.last_mut().ok_or("partial")?;
        let Statement::DerivativeOn {
            function,
            derivative,
            ..
        } = &mut partial.conclusion
        else {
            return Err("partial shape".into());
        };
        function.clone_from(&subject);
        *derivative = term(
            &mut f.cas,
            &f.header,
            Operator::Derivative("x".into()),
            &[subject],
        )?;
        reject(&mut f, &altered)?;
    }
    for output in [false, true] {
        let mut bad = drafts.clone();
        let step = bad.last_mut().ok_or("rule")?;
        let Statement::DerivativeOn {
            derivative, domain, ..
        } = &mut step.conclusion
        else {
            return Err("partial".into());
        };
        if output {
            derivative.clone_from(&x);
        } else {
            domain.clone_from(&empty);
        }
        reject(&mut f, &bad)?;
    }
    strict_elimination(&mut f, drafts.first().ok_or("regularity")?)?;
    foreign_frame(&mut f, drafts)
}

fn foreign_frame(
    f: &mut super::Fixture,
    mut drafts: Vec<crate::proof_model::ApplicationDraft>,
) -> TestResult {
    use super::{AssumptionDraft, ContextDraft};
    use crate::proof_model::Certificate;

    let first = drafts.first_mut().ok_or("hypothesis")?;
    let Statement::PredicateFact { predicate, .. } = &first.conclusion else {
        return Err("regularity fact".into());
    };
    let other = Draft::Context(ContextDraft::Root {
        header: Reference::Existing(f.header.clone()),
        admissible: Reference::Existing(f.domain.clone()),
        assumptions: vec![AssumptionDraft {
            key: "another".into(),
            condition: Reference::Existing(predicate.clone()),
        }],
    });
    let mut budget = default_budget()?;
    let frame = f.cas.admit(&[other], &mut budget)?.pop().ok_or("root")?;
    assert_ne!(frame, f.context);
    first.context.clone_from(&frame);
    first.certificate = Certificate::Hypothesis(crate::domain_model::HypothesisRef {
        context: frame.clone(),
        slot: 0,
    });
    f.cas
        .check_proof(&frame, std::slice::from_ref(first), &mut budget)?;
    reject(f, &drafts)
}

/// Only invalid evidence counts as a checker refusal.
pub(super) fn reject(
    f: &mut super::Fixture,
    steps: &[crate::proof_model::ApplicationDraft],
) -> TestResult {
    let fault = f
        .cas
        .check_proof(&f.context, steps, &mut default_budget()?)
        .err()
        .ok_or("forgery")?;
    assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
    Ok(())
}

/// Only the exact unary meet represents the parent guard.
pub(super) fn foreign_guards(
    f: &mut super::Fixture,
    steps: &mut Vec<crate::proof_model::ApplicationDraft>,
    defined: &crate::proof_model::ApplicationDraft,
    budget: &mut crate::budget::Budget,
) -> TestResult {
    let header = Reference::Existing(f.header.clone());
    let ambient = crate::domain_model::AmbientDomain::Assignments;
    let empty = Draft::Region(crate::domain_model::RegionDraft {
        header: header.clone(),
        scope: Vec::new(),
        ambient: ambient.clone(),
        expression: crate::domain_model::RegionExpr::Empty,
    });
    let foreign = f
        .cas
        .admit(&[empty], budget)?
        .pop()
        .ok_or("foreign region")?;
    for members in [vec![foreign.clone()], vec![foreign, f.domain.clone()]] {
        let meet = Draft::Region(crate::domain_model::RegionDraft {
            header: header.clone(),
            scope: Vec::new(),
            ambient: ambient.clone(),
            expression: crate::domain_model::RegionExpr::Meet(
                members.into_iter().map(Reference::Existing).collect(),
            ),
        });
        let mut altered = defined.clone();
        let Statement::PredicateFact { region, .. } = &mut altered.conclusion else {
            return Err("density guard".into());
        };
        *region = f.cas.admit(&[meet], budget)?.pop().ok_or("intersection")?;
        steps.push(altered);
        let fault = f
            .cas
            .check_proof(&f.context, steps, budget)
            .err()
            .ok_or("foreign guard")?;
        assert!(matches!(fault.kind, crate::FaultKind::Invalid(_)));
        steps.pop();
    }

    Ok(())
}

/// A complete singleton cover preserves the regularity used by its closed member.
fn strict_elimination(
    f: &mut super::Fixture,
    slot: &crate::proof_model::ApplicationDraft,
) -> TestResult {
    use super::ContextDraft;
    use crate::case_producer::Plan;
    use crate::proof_model::{Certificate, ConstructorLaw};
    use crate::request_model::Outcome;
    use crate::rule::Primitive;
    use crate::search::SearchPolicy;
    use crate::task::Task;

    let policy = SearchPolicy::default();
    let mut plan = Plan::new(&policy);
    let mut generation = default_budget()?;
    let mut checker = default_budget()?;
    let regions = vec![f.domain.clone()];
    let cover = crate::case_recipes::cover(
        &mut plan,
        &mut f.cas,
        &f.context,
        &f.domain,
        &regions,
        &mut generation,
        &mut checker,
    )?;
    let frame = Draft::Context(ContextDraft::Local {
        parent: Reference::Existing(f.context.clone()),
        region: Reference::Existing(f.domain.clone()),
        hypotheses: Vec::new(),
    });
    let local = f
        .cas
        .admit(&[frame], &mut generation)?
        .pop()
        .ok_or("member")?;
    let region = f.cas.admissible_region(&local, &mut generation)?;
    let claim = crate::context_check::restricted(&slot.conclusion, &region);
    let member = plan.push(
        &mut f.cas,
        &local,
        Primitive::ContextHypothesis,
        claim.clone(),
        &[],
        slot.certificate.clone(),
        &mut generation,
        &mut checker,
    )?;
    let guard = plan.push(
        &mut f.cas,
        &f.context,
        Primitive::RegionConstruct,
        Statement::Constructor {
            region,
            law: ConstructorLaw::Membership,
        },
        &[],
        Certificate::None,
        &mut generation,
        &mut checker,
    )?;
    let closed = plan.push(
        &mut f.cas,
        &f.context,
        Primitive::ContextClose,
        claim,
        &[member, guard],
        Certificate::Close { frame: local },
        &mut generation,
        &mut checker,
    )?;
    let task = Task::Eliminate {
        regions,
        conclusion: Box::new(slot.conclusion.clone()),
    };
    let request = crate::request_model::Request {
        task,
        context: f.context.clone(),
        inputs: Vec::new(),
        premises: vec![
            f.cas.seal_scoped(&cover, &mut checker)?,
            f.cas.seal_scoped(&closed, &mut checker)?,
        ],
        limits: crate::budget::LimitsOverride::default(),
    };
    let Outcome::Proved { result, .. } = f.cas.run(&request) else {
        return Err("conditional elimination".into());
    };
    assert!(result.witness.is_discharged());
    assert_eq!(result.witness.hypotheses().len(), 1);
    let strict = SearchPolicy {
        allow_conditional: false,
        ..policy
    };
    assert!(matches!(
        f.cas.run_with_policy(&request, &strict),
        Outcome::PendingPremise { .. }
    ));
    Ok(())
}
