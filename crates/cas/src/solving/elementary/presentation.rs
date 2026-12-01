// SPDX-License-Identifier: AGPL-3.0-only
//! Structural exact presentations retain all root and family provenance.

mod compose;

use super::evaluate::Evaluation;
use super::proof::{AT, invalid, problem, tuple};
use crate::budget::Budget;
use crate::error::Fault;
use crate::graph::{Cas, ExpressionAttachment, Handle, LogicalId};
use crate::model::Operator;
use crate::ordered_scratch::Visited;
use crate::proof_model::{ApplicationDraft, CheckedApplication, Statement};
use crate::solving::coefficients::arithmetic::Engine;
use crate::solving::coefficients::storage::{polynomial, vector};
use crate::solving::{
    CertificateRootSelectionRefinement, RefinementTargetKind, SolutionBranchKind, SolveDraft,
    SolveForm, SolveStatement,
};

/// A root of unity needs its exact order theorem; other radicals need a binomial defining relation.
fn root(
    evaluation: &Evaluation<'_>,
    root: (LogicalId, LogicalId, u32),
    form: SolveForm,
    pending: &mut Vec<LogicalId>,
    seen: &mut Visited<LogicalId>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let (id, selected, slot) = root;
    evaluation.existence(selected, budget)?;
    let selected =
        super::selected::selection(evaluation.cas, &evaluation.cas.handle(selected), budget)?;
    let relation = super::selected::relation(
        evaluation.cas,
        selected
            .relations
            .get(usize::try_from(slot).map_err(|_| invalid())?)
            .ok_or_else(invalid)?,
        budget,
    )?;
    if form == SolveForm::Radicals && selected.cell.is_some() {
        return Err(invalid());
    }
    let polynomial = polynomial(&evaluation.cas.state, &relation.polynomial, budget)?;
    let order_proved = evaluation.premises.iter().any(|premise| matches!(&premise.judgment.statement, Statement::Solve(statement) if matches!(statement.as_ref(), SolveStatement::RootOrder(value) if value.value.logical_id() == id && &value.region == evaluation.region)));
    if form == SolveForm::Radicals && !order_proved {
        let degree = &polynomial.terms.first().ok_or_else(invalid)?.exponents;
        if degree.first().is_none_or(|power| *power == 0)
            || polynomial
                .terms
                .iter()
                .any(|term| &term.exponents != degree && term.exponents != [0])
        {
            return Err(invalid());
        }
    }
    let SolveDraft::CoefficientMap(map) =
        crate::solving::graph::object(&evaluation.cas.state, relation.map.logical_id(), budget)?
    else {
        return Err(invalid());
    };
    if form == SolveForm::Radicals && !order_proved {
        let leading = &polynomial.terms.first().ok_or_else(invalid)?.coefficient;
        evaluation.nonzero(&evaluation.mapped(leading, map, budget)?, budget)?;
    }
    seen.reserve_pending(pending, map.images.len(), budget, AT)?;
    pending.extend(map.images.iter().map(Handle::logical_id));
    crate::solving::coefficients::proof::defined(
        evaluation.cas,
        &relation.polynomial,
        evaluation.region,
        evaluation.premises,
        budget,
    )
}

/// The explicit stack visits nested root maps as well as visible arithmetic expressions.
fn expression(
    evaluation: &Evaluation<'_>,
    handle: &Handle,
    form: SolveForm,
    family: bool,
    budget: &mut Budget,
) -> Result<(), Fault> {
    expression_with_expansion(evaluation, handle, form, family, budget, |_| {})
}

/// Observe first visits in a shared expression control.
fn expression_with_expansion(
    evaluation: &Evaluation<'_>,
    handle: &Handle,
    form: SolveForm,
    family: bool,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<(), Fault> {
    let region = evaluation
        .cas
        .state
        .region(evaluation.region.logical_id(), budget)?;
    let crate::domain_model::AmbientDomain::Product { coordinates } = &region.ambient else {
        return Err(invalid());
    };
    let allowed = super::proof::coordinates(evaluation.cas, coordinates, budget)?;
    let mut pending = vector(1, budget)?;
    pending.push(handle.logical_id());
    let mut seen = Visited::<LogicalId>::new(1);
    while let Some(id) = pending.pop() {
        if !seen.mark(id, &pending, budget, AT)? {
            continue;
        }
        expanded(id);
        budget.work(1, AT)?;
        let value = evaluation.cas.state.expression(id, budget)?;
        match (&value.operator, &value.attachment) {
            (Operator::Free(key), None)
                if allowed.coordinates.iter().any(|entry| &entry.key == key) => {}
            (Operator::Bound { depth: 0, .. }, None) if family => {}
            (
                Operator::Rational(_)
                | Operator::Add
                | Operator::Sub
                | Operator::Mul
                | Operator::Div
                | Operator::Neg,
                None,
            ) => {}
            (Operator::IntegerPower(power), None) if *power > 0 => {}
            (Operator::RootValue { slot }, Some(ExpressionAttachment::SelectedRoot(selected))) => {
                root(
                    evaluation,
                    (id, *selected, *slot),
                    form,
                    &mut pending,
                    &mut seen,
                    budget,
                )?;
            }
            (
                Operator::ExactCoefficient,
                Some(ExpressionAttachment::ExactCoefficient { value, map }),
            ) => {
                let SolveDraft::CoefficientMap(map) =
                    crate::solving::graph::object(&evaluation.cas.state, *map, budget)?
                else {
                    return Err(invalid());
                };
                crate::solving::coefficients::proof::identity_map(
                    evaluation.cas,
                    map,
                    evaluation.premises,
                    budget,
                )?;
                crate::solving::coefficients::proof::defined(
                    evaluation.cas,
                    &evaluation.cas.handle(*value),
                    evaluation.region,
                    evaluation.premises,
                    budget,
                )?;
                seen.reserve_pending(&mut pending, map.images.len(), budget, AT)?;
                pending.extend(map.images.iter().map(Handle::logical_id));
            }
            _ => return Err(invalid()),
        }
        seen.reserve_pending(&mut pending, value.operands.len(), budget, AT)?;
        pending.extend(&value.operands);
    }
    Ok(())
}

/// Family bodies remain under their declared binder and require universal membership evidence.
fn family(
    evaluation: &Evaluation<'_>,
    problem: &Handle,
    handle: &Handle,
    form: SolveForm,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let proved = evaluation.premises.iter().any(|premise| matches!(&premise.judgment.statement, Statement::Solve(statement) if matches!(statement.as_ref(), SolveStatement::FamilyMembership(value) if (&value.problem, &value.family, &value.region) == (problem, handle, evaluation.region))));
    if !proved {
        return Err(invalid());
    }
    let map = super::proof::family(evaluation.cas, handle, budget)?;
    for entry in &tuple(evaluation.cas, &map.body, budget)?.entries {
        expression(evaluation, entry, form, true, budget)?;
    }
    Ok(())
}

/// Every branch is inspected; an unresolved general algebraic placeholder cannot masquerade as a radical.
fn branches(
    evaluation: &Evaluation<'_>,
    set: &crate::solving::SolutionSetData<Handle>,
    form: SolveForm,
    budget: &mut Budget,
) -> Result<(), Fault> {
    for handle in &set.branches {
        budget.work(1, AT)?;
        let SolveDraft::SolutionBranch(branch) =
            crate::solving::graph::object(&evaluation.cas.state, handle.logical_id(), budget)?
        else {
            return Err(invalid());
        };
        if branch.region != *evaluation.region {
            return Err(invalid());
        }
        match &branch.kind {
            SolutionBranchKind::Finite { tuples } => {
                if form == SolveForm::ExactFamily {
                    return Err(invalid());
                }
                for handle in tuples {
                    for entry in &tuple(evaluation.cas, handle, budget)?.entries {
                        evaluation.expression(entry.logical_id(), true, budget)?;
                        expression(evaluation, entry, form, false, budget)?;
                    }
                }
            }
            SolutionBranchKind::Image { family: handle } => {
                family(evaluation, &set.problem, handle, form, budget)?;
            }
            SolutionBranchKind::Empty => {}
            SolutionBranchKind::Algebraic { selection }
                if matches!(form, SolveForm::AnyExact | SolveForm::AlgebraicRoots) =>
            {
                evaluation.existence(selection.logical_id(), budget)?;
            }
            _ => return Err(invalid()),
        }
    }
    Ok(())
}

/// Presentation is an exact representation theorem, separate from membership and completeness.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    certificate: &CertificateRootSelectionRefinement,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<(), Fault> {
    if certificate.target_kind != RefinementTargetKind::SolutionSet
        || !certificate.witnesses.is_empty()
    {
        return Err(invalid());
    }
    let Statement::Solve(statement) = &draft.conclusion else {
        return Err(invalid());
    };
    let SolveStatement::Presentation(claim) = statement.as_ref() else {
        return Err(invalid());
    };
    if (&claim.set, Some(claim.form)) != (&certificate.target, certificate.form)
        || claim.form == SolveForm::LocalBranch
    {
        return Err(invalid());
    }
    let SolveDraft::SolutionSet(set) =
        crate::solving::graph::object(&cas.state, claim.set.logical_id(), budget)?
    else {
        return Err(invalid());
    };
    let original = problem(cas, &set.problem, budget)?;
    if claim.form == SolveForm::RealExact {
        if original.ambient != crate::model::Field::Real {
            return Err(invalid());
        }
        crate::solving::real::closure::evidence(cas, &claim.set, premises, budget)?;
    }
    super::proof::region(cas, &draft.context, original, &claim.region, budget)?;
    let evaluation = Evaluation {
        exclusions: &[],
        cas,
        engine: Engine {
            state: &cas.state,
            domain: &original.coefficient_domain,
        },
        region: &claim.region,
        premises,
        free: &[],
        bound: &[],
    };
    if certificate.compatibility.is_empty() {
        branches(&evaluation, set, claim.form, budget)
    } else {
        compose::check(&evaluation, draft, certificate, set, budget)
    }
}

#[cfg(test)]
mod tests {
    use super::{Evaluation, SolveForm, expression_with_expansion};
    use crate::budget::Budget;
    use crate::limits::Limits;
    use crate::model::Operator;
    use crate::solving::coefficients::arithmetic::Engine;
    use crate::testing::common::TestResult;

    /// ´test:unit:presentation-shared-expression-expansions´
    #[test]
    fn presentation_shared_expression_expansions() -> TestResult {
        let (mut source, _) = crate::testing::solve_blind::symbolic(&["p"])?;
        let mut top = source.integer(0, false)?;
        for _ in 0..8 {
            top = source.expression(Operator::Add, &[top.clone(), top.clone()], false)?;
        }
        let evaluation = Evaluation {
            exclusions: &[],
            cas: &source.cas,
            engine: Engine {
                state: &source.cas.state,
                domain: &source.algebra,
            },
            region: &source.region,
            premises: &[],
            free: &[],
            bound: &[],
        };
        let mut expanded = Vec::new();
        expression_with_expansion(
            &evaluation,
            &top,
            SolveForm::Radicals,
            false,
            &mut Budget::new(Limits::blind_cubic())?,
            |id| expanded.push(id),
        )?;
        assert_eq!(expanded.len(), 9);
        Ok(())
    }
}
