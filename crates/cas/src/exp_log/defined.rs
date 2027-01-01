// SPDX-License-Identifier: AGPL-3.0-only
//! Positive logarithm authority shared between the two independent applications.

use crate::budget::Budget;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId};
use crate::proof_model::{ApplicationDraft, CheckedApplication, SemanticPremise};
use crate::rule::Primitive;
use crate::solving::RealSignConclusion;

/// Refuse a changed discriminator, domain or arity.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, Location::new("elementary totality"))
}

/// Read only a positive projection for the identical checked subject.
pub(crate) fn positive(
    cas: &Cas,
    draft: &ApplicationDraft,
    source: &CheckedApplication,
    subject: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::proof_view::semantic_premise(
        cas,
        draft.rule.specification().version,
        source,
        &draft.context,
        subject,
        SemanticPremise::StrictSign(RealSignConclusion::Positive),
        budget,
    )?;
    Ok(())
}

/// Select the registered totality law before the common guard join.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    function: LogicalId,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let expression = cas.state.expression(function, budget)?;
    if super::law(&expression.operator) != Some(draft.rule) {
        return Err(invalid());
    }
    let home = cas.admissible_region(&draft.context, budget)?;
    if domain != &home {
        // Closing a frame over its parent's full region interns the singleton
        // intersection. Its only member must be the exact original region.
        let local = cas.state.region(cas.checked(domain, budget)?, budget)?;
        if draft.rule != Primitive::ExpDefined
            || !matches!(&local.expression, crate::domain_model::RegionExpr::Meet(items)
                if items.as_slice() == [cas.checked(&home, budget)?])
        {
            return Err(invalid());
        }
    }
    let subject = crate::trig::defined::real_operand(cas, &cas.handle(function), budget)?;
    match (draft.rule, premises) {
        (Primitive::LogDefined, [_, sign]) => positive(cas, draft, sign, &subject, budget)?,
        (Primitive::ExpDefined, [_]) => {}
        _ => return Err(invalid()),
    }
    Ok(subject)
}

/// Reuse an explicit positive predicate, including its qualified home slot.
pub(crate) fn assumption(
    cas: &Cas,
    context: &Handle,
    subject: &Handle,
    budget: &mut Budget,
) -> Result<Option<ApplicationDraft>, Fault> {
    let argument = cas.checked(subject, budget)?;
    matching_assumption(cas, context, budget, |fact, _| {
        Ok(fact.kind == crate::model::PredicateKind::Positive && fact.arguments == [argument])
    })
}

/// Resolve a predicate without losing the exact introducing frame or slot.
pub(crate) fn matching_assumption(
    cas: &Cas,
    context: &Handle,
    budget: &mut Budget,
    matches: impl Fn(&crate::graph::Condition, &mut Budget) -> Result<bool, Fault>,
) -> Result<Option<ApplicationDraft>, Fault> {
    use crate::domain_model::HypothesisRef;
    use crate::graph::Vertex;
    use crate::proof_model::{Certificate, Statement};

    const AT: Location = Location::new("predicate lookup");
    let mut next = Some(cas.checked(context, budget)?);
    let region = cas.admissible_region(context, budget)?;
    while let Some(id) = next {
        budget.condition(1, AT)?;
        let frame = cas.state.context(id, budget)?;
        budget.check(crate::budget::BudgetKind::HypothesisDepth, frame.depth, AT)?;
        next = frame.parent;
        let home = cas.handle(id);
        // Each introducing frame owns its slot numbering. The claim itself
        // uses the requesting frame and its restricted region.
        let local = frame.parent.is_some();
        let entries = if local {
            &frame.frame
        } else {
            &frame.assumptions
        };
        for (index, (_, id)) in entries.iter().enumerate() {
            budget.work(1, AT)?;
            let Vertex::Condition(fact) = cas.state.node(*id, budget)? else {
                return Err(invalid());
            };
            if matches(fact, budget)? {
                let slot = u32::try_from(index)
                    .ok()
                    .and_then(|i| i.checked_add(u32::from(local)))
                    .ok_or_else(invalid)?;
                return Ok(Some(ApplicationDraft {
                    rule: Primitive::ContextHypothesis,
                    context: context.clone(),
                    conclusion: Statement::PredicateFact {
                        region,
                        predicate: cas.handle(*id),
                    },
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::Hypothesis(HypothesisRef {
                        context: home,
                        slot,
                    }),
                }));
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use crate::exp_log::law;
    use crate::model::Operator;
    use crate::rule::Primitive;

    /// A named function has no authority even under the same spelling.
    /// ´test:unit:elementary-chain-discriminator´
    #[test]
    fn elementary_chain_discriminator() {
        assert_eq!(law(&Operator::NaturalLog), Some(Primitive::LogDefined));
        assert_eq!(law(&Operator::Exponential), Some(Primitive::ExpDefined));
        for key in ["exp", "log", "sigmoid", "tanh"] {
            assert_eq!(law(&Operator::Call(key.into())), None);
        }
    }
}
