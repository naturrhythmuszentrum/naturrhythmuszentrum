// SPDX-License-Identifier: AGPL-3.0-only
//! Complete guarded source domain for a future graph-fibre implication.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the bridge judgment consumes the complete guarded domain"
    )
)]

use super::{AT, graph_term, invalid, lift_original_predicate};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{ContextDraft, RegionDraft, RegionExpr};
use crate::enclosure::lc_joint::Question;
use crate::graph::{Draft, Reference};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::proof_model::{ApplicationDraft, Certificate, Statement, VerifiedWitness};
use crate::rule::Primitive;
use crate::{Cas, Fault, Handle};
use std::mem::size_of;

/// Rebuild a finite original guard cell in the checked affine header. The
/// result preserves face ownership but grants no subset or map conclusion.
pub(super) fn lift_guarded_cell(
    cas: &mut Cas,
    parent: &Handle,
    extended: &Handle,
    original: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let mut guards = Vec::new();
    let mut cursor = original.clone();
    loop {
        budget.work(4, AT)?;
        let region = cas.state.region(cas.checked(&cursor, budget)?, budget)?;
        if region.header != parent.logical_id()
            || !region.scope.is_empty()
            || region.ambient != crate::domain_model::AmbientDomain::Assignments
        {
            return Err(invalid());
        }
        let next = match &region.expression {
            RegionExpr::Ambient => break,
            RegionExpr::GuardTrue { base, predicate } => (true, *base, *predicate),
            RegionExpr::GuardFalse { base, predicate } => (false, *base, *predicate),
            _ => return Err(invalid()),
        };
        let count = guards.len().checked_add(1).ok_or_else(invalid)?;
        budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (count as u64)
                .checked_mul(size_of::<(bool, Handle)>() as u64)
                .ok_or_else(invalid)?,
            AT,
        )?;
        guards.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        guards.push((next.0, cas.handle(next.2)));
        cursor = cas.handle(next.1);
    }
    let mut lifted = cas
        .admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(extended.clone()),
                scope: Vec::new(),
                ambient: crate::domain_model::AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    for (true_face, predicate) in guards.iter().rev() {
        let predicate = lift_original_predicate(cas, parent, extended, predicate, budget)?;
        lifted = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(extended.clone()),
                    scope: Vec::new(),
                    ambient: crate::domain_model::AmbientDomain::Assignments,
                    expression: if *true_face {
                        RegionExpr::GuardTrue {
                            base: Reference::Existing(lifted),
                            predicate: Reference::Existing(predicate),
                        }
                    } else {
                        RegionExpr::GuardFalse {
                            base: Reference::Existing(lifted),
                            predicate: Reference::Existing(predicate),
                        }
                    },
                })],
                budget,
            )?
            .pop()
            .ok_or_else(invalid)?;
    }
    Ok(lifted)
}

/// Rebuild every root guard in the affine frame, retaining ordered repeats,
/// assumptions and original nonzero obligations after the checked cell lift.
/// This constructs D in the new header; implication to C is checked later.
pub(super) fn lift_complete(
    cas: &mut Cas,
    question: &Question,
    cell: &Handle,
    parent: &Handle,
    extended: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    // The pending attachment authenticates this independent question before
    // calling either domain builder.
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    if context.header_id != parent.logical_id() {
        return Err(invalid());
    }
    let assumption_count = context.assumptions.len();
    let count = question
        .constraints
        .len()
        .checked_add(assumption_count)
        .and_then(|n| n.checked_add(question.denominators.len()))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (assumption_count as u64)
            .checked_mul(size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work((count as u64).checked_mul(3).ok_or_else(invalid)?, AT)?;
    let mut assumptions = Vec::new();
    assumptions
        .try_reserve_exact(assumption_count)
        .map_err(|_| Fault::allocation(AT))?;
    for (_, predicate) in &context.assumptions {
        assumptions.push(cas.handle(*predicate));
    }
    let mut lifted = lift_guarded_cell(cas, parent, extended, cell, budget)?;
    for predicate in question.constraints.iter().chain(&assumptions) {
        let predicate = lift_original_predicate(cas, parent, extended, predicate, budget)?;
        lifted = guard(
            cas,
            extended,
            &crate::domain_model::AmbientDomain::Assignments,
            &lifted,
            &predicate,
            budget,
        )?;
    }
    for denominator in &question.denominators {
        let denominator =
            super::lift_original_expression(cas, parent, extended, denominator, budget)?;
        let nonzero = graph_term(
            cas,
            extended,
            Operator::Predicate(PredicateKind::NonZero),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(&denominator),
            budget,
        )?;
        lifted = guard(
            cas,
            extended,
            &crate::domain_model::AmbientDomain::Assignments,
            &lifted,
            &nonzero,
            budget,
        )?;
    }
    Ok(lifted)
}

/// Checked structural path from the full lifted root through every guard.
/// Each requested source predicate must occur on a true face of that path.
#[derive(Clone, Debug)]
pub(super) struct GuardInclusion {
    /// Full guarded root in the affine frame.
    pub domain: Handle,
    /// Every exact checked edge, including false faces that narrow the root.
    pub edges: Vec<VerifiedWitness>,
}

/// Prove whole-domain inclusion into the rebuilt original source strips by
/// tracing the root guard chain and matching every ordered source predicate.
#[expect(
    clippy::too_many_arguments,
    reason = "the guarded domain and ordered source ranges are independent checked inputs"
)]
pub(super) fn forward_inclusion(
    cas: &mut Cas,
    extended: &Handle,
    root: &Handle,
    rate: &Handle,
    positive: &Handle,
    occurrences: &[super::Occurrence],
    range_targets: &[Handle],
    derived: &[u32],
    budget: &mut Budget,
) -> Result<GuardInclusion, Fault> {
    if !range_targets.is_empty() && range_targets.len() != occurrences.len() {
        return Err(invalid());
    }
    let target_count = occurrences
        .len()
        .checked_mul(2)
        .and_then(|n| n.checked_add(2))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, target_count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (target_count as u64)
            .checked_mul(size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(target_count as u64, AT)?;
    let mut targets = Vec::new();
    targets
        .try_reserve_exact(target_count)
        .map_err(|_| Fault::allocation(AT))?;
    targets.push(positive.clone());
    for (index, item) in occurrences.iter().enumerate() {
        let lower = index
            .checked_mul(2)
            .and_then(|n| n.checked_add(1))
            .ok_or_else(invalid)?;
        let upper = lower.checked_add(1).ok_or_else(invalid)?;
        if !derived.contains(&u32::try_from(lower).map_err(|_| invalid())?) {
            targets.push(item.lower.clone());
        }
        if !derived.contains(&u32::try_from(upper).map_err(|_| invalid())?) {
            targets.push(range_targets.get(index).unwrap_or(&item.upper).clone());
        }
    }
    targets.push(graph_term(
        cas,
        extended,
        Operator::Predicate(PredicateKind::NonZero),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(rate),
        budget,
    )?);
    guard_inclusion_for_targets(cas, extended, root, &targets, budget)
}

/// Authenticate a true-face guard path and retain each checked subset edge.
pub(super) fn guard_inclusion_for_targets(
    cas: &mut Cas,
    extended: &Handle,
    root: &Handle,
    targets: &[Handle],
    budget: &mut Budget,
) -> Result<GuardInclusion, Fault> {
    let target_count = targets.len();
    let context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(extended.clone()),
                admissible: Reference::Existing(root.clone()),
                assumptions: Vec::new(),
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let mut current = root.clone();
    let mut edges = Vec::new();
    let mut seen = Vec::new();
    loop {
        budget.work(1, AT)?;
        let region = cas.state.region(cas.checked(&current, budget)?, budget)?;
        if region.header != extended.logical_id()
            || !region.scope.is_empty()
            || region.ambient != crate::domain_model::AmbientDomain::Assignments
        {
            return Err(invalid());
        }
        let (base, predicate) = match &region.expression {
            RegionExpr::Ambient => break,
            RegionExpr::GuardTrue { base, predicate } => (*base, Some(*predicate)),
            RegionExpr::GuardFalse { base, .. } => (*base, None),
            _ => return Err(invalid()),
        };
        let count = edges.len().checked_add(1).ok_or_else(invalid)?;
        budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (count as u64)
                .checked_mul((size_of::<VerifiedWitness>() + size_of::<Handle>()) as u64)
                .and_then(|bytes| {
                    bytes
                        .checked_add((target_count as u64).checked_mul(size_of::<Handle>() as u64)?)
                })
                .ok_or_else(invalid)?,
            AT,
        )?;
        budget.work(
            (targets.len() as u64).checked_add(2).ok_or_else(invalid)?,
            AT,
        )?;
        edges.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        seen.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        let base = cas.handle(base);
        let subset = cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: context.clone(),
                conclusion: Statement::Subset {
                    subset: current.clone(),
                    superset: base.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            budget,
        )?;
        if !subset.is_unconditional() {
            return Err(invalid());
        }
        edges.push(subset);
        if let Some(predicate) = predicate {
            seen.push(cas.handle(predicate));
        }
        current = base;
    }
    if targets.iter().any(|target| !seen.contains(target)) {
        return Err(invalid());
    }
    Ok(GuardInclusion {
        domain: root.clone(),
        edges,
    })
}

/// List every guarded target of a reverse implication in outer-to-inner
/// order. A false face needs an independent checked regional implication;
/// this first predicate path refuses it instead of treating its atom as true.
pub(crate) fn true_guard_targets(
    cas: &Cas,
    extended: &Handle,
    root: &Handle,
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let mut current = root.clone();
    let mut targets = Vec::new();
    loop {
        budget.work(2, AT)?;
        let region = cas.state.region(cas.checked(&current, budget)?, budget)?;
        if region.header != extended.logical_id()
            || !region.scope.is_empty()
            || region.ambient != crate::domain_model::AmbientDomain::Assignments
        {
            return Err(invalid());
        }
        if matches!(&region.expression, RegionExpr::GuardFalse { .. }) {
            return Err(invalid());
        }
        let (base, predicate) = match &region.expression {
            RegionExpr::GuardTrue { base, predicate }
            | RegionExpr::GuardFalse { base, predicate } => (base, predicate),
            RegionExpr::Ambient => return Ok(targets),
            _ => return Err(invalid()),
        };
        let count = targets.len().checked_add(1).ok_or_else(invalid)?;
        budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (count as u64)
                .checked_mul(size_of::<Handle>() as u64)
                .ok_or_else(invalid)?,
            AT,
        )?;
        targets.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        targets.push(cas.handle(*predicate));
        current = cas.handle(*base);
    }
}

/// Each checked inclusion from the complete root domain to its original cell.
/// The ordered path also retains every intervening guard face.
#[derive(Clone, Debug)]
pub(super) struct RootChain {
    /// Full original question restricted to the candidate cover cell.
    pub domain: Handle,
    /// One proof per original constraint, context assumption and denominator.
    pub path: Vec<(Handle, VerifiedWitness)>,
}

/// Prove each structural inclusion in the complete original guard chain.
/// The endpoint must be the independently supplied cell, even with repeated
/// predicate occurrences.
pub(super) fn root_chain(
    cas: &mut Cas,
    question: &Question,
    cell: &Handle,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<RootChain, Fault> {
    let root = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    let count = question
        .constraints
        .len()
        .checked_add(root.assumptions.len())
        .and_then(|n| n.checked_add(question.denominators.len()))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (count as u64)
            .checked_mul(size_of::<(Handle, VerifiedWitness)>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work((count as u64).checked_mul(2).ok_or_else(invalid)?, AT)?;
    let header = cas.handle(root.header_id);
    let context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let mut path = Vec::new();
    path.try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    let mut current = domain.clone();
    for _ in 0..count {
        let region = cas.state.region(cas.checked(&current, budget)?, budget)?;
        let RegionExpr::GuardTrue { base, .. } = &region.expression else {
            return Err(invalid());
        };
        let base = cas.handle(*base);
        let subset = cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: context.clone(),
                conclusion: Statement::Subset {
                    subset: current.clone(),
                    superset: base.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            budget,
        )?;
        if !subset.is_unconditional() {
            return Err(invalid());
        }
        path.push((current, subset));
        current = base;
    }
    if current != *cell {
        return Err(invalid());
    }
    Ok(RootChain {
        domain: domain.clone(),
        path,
    })
}

/// Build the quantified source cell with every original constraint occurrence,
/// assumption and nonzero obligation still present. Extra predicates in the
/// question are partition candidates, so only a checked cell may select them.
/// Repeated constraints remain repeated steps. This defines a domain; it does
/// not prove an implication.
pub(crate) fn complete(
    cas: &mut Cas,
    question: &Question,
    cell: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    // The pending attachment authenticates this independent question before
    // calling either domain builder.
    let context = cas
        .state
        .context(cas.checked(&question.context, budget)?, budget)?;
    let header = cas.handle(context.header_id);
    let assumptions: Vec<_> = context
        .assumptions
        .iter()
        .map(|(_, predicate)| cas.handle(*predicate))
        .collect();
    let region = cas.state.region(cas.checked(cell, budget)?, budget)?;
    if region.header != context.header_id || !region.scope.is_empty() {
        return Err(invalid());
    }
    let ambient = region.ambient.clone();
    let count = question
        .constraints
        .len()
        .checked_add(question.denominators.len())
        .and_then(|n| n.checked_add(assumptions.len()))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
    budget.work(count as u64 + 1, AT)?;
    let mut current = cell.clone();
    for predicate in question.constraints.iter().chain(&assumptions) {
        current = guard(cas, &header, &ambient, &current, predicate, budget)?;
    }
    for denominator in &question.denominators {
        let nonzero = graph_term(
            cas,
            &header,
            Operator::Predicate(PredicateKind::NonZero),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(denominator),
            budget,
        )?;
        current = guard(cas, &header, &ambient, &current, &nonzero, budget)?;
    }
    Ok(current)
}

/// Checked finite inclusions from the complete fibre cell to its exact
/// positive-rate guard. The guard itself owns the defined-and-positive face.
#[derive(Clone, Debug)]
pub(super) struct PositiveChain {
    /// Full guarded source or child domain.
    pub domain: Handle,
    /// First encountered guard whose predicate is exactly rate > 0.
    pub positive_region: Handle,
    /// Ordered direct inclusions, including every intervening restriction.
    pub edges: Vec<VerifiedWitness>,
}

/// Trace only checked structural inclusions through nested true guards. A
/// numeric interval that happens to imply positivity needs its own admitted
/// one-coordinate proof; this path refuses it rather than guessing.
pub(super) fn positive_chain(
    cas: &mut Cas,
    header: &Handle,
    domain: &Handle,
    rate: &Handle,
    budget: &mut Budget,
) -> Result<PositiveChain, Fault> {
    let positive = graph_term(
        cas,
        header,
        Operator::Predicate(PredicateKind::Positive),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(rate),
        budget,
    )?;
    let context = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(domain.clone()),
                assumptions: Vec::new(),
            })],
            budget,
        )?
        .pop()
        .ok_or_else(invalid)?;
    let mut current = domain.clone();
    let mut edges = Vec::new();
    loop {
        budget.work(1, AT)?;
        budget.check(BudgetKind::ProofNodes, edges.len() as u64 + 1, AT)?;
        let region = cas.state.region(cas.checked(&current, budget)?, budget)?;
        let RegionExpr::GuardTrue { base, predicate } = &region.expression else {
            return Err(invalid());
        };
        if *predicate == positive.logical_id() {
            return Ok(PositiveChain {
                domain: domain.clone(),
                positive_region: current,
                edges,
            });
        }
        let base = cas.handle(*base);
        let subset = cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: context.clone(),
                conclusion: Statement::Subset {
                    subset: current.clone(),
                    superset: base.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            budget,
        )?;
        if !subset.is_unconditional() {
            return Err(invalid());
        }
        budget.check(
            BudgetKind::StagedPayloadBytes,
            (edges.len() as u64 + 1)
                .checked_mul(std::mem::size_of::<VerifiedWitness>() as u64)
                .ok_or_else(invalid)?,
            AT,
        )?;
        edges.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
        edges.push(subset);
        current = base;
    }
}

/// Add one defined-and-true predicate to the exact original cell.
pub(super) fn guard(
    cas: &mut Cas,
    header: &Handle,
    ambient: &crate::domain_model::AmbientDomain,
    base: &Handle,
    predicate: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    cas.admit(
        &[Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient.clone(),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(base.clone()),
                predicate: Reference::Existing(predicate.clone()),
            },
        })],
        budget,
    )?
    .pop()
    .ok_or_else(invalid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain_model::{AmbientDomain, ContextDraft};
    use crate::graph::Vertex;
    use crate::model::Declaration;
    use crate::testing::common::TestResult;

    /// ´test:unit:lc-future-bridge-complete-domain-keeps-occurrences´
    #[test]
    fn complete_domain_keeps_repeated_guards_and_nonzero() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let cell = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("cell")?;
        let context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(cell.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("context")?;
        let positive = graph_term(
            &mut cas,
            &header,
            Operator::Predicate(PredicateKind::Positive),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(&coordinates.rate),
            &mut budget,
        )?;
        let candidate = graph_term(
            &mut cas,
            &header,
            Operator::Predicate(PredicateKind::NonNegative),
            Sort::Value(AtomicSort::Boolean),
            &[coordinates.initial],
            &mut budget,
        )?;
        let question = Question {
            context,
            variables: vec![coordinates.rate.clone()],
            constraints: vec![positive.clone(), positive.clone()],
            predicates: vec![positive.clone(), positive, candidate],
            denominators: vec![coordinates.rate],
            queries: Vec::new(),
            solve_problem: None,
            solve_domain: None,
        };
        let full = complete(&mut cas, &question, &cell, &mut budget)?;
        let mut cursor = cas.checked(&full, &mut budget)?;
        let mut seen = 0;
        loop {
            let Vertex::Region(region) = cas.state.node(cursor, &mut budget)? else {
                return Err("region".into());
            };
            let RegionExpr::GuardTrue { base, .. } = &region.expression else {
                break;
            };
            seen += 1;
            cursor = *base;
        }
        assert_eq!(seen, 3);
        assert_eq!(cursor, cell.logical_id());
        Ok(())
    }

    /// ´test:unit:lc-future-bridge-lift-guarded-root-cell´
    #[test]
    fn guarded_cell_keeps_its_face_in_the_extended_header() -> TestResult {
        let (mut cas, header, coordinates, _, _) = super::super::tests::fixture()?;
        let mut budget = super::super::tests::budget()?;
        let extended = cas
            .admit(
                &[Draft::Header(crate::domain_model::HeaderDraft::Extend {
                    parent: Reference::Existing(header.clone()),
                    declarations: vec![Declaration {
                        key: "extra".into(),
                        display_name: "extra".into(),
                        sort: super::super::real(),
                    }],
                    spaces: Vec::new(),
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("extended")?;
        let ambient = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("ambient")?;
        let positive = graph_term(
            &mut cas,
            &header,
            Operator::Predicate(PredicateKind::Positive),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(&coordinates.rate),
            &mut budget,
        )?;
        let guarded = guard(
            &mut cas,
            &header,
            &AmbientDomain::Assignments,
            &ambient,
            &positive,
            &mut budget,
        )?;
        let lifted = lift_guarded_cell(&mut cas, &header, &extended, &guarded, &mut budget)?;
        let lifted_region = cas
            .state
            .region(cas.checked(&lifted, &mut budget)?, &mut budget)?;
        let RegionExpr::GuardTrue { predicate, .. } = &lifted_region.expression else {
            return Err("lost true face".into());
        };
        super::super::same_extended_expression(
            &cas,
            &header,
            &extended,
            &positive,
            &cas.handle(*predicate),
            &mut budget,
        )?;
        let false_cell = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: Reference::Existing(ambient),
                        predicate: Reference::Existing(positive),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("false cell")?;
        let lifted_false =
            lift_guarded_cell(&mut cas, &header, &extended, &false_cell, &mut budget)?;
        assert!(matches!(
            &cas.state
                .region(cas.checked(&lifted_false, &mut budget)?, &mut budget)?
                .expression,
            RegionExpr::GuardFalse { .. }
        ));
        assert!(
            lift_guarded_cell(&mut cas, &extended, &header, &guarded, &mut budget)
                .is_err_and(|fault| fault.kind
                    == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }
}
