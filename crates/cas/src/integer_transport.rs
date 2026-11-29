// SPDX-License-Identifier: AGPL-3.0-only
//! Complete source-edge joins for symbolic residue-cover transport.
#![expect(
    clippy::redundant_pub_crate,
    reason = "the registered transport checker is internal to the CAS"
)]

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle};
use crate::integer::{Claim, Frame, ResidueEdge};
use crate::model::Operator;
use crate::number::Rational;
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, ScopedConditions, Statement,
};
use std::cmp::Ordering;

/// Location of Integer residue transport checks.
const AT: Location = Location::new("Integer residue transport");

/// Refuse a malformed transport premise or target.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// Target residue with all contributing source guards and quotients.
struct Group {
    /// Exact target residue.
    residue: Rational,
    /// Source guard and local quotient pairs in checked order.
    sources: Vec<(Handle, Handle)>,
}

/// Charge a request-sized bound for ordering local associations.
fn sort_work(len: usize, budget: &mut Budget) -> Result<(), Fault> {
    let count = u64::try_from(len).map_err(|_| invalid())?;
    budget.work(count.checked_mul(count).ok_or_else(invalid)?, AT)
}

/// Check one source guard against its local residue witness.
fn local_witness<'a>(
    cas: &Cas,
    source: &Frame,
    edge: &ResidueEdge,
    proof: &'a CheckedApplication,
    k: &Handle,
    modulus: &Rational,
    budget: &mut Budget,
) -> Result<(&'a Handle, Rational), Fault> {
    let Statement::Integer(statement) = &proof.judgment.statement else {
        return Err(invalid());
    };
    let Claim::ResidueWitness {
        k: local_k,
        modulus: local_modulus,
        quotient,
        remainder,
    } = &statement.claim
    else {
        return Err(invalid());
    };
    let context = cas
        .state
        .context(cas.checked(&statement.frame.context, budget)?, budget)?;
    if local_k != k
        || local_modulus != modulus
        || statement.frame.binders != source.binders
        || proof.judgment.context != statement.frame.context
        || context.parent != Some(cas.checked(&source.context, budget)?)
        || context.restriction != Some(cas.checked(&edge.guard, budget)?)
        || context.admissible != cas.checked(&statement.frame.domain, budget)?
        || !context.frame.is_empty()
    {
        return Err(invalid());
    }
    let residue = crate::integer::literal(cas, remainder, budget)?.ok_or_else(invalid)?;
    if residue.is_negative() || residue.compare(modulus, budget)? != Ordering::Less {
        return Err(invalid());
    }
    Ok((quotient, residue))
}

/// Insert a local witness into canonical residue order.
fn group(
    groups: &mut Vec<Group>,
    residue: &Rational,
    guard: &Handle,
    quotient: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(u64::try_from(groups.len()).map_err(|_| invalid())?, AT)?;
    let mut insert = groups.len();
    for (index, entry) in groups.iter_mut().enumerate() {
        match residue.compare(&entry.residue, budget)? {
            Ordering::Equal => {
                entry
                    .sources
                    .try_reserve(1)
                    .map_err(|_| Fault::allocation(AT))?;
                entry.sources.push((guard.clone(), quotient.clone()));
                return Ok(());
            }
            Ordering::Less => {
                insert = index;
                break;
            }
            Ordering::Greater => {}
        }
    }
    budget.check(
        BudgetKind::ProofNodes,
        u64::try_from(groups.len().saturating_add(1)).map_err(|_| invalid())?,
        AT,
    )?;
    groups.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
    groups.insert(
        insert,
        Group {
            residue: residue.clone(),
            sources: vec![(guard.clone(), quotient.clone())],
        },
    );
    Ok(())
}

/// Check a singleton guard or the exact union of grouped guards.
fn guard(cas: &Cas, actual: &Handle, group: &Group, budget: &mut Budget) -> Result<(), Fault> {
    if group.sources.len() == 1 {
        return if *actual == group.sources[0].0 {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    let region = cas.state.region(cas.checked(actual, budget)?, budget)?;
    let RegionExpr::Union(parts) = &region.expression else {
        return Err(invalid());
    };
    let mut expected = Vec::new();
    expected
        .try_reserve_exact(group.sources.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (source, _) in &group.sources {
        expected.push(cas.checked(source, budget)?);
    }
    sort_work(expected.len(), budget)?;
    expected.sort_unstable();
    expected.dedup();
    if expected.len() != group.sources.len() || *parts != expected {
        return Err(invalid());
    }
    Ok(())
}

/// Check a singleton quotient or the exact guarded Cases expression.
fn quotient(
    cas: &Cas,
    actual: &Handle,
    guard: &Handle,
    group: &Group,
    budget: &mut Budget,
) -> Result<(), Fault> {
    if group.sources.len() == 1 {
        return if *actual == group.sources[0].1 {
            Ok(())
        } else {
            Err(invalid())
        };
    }
    let expression = cas.state.expression(cas.checked(actual, budget)?, budget)?;
    if expression.operator != Operator::Cases
        || expression.domain != Some(cas.checked(guard, budget)?)
        || expression.arms.len() != group.sources.len()
    {
        return Err(invalid());
    }
    let mut actual_pairs = Vec::new();
    actual_pairs
        .try_reserve_exact(expression.arms.len())
        .map_err(|_| Fault::allocation(AT))?;
    for arm in &expression.arms {
        let arm = cas.state.arm(*arm, budget)?;
        if !arm.placements.is_empty() {
            return Err(invalid());
        }
        actual_pairs.push((arm.region, arm.value));
    }
    sort_work(actual_pairs.len(), budget)?;
    actual_pairs.sort_unstable();
    let mut expected_pairs = Vec::new();
    expected_pairs
        .try_reserve_exact(group.sources.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (guard, value) in &group.sources {
        expected_pairs.push((cas.checked(guard, budget)?, cas.checked(value, budget)?));
    }
    sort_work(expected_pairs.len(), budget)?;
    expected_pairs.sort_unstable();
    if actual_pairs != expected_pairs {
        return Err(invalid());
    }
    Ok(())
}

/// Lift the local witness conditions into the parent frame.
fn lift(
    cas: &Cas,
    target: &mut ScopedConditions,
    proof: &CheckedApplication,
    source: &Frame,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let used = proof
        .conditions
        .hypotheses
        .len()
        .checked_add(proof.conditions.requirements.len())
        .and_then(|count| count.checked_add(proof.conditions.residuals.len()))
        .ok_or_else(invalid)?;
    budget.check(
        BudgetKind::ConditionAtoms,
        u64::try_from(used).map_err(|_| invalid())?,
        AT,
    )?;
    budget.work(u64::try_from(used).map_err(|_| invalid())?, AT)?;
    let mut conditions = proof.conditions.clone();
    conditions
        .hypotheses
        .retain(|used| used.context != proof.judgment.context || used.slot != 0);
    for used in &conditions.hypotheses {
        if !crate::context_check::ancestor(
            cas,
            cas.checked(&used.context, budget)?,
            cas.checked(&source.context, budget)?,
            budget,
        )? {
            return Err(invalid());
        }
    }
    for values in [&mut conditions.requirements, &mut conditions.residuals] {
        for required in values.iter_mut() {
            if required.home == proof.judgment.context {
                required.home.clone_from(&source.context);
            }
        }
    }
    crate::statement::merge(cas, target, &conditions, budget)
}

/// Every source guard contributes exactly one checked local witness to the target.
pub(crate) fn check(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::Integer(target) = &draft.conclusion else {
        return Err(invalid());
    };
    let Claim::ResidueCover {
        k,
        modulus,
        edges: target_edges,
    } = &target.claim
    else {
        return Err(invalid());
    };
    let [source, defined, witnesses @ ..] = premises else {
        return Err(invalid());
    };
    let Statement::Integer(source_statement) = &source.judgment.statement else {
        return Err(invalid());
    };
    let Claim::ResidueCover {
        edges: source_edges,
        ..
    } = &source_statement.claim
    else {
        return Err(invalid());
    };
    if draft.certificate != Certificate::None
        || !draft.substitutions.is_empty()
        || source_statement.frame != target.frame
        || witnesses.len() != source_edges.len()
    {
        return Err(invalid());
    }
    crate::integer::validate(cas, target, budget)?;
    crate::integer_check::defined(defined, &target.frame, k, budget)?;
    let mut groups = Vec::new();
    let mut result = ScopedConditions::default();
    crate::statement::merge(cas, &mut result, &source.conditions, budget)?;
    crate::statement::merge(cas, &mut result, &defined.conditions, budget)?;
    for (edge, proof) in source_edges.iter().zip(witnesses) {
        let (local_q, residue) = local_witness(
            cas,
            &source_statement.frame,
            edge,
            proof,
            k,
            modulus,
            budget,
        )?;
        group(&mut groups, &residue, &edge.guard, local_q, budget)?;
        lift(cas, &mut result, proof, &source_statement.frame, budget)?;
    }
    budget.work(u64::try_from(groups.len()).map_err(|_| invalid())?, AT)?;
    if groups.len() != target_edges.len() {
        return Err(invalid());
    }
    for (group, edge) in groups.iter().zip(target_edges) {
        budget.work(1, AT)?;
        if group.residue != edge.residue {
            return Err(invalid());
        }
        guard(cas, &edge.guard, group, budget)?;
        quotient(cas, &edge.quotient, &edge.guard, group, budget)?;
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::{group, guard, quotient};
    use crate::domain_model::{
        AmbientDomain, CaseArmDraft, CasesDraft, HeaderDraft, RegionDraft, RegionExpr,
    };
    use crate::graph::{Cas, Draft, ExpressionDraft, Handle, Reference};
    use crate::model::{AtomicSort, Environment, Operator, PredicateKind, Sort};
    use crate::number::Rational;
    use crate::testing::common::{TestResult, default_budget};

    /// Admit one graph object for the grouped transport fixture.
    fn admit(cas: &mut Cas, draft: Draft) -> TestResult<Handle> {
        Ok(cas
            .admit(&[draft], &mut default_budget()?)?
            .pop()
            .ok_or("object")?)
    }

    /// Admit one Integer literal in the fixture header.
    fn literal(cas: &mut Cas, header: &Handle, value: i64) -> TestResult<Handle> {
        admit(
            cas,
            Draft::Expression(ExpressionDraft {
                header: Reference::Existing(header.clone()),
                space: None,
                operator: Operator::Rational(Rational::from_ratio(
                    value,
                    1,
                    &mut default_budget()?,
                )?),
                sort: Sort::Value(AtomicSort::Integer),
                scope: Vec::new(),
                binding: None,
                operands: Vec::new(),
            }),
        )
    }

    /// A grouped residue requires the exact union and region-to-quotient Cases arms.
    /// ´test:crate:integer-grouped-transport-guard-quotient´
    #[expect(
        clippy::too_many_lines,
        reason = "the grouped guard and Cases twins share their graph fixture"
    )]
    #[test]
    fn integer_grouped_transport_guard_quotient() -> TestResult {
        let mut cas = Cas::new(default_budget()?.limits().clone())?;
        let header = admit(
            &mut cas,
            Draft::Header(HeaderDraft::Core(Environment::default())),
        )?;
        let domain = admit(
            &mut cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
        )?;
        let zero = literal(&mut cas, &header, 0)?;
        let one = literal(&mut cas, &header, 1)?;
        let mut guards = Vec::new();
        for value in [&zero, &one] {
            let predicate = admit(
                &mut cas,
                Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Defined,
                    arguments: vec![Reference::Existing(value.clone())],
                },
            )?;
            guards.push(admit(
                &mut cas,
                Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(domain.clone()),
                        predicate: Reference::Existing(predicate),
                    },
                }),
            )?);
        }
        let union = admit(
            &mut cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Union(
                    guards.iter().cloned().map(Reference::Existing).collect(),
                ),
            }),
        )?;
        let mut arms = Vec::new();
        for (region, value) in guards.iter().zip([&zero, &one]) {
            arms.push(admit(
                &mut cas,
                Draft::CaseArm(CaseArmDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    placements: Vec::new(),
                    region: Reference::Existing(region.clone()),
                    value: Reference::Existing(value.clone()),
                }),
            )?);
        }
        let cases = admit(
            &mut cas,
            Draft::Cases(CasesDraft {
                sort: Sort::Value(AtomicSort::Integer),
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                domain: Reference::Existing(union.clone()),
                arms: arms.iter().cloned().map(Reference::Existing).collect(),
            }),
        )?;
        let mut groups = Vec::new();
        group(
            &mut groups,
            &Rational::zero(),
            &guards[0],
            &zero,
            &mut default_budget()?,
        )?;
        group(
            &mut groups,
            &Rational::zero(),
            &guards[1],
            &one,
            &mut default_budget()?,
        )?;
        let grouped = groups.first().ok_or("group")?;
        assert_eq!(grouped.sources.len(), 2);
        guard(&cas, &union, grouped, &mut default_budget()?)?;
        quotient(&cas, &cases, &union, grouped, &mut default_budget()?)?;
        let wrong_guard = guard(&cas, &guards[0], grouped, &mut default_budget()?)
            .err()
            .ok_or("grouped guard accepted singleton")?;
        assert_eq!(wrong_guard.location.operation, "Integer residue transport");
        let wrong_arm = admit(
            &mut cas,
            Draft::CaseArm(CaseArmDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                placements: Vec::new(),
                region: Reference::Existing(guards[1].clone()),
                value: Reference::Existing(zero),
            }),
        )?;
        let wrong_cases = admit(
            &mut cas,
            Draft::Cases(CasesDraft {
                sort: Sort::Value(AtomicSort::Integer),
                header: Reference::Existing(header),
                scope: Vec::new(),
                domain: Reference::Existing(union.clone()),
                arms: vec![
                    Reference::Existing(arms[0].clone()),
                    Reference::Existing(wrong_arm),
                ],
            }),
        )?;
        let wrong_quotient = quotient(&cas, &wrong_cases, &union, grouped, &mut default_budget()?)
            .err()
            .ok_or("changed grouped quotient accepted")?;
        assert_eq!(
            wrong_quotient.location.operation,
            "Integer residue transport"
        );
        Ok(())
    }
}
