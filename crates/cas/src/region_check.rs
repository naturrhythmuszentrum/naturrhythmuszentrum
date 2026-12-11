// SPDX-License-Identifier: AGPL-3.0-only
//! Independent exact certificates and structural constructor laws for region judgments.

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId, size};
use crate::model::{Operator, PredicateKind};
use crate::proof_model::{Certificate, ConstructorLaw, Statement};
use crate::region::RegionCertificate;

/// Exact set theorem location.
const AT: Location = Location::new("region theorem");

/// A certificate or conclusion did not match its registered schema.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// Ordered roots defining the exact rows of a region decision certificate.
pub(crate) fn roots(
    cas: &Cas,
    statement: &Statement,
    budget: &mut crate::budget::Budget,
) -> Result<Vec<LogicalId>, Fault> {
    let handles: Vec<&Handle> = match statement {
        Statement::Subset { subset, superset } => vec![subset, superset],
        Statement::Disjoint { left, right } => vec![left, right],
        Statement::Cover { domain, members } => {
            let mut result = vec![domain];
            result
                .try_reserve(members.len())
                .map_err(|_| Fault::allocation(AT))?;
            result.extend(members);
            result
        }
        Statement::Empty { region } | Statement::PredicateFact { region, .. } => vec![region],
        Statement::Incidence {
            region,
            neighborhood,
            ..
        } => vec![region, neighborhood],
        _ => return Err(invalid()),
    };
    let mut result = Vec::new();
    result
        .try_reserve_exact(handles.len())
        .map_err(|_| Fault::allocation(AT))?;
    for handle in handles {
        let id = cas.checked(handle, budget)?;
        cas.state.region(id, budget)?;
        result.push(id);
    }
    Ok(result)
}

/// Recompute cuts and every cell before checking the asserted set relation.
pub(crate) fn decide(
    cas: &mut Cas,
    statement: &Statement,
    certificate: &Certificate,
    budget: &mut Budget,
) -> Result<(), Fault> {
    let Certificate::Region(certificate) = certificate else {
        return Err(invalid());
    };
    measure(certificate, budget)?;
    let expected = evidence(cas, statement, budget)?;
    if *certificate != expected {
        return Err(invalid());
    }
    let first = expected.membership.first().ok_or_else(invalid)?;
    let valid = match statement {
        Statement::Empty { .. } => first.iter().all(|value| !value),
        Statement::PredicateFact { .. } => expected.membership.get(1).map_or_else(
            || first.iter().all(|value| !value),
            |truth| {
                first
                    .iter()
                    .zip(truth)
                    .all(|(reached, holds)| !reached || *holds)
            },
        ),
        Statement::Incidence { .. } => incidence(cas, statement, &expected, budget)?,
        Statement::Subset { .. } => {
            let second = expected.membership.get(1).ok_or_else(invalid)?;
            first
                .iter()
                .zip(second)
                .all(|(left, right)| !left || *right)
        }
        Statement::Disjoint { .. } => {
            let second = expected.membership.get(1).ok_or_else(invalid)?;
            first
                .iter()
                .zip(second)
                .all(|(left, right)| !(*left && *right))
        }
        Statement::Cover { .. } => covered(&expected, budget)?,
        _ => false,
    };
    if valid { Ok(()) } else { Err(invalid()) }
}

/// Every inhabited parent cell needs at least one explicit covering member.
fn covered(cells: &RegionCertificate, budget: &mut Budget) -> Result<bool, Fault> {
    let parent = cells.membership.first().ok_or_else(invalid)?;
    let mut valid = true;
    for (index, member) in parent.iter().enumerate() {
        budget.condition(1, AT)?;
        if *member
            && !cells
                .membership
                .iter()
                .skip(1)
                .any(|row| row.get(index) == Some(&true))
        {
            valid = false;
        }
    }
    Ok(valid)
}

/// Reconstruct predicate truth only after checking whether its region is empty.
pub(crate) fn evidence(
    cas: &mut Cas,
    statement: &Statement,
    budget: &mut Budget,
) -> Result<RegionCertificate, Fault> {
    let mut roots = roots(cas, statement, budget)?;
    if let Statement::PredicateFact { region, predicate } = statement {
        let empty = crate::region_cache::partition(cas, &roots, budget)?;
        if empty
            .membership
            .first()
            .ok_or_else(invalid)?
            .iter()
            .all(|value| !value)
        {
            return Ok(empty);
        }
        let region = cas.checked(region, budget)?;
        let predicate = cas.checked(predicate, budget)?;
        let truth = crate::case_syntax::guarded(cas, region, predicate, budget)?;
        roots.push(truth);
    }
    let boundary = match statement {
        Statement::Incidence { boundary, .. } => Some(crate::region::boundary_point(
            &cas.state,
            cas.checked(boundary, budget)?,
            budget,
        )?),
        _ => None,
    };
    crate::region_cache::partition_at(cas, &roots, boundary.as_ref(), budget)
}

/// Bound untrusted rows and exact numbers before comparison or copying.
pub(crate) fn measure(value: &RegionCertificate, budget: &mut Budget) -> Result<(), Fault> {
    let cells = size(value.cuts.len(), AT)?
        .checked_mul(2)
        .and_then(|n| n.checked_add(1))
        .ok_or_else(|| Fault::capacity(BudgetKind::RegionCells, AT))?;
    budget.specialized(BudgetKind::RegionCells, cells, false, AT)?;
    budget.check(
        BudgetKind::RegionNodes,
        size(value.membership.len(), AT)?,
        AT,
    )?;
    let bytes = cells
        .checked_mul(size(value.membership.len(), AT)?)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.work(bytes, AT)?;
    for row in &value.membership {
        if size(row.len(), AT)? != cells {
            return Err(invalid());
        }
    }
    for cut in &value.cuts {
        cut.check(budget, AT)?;
    }
    Ok(())
}

/// Check only defining set identities; an undefined false branch is never a complement.
pub(crate) fn construct(
    cas: &Cas,
    statement: &Statement,
    certificate: &Certificate,
    budget: &mut Budget,
) -> Result<(), Fault> {
    crate::work_observation::observe!(budget, AT, {
        if *certificate != Certificate::None {
            return Err(invalid());
        }
        budget.condition(1, AT)?;
        match statement {
            Statement::Constructor {
                region,
                law: ConstructorLaw::Membership,
            } => {
                cas.state.region(cas.checked(region, budget)?, budget)?;
                Ok(())
            }
            Statement::Subset { subset, superset } => {
                let subset = cas.checked(subset, budget)?;
                let superset = cas.checked(superset, budget)?;
                let smaller = cas.state.region(subset, budget)?;
                let larger = cas.state.region(superset, budget)?;
                if smaller.ambient != larger.ambient || smaller.scope != larger.scope {
                    return Err(invalid());
                }
                let valid = subset == superset
                    || matches!(smaller.expression, RegionExpr::Empty)
                    || matches!(larger.expression, RegionExpr::Ambient)
                    || matches!(&smaller.expression, RegionExpr::Meet(members) if
                        members.contains(&superset))
                    || matches!(&larger.expression, RegionExpr::Union(members) if
                        members.contains(&subset))
                    || matches!(smaller.expression, RegionExpr::GuardTrue { base, .. }
                        | RegionExpr::GuardFalse { base, .. } | RegionExpr::Difference { base, .. } if
                            base == superset);
                if valid {
                    Ok(())
                } else if smaller.lies_over.is_some() || larger.lies_over.is_some() {
                    if crate::solving::family::region::subset(cas, subset, superset, budget)? {
                        Ok(())
                    } else {
                        Err(invalid())
                    }
                } else {
                    Err(invalid())
                }
            }
            Statement::Empty { region } => {
                let expression = &cas
                    .state
                    .region(cas.checked(region, budget)?, budget)?
                    .expression;
                if matches!(expression, RegionExpr::Empty)
                    || matches!(expression, RegionExpr::Union(members) if members.is_empty())
                {
                    Ok(())
                } else {
                    Err(invalid())
                }
            }
            Statement::Cover { domain, members } => construct_cover(cas, domain, members, budget),
            Statement::Disjoint { left, right } => {
                let first = &cas
                    .state
                    .region(cas.checked(left, budget)?, budget)?
                    .expression;
                let second = &cas
                    .state
                    .region(cas.checked(right, budget)?, budget)?
                    .expression;
                if matches!(first, RegionExpr::Empty) || matches!(second, RegionExpr::Empty) {
                    return Ok(());
                }
                let valid = match (first, second) {
                    (
                        RegionExpr::GuardTrue { base, predicate },
                        RegionExpr::GuardTrue {
                            base: other,
                            predicate: guard,
                        },
                    ) if base == other => opposite_strict_signs(cas, *predicate, *guard, budget)?,
                    (
                        RegionExpr::GuardTrue { base, predicate },
                        RegionExpr::GuardFalse {
                            base: other,
                            predicate: guard,
                        },
                    )
                    | (
                        RegionExpr::GuardFalse { base, predicate },
                        RegionExpr::GuardTrue {
                            base: other,
                            predicate: guard,
                        },
                    ) => base == other && predicate == guard,
                    _ => false,
                };
                if valid { Ok(()) } else { Err(invalid()) }
            }
            _ => Err(invalid()),
        }
    })
}

/// Strict positivity of a Real expression and its exact negation cannot overlap.
fn opposite_strict_signs(
    cas: &Cas,
    left: LogicalId,
    right: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    budget.work(1, AT)?;
    let (left_kind, left_arguments) =
        crate::solving::elementary::evidence::predicate(cas, left, budget)?;
    let (right_kind, right_arguments) =
        crate::solving::elementary::evidence::predicate(cas, right, budget)?;
    if *left_kind != PredicateKind::Positive || *right_kind != PredicateKind::Positive {
        return Ok(false);
    }
    let ([left_subject], [right_subject]) = (left_arguments, right_arguments) else {
        return Ok(false);
    };
    let left_value = cas.state.expression(*left_subject, budget)?;
    let right_value = cas.state.expression(*right_subject, budget)?;
    Ok(
        (left_value.operator == Operator::Neg && left_value.operands == [*right_subject])
            || (right_value.operator == Operator::Neg && right_value.operands == [*left_subject]),
    )
}

/// Compare the exact constructor cover inventory without changing its accounting.
fn construct_cover(
    cas: &Cas,
    domain: &crate::graph::Handle,
    members: &[crate::graph::Handle],
    budget: &mut Budget,
) -> Result<(), Fault> {
    if cas
        .state
        .region(domain.logical_id(), budget)?
        .lies_over
        .is_some()
        && crate::solving::family::region::identity_cover(cas, domain, members, budget)?
    {
        return Ok(());
    }
    let domain = cas.state.region(cas.checked(domain, budget)?, budget)?;
    let RegionExpr::Union(expected) = &domain.expression else {
        return Err(invalid());
    };
    let mut actual = Vec::new();
    actual
        .try_reserve_exact(members.len())
        .map_err(|_| Fault::allocation(AT))?;
    for member in members {
        actual.push(cas.checked(member, budget)?);
    }
    actual.sort_unstable();
    actual.dedup();
    if actual == *expected {
        Ok(())
    } else {
        Err(invalid())
    }
}

/// Establish a genuine nonempty one-sided neighborhood ending at the exact boundary.
fn incidence(
    cas: &Cas,
    statement: &Statement,
    value: &RegionCertificate,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let Statement::Incidence {
        region,
        boundary,
        side,
        neighborhood,
    } = statement
    else {
        return Err(invalid());
    };
    let region = cas.state.region(cas.checked(region, budget)?, budget)?;
    let boundary_id = cas.checked(boundary, budget)?;
    let location = cas.state.boundary(boundary_id, budget)?;
    if region.ambient != location.ambient || region.scope != location.scope {
        return Err(invalid());
    }
    crate::region_cache::open_interval(cas, cas.checked(neighborhood, budget)?, budget)?;
    let point = crate::region::boundary_point(&cas.state, boundary_id, budget)?;
    let position = value
        .cuts
        .iter()
        .position(|cut| *cut == point)
        .ok_or_else(invalid)?;
    let point = position
        .checked_mul(2)
        .and_then(|value| value.checked_add(1))
        .ok_or_else(invalid)?;
    let region = value.membership.first().ok_or_else(invalid)?;
    let near = value.membership.get(1).ok_or_else(invalid)?;
    if !near
        .iter()
        .zip(region)
        .all(|(near, region)| !near || *region)
    {
        return Ok(false);
    }
    Ok(match side {
        crate::domain_model::Side::Below => {
            near.iter().rposition(|value| *value) == point.checked_sub(1)
        }
        crate::domain_model::Side::Above => {
            near.iter().position(|value| *value) == point.checked_add(1)
        }
    })
}
