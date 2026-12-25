// SPDX-License-Identifier: AGPL-3.0-only
//! Independent exact certificates and structural constructor laws for region judgments.

use crate::budget::{Budget, BudgetKind};
use crate::domain_model::{AmbientDomain, RegionExpr};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId, Vertex, size};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, ConstructorLaw, ScopedConditions, Statement,
};
use crate::region::RegionCertificate;

/// Exact set theorem location.
const AT: Location = Location::new("region theorem");

/// A certificate or conclusion did not match its registered schema.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// Read a supplied predicate occurrence without replacing its graph identity.
pub(crate) fn selector_predicate_arguments<'a>(
    cas: &'a Cas,
    predicate: LogicalId,
    kind: &PredicateKind,
    budget: &mut Budget,
) -> Result<&'a [LogicalId], Fault> {
    match cas.state.node(predicate, budget)? {
        Vertex::Condition(value) if &value.kind == kind => Ok(&value.arguments),
        Vertex::Expression(value)
            if value.sort == Sort::Value(AtomicSort::Boolean)
                && value.operator == Operator::Predicate(kind.clone()) =>
        {
            Ok(&value.operands)
        }
        _ => Err(invalid()),
    }
}

/// A relative finite split retaining the checked base and ordered cell identities.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SelectorPartition {
    /// Proof context for both resulting judgments.
    pub context: Handle,
    /// Original Assignments base, shared without numerical compilation.
    pub base: Handle,
    /// Base guarded by the inclusive selector range.
    pub domain: Handle,
    /// Original Integer question binder.
    pub selector: Handle,
    /// First included selector value.
    pub lower: crate::number::Rational,
    /// Last included selector value.
    pub upper: crate::number::Rational,
    /// Every equality face in increasing order.
    pub cells: Vec<Handle>,
}

/// Check a partition solely from the Integer declaration and exact guard chain.
#[expect(
    clippy::too_many_lines,
    reason = "the relative partition is one closed certificate schema"
)]
pub(crate) fn selector_partition(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Certificate::SelectorPartition(value) = &draft.certificate else {
        return Err(invalid());
    };
    if !premises.is_empty() || !draft.substitutions.is_empty() || draft.context != value.context {
        return Err(invalid());
    }
    if !value.lower.is_integer() || !value.upper.is_integer() {
        return Err(invalid());
    }
    let count = value
        .upper
        .sub(&value.lower, budget)?
        .add(&crate::number::Rational::one(), budget)?
        .integer_exponent(budget)?
        .ok_or_else(invalid)?;
    let count = usize::try_from(count).map_err(|_| invalid())?;
    if count == 0 || count != value.cells.len() {
        return Err(invalid());
    }
    let count_u64 = size(count, AT)?;
    budget.check(BudgetKind::RegionCells, count_u64, AT)?;
    budget.check(BudgetKind::StagedVertices, count_u64, AT)?;
    budget.check(BudgetKind::StagedEdges, count_u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count_u64
            .checked_mul(std::mem::size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(count_u64, AT)?;
    let context = cas
        .state
        .context(cas.checked(&value.context, budget)?, budget)?;
    let base_id = cas.checked(&value.base, budget)?;
    let domain_id = cas.checked(&value.domain, budget)?;
    let selector_id = cas.checked(&value.selector, budget)?;
    let base = cas.state.region(base_id, budget)?;
    let domain = cas.state.region(domain_id, budget)?;
    let selector = cas.state.expression(selector_id, budget)?;
    if base.ambient != AmbientDomain::Assignments
        || domain.ambient != AmbientDomain::Assignments
        || base.header != context.header_id
        || domain.header != base.header
        || domain.scope != base.scope
        || selector.header != base.header
        || selector.sort != crate::model::Sort::Value(crate::model::AtomicSort::Integer)
        || !matches!(&selector.operator, crate::model::Operator::Free(_))
    {
        return Err(invalid());
    }
    let RegionExpr::GuardTrue {
        base: guarded_base,
        predicate: range_id,
    } = domain.expression
    else {
        return Err(invalid());
    };
    if guarded_base != base_id {
        return Err(invalid());
    }
    let range = selector_predicate_arguments(cas, range_id, &PredicateKind::IntegerRange, budget)?;
    if range.len() != 3 || range[0] != selector_id {
        return Err(invalid());
    }
    let lower_id = cas.handle(range[1]);
    let upper_id = cas.handle(range[2]);
    if crate::integer::literal(cas, &lower_id, budget)?.as_ref() != Some(&value.lower)
        || crate::integer::literal(cas, &upper_id, budget)?.as_ref()
            != Some(&value.upper.add(&crate::number::Rational::one(), budget)?)
    {
        return Err(invalid());
    }
    let cell_fact = if let Statement::PredicateFact { region, predicate } = &draft.conclusion {
        budget.work(count_u64, AT)?;
        if value.cells.contains(region) {
            let record = cas.state.region(region.logical_id(), budget)?;
            matches!(record.expression, RegionExpr::GuardTrue { predicate: face, .. } if face == predicate.logical_id())
        } else {
            false
        }
    } else {
        false
    };
    let cover_members_match = if let Statement::Cover { members, .. } = &draft.conclusion {
        budget.work(count_u64.checked_mul(count_u64).ok_or_else(invalid)?, AT)?;
        members.len() == count
            && value
                .cells
                .iter()
                .all(|cell| members.iter().filter(|member| *member == cell).count() == 1)
    } else {
        false
    };
    match &draft.conclusion {
        Statement::Cover { domain, members }
            if domain == &value.domain && members.len() == count && cover_members_match => {}
        Statement::PredicateFact { region, predicate }
            if region == &value.domain && predicate.logical_id() == range_id => {}
        Statement::PredicateFact { .. } if cell_fact => {}
        _ => return Err(invalid()),
    }
    let mut expected = value.lower.clone();
    for cell_handle in &value.cells {
        budget.work(3, AT)?;
        let cell = cas
            .state
            .region(cas.checked(cell_handle, budget)?, budget)?;
        if cell.header != base.header
            || cell.scope != base.scope
            || cell.ambient != AmbientDomain::Assignments
        {
            return Err(invalid());
        }
        let RegionExpr::GuardTrue {
            base: parent,
            predicate,
        } = cell.expression
        else {
            return Err(invalid());
        };
        if parent != domain_id {
            return Err(invalid());
        }
        let equality = selector_predicate_arguments(cas, predicate, &PredicateKind::Equal, budget)?;
        if equality.len() != 2 || equality[0] != selector_id {
            return Err(invalid());
        }
        let literal = cas.handle(equality[1]);
        if crate::integer::literal(cas, &literal, budget)?.as_ref() != Some(&expected) {
            return Err(invalid());
        }
        expected = expected.add(&crate::number::Rational::one(), budget)?;
    }
    Ok(ScopedConditions::default())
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
#[expect(
    clippy::too_many_lines,
    reason = "the finite region constructor arms share one checker"
)]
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
                    ) if base == other => {
                        opposite_strict_signs(cas, *predicate, *guard, budget)?
                            || strict_sign_and_zero(cas, *predicate, *guard, budget)?
                            || strict_sign_and_zero(cas, *guard, *predicate, budget)?
                    }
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

/// A strict sign and equality to zero for the same Real subject are disjoint.
fn strict_sign_and_zero(
    cas: &Cas,
    strict: LogicalId,
    zero: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    budget.work(1, AT)?;
    let (strict_kind, strict_args) =
        crate::solving::elementary::evidence::predicate(cas, strict, budget)?;
    let (zero_kind, zero_args) =
        crate::solving::elementary::evidence::predicate(cas, zero, budget)?;
    let ([strict_subject], [left, right]) = (strict_args, zero_args) else {
        return Ok(false);
    };
    if *strict_kind != PredicateKind::Positive || *zero_kind != PredicateKind::Equal {
        return Ok(false);
    }
    let subject = cas.state.expression(*strict_subject, budget)?;
    let actual = if subject.operator == Operator::Neg {
        subject.operands.first().copied().unwrap_or(*strict_subject)
    } else {
        *strict_subject
    };
    let other = if *left == actual {
        *right
    } else if *right == actual {
        *left
    } else {
        return Ok(false);
    };
    Ok(matches!(&cas.state.expression(other, budget)?.operator,
        Operator::Rational(value) if value.is_zero()))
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
