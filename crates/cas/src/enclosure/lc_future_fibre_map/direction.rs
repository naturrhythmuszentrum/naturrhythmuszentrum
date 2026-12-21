// SPDX-License-Identifier: AGPL-3.0-only
//! Whole-fibre predicate transport from finite closed local steps.

#![cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "the registered bridge consumes full-domain transport"
    )
)]

use super::{
    AT, ExtendedFrame, MapAlgebra, MapBodies, child, domain, free_key, graph_term, invalid, steps,
};
use crate::budget::{Budget, BudgetKind};
use crate::model::{AtomicSort, Operator, PredicateKind, Sort};
use crate::proof_model::{DomainContract, Statement};
use crate::substitution::Substitution;
use crate::{Cas, Fault, Handle};
use std::mem::size_of;

/// A separate requested implication; a forward proof never supplies a Lift.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Direction {
    /// Every point of the original source fibre reaches the child source fibre.
    Forward,
    /// Every point of the child source fibre reaches the original source fibre.
    Lifting,
}

/// A checked phase identity scoped to the complete guarded source fibre.
/// This does not bind that fibre to the independently expected root cell.
#[derive(Clone, Debug)]
pub(super) struct PhaseTransport {
    /// Full original or child source domain.
    pub domain: Handle,
    /// Checked structural path from that domain to the positive-rate guard.
    pub positive: domain::PositiveChain,
    /// The one implication whose phase identity was authenticated.
    pub direction: Direction,
}

/// Scoped reverse check against every predicate of the independently rebuilt
/// root, including residuals and the original nonzero obligation.
#[derive(Clone, Debug)]
pub(super) struct ReverseRootGuards {
    /// Full child domain under the checked lifting tuple.
    pub domain: Handle,
    /// Checked inclusion in every source premise used by the paths.
    pub source_inclusion: domain::GuardInclusion,
}

/// Require a closed path for every true guard of the lifted original root.
/// A false guard is left unresolved until a checked regional implication is
/// supplied; a child strip alone does not establish its complement.
#[expect(
    clippy::too_many_arguments,
    reason = "the original frame, child map, guarded domains and ordered paths are distinct checked inputs"
)]
pub(super) fn check_root_reverse(
    cas: &mut Cas,
    header: &Handle,
    rate: &Handle,
    original_coordinates: &[Handle],
    fibre: &child::ChildFibre,
    map: &MapBodies,
    root: &Handle,
    child_domain: &Handle,
    paths: &[OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<ReverseRootGuards, Fault> {
    let domain = child_domain.clone();
    let source_inclusion = domain::forward_inclusion(
        cas,
        header,
        &domain,
        rate,
        &fibre.rate_positive,
        &fibre.occurrences,
        budget,
    )?;
    let mut source = predicates(&fibre.rate_positive, &fibre.occurrences, budget)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (source.len() as u64 + 1)
            .checked_mul(size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(2, AT)?;
    source.try_reserve(1).map_err(|_| Fault::allocation(AT))?;
    source.push(graph_term(
        cas,
        header,
        Operator::Predicate(PredicateKind::NonZero),
        Sort::Value(AtomicSort::Boolean),
        std::slice::from_ref(rate),
        budget,
    )?);
    let targets = domain::true_guard_targets(cas, header, root, budget)?;
    check_predicates(
        cas,
        &domain,
        rate,
        &source,
        &targets,
        original_coordinates,
        &map.lifting,
        paths,
        budget,
    )?;
    Ok(ReverseRootGuards {
        domain,
        source_inclusion,
    })
}

/// Restrict one checked positive-rate phase identity to the complete source
/// fibre through checked guard inclusions. The converse uses its own proof.
pub(super) fn check_phase(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    fibre: &child::ChildFibre,
    map: &MapBodies,
    algebra: &MapAlgebra,
    direction: Direction,
    budget: &mut Budget,
) -> Result<PhaseTransport, Fault> {
    let domain = match direction {
        Direction::Forward => child::original_domain(cas, frame, fibre, budget)?,
        Direction::Lifting => child::domain(cas, frame, fibre, budget)?,
    };
    let positive =
        domain::positive_chain(cas, &frame.header, &domain, &frame.original.rate, budget)?;
    let witness = match direction {
        Direction::Forward => &algebra.phase,
        Direction::Lifting => &algebra.reverse_phase,
    };
    let (variables, bodies, target, original) = match direction {
        Direction::Forward => (
            &fibre.variables,
            &map.forward,
            &fibre.future_phase,
            &fibre.original.future_phase,
        ),
        Direction::Lifting => (
            &fibre.original.coordinates,
            &map.lifting,
            &fibre.original.future_phase,
            &fibre.future_phase,
        ),
    };
    if variables.len() != bodies.len() {
        return Err(invalid());
    }
    let count = u64::try_from(variables.len()).map_err(|_| invalid())?;
    budget.check(BudgetKind::StagedVertices, count, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        count
            .checked_mul(size_of::<Substitution>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(count.checked_mul(2).ok_or_else(invalid)?, AT)?;
    let mut replacements = Vec::new();
    replacements
        .try_reserve_exact(variables.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (variable, body) in variables.iter().zip(bodies) {
        replacements.push(Substitution {
            key: free_key(cas, variable, budget)?,
            replacement: body.clone(),
        });
    }
    replacements.sort_by(|left, right| left.key.cmp(&right.key));
    let substituted = cas.substitute(target, &replacements, budget)?;
    if positive.positive_region != algebra.domain || !witness.is_discharged() {
        return Err(invalid());
    }
    let proof = cas.checked(witness.proof(), budget)?;
    let application = crate::proof_view::application(cas, proof, budget)?;
    let Statement::Equality {
        left,
        right,
        domain: proved_domain,
        domain_contract,
    } = &application.judgment.statement
    else {
        return Err(invalid());
    };
    if application.judgment != *witness.judgment()
        || application.judgment.context != algebra.context
        || *proved_domain != algebra.domain
        || *domain_contract != DomainContract::DefinedAndEqual
        || *left != substituted
        || *right != *original
    {
        return Err(invalid());
    }
    Ok(PhaseTransport {
        domain,
        positive,
        direction,
    })
}

/// One path for one target occurrence, in exact target order. Its source is
/// one authenticated predicate of the entire source fibre, not a free premise.
pub(crate) struct OccurrencePath<'a> {
    /// Ordered source predicate position, including repeated positions.
    pub source: u32,
    /// Closed implication steps on the entire source fibre domain.
    pub(super) links: Vec<steps::Link<'a>>,
}

/// Check every target predicate under one complete source-fibre domain. The
/// result is local transport only: the enclosing judgment still has to bind
/// this source fibre to the independently expected root cell and check phase.
pub(super) fn check(
    cas: &mut Cas,
    frame: &ExtendedFrame,
    fibre: &child::ChildFibre,
    map: &MapBodies,
    direction: Direction,
    paths: &[OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let (source_domain, source, target, variables, bodies) = match direction {
        Direction::Forward => (
            child::original_domain(cas, frame, fibre, budget)?,
            predicates(
                &fibre.original.rate_positive,
                &fibre.original.occurrences,
                budget,
            )?,
            predicates(&fibre.rate_positive, &fibre.occurrences, budget)?,
            &fibre.variables,
            &map.forward,
        ),
        Direction::Lifting => (
            child::domain(cas, frame, fibre, budget)?,
            predicates(&fibre.rate_positive, &fibre.occurrences, budget)?,
            predicates(
                &fibre.original.rate_positive,
                &fibre.original.occurrences,
                budget,
            )?,
            &fibre.original.coordinates,
            &map.lifting,
        ),
    };
    check_predicates(
        cas,
        &source_domain,
        &frame.original.rate,
        &source,
        &target,
        variables,
        bodies,
        paths,
        budget,
    )?;
    Ok(source_domain)
}

/// Preserve the rate premise and both sides of each ordered interval strip.
fn predicates(
    positive: &Handle,
    occurrences: &[super::Occurrence],
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let count = occurrences
        .len()
        .checked_mul(2)
        .and_then(|value| value.checked_add(1))
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (count as u64)
            .checked_mul(size_of::<Handle>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    budget.work(count as u64, AT)?;
    let mut list = Vec::new();
    list.try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    list.push(positive.clone());
    for occurrence in occurrences {
        list.extend([occurrence.lower.clone(), occurrence.upper.clone()]);
    }
    Ok(list)
}

/// Check an exact target census and every positional premise-to-target path.
#[expect(
    clippy::too_many_arguments,
    reason = "the source, target and substitution frames are independently authenticated inputs"
)]
fn check_predicates(
    cas: &mut Cas,
    source_domain: &Handle,
    expected_rate: &Handle,
    source: &[Handle],
    target: &[Handle],
    variables: &[Handle],
    bodies: &[Handle],
    paths: &[OccurrencePath<'_>],
    budget: &mut Budget,
) -> Result<(), Fault> {
    let count = target.len();
    budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
    budget.work(
        (count as u64)
            .checked_add(source.len() as u64)
            .and_then(|value| value.checked_add(variables.len() as u64))
            .ok_or_else(invalid)?,
        AT,
    )?;
    if paths.len() != count || variables.len() != bodies.len() {
        return Err(invalid());
    }
    budget.check(
        BudgetKind::StagedPayloadBytes,
        (variables.len() as u64)
            .checked_mul(size_of::<Substitution>() as u64)
            .ok_or_else(invalid)?,
        AT,
    )?;
    let mut substitution = Vec::new();
    substitution
        .try_reserve_exact(variables.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (variable, body) in variables.iter().zip(bodies) {
        substitution.push(Substitution {
            key: free_key(cas, variable, budget)?,
            replacement: body.clone(),
        });
    }
    substitution.sort_by(|left, right| left.key.cmp(&right.key));
    for (predicate, path) in target.iter().zip(paths) {
        let antecedent = source.get(path.source as usize).ok_or_else(invalid)?;
        let pulled = cas.substitute(predicate, &substitution, budget)?;
        check_source_rate(&path.links, expected_rate, budget)?;
        steps::check_chain(cas, source_domain, antecedent, &pulled, &path.links, budget)?;
    }
    Ok(())
}

/// A checked positive factor in a local step must be this source's rate.
pub(super) fn check_source_rate(
    links: &[steps::Link<'_>],
    expected_rate: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(links.len() as u64, AT)?;
    for link in links {
        let rate = match link.step {
            steps::Step::PositiveScale { rate, .. } | steps::Step::PositiveDivide { rate, .. } => {
                Some(rate)
            }
            _ => None,
        };
        if rate.is_some_and(|rate| rate != expected_rate) {
            return Err(invalid());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::domain_model::{AmbientDomain, RegionDraft, RegionExpr};
    use crate::enclosure::lc_future_ray::FutureRayForm;
    use crate::graph::{Draft, Reference};
    use crate::testing::common::TestResult;

    fn check_root_reverse(
        cas: &mut Cas,
        frame: &ExtendedFrame,
        fibre: &child::ChildFibre,
        map: &MapBodies,
        root: &Handle,
        paths: &[OccurrencePath<'_>],
        budget: &mut Budget,
    ) -> Result<ReverseRootGuards, Fault> {
        let child_domain = child::domain(cas, frame, fibre, budget)?;
        super::check_root_reverse(
            cas,
            &frame.header,
            &frame.original.rate,
            &fibre.original.coordinates,
            fibre,
            map,
            root,
            &child_domain,
            paths,
            budget,
        )
    }

    /// ´test:unit:lc-future-bridge-complete-target-census´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the same identity fixture checks local and complete reverse target censuses"
    )]
    fn identity_transport_needs_every_target() -> TestResult {
        let (mut cas, header, mut coords, future, source) = super::super::tests::fixture()?;
        coords.clock = None;
        coords.offset = None;
        coords.observations[0].error = None;
        let mut budget = super::super::tests::budget()?;
        let fibre = super::super::elaborate(
            &mut cas,
            &header,
            &source,
            FutureRayForm::Plain,
            &coords,
            &future,
            &mut budget,
        )?;
        let domain = cas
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
            .ok_or("domain")?;
        let predicates = predicates(&fibre.rate_positive, &fibre.occurrences, &mut budget)?;
        let paths: Vec<_> = (0..predicates.len())
            .map(|index| {
                Ok(OccurrencePath {
                    source: u32::try_from(index)?,
                    links: Vec::new(),
                })
            })
            .collect::<Result<_, std::num::TryFromIntError>>()?;
        check_predicates(
            &mut cas,
            &domain,
            &coords.rate,
            &predicates,
            &predicates,
            &fibre.coordinates,
            &fibre.coordinates,
            &paths,
            &mut budget,
        )?;
        let frame = ExtendedFrame {
            header,
            original: coords,
            child: super::super::AffineCoordinates {
                gamma: fibre.coordinates[1].clone(),
                z: fibre.coordinates[0].clone(),
                errors: Vec::new(),
            },
            future_time: future,
        };
        let child = child::ChildFibre {
            original: fibre.clone(),
            variables: fibre.coordinates.clone(),
            occurrences: fibre.occurrences.clone(),
            rate_positive: fibre.rate_positive.clone(),
            future_phase: fibre.future_phase.clone(),
        };
        let map = MapBodies {
            forward: fibre.coordinates.clone(),
            lifting: fibre.coordinates.clone(),
            denominators: Vec::new(),
        };
        check(
            &mut cas,
            &frame,
            &child,
            &map,
            Direction::Forward,
            &paths,
            &mut budget,
        )?;
        check(
            &mut cas,
            &frame,
            &child,
            &map,
            Direction::Lifting,
            &paths,
            &mut budget,
        )?;
        assert!(
            check_predicates(
                &mut cas,
                &domain,
                &frame.original.rate,
                &predicates,
                &predicates,
                &fibre.coordinates,
                &fibre.coordinates,
                &paths[..paths.len() - 1],
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        let root = child::domain(&mut cas, &frame, &child, &mut budget)?;
        let targets = domain::true_guard_targets(&cas, &frame.header, &root, &mut budget)?;
        let mut sources = super::predicates(&child.rate_positive, &child.occurrences, &mut budget)?;
        sources.push(graph_term(
            &mut cas,
            &frame.header,
            Operator::Predicate(PredicateKind::NonZero),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(&frame.original.rate),
            &mut budget,
        )?);
        let complete: Vec<_> = targets
            .iter()
            .map(|target| {
                let source = sources
                    .iter()
                    .position(|item| item == target)
                    .ok_or("source")?;
                Ok(OccurrencePath {
                    source: u32::try_from(source)?,
                    links: Vec::new(),
                })
            })
            .collect::<TestResult<_>>()?;
        let checked = check_root_reverse(
            &mut cas,
            &frame,
            &child,
            &map,
            &root,
            &complete,
            &mut budget,
        )?;
        assert_eq!(checked.domain, root);
        assert!(!checked.source_inclusion.edges.is_empty());
        let residual = graph_term(
            &mut cas,
            &frame.header,
            Operator::Predicate(PredicateKind::NonNegative),
            Sort::Value(AtomicSort::Boolean),
            std::slice::from_ref(&frame.original.rate),
            &mut budget,
        )?;
        let narrowed = domain::guard(
            &mut cas,
            &frame.header,
            &AmbientDomain::Assignments,
            &root,
            &residual,
            &mut budget,
        )?;
        assert!(
            check_root_reverse(
                &mut cas,
                &frame,
                &child,
                &map,
                &narrowed,
                &complete,
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        let false_root = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(frame.header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: Reference::Existing(root.clone()),
                        predicate: Reference::Existing(child.rate_positive.clone()),
                    },
                })],
                &mut budget,
            )?
            .pop()
            .ok_or("false root")?;
        let false_paths: Vec<_> = std::iter::once(Ok(OccurrencePath {
            source: 0,
            links: Vec::new(),
        }))
        .chain(targets.iter().map(|target| {
            let source = sources
                .iter()
                .position(|item| item == target)
                .ok_or("source")?;
            Ok(OccurrencePath {
                source: u32::try_from(source)?,
                links: Vec::new(),
            })
        }))
        .collect::<TestResult<_>>()?;
        assert!(
            check_root_reverse(
                &mut cas,
                &frame,
                &child,
                &map,
                &false_root,
                &false_paths,
                &mut budget
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
        );
        Ok(())
    }
}
