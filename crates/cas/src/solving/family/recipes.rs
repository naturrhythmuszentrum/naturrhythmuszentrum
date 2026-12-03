// SPDX-License-Identifier: AGPL-3.0-only
//! Family recipes publish only existing region, context and case applications.

use super::{AT, body, invalid, native};
use crate::budget::{Budget, BudgetKind};
use crate::case_producer::Plan;
use crate::domain_model::{RegionDraft, RegionExpr};
use crate::error::Fault;
use crate::graph::{Cas, Draft, Handle, LogicalId, Reference};
use crate::model::{AtomicSort, Extent, Field};
use crate::ordered_scratch::Map;
use crate::proof_model::{Certificate, DomainContract, Statement, VerifiedWitness};
use crate::rule::Primitive;
use crate::search::SearchPolicy;
use crate::solving::radicals::construction::admit;

impl Cas {
    /// Prove an identity on the exact current family piece by component arithmetic.
    ///
    /// The exported proof contains ordinary projection subsets and case congruence.
    ///
    /// # Errors
    /// Refuses missing projection, definedness, reciprocal or selection evidence, or an exhausted budget.
    pub fn family_identity(
        &mut self,
        context: &Handle,
        left: &Handle,
        right: &Handle,
        generation: &mut Budget,
        checker: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.transaction(generation, |cas, generation| {
            let domain = cas.handle(
                cas.state
                    .context(cas.checked(context, generation)?, generation)?
                    .admissible,
            );
            let conclusion = Statement::Equality {
                left: left.clone(),
                right: right.clone(),
                domain,
                domain_contract: DomainContract::DefinedAndEqual,
            };
            identity(cas, context, &conclusion, generation, checker)
        })
    }

    /// Prove overlap compatibility of two original native family associations.
    ///
    /// # Errors
    /// Refuses an unproved overlap, mismatched family, partial value or failed component identity.
    pub fn family_agreement(
        &mut self,
        context: &Handle,
        left: &Handle,
        right: &Handle,
        generation: &mut Budget,
        checker: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.transaction(generation, |cas, generation| {
            let region = cas.handle(
                cas.state
                    .context(cas.checked(context, generation)?, generation)?
                    .admissible,
            );
            identity(
                cas,
                context,
                &Statement::Compatibility {
                    left: left.clone(),
                    right: right.clone(),
                    region,
                },
                generation,
                checker,
            )
        })
    }

    /// Restrict a family identity or closed base-local fact with explicit subset evidence.
    ///
    /// # Errors
    /// Refuses widening, unrelated contexts or families, or an exhausted ledger.
    pub fn family_restrict(
        &mut self,
        context: &Handle,
        source: &VerifiedWitness,
        generation: &mut Budget,
        checker: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        self.transaction(generation, |cas, generation| {
            let statement = &source.judgment().statement;
            let original = super::restriction::domain(statement)
                .ok_or_else(invalid)?
                .clone();
            let target = cas.handle(
                cas.state
                    .context(cas.checked(context, generation)?, generation)?
                    .admissible,
            );
            super::region::family(cas, target.logical_id(), generation)?;
            let original = if cas.state.region(original.logical_id(), generation)?.ambient
                == cas.state.region(target.logical_id(), generation)?.ambient
            {
                original
            } else {
                pullback_from(cas, &target, &original, generation)?
            };
            let policy = SearchPolicy::default();
            let mut plan = Plan::new(&policy);
            let subset = plan.push(
                cas,
                context,
                Primitive::RegionConstruct,
                Statement::Subset {
                    subset: target.clone(),
                    superset: original,
                },
                &[],
                Certificate::None,
                generation,
                checker,
            )?;
            let proof = plan.push(
                cas,
                context,
                Primitive::ContextWeaken,
                super::restriction::restricted(statement, &target),
                &[source.proof().clone(), subset],
                Certificate::None,
                generation,
                checker,
            )?;
            Ok(plan.finish(cas, &proof, Vec::new(), checker)?.witness)
        })
    }
}

/// Local agreement is a finite expansion, not a family theorem manifest.
fn identity(
    cas: &mut Cas,
    context: &Handle,
    conclusion: &Statement,
    generation: &mut Budget,
    checker: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    if !native::handles(cas, conclusion, checker)? {
        return Err(invalid());
    }
    let policy = SearchPolicy::default();
    let mut plan = Plan::new(&policy);
    let proof = push(
        &mut plan,
        cas,
        context,
        Primitive::CaseCongruence,
        conclusion,
        &[],
        generation,
        checker,
    )?;
    Ok(plan.finish(cas, &proof, Vec::new(), checker)?.witness)
}

/// Retain all original piece domains reached through local bodies or scalar operands.
pub(crate) fn regions(
    cas: &Cas,
    statement: &Statement,
    budget: &mut Budget,
) -> Result<Vec<Handle>, Fault> {
    let mut pending = match statement {
        Statement::Equality { left, right, .. } => vec![left.logical_id(), right.logical_id()],
        Statement::Compatibility { left, right, .. } => vec![
            cas.state.arm(left.logical_id(), budget)?.value,
            cas.state.arm(right.logical_id(), budget)?.value,
        ],
        Statement::DefinedDomain { function, .. } => vec![function.logical_id()],
        Statement::PredicateFact { predicate, .. } => {
            super::native::predicate(cas, predicate.logical_id(), budget)?
                .1
                .to_vec()
        }
        _ => return Err(invalid()),
    };
    let mut result = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(id) = pending.pop() {
        budget.work(crate::graph::size(seen.len().saturating_add(1), AT)?, AT)?;
        if !seen.insert(id) {
            continue;
        }
        if let Some(value) = body(cas, id, budget)? {
            if !result.contains(&value.region) {
                result.push(value.region.clone());
            }
            pending.extend(
                value
                    .arguments
                    .iter()
                    .map(|argument| argument.value.logical_id()),
            );
        } else {
            let expression = cas.state.expression(id, budget)?;
            pending.extend(&expression.operands);
            for arm in &expression.arms {
                pending.push(cas.state.arm(*arm, budget)?.value);
            }
        }
    }
    Ok(result)
}

/// Materialize the exact preimage syntax before any subset theorem is requested.
pub(crate) fn pullback(
    cas: &mut Cas,
    total: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let over = cas
        .state
        .region(cas.checked(total, budget)?, budget)?
        .lies_over
        .as_ref()
        .ok_or_else(invalid)?;
    let source = cas.handle(over.stratum);
    pullback_from(cas, total, &source, budget)
}

/// A source theorem's base region is copied explicitly into the total coordinate product.
fn pullback_from(
    cas: &mut Cas,
    total: &Handle,
    source: &Handle,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let region = cas
        .state
        .region(cas.checked(total, budget)?, budget)?
        .clone();
    let family = super::region::family(cas, total.logical_id(), budget)?;
    let mut completed = Map::<(LogicalId, u64), Handle>::new();
    let root = lift(
        cas,
        source.logical_id(),
        &region.ambient,
        1,
        &mut completed,
        budget,
    )?;
    let copied = cas.state.region(root.logical_id(), budget)?.clone();
    admit(
        cas,
        &Draft::FamilyRegion {
            region: RegionDraft {
                header: Reference::Existing(cas.handle(copied.header)),
                scope: copied.scope,
                ambient: copied.ambient,
                expression: references(cas, &copied.expression),
            },
            lies_over: crate::solving::LiesOver {
                family: Reference::Existing(cas.handle(family)),
                stratum: Reference::Existing(source.clone()),
            },
        },
        budget,
    )
}

/// Count the source clone retained while its ordered descendants are copied.
fn copied_source_bytes(source: &crate::domain_model::Region) -> Result<u64, Fault> {
    use crate::solving::coefficients::storage::{add, product};

    let mut bytes = product(
        crate::graph::size(source.scope.len(), AT)?,
        crate::graph::size(std::mem::size_of::<Vec<AtomicSort>>(), AT)?,
    )?;
    for frame in &source.scope {
        bytes = add(
            bytes,
            product(
                crate::graph::size(frame.len(), AT)?,
                crate::graph::size(std::mem::size_of::<AtomicSort>(), AT)?,
            )?,
        )?;
        for sort in frame {
            let field = match sort {
                AtomicSort::Scalar(field) | AtomicSort::Matrix { field, .. } => Some(field),
                AtomicSort::Integer | AtomicSort::Boolean => None,
            };
            if let Some(Field::Named(name)) = field {
                bytes = add(bytes, crate::graph::size(name.len(), AT)?)?;
            }
            if let AtomicSort::Matrix { rows, columns, .. } = sort {
                for extent in [rows, columns] {
                    if let Extent::Parameter(name) = extent {
                        bytes = add(bytes, crate::graph::size(name.len(), AT)?)?;
                    }
                }
            }
        }
    }
    if let crate::domain_model::AmbientDomain::Real(name)
    | crate::domain_model::AmbientDomain::Integer(name)
    | crate::domain_model::AmbientDomain::Opaque(name) = &source.ambient
    {
        bytes = add(bytes, crate::graph::size(name.len(), AT)?)?;
    }
    if let RegionExpr::Meet(parts) | RegionExpr::Union(parts) = &source.expression {
        bytes = add(
            bytes,
            product(
                crate::graph::size(parts.len(), AT)?,
                crate::graph::size(std::mem::size_of::<LogicalId>(), AT)?,
            )?,
        )?;
    }
    Ok(bytes)
}

/// Copy a finite base predicate tree into the exact total coordinate product.
fn lift(
    cas: &mut Cas,
    root: LogicalId,
    ambient: &crate::domain_model::AmbientDomain,
    depth: u64,
    completed: &mut Map<(LogicalId, u64), Handle>,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    budget.work(1, AT)?;
    budget.check(BudgetKind::Depth, depth, AT)?;
    let key = (root, budget.limits().depth - depth);
    if let Some(result) = completed.get(&key, budget, AT)? {
        return Ok(result.clone());
    }
    let (source, source_bytes) =
        budget.with_retained_payload(completed.reserved_bytes(AT)?, AT, |budget| {
            let source = cas.state.region(root, budget)?;
            let bytes = copied_source_bytes(source)?;
            budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
            Ok::<_, Fault>((source.clone(), bytes))
        })?;
    let next = depth.saturating_add(1);
    let expression = match source.expression {
        RegionExpr::Ambient => RegionExpr::Ambient,
        RegionExpr::Empty => RegionExpr::Empty,
        RegionExpr::GuardTrue { base, predicate } => RegionExpr::GuardTrue {
            base: Reference::Existing(budget.with_retained_payload(
                source_bytes,
                AT,
                |budget| lift(cas, base, ambient, next, completed, budget),
            )?),
            predicate: Reference::Existing(cas.handle(predicate)),
        },
        RegionExpr::GuardFalse { base, predicate } => RegionExpr::GuardFalse {
            base: Reference::Existing(budget.with_retained_payload(
                source_bytes,
                AT,
                |budget| lift(cas, base, ambient, next, completed, budget),
            )?),
            predicate: Reference::Existing(cas.handle(predicate)),
        },
        RegionExpr::Meet(parts) => RegionExpr::Meet(lift_parts(
            cas,
            &parts,
            ambient,
            next,
            source_bytes,
            completed,
            budget,
        )?),
        RegionExpr::Union(parts) => RegionExpr::Union(lift_parts(
            cas,
            &parts,
            ambient,
            next,
            source_bytes,
            completed,
            budget,
        )?),
        RegionExpr::Difference { base, excluded } => RegionExpr::Difference {
            base: Reference::Existing(budget.with_retained_payload(
                source_bytes,
                AT,
                |budget| lift(cas, base, ambient, next, completed, budget),
            )?),
            excluded: Reference::Existing(budget.with_retained_payload(
                source_bytes,
                AT,
                |budget| lift(cas, excluded, ambient, next, completed, budget),
            )?),
        },
    };
    drop(source.ambient);
    let expression_bytes = match &expression {
        RegionExpr::Meet(parts) | RegionExpr::Union(parts) => {
            crate::solving::coefficients::storage::product(
                crate::graph::size(parts.len(), AT)?,
                crate::graph::size(std::mem::size_of::<Reference>(), AT)?,
            )?
        }
        _ => 0,
    };
    let retained = crate::solving::coefficients::storage::add(
        completed.reserved_bytes(AT)?,
        expression_bytes,
    )?;
    let result = budget.with_retained_payload(retained, AT, |budget| {
        admit(
            cas,
            &Draft::Region(RegionDraft {
                header: Reference::Existing(cas.handle(source.header)),
                scope: source.scope,
                ambient: ambient.clone(),
                expression,
            }),
            budget,
        )
    })?;
    completed.insert(key, result.clone(), budget, AT)?;
    Ok(result)
}

/// A region's finite child list shares the same depth and request ledger.
fn lift_parts(
    cas: &mut Cas,
    parts: &[LogicalId],
    ambient: &crate::domain_model::AmbientDomain,
    depth: u64,
    source_bytes: u64,
    completed: &mut Map<(LogicalId, u64), Handle>,
    budget: &mut Budget,
) -> Result<Vec<Reference>, Fault> {
    let retained =
        crate::solving::coefficients::storage::add(completed.reserved_bytes(AT)?, source_bytes)?;
    let mut result = budget.with_retained_payload(retained, AT, |budget| {
        crate::solving::coefficients::storage::vector(parts.len(), budget)
    })?;
    let result_bytes = crate::solving::coefficients::storage::product(
        crate::graph::size(parts.len(), AT)?,
        crate::graph::size(std::mem::size_of::<Reference>(), AT)?,
    )?;
    let retained = crate::solving::coefficients::storage::add(source_bytes, result_bytes)?;
    for part in parts {
        result.push(Reference::Existing(budget.with_retained_payload(
            retained,
            AT,
            |budget| lift(cas, *part, ambient, depth, completed, budget),
        )?));
    }
    Ok(result)
}

/// Change only reference representation when attaching the final explicit projection.
fn references(cas: &Cas, expression: &RegionExpr<LogicalId>) -> RegionExpr {
    let handle = |id| Reference::Existing(cas.handle(id));
    match expression {
        RegionExpr::Ambient => RegionExpr::Ambient,
        RegionExpr::Empty => RegionExpr::Empty,
        RegionExpr::GuardTrue { base, predicate } => RegionExpr::GuardTrue {
            base: handle(*base),
            predicate: handle(*predicate),
        },
        RegionExpr::GuardFalse { base, predicate } => RegionExpr::GuardFalse {
            base: handle(*base),
            predicate: handle(*predicate),
        },
        RegionExpr::Meet(parts) => RegionExpr::Meet(parts.iter().copied().map(handle).collect()),
        RegionExpr::Union(parts) => RegionExpr::Union(parts.iter().copied().map(handle).collect()),
        RegionExpr::Difference { base, excluded } => RegionExpr::Difference {
            base: handle(*base),
            excluded: handle(*excluded),
        },
    }
}

/// Native services share the request's one plan and both cumulative ledgers.
#[expect(
    clippy::too_many_arguments,
    reason = "the existing case plan and independent ledgers remain explicit"
)]
pub(crate) fn push(
    plan: &mut Plan<'_>,
    cas: &mut Cas,
    context: &Handle,
    rule: Primitive,
    conclusion: &Statement,
    supplied: &[Handle],
    generation: &mut Budget,
    checker: &mut Budget,
) -> Result<Handle, Fault> {
    let regions = regions(cas, conclusion, generation)?;
    let mut premises = crate::solving::coefficients::storage::copied(supplied, generation)?;
    for region in regions {
        let lift = pullback(cas, &region, generation)?;
        premises.push(plan.push(
            cas,
            context,
            Primitive::RegionConstruct,
            Statement::Subset {
                subset: region,
                superset: lift,
            },
            &[],
            Certificate::None,
            generation,
            checker,
        )?);
    }
    plan.push(
        cas,
        context,
        rule,
        conclusion.clone(),
        &premises,
        Certificate::None,
        generation,
        checker,
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::AmbientDomain;
    use crate::error::FaultKind;
    use crate::testing::common::TestResult;
    use crate::testing::sorts::{Fixture, admit as fixture_admit, reference};

    fn lift_diamond(limits: Limits) -> TestResult<(Cas, Result<Handle, Fault>, Budget)> {
        let mut fixture = Fixture::new()?;
        let family = fixture.family()?;
        let predicate = fixture_admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: crate::model::PredicateKind::Positive,
                arguments: vec![reference(&fixture.real)],
            },
        )?;
        let mut top = family.base_region;
        let ambient = AmbientDomain::Product {
            coordinates: family.parameters,
        };
        for _ in 0..10 {
            let mut guard = |truth| -> TestResult<Handle> {
                fixture_admit(
                    &mut fixture.cas,
                    Draft::Region(RegionDraft {
                        header: reference(&fixture.header),
                        scope: Vec::new(),
                        ambient: ambient.clone(),
                        expression: if truth {
                            RegionExpr::GuardTrue {
                                base: reference(&top),
                                predicate: reference(&predicate),
                            }
                        } else {
                            RegionExpr::GuardFalse {
                                base: reference(&top),
                                predicate: reference(&predicate),
                            }
                        },
                    }),
                )
            };
            let left = guard(true)?;
            let right = guard(false)?;
            top = fixture_admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: ambient.clone(),
                    expression: RegionExpr::Meet(vec![reference(&left), reference(&right)]),
                }),
            )?;
        }
        let mut budget = Budget::new(limits)?;
        let output = pullback_from(&mut fixture.cas, &family.region, &top, &mut budget);
        Ok((fixture.cas, output, budget))
    }

    /// Reused bases keep their first admitted identity and the two guard positions.
    #[test]
    fn lift_shared_diamond_order_and_work() -> TestResult {
        let (cas, output, budget) = lift_diamond(Limits {
            work: 33_151,
            ..Limits::default()
        })?;
        let output = output?;
        assert_eq!(budget.usage().work, 33_151);
        let region = cas
            .state
            .region(output.logical_id(), &mut Budget::new(Limits::default())?)?;
        let RegionExpr::Meet(parts) = &region.expression else {
            panic!("expected lifted meet");
        };
        assert_eq!(parts.len(), 2);
        let left = cas
            .state
            .region(parts[0], &mut Budget::new(Limits::default())?)?;
        let right = cas
            .state
            .region(parts[1], &mut Budget::new(Limits::default())?)?;
        let RegionExpr::GuardTrue {
            base: left_base, ..
        } = &left.expression
        else {
            panic!("expected first true guard");
        };
        let RegionExpr::GuardFalse {
            base: right_base, ..
        } = &right.expression
        else {
            panic!("expected second false guard");
        };
        assert_eq!(left_base, right_base);
        let (_, refusal, _) = lift_diamond(Limits {
            work: 33_150,
            ..Limits::default()
        })?;
        assert!(matches!(
            refusal.expect_err("one below exact Work").kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        let (_, accepted, _) = lift_diamond(Limits {
            work: 33_151,
            staged_payload_bytes: 40_225,
            ..Limits::default()
        })?;
        accepted?;
        let (_, refusal, _) = lift_diamond(Limits {
            work: 33_151,
            staged_payload_bytes: 40_224,
            ..Limits::default()
        })?;
        assert!(matches!(
            refusal.expect_err("one below exact staged ceiling").kind,
            FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes,
                ..
            }
        ));
        Ok(())
    }

    /// A deeper second occurrence still reaches its own Depth check.
    #[test]
    fn lift_shared_source_checks_remaining_depth() -> TestResult {
        for (depth, accepted) in [(3, false), (4, true)] {
            let mut fixture = Fixture::new()?;
            let family = fixture.family()?;
            let ambient = AmbientDomain::Product {
                coordinates: family.parameters,
            };
            let leaf = family.base_region;
            let shared = fixture_admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: ambient.clone(),
                    expression: RegionExpr::Meet(vec![reference(&leaf)]),
                }),
            )?;
            let longer = fixture_admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: ambient.clone(),
                    expression: RegionExpr::Meet(vec![reference(&shared)]),
                }),
            )?;
            let root = fixture_admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient,
                    expression: RegionExpr::Meet(vec![reference(&shared), reference(&longer)]),
                }),
            )?;
            let result = pullback_from(
                &mut fixture.cas,
                &family.region,
                &root,
                &mut Budget::new(Limits {
                    depth,
                    ..Limits::default()
                })?,
            );
            if accepted {
                result?;
            } else {
                assert!(matches!(
                    result.expect_err("deeper occurrence must refuse").kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Depth,
                        ..
                    }
                ));
            }
        }
        Ok(())
    }
}
