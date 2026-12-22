// SPDX-License-Identifier: AGPL-3.0-only
//! Checked Integer-cell fixture shared by cover and inventory controls.

use super::cover::{Edge, Form, Node};
use crate::budget::{Budget, Limits};
use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::graph::{Draft, Reference};
use crate::model::{AtomicSort, Declaration, Environment, Operator, PredicateKind, Sort};
use crate::proof_model::{ApplicationDraft, Certificate, Statement, VerifiedWitness};
use crate::rule::Primitive;
use crate::syntax::ExpressionDraft;
use crate::testing::common::TestResult;
use crate::testing::native::{admit, predicate};
use crate::{Cas, Handle, Rational};

fn budget() -> TestResult<Budget> {
    Ok(Budget::new(Limits::blind_cubic())?)
}

/// Proof-backed Integer cells and their original question ingredients.
pub(super) struct Fixture {
    pub(super) cas: Cas,
    pub(super) header: Handle,
    pub(super) context: Handle,
    pub(super) domain: Handle,
    pub(super) k: Handle,
    pub(super) range: Handle,
    pub(super) minus_one: Rational,
    pub(super) zero_expression: Handle,
    pub(super) foreign_expression: Handle,
    pub(super) negative_equality: Handle,
    pub(super) zero_equality: Handle,
    pub(super) nodes: [Node; 3],
    pub(super) bounds: VerifiedWitness,
    pub(super) cover: VerifiedWitness,
    pub(super) wide_bounds: VerifiedWitness,
    pub(super) subsets: Vec<VerifiedWitness>,
    pub(super) selector_certificate: Option<crate::region_check::SelectorPartition>,
}

/// Build a checked signed two-cell cover with both range authorities.
pub(super) fn fixture() -> TestResult<Fixture> {
    fixture_with_frame(&[], AmbientDomain::Integer("k".into()))
}

/// Build the same finite selector cover with source-coordinate declarations.
pub(super) fn source_frame_fixture() -> TestResult<Fixture> {
    fixture_with_frame(
        &[
            ("a", AtomicSort::Scalar(crate::model::Field::Real)),
            ("alpha", AtomicSort::Scalar(crate::model::Field::Real)),
            ("t", AtomicSort::Scalar(crate::model::Field::Real)),
            ("r", AtomicSort::Scalar(crate::model::Field::Real)),
            ("turn", AtomicSort::Integer),
        ],
        AmbientDomain::Assignments,
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs checked Integer cells and their separate proof authorities"
)]
fn fixture_with_frame(
    extras: &[(&str, AtomicSort)],
    ambient_domain: AmbientDomain,
) -> TestResult<Fixture> {
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let mut declarations = vec![
        Declaration {
            key: "k".into(),
            display_name: "k".into(),
            sort: Sort::Value(AtomicSort::Integer),
        },
        Declaration {
            key: "z".into(),
            display_name: "z".into(),
            sort: Sort::Value(AtomicSort::Integer),
        },
    ];
    declarations.extend(extras.iter().map(|(name, sort)| Declaration {
        key: (*name).into(),
        display_name: (*name).into(),
        sort: Sort::Value(sort.clone()),
    }));
    let header = admit(
        &mut cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations,
            ..Environment::default()
        })),
    )?;
    let ambient = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient_domain.clone(),
            expression: RegionExpr::Ambient,
        }),
    )?;
    let mut integer = |operator| {
        admit(
            &mut cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                sort: Sort::Value(AtomicSort::Integer),
                operator,
                binding: None,
                operands: Vec::new(),
            }),
        )
    };
    let k = integer(Operator::Free("k".into()))?;
    let z = integer(Operator::Free("z".into()))?;
    let minus_one = Rational::from_ratio(-1, 1, &mut budget()?)?;
    let zero = Rational::zero();
    let one = Rational::one();
    let two = Rational::from_ratio(2, 1, &mut budget()?)?;
    let low = integer(Operator::Rational(minus_one.clone()))?;
    let middle = integer(Operator::Rational(zero.clone()))?;
    let high = integer(Operator::Rational(one))?;
    let wide_high = integer(Operator::Rational(two))?;
    let range = predicate(
        &mut cas,
        &header,
        PredicateKind::IntegerRange,
        &[k.clone(), low.clone(), high],
    )?;
    let wide_range = predicate(
        &mut cas,
        &header,
        PredicateKind::IntegerRange,
        &[k.clone(), low.clone(), wide_high],
    )?;
    let negative_equality = predicate(&mut cas, &header, PredicateKind::Equal, &[k.clone(), low])?;
    let zero_equality = predicate(
        &mut cas,
        &header,
        PredicateKind::Equal,
        &[k.clone(), middle.clone()],
    )?;
    let zero_expression = admit(
        &mut cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::Equal),
            binding: None,
            operands: vec![
                Reference::Existing(k.clone()),
                Reference::Existing(middle.clone()),
            ],
        }),
    )?;
    let foreign_expression = admit(
        &mut cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::Equal),
            binding: None,
            operands: vec![Reference::Existing(z), Reference::Existing(middle)],
        }),
    )?;
    let relative = ambient_domain == AmbientDomain::Assignments;
    let range_domain = if relative {
        Some(admit(
            &mut cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: ambient_domain.clone(),
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(ambient.clone()),
                    predicate: Reference::Existing(range.clone()),
                },
            }),
        )?)
    } else {
        None
    };
    let cell_base = range_domain.as_ref().unwrap_or(&ambient).clone();
    let negative = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient_domain.clone(),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(cell_base.clone()),
                predicate: Reference::Existing(negative_equality.clone()),
            },
        }),
    )?;
    let zero_cell = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient_domain.clone(),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(cell_base),
                predicate: Reference::Existing(zero_equality.clone()),
            },
        }),
    )?;
    let domain = if let Some(domain) = range_domain {
        domain
    } else {
        admit(
            &mut cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: ambient_domain,
                expression: RegionExpr::Union(vec![
                    Reference::Existing(negative.clone()),
                    Reference::Existing(zero_cell.clone()),
                ]),
            }),
        )?
    };
    let context = admit(
        &mut cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let bound_statement = Statement::PredicateFact {
        region: domain.clone(),
        predicate: range.clone(),
    };
    let selector_certificate = crate::region_check::SelectorPartition {
        context: context.clone(),
        base: ambient,
        domain: domain.clone(),
        selector: k.clone(),
        lower: minus_one.clone(),
        upper: zero.clone(),
        cells: vec![negative.clone(), zero_cell.clone()],
    };
    let bound_certificate = if relative {
        Certificate::SelectorPartition(Box::new(selector_certificate.clone()))
    } else {
        Certificate::Region(crate::region_check::evidence(
            &mut cas,
            &bound_statement,
            &mut budget()?,
        )?)
    };
    let bounds = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: bound_statement,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: bound_certificate,
        }],
        &mut budget()?,
    )?;
    let wide_statement = Statement::PredicateFact {
        region: domain.clone(),
        predicate: wide_range,
    };
    let wide_bounds = if relative {
        bounds.clone()
    } else {
        let wide_certificate =
            crate::region_check::evidence(&mut cas, &wide_statement, &mut budget()?)?;
        cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: context.clone(),
                conclusion: wide_statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(wide_certificate),
            }],
            &mut budget()?,
        )?
    };
    let cover_statement = Statement::Cover {
        domain: domain.clone(),
        members: vec![negative.clone(), zero_cell.clone()],
    };
    let cover_certificate = if relative {
        Certificate::SelectorPartition(Box::new(selector_certificate.clone()))
    } else {
        Certificate::Region(crate::region_check::evidence(
            &mut cas,
            &cover_statement,
            &mut budget()?,
        )?)
    };
    let cover = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: cover_statement,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: cover_certificate,
        }],
        &mut budget()?,
    )?;
    let mut subsets = Vec::new();
    for cell in [&negative, &zero_cell] {
        let statement = Statement::Subset {
            subset: cell.clone(),
            superset: domain.clone(),
        };
        let certificate = if relative {
            Certificate::None
        } else {
            Certificate::Region(crate::region_check::evidence(
                &mut cas,
                &statement,
                &mut budget()?,
            )?)
        };
        subsets.push(cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: if relative {
                    Primitive::RegionConstruct
                } else {
                    Primitive::RegionDecide
                },
                context: context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            }],
            &mut budget()?,
        )?);
    }
    let nodes = [
        Node {
            domain: domain.clone(),
            binders: vec![k.clone()],
            constraints: Vec::new(),
            form: Form::IntegerCells {
                binder: k.clone(),
                lower: minus_one.clone(),
                upper: zero,
                bounds: 0,
                cover: 1,
                edges: vec![
                    Edge {
                        cell: negative.clone(),
                        target: 1,
                        within_parent: Some(3),
                        into_target: None,
                    },
                    Edge {
                        cell: zero_cell.clone(),
                        target: 2,
                        within_parent: Some(4),
                        into_target: None,
                    },
                ],
            },
        },
        Node {
            domain: negative,
            binders: vec![k.clone()],
            constraints: Vec::new(),
            form: Form::Future { child: 0 },
        },
        Node {
            domain: zero_cell,
            binders: vec![k.clone()],
            constraints: Vec::new(),
            form: Form::Future { child: 1 },
        },
    ];
    Ok(Fixture {
        cas,
        header,
        context,
        domain,
        k,
        range,
        minus_one,
        zero_expression,
        foreign_expression,
        negative_equality,
        zero_equality,
        nodes,
        bounds,
        cover,
        wide_bounds,
        subsets,
        selector_certificate: relative.then_some(selector_certificate),
    })
}

/// `test:unit:lc-future-union-source-frame-selector-cover`.
#[test]
fn source_frame_selector_cover_is_checked() -> TestResult {
    let frame = source_frame_fixture()?;
    assert_eq!(frame.nodes.len(), 3);
    assert_ne!(frame.header, frame.k);
    let bytes = frame.cover.bytes;
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let imported = receiver.inspect(&bytes, &mut budget()?)?;
    assert_eq!(imported.bytes, bytes);
    assert!(imported.is_unconditional());
    Ok(())
}

/// Build the same relative two-cell theorem over an independently chosen base.
fn relative_cover_on_base(frame: &mut Fixture, base: &Handle) -> TestResult<VerifiedWitness> {
    let region = |base: &Handle, predicate: &Handle| RegionDraft {
        header: Reference::Existing(frame.header.clone()),
        scope: Vec::new(),
        ambient: AmbientDomain::Assignments,
        expression: RegionExpr::GuardTrue {
            base: Reference::Existing(base.clone()),
            predicate: Reference::Existing(predicate.clone()),
        },
    };
    let domain = admit(&mut frame.cas, Draft::Region(region(base, &frame.range)))?;
    let negative = admit(
        &mut frame.cas,
        Draft::Region(region(&domain, &frame.negative_equality)),
    )?;
    let zero = admit(
        &mut frame.cas,
        Draft::Region(region(&domain, &frame.zero_equality)),
    )?;
    let context = admit(
        &mut frame.cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(frame.header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    Ok(frame.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: vec![negative.clone(), zero.clone()],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(
                crate::region_check::SelectorPartition {
                    context: context.clone(),
                    base: base.clone(),
                    domain,
                    selector: frame.k.clone(),
                    lower: frame.minus_one.clone(),
                    upper: Rational::zero(),
                    cells: vec![negative, zero],
                },
            )),
        }],
        &mut budget()?,
    )?)
}

/// `test:unit:lc-future-union-relative-selector-preserves-source-base`.
#[test]
fn relative_selector_keeps_repeated_source_and_empty_base() -> TestResult {
    let mut frame = source_frame_fixture()?;
    let real = Sort::Value(AtomicSort::Scalar(crate::model::Field::Real));
    let mut free = |name: &str| {
        admit(
            &mut frame.cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                sort: real.clone(),
                operator: Operator::Free(name.into()),
                binding: None,
                operands: Vec::new(),
            }),
        )
    };
    let a = free("a")?;
    let alpha = free("alpha")?;
    let mixed = predicate(
        &mut frame.cas,
        &frame.header,
        PredicateKind::Equal,
        &[a, alpha],
    )?;
    let ambient = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
    )?;
    let guarded = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(ambient),
                predicate: Reference::Existing(mixed.clone()),
            },
        }),
    )?;
    let repeated = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(guarded),
                predicate: Reference::Existing(mixed),
            },
        }),
    )?;
    let repeated_cover = relative_cover_on_base(&mut frame, &repeated)?;
    assert!(repeated_cover.is_unconditional());
    let empty = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Empty,
        }),
    )?;
    let empty_cover = relative_cover_on_base(&mut frame, &empty)?;
    assert!(empty_cover.is_unconditional());
    Ok(())
}

/// `test:unit:lc-future-union-relative-selector-singleton`.
#[test]
fn relative_selector_singleton_has_one_exact_cell() -> TestResult {
    let mut frame = source_frame_fixture()?;
    let mut setup = budget()?;
    let source = frame
        .cas
        .state
        .region(frame.cas.checked(&frame.domain, &mut setup)?, &mut setup)?;
    let RegionExpr::GuardTrue { base, .. } = source.expression else {
        return Err("source range".into());
    };
    let base = frame.cas.handle(base);
    let lower = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Integer),
            operator: Operator::Rational(frame.minus_one.clone()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let upper = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Integer),
            operator: Operator::Rational(Rational::zero()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let range = predicate(
        &mut frame.cas,
        &frame.header,
        PredicateKind::IntegerRange,
        &[frame.k.clone(), lower, upper],
    )?;
    let region = |base: &Handle, predicate: &Handle| RegionDraft {
        header: Reference::Existing(frame.header.clone()),
        scope: Vec::new(),
        ambient: AmbientDomain::Assignments,
        expression: RegionExpr::GuardTrue {
            base: Reference::Existing(base.clone()),
            predicate: Reference::Existing(predicate.clone()),
        },
    };
    let domain = admit(&mut frame.cas, Draft::Region(region(&base, &range)))?;
    let cell = admit(
        &mut frame.cas,
        Draft::Region(region(&domain, &frame.negative_equality)),
    )?;
    let context = admit(
        &mut frame.cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(frame.header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let witness = frame.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: vec![cell.clone()],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(
                crate::region_check::SelectorPartition {
                    context: context.clone(),
                    base,
                    domain,
                    selector: frame.k.clone(),
                    lower: frame.minus_one.clone(),
                    upper: frame.minus_one.clone(),
                    cells: vec![cell],
                },
            )),
        }],
        &mut budget()?,
    )?;
    assert!(witness.is_unconditional());
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let replayed = receiver.inspect(&witness.bytes, &mut budget()?)?;
    assert_eq!(replayed.bytes, witness.bytes);
    assert!(replayed.is_unconditional());
    Ok(())
}

/// `test:unit:lc-future-union-relative-selector-refusals`.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the relative partition fixture checks each resource and malformed claim independently"
)]
fn relative_selector_partition_refuses_changed_claims() -> TestResult {
    let frame = source_frame_fixture()?;
    let mut setup = budget()?;
    let domain = frame
        .cas
        .state
        .region(frame.cas.checked(&frame.domain, &mut setup)?, &mut setup)?;
    let RegionExpr::GuardTrue { base, .. } = domain.expression else {
        return Err("range guard".into());
    };
    let original = crate::region_check::SelectorPartition {
        context: frame.context.clone(),
        base: frame.cas.handle(base),
        domain: frame.domain.clone(),
        selector: frame.k.clone(),
        lower: frame.minus_one.clone(),
        upper: Rational::zero(),
        cells: frame.nodes[1..]
            .iter()
            .map(|node| node.domain.clone())
            .collect(),
    };
    let draft = |certificate: crate::region_check::SelectorPartition| ApplicationDraft {
        rule: Primitive::RegionDecide,
        context: frame.context.clone(),
        conclusion: Statement::Cover {
            domain: frame.domain.clone(),
            members: certificate.cells.clone(),
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::SelectorPartition(Box::new(certificate)),
    };
    let mut measured = budget()?;
    crate::region_check::selector_partition(
        &frame.cas,
        &draft(original.clone()),
        &[],
        &mut measured,
    )?;
    assert_eq!(measured.usage().work, 2_028);
    let mut exact_work = Limits::blind_cubic();
    exact_work.work = 2_028;
    crate::region_check::selector_partition(
        &frame.cas,
        &draft(original.clone()),
        &[],
        &mut Budget::new(exact_work)?,
    )?;
    let mut short_work = Limits::blind_cubic();
    short_work.work = 2_027;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &draft(original.clone()),
            &[],
            &mut Budget::new(short_work)?
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    let mut exact_bytes = Limits::blind_cubic();
    exact_bytes.staged_payload_bytes = 48;
    crate::region_check::selector_partition(
        &frame.cas,
        &draft(original.clone()),
        &[],
        &mut Budget::new(exact_bytes)?,
    )?;
    let mut short_bytes = Limits::blind_cubic();
    short_bytes.staged_payload_bytes = 47;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &draft(original.clone()),
            &[],
            &mut Budget::new(short_bytes)?
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ))
    );
    let mut short_cells = Limits::blind_cubic();
    short_cells.region_cells = 1;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &draft(original.clone()),
            &[],
            &mut Budget::new(short_cells)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::RegionCells,
                ..
            }
        ))
    );
    let mut changed = original.clone();
    changed.base = frame.domain.clone();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.upper = Rational::one();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.cells.reverse();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.cells.pop();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.cells[1] = changed.cells[0].clone();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed_claim = draft(original.clone());
    if let Statement::Cover { members, .. } = &mut changed_claim.conclusion {
        members[1] = members[0].clone();
    }
    assert!(
        crate::region_check::selector_partition(&frame.cas, &changed_claim, &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.context = frame.domain.clone();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original;
    changed.selector = frame.zero_expression;
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    Ok(())
}

/// Compose two checked source cells and physical child tails.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture binds two independent child rays to the checked finite selector cover"
)]
fn integer_cell_bridge_frame_is_checked() -> TestResult {
    use crate::enclosure::lc_affine_fibre::PiAffine;
    use crate::enclosure::lc_future_fibre_map::{
        Coordinates, ExpectedAttachment, ObservationCoordinates, check_pending_attachment,
        elaborate,
    };
    use crate::enclosure::lc_future_ray::future_ray_test_request;
    use crate::enclosure::lc_joint::Question;
    let mut frame = source_frame_fixture()?;
    let fact_draft = ApplicationDraft {
        rule: Primitive::RegionDecide,
        context: frame.context.clone(),
        conclusion: Statement::PredicateFact {
            region: frame.nodes[1].domain.clone(),
            predicate: frame.negative_equality.clone(),
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::SelectorPartition(Box::new(
            frame
                .selector_certificate
                .clone()
                .ok_or("selector certificate")?,
        )),
    };
    let mut fact_budget = budget()?;
    crate::region_check::selector_partition(&frame.cas, &fact_draft, &[], &mut fact_budget)
        .expect("selector cell predicate fact");
    assert_eq!(fact_budget.usage().work, 2_026);
    let mut short_fact = Limits::blind_cubic();
    short_fact.work = 2_025;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &fact_draft,
            &[],
            &mut Budget::new(short_fact)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    let mut free = |name: &str, sort: Sort| -> TestResult<Handle> {
        admit(
            &mut frame.cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                sort,
                operator: Operator::Free(name.into()),
                binding: None,
                operands: Vec::new(),
            }),
        )
    };
    let real = Sort::Value(AtomicSort::Scalar(crate::model::Field::Real));
    let coordinates = Coordinates {
        rate: free("a", real.clone())?,
        initial: free("alpha", real.clone())?,
        clock: None,
        offset: None,
        observations: vec![ObservationCoordinates {
            time: Some(free("t", real.clone())?),
            error: None,
            turn: free("turn", Sort::Value(AtomicSort::Integer))?,
        }],
    };
    let future = free("r", real)?;
    let child = future_ray_test_request(&frame.cas)?;
    let mut second = child.clone();
    second.branches[0].id = 1;
    let mut source_root = child.clone();
    source_root.branches.push(second.branches[0].clone());
    let source = &child.branches[0].source;
    let fibre = elaborate(
        &mut frame.cas,
        &frame.header,
        source,
        child.form,
        &coordinates,
        &future,
        &mut budget()?,
    )?;
    let constraints: Vec<_> = std::iter::once(fibre.rate_positive.clone())
        .chain(
            fibre
                .occurrences
                .iter()
                .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
        )
        .collect();
    let mut variables = fibre.coordinates.clone();
    variables.push(frame.k.clone());
    let question = Question {
        context: frame.context.clone(),
        variables,
        constraints: constraints.clone(),
        predicates: constraints,
        denominators: vec![fibre.coordinates[0].clone()],
        queries: vec![fibre.future_phase],
        solve_problem: None,
        solve_domain: None,
    };
    let roles = (0..fibre.coordinates.len())
        .map(u32::try_from)
        .collect::<Result<Vec<_>, _>>()?;
    let occurrences = (0..fibre.occurrences.len())
        .map(|index| Ok([u32::try_from(index * 2 + 1)?, u32::try_from(index * 2 + 2)?]))
        .collect::<Result<Vec<_>, std::num::TryFromIntError>>()?;
    let receipt = frame.cas.construct_lc_future_ray(&child, &mut budget()?)?;
    let checked =
        frame
            .cas
            .retain_checked_future_ray(receipt, &question.context, &mut budget()?)?;
    let start = PiAffine::rational(child.reference.clone());
    let expected = ExpectedAttachment {
        question: &question,
        cell: &frame.nodes[1].domain,
        sources: &source_root,
        coordinates: &coordinates,
        roles: &roles,
        occurrences: &occurrences,
        branch: [0, 0],
        future_time: &future,
        child: &child,
        checked: &checked,
        start: &start,
    };
    check_pending_attachment(&mut frame.cas, &expected, &mut budget()?)?;
    let first_forward = frame.cas.check_lc_future_fibre_map(
        &expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Forward,
        &[],
        &[],
        &mut budget()?,
    )?;
    let root = crate::enclosure::lc_future_fibre_map::domain::complete(
        &mut frame.cas,
        &question,
        &frame.nodes[1].domain,
        &mut budget()?,
    )?;
    let targets = crate::enclosure::lc_future_fibre_map::domain::true_guard_targets(
        &frame.cas,
        &frame.header,
        &root,
        &mut budget()?,
    )?;
    let nonzero = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::NonZero),
            binding: None,
            operands: vec![Reference::Existing(coordinates.rate.clone())],
        }),
    )?;
    let sources: Vec<_> = std::iter::once(fibre.rate_positive.clone())
        .chain(
            fibre
                .occurrences
                .iter()
                .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
        )
        .chain(std::iter::once(nonzero))
        .collect();
    let root_paths: Vec<_> = targets
        .iter()
        .map(|target| {
            let source = if target == &frame.negative_equality || target == &frame.range {
                0
            } else {
                u32::try_from(
                    sources
                        .iter()
                        .position(|item| item == target)
                        .ok_or("source")?,
                )?
            };
            Ok(
                crate::enclosure::lc_future_fibre_map::direction::OccurrencePath::identity_for_test(
                    source,
                ),
            )
        })
        .collect::<TestResult<_>>()?;
    let first_lift = frame.cas.check_lc_future_fibre_map(
        &expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Lifting,
        &[],
        &root_paths,
        &mut budget()?,
    )?;
    let wrong_paths: Vec<_> = targets
        .iter()
        .map(|target| {
            let source = if target == &frame.negative_equality || target == &frame.range {
                1
            } else {
                u32::try_from(
                    sources
                        .iter()
                        .position(|item| item == target)
                        .ok_or("source")?,
                )?
            };
            Ok(
                crate::enclosure::lc_future_fibre_map::direction::OccurrencePath::identity_for_test(
                    source,
                ),
            )
        })
        .collect::<TestResult<_>>()?;
    assert!(
        frame
            .cas
            .check_lc_future_fibre_map(
                &expected,
                crate::enclosure::lc_future_fibre_map::direction::Direction::Lifting,
                &[],
                &wrong_paths,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let second_receipt = frame.cas.construct_lc_future_ray(&second, &mut budget()?)?;
    let second_checked =
        frame
            .cas
            .retain_checked_future_ray(second_receipt, &question.context, &mut budget()?)?;
    let second_expected = ExpectedAttachment {
        cell: &frame.nodes[2].domain,
        branch: [1, 0],
        child: &second,
        checked: &second_checked,
        ..expected
    };
    let second_forward = frame.cas.check_lc_future_fibre_map(
        &second_expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Forward,
        &[],
        &[],
        &mut budget()?,
    )?;
    let second_root = crate::enclosure::lc_future_fibre_map::domain::complete(
        &mut frame.cas,
        &question,
        &frame.nodes[2].domain,
        &mut budget()?,
    )?;
    let second_targets = crate::enclosure::lc_future_fibre_map::domain::true_guard_targets(
        &frame.cas,
        &frame.header,
        &second_root,
        &mut budget()?,
    )?;
    let second_paths: Vec<_> = second_targets
        .iter()
        .map(|target| {
            let source = if target == &frame.zero_equality || target == &frame.range {
                0
            } else {
                u32::try_from(
                    sources
                        .iter()
                        .position(|item| item == target)
                        .ok_or("source")?,
                )?
            };
            Ok(
                crate::enclosure::lc_future_fibre_map::direction::OccurrencePath::identity_for_test(
                    source,
                ),
            )
        })
        .collect::<TestResult<_>>()?;
    let second_lift = frame.cas.check_lc_future_fibre_map(
        &second_expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Lifting,
        &[],
        &second_paths,
        &mut budget()?,
    )?;
    assert_ne!(second_forward.judgment(), second_lift.judgment());
    let mut selectors = Vec::new();
    for (cell, predicate) in [
        (&frame.nodes[1].domain, &frame.negative_equality),
        (&frame.nodes[2].domain, &frame.zero_equality),
    ] {
        let statement = Statement::PredicateFact {
            region: cell.clone(),
            predicate: predicate.clone(),
        };
        let certificate = Certificate::SelectorPartition(Box::new(
            frame
                .selector_certificate
                .clone()
                .ok_or("selector certificate")?,
        ));
        selectors.push(frame.cas.check_proof(
            &frame.context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: frame.context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            }],
            &mut budget()?,
        )?);
    }
    let selectors: [VerifiedWitness; 2] = selectors.try_into().map_err(|_| "selectors")?;
    let pi = match &child.branches[0].source {
        crate::enclosure::lc_future_ray::FutureRaySource::Timing(source, _) => {
            source.pi.clone().check(&mut budget()?)?
        }
        _ => return Err("expected timing source".into()),
    };
    let horizon_start = PiAffine::rational(Rational::from_ratio(10, 1, &mut budget()?)?);
    let horizon_end = PiAffine::rational(Rational::from_ratio(1001, 100, &mut budget()?)?);
    let foreign_value = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Scalar(crate::model::Field::Real)),
            operator: Operator::Rational(Rational::one()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let foreign_guard = predicate(
        &mut frame.cas,
        &frame.header,
        PredicateKind::Equal,
        &[coordinates.rate.clone(), foreign_value],
    )?;
    let foreign_cell = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(frame.nodes[1].domain.clone()),
                predicate: Reference::Existing(foreign_guard),
            },
        }),
    )?;
    let mut foreign_nodes = frame.nodes.clone();
    foreign_nodes[1].domain = foreign_cell;
    let original = super::cover::Original {
        question: &question,
        domain: &frame.domain,
        rest: None,
        child_count: 2,
    };
    assert!(
        super::inventory::check_selector_product(
            &frame.cas,
            &original,
            &foreign_nodes,
            &frame.k,
            &mut budget()?,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let children = [child, second];
    let receipts = [checked, second_checked];
    let forwards = [
        first_forward.judgment().clone(),
        second_forward.judgment().clone(),
    ];
    let lifts = [
        first_lift.judgment().clone(),
        second_lift.judgment().clone(),
    ];
    let mut composed_budget = budget()?;
    super::inventory::check_two_leaf_full_ray(
        &frame.cas,
        &frame,
        &question,
        &source_root,
        &children,
        &receipts,
        &forwards,
        &lifts,
        &selectors,
        &horizon_start,
        &horizon_end,
        &pi,
        &mut composed_budget,
    )?;
    assert_eq!(composed_budget.usage().work, 55_024_450);
    let mut one_below_limits = Limits::blind_cubic();
    one_below_limits.work = 55_024_449;
    assert!(
        super::inventory::check_two_leaf_full_ray(
            &frame.cas,
            &frame,
            &question,
            &source_root,
            &children,
            &receipts,
            &forwards,
            &lifts,
            &selectors,
            &horizon_start,
            &horizon_end,
            &pi,
            &mut Budget::new(one_below_limits)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    let dependencies: Vec<_> = forwards
        .iter()
        .map(|handle| (super::dependencies::Role::Forward, handle))
        .chain(
            lifts
                .iter()
                .map(|handle| (super::dependencies::Role::Lift, handle)),
        )
        .collect();
    let mut wire_budget = budget()?;
    let wire = super::dependencies::encode(&frame.cas, &dependencies, &mut wire_budget)?;
    super::dependencies::matches(&frame.cas, &wire, &dependencies, &mut wire_budget)?;
    assert_eq!(wire.len(), 66_165);
    assert_eq!(wire_budget.usage().work, 595_200);
    let mut exact_match_input = Limits::blind_cubic();
    exact_match_input.witness_bytes = 66_165;
    super::dependencies::matches(
        &frame.cas,
        &wire,
        &dependencies,
        &mut Budget::new(exact_match_input)?,
    )?;
    let mut one_below_match_input = Limits::blind_cubic();
    one_below_match_input.witness_bytes = 66_164;
    assert!(
        super::dependencies::matches(
            &frame.cas,
            &wire,
            &dependencies,
            &mut Budget::new(one_below_match_input)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::WitnessBytes,
                ..
            }
        ) && fault.location == super::AT)
    );
    let mut exact_wire_output = Limits::blind_cubic();
    exact_wire_output.witness_bytes = 66_165;
    assert_eq!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(exact_wire_output)?,
        )?,
        wire
    );
    let mut one_below_wire_output = Limits::blind_cubic();
    one_below_wire_output.witness_bytes = 66_164;
    assert!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(one_below_wire_output)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::WitnessBytes,
                ..
            }
        ) && fault.location == super::AT)
    );
    let mut one_below_wire_work = Limits::blind_cubic();
    one_below_wire_work.work = 595_199;
    let mut work_budget = Budget::new(one_below_wire_work)?;
    let same_wire = super::dependencies::encode(&frame.cas, &dependencies, &mut work_budget)?;
    assert_eq!(same_wire, wire);
    assert!(
        super::dependencies::matches(&frame.cas, &wire, &dependencies, &mut work_budget)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    let mut one_below_wire_bytes = Limits::blind_cubic();
    one_below_wire_bytes.staged_payload_bytes = 66_260;
    assert!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(one_below_wire_bytes)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ) && fault.location == super::AT)
    );
    let mut exact_wire_bytes = Limits::blind_cubic();
    exact_wire_bytes.staged_payload_bytes = 66_261;
    assert_eq!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(exact_wire_bytes)?,
        )?,
        wire
    );
    let mut reordered = dependencies.clone();
    reordered.swap(0, 1);
    assert!(
        super::dependencies::matches(&frame.cas, &wire, &reordered, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let role_start = wire.len() - dependencies.len() * 5;
    let mut wrong_role = wire.clone();
    wrong_role[role_start] = 2;
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_role, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut wrong_index = wire.clone();
    wrong_index[role_start + 1..role_start + 5].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_index, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let shared = [
        (super::dependencies::Role::Forward, &forwards[0]),
        (super::dependencies::Role::Lift, &forwards[0]),
    ];
    let shared_wire = super::dependencies::encode(&frame.cas, &shared, &mut budget()?)?;
    assert_eq!(&shared_wire[1..5], &1_u32.to_le_bytes());
    super::dependencies::matches(&frame.cas, &shared_wire, &shared, &mut budget()?)?;
    let distinct = [
        (super::dependencies::Role::Forward, &forwards[0]),
        (super::dependencies::Role::Forward, &forwards[1]),
        (super::dependencies::Role::Lift, &forwards[0]),
    ];
    let distinct_wire = super::dependencies::encode(&frame.cas, &distinct, &mut budget()?)?;
    let mut exact_match_stage = Limits::blind_cubic();
    exact_match_stage.staged_payload_bytes = 32;
    super::dependencies::matches(
        &frame.cas,
        &distinct_wire,
        &distinct,
        &mut Budget::new(exact_match_stage)?,
    )?;
    let mut short_match_stage = Limits::blind_cubic();
    short_match_stage.staged_payload_bytes = 31;
    assert!(
        super::dependencies::matches(
            &frame.cas,
            &distinct_wire,
            &distinct,
            &mut Budget::new(short_match_stage)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ))
    );
    let first_end = 9 + usize::try_from(u32::from_le_bytes(distinct_wire[5..9].try_into()?))?;
    let second_end = first_end
        + 4
        + usize::try_from(u32::from_le_bytes(
            distinct_wire[first_end..first_end + 4].try_into()?,
        ))?;
    let mut permuted = vec![distinct_wire[0]];
    permuted.extend_from_slice(&2_u32.to_le_bytes());
    permuted.extend_from_slice(&distinct_wire[first_end..second_end]);
    permuted.extend_from_slice(&distinct_wire[5..first_end]);
    permuted.extend_from_slice(&distinct_wire[second_end..]);
    let references = permuted.len() - distinct.len() * 5;
    permuted[references + 1..references + 5].copy_from_slice(&1_u32.to_le_bytes());
    permuted[references + 6..references + 10].copy_from_slice(&0_u32.to_le_bytes());
    permuted[references + 11..references + 15].copy_from_slice(&1_u32.to_le_bytes());
    assert!(
        super::dependencies::matches(&frame.cas, &permuted, &distinct, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let first_entry_end = 9 + usize::try_from(u32::from_le_bytes(wire[5..9].try_into()?))?;
    let mut duplicate_table = vec![wire[0]];
    duplicate_table.extend_from_slice(&2_u32.to_le_bytes());
    duplicate_table.extend_from_slice(&wire[5..first_entry_end]);
    duplicate_table.extend_from_slice(&wire[5..first_entry_end]);
    duplicate_table.extend_from_slice(&2_u32.to_le_bytes());
    duplicate_table.extend_from_slice(&[0, 0, 0, 0, 0, 1, 1, 0, 0, 0]);
    assert!(
        super::dependencies::matches(&frame.cas, &duplicate_table, &shared, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut wrong_kind = dependencies.clone();
    wrong_kind[0].1 = receipts[0].handle();
    assert!(
        super::dependencies::matches(&frame.cas, &wire, &wrong_kind, &mut budget()?).is_err_and(
            |fault| fault.kind == crate::FaultKind::Invalid(crate::InvalidCode::Reference)
        )
    );
    let mut wrong_version = wire.clone();
    wrong_version[0] += 1;
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_version, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut wrong_count = wire.clone();
    wrong_count[1] += 1;
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_count, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        super::dependencies::matches(
            &frame.cas,
            &wire[..wire.len() - 1],
            &dependencies,
            &mut budget()?
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut trailing = wire.clone();
    trailing.push(0);
    assert!(
        super::dependencies::matches(&frame.cas, &trailing, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    Ok(())
}
