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
    pub(super) context: Handle,
    pub(super) domain: Handle,
    pub(super) k: Handle,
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
}

#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs checked Integer cells and their separate proof authorities"
)]
/// Build a checked signed two-cell cover with both range authorities.
pub(super) fn fixture() -> TestResult<Fixture> {
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let header = admit(
        &mut cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations: vec![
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
            ],
            ..Environment::default()
        })),
    )?;
    let ambient = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Integer("k".into()),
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
    let negative = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Integer("k".into()),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(ambient.clone()),
                predicate: Reference::Existing(negative_equality.clone()),
            },
        }),
    )?;
    let zero_cell = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Integer("k".into()),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(ambient),
                predicate: Reference::Existing(zero_equality.clone()),
            },
        }),
    )?;
    let domain = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Integer("k".into()),
            expression: RegionExpr::Union(vec![
                Reference::Existing(negative.clone()),
                Reference::Existing(zero_cell.clone()),
            ]),
        }),
    )?;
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
        predicate: range,
    };
    let bound_certificate =
        crate::region_check::evidence(&mut cas, &bound_statement, &mut budget()?)?;
    let bounds = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: bound_statement,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::Region(bound_certificate),
        }],
        &mut budget()?,
    )?;
    let wide_statement = Statement::PredicateFact {
        region: domain.clone(),
        predicate: wide_range,
    };
    let wide_certificate =
        crate::region_check::evidence(&mut cas, &wide_statement, &mut budget()?)?;
    let wide_bounds = cas.check_proof(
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
    )?;
    let cover_statement = Statement::Cover {
        domain: domain.clone(),
        members: vec![negative.clone(), zero_cell.clone()],
    };
    let cover_certificate =
        crate::region_check::evidence(&mut cas, &cover_statement, &mut budget()?)?;
    let cover = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: cover_statement,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::Region(cover_certificate),
        }],
        &mut budget()?,
    )?;
    let mut subsets = Vec::new();
    for cell in [&negative, &zero_cell] {
        let statement = Statement::Subset {
            subset: cell.clone(),
            superset: domain.clone(),
        };
        let certificate = crate::region_check::evidence(&mut cas, &statement, &mut budget()?)?;
        subsets.push(cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(certificate),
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
        context,
        domain,
        k,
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
    })
}
