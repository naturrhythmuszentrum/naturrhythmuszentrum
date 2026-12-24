// SPDX-License-Identifier: AGPL-3.0-only
//! Public selector partition certificates.

use crate::testing::common::TestResult;
use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::SelectorPartition;
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::proof::{ApplicationDraft, Certificate, Primitive, Statement};
use nrz_cas::syntax::{
    AtomicSort, Declaration, Draft, Environment, ExpressionDraft, Operator, PredicateKind, Sort,
};
use nrz_cas::{Cas, Fault, Handle, Rational, Reference};

fn budget() -> Result<Budget, Fault> {
    Budget::new(Limits::blind_cubic())
}

fn admit(cas: &mut Cas, draft: Draft) -> TestResult<Handle> {
    Ok(cas.admit(&[draft], &mut budget()?)?.remove(0))
}

fn expression(
    cas: &mut Cas,
    header: &Handle,
    sort: Sort,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    admit(
        cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort,
            operator,
            binding: None,
            operands: operands.iter().cloned().map(Reference::Existing).collect(),
        }),
    )
}

fn region(cas: &mut Cas, header: &Handle, expression: RegionExpr) -> TestResult<Handle> {
    admit(
        cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression,
        }),
    )
}

/// ´test:integration:lc-future-union-public-selector-certificate´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "independent public partition proof graph"
)]
fn public_selector_partition_checks_complete_cover() -> TestResult {
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let header = admit(
        &mut cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations: vec![Declaration {
                key: "k".into(),
                display_name: "k".into(),
                sort: Sort::Value(AtomicSort::Integer),
            }],
            ..Environment::default()
        })),
    )?;
    let ambient = region(&mut cas, &header, RegionExpr::Ambient)?;
    let integer = Sort::Value(AtomicSort::Integer);
    let boolean = Sort::Value(AtomicSort::Boolean);
    let selector = expression(
        &mut cas,
        &header,
        integer.clone(),
        Operator::Free("k".into()),
        &[],
    )?;
    let zero = expression(
        &mut cas,
        &header,
        integer.clone(),
        Operator::Rational(Rational::zero()),
        &[],
    )?;
    let one = expression(
        &mut cas,
        &header,
        integer.clone(),
        Operator::Rational(Rational::one()),
        &[],
    )?;
    let two = expression(
        &mut cas,
        &header,
        integer,
        Operator::Rational(Rational::from_ratio(2, 1, &mut budget()?)?),
        &[],
    )?;
    let range = expression(
        &mut cas,
        &header,
        boolean.clone(),
        Operator::Predicate(PredicateKind::IntegerRange),
        &[selector.clone(), zero.clone(), two],
    )?;
    let equal_zero = expression(
        &mut cas,
        &header,
        boolean.clone(),
        Operator::Predicate(PredicateKind::Equal),
        &[selector.clone(), zero],
    )?;
    let equal_one = expression(
        &mut cas,
        &header,
        boolean,
        Operator::Predicate(PredicateKind::Equal),
        &[selector.clone(), one],
    )?;
    let domain = region(
        &mut cas,
        &header,
        RegionExpr::GuardTrue {
            base: Reference::Existing(ambient.clone()),
            predicate: Reference::Existing(range),
        },
    )?;
    let cell_zero = region(
        &mut cas,
        &header,
        RegionExpr::GuardTrue {
            base: Reference::Existing(domain.clone()),
            predicate: Reference::Existing(equal_zero),
        },
    )?;
    let cell_one = region(
        &mut cas,
        &header,
        RegionExpr::GuardTrue {
            base: Reference::Existing(domain.clone()),
            predicate: Reference::Existing(equal_one),
        },
    )?;
    let context = admit(
        &mut cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let partition = SelectorPartition {
        context: context.clone(),
        base: ambient,
        domain: domain.clone(),
        selector,
        lower: Rational::zero(),
        upper: Rational::one(),
        cells: vec![cell_zero.clone(), cell_one.clone()],
    };
    let mut short = partition.clone();
    short.cells.pop();
    let mut reversed = partition.clone();
    reversed.cells.reverse();
    let mut widened = partition.clone();
    widened.upper = Rational::from_ratio(2, 1, &mut budget()?)?;
    for altered in [short, reversed, widened] {
        assert!(matches!(
            cas.check_proof(
                &context,
                &[ApplicationDraft {
                    rule: Primitive::RegionDecide,
                    context: context.clone(),
                    conclusion: Statement::Cover {
                        domain: domain.clone(),
                        members: vec![cell_zero.clone(), cell_one.clone()],
                    },
                    premises: Vec::new(),
                    substitutions: Vec::new(),
                    certificate: Certificate::SelectorPartition(Box::new(altered)),
                }],
                &mut budget()?,
            ),
            Err(Fault {
                kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::Rule),
                ..
            })
        ));
    }
    let proof = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: Statement::Cover {
                domain,
                members: vec![cell_zero, cell_one],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(partition.clone())),
        }],
        &mut budget()?,
    )?;
    assert_eq!(&proof.judgment().context, &partition.context);
    Ok(())
}
