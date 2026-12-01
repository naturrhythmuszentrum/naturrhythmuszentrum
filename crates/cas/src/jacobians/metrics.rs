// SPDX-License-Identifier: AGPL-3.0-only
//! Independent proof-plan extraction measures checking and fresh replay per witness family.

use super::{SourceCoordinates, SourceJacobian};
use crate::budget::{Budget, Limits};
use crate::domain::{
    AmbientDomain, AssumptionDraft, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
};
use crate::graph::{Cas, Draft, Handle, LogicalId, Reference};
use crate::model::{AtomicSort, Declaration, Environment, Field, Operator, PredicateKind, Sort};
use crate::proof_model::{ApplicationDraft, VerifiedWitness};
use std::collections::BTreeMap;

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;
type Measurement = ([u64; 3], Vec<(String, u64)>);

fn limits() -> Limits {
    Limits {
        work: 100_000_000,
        replay_work: 100_000_000,
        ..Limits::default()
    }
}

fn ledger() -> TestResult<Budget> {
    Ok(Budget::new(limits())?)
}

fn admit(cas: &mut Cas, draft: Draft) -> TestResult<Handle> {
    cas.admit(&[draft], &mut ledger()?)?
        .pop()
        .ok_or_else(|| "measurement fixture".into())
}

fn declaration_header(cas: &mut Cas) -> TestResult<Handle> {
    let declarations = ["L", "C", "x", "y"]
        .into_iter()
        .map(|key| Declaration {
            key: key.into(),
            display_name: key.into(),
            sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
        })
        .collect();
    admit(
        cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations,
            ..Environment::default()
        })),
    )
}

/// Selected validation and embedding ignore unrelated target declarations.
/// ´test:unit:selected-declaration-preflight-request-local-work´
#[test]
fn selected_declaration_preflight_request_local_work() -> TestResult {
    let mut whole = Vec::new();
    for extra in [1, 24] {
        let mut cas = Cas::new(limits())?;
        let base = admit(
            &mut cas,
            Draft::Header(HeaderDraft::Core(Environment {
                declarations: [
                    Declaration {
                        key: "x".into(),
                        display_name: "x".into(),
                        sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    },
                    Declaration {
                        key: "wrong".into(),
                        display_name: "wrong".into(),
                        sort: Sort::Value(AtomicSort::Boolean),
                    },
                ]
                .into(),
                ..Environment::default()
            })),
        )?;
        let declarations = (0..extra)
            .map(|index| Declaration {
                key: format!("z{index}"),
                display_name: format!("z{index}"),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            })
            .collect();
        let target = admit(
            &mut cas,
            Draft::Header(HeaderDraft::Extend {
                parent: Reference::Existing(base.clone()),
                declarations,
                spaces: Vec::new(),
            }),
        )?;
        let context = fixture_context(&mut cas, &target, false)?;
        check_selected_request_validation(&cas, &base, &target, &context)?;
        check_selected_coordinate_and_replacement(&mut cas, &target)?;
        whole.push(check_whole_preflight(&mut cas, &target, &context)?);
    }
    assert_eq!(whole[0], whole[1]);
    Ok(())
}

fn check_whole_preflight(
    cas: &mut Cas,
    header: &Handle,
    context: &Handle,
) -> TestResult<(u64, u64)> {
    let original = crate::parser::parse_original(cas, "input", "x", header, &mut ledger()?)?;
    let task = crate::task::Task::Jacobian(vec!["x".into()]);
    let mut request = ledger()?;
    crate::request_model::validate(
        &cas.state,
        &task,
        context.logical_id(),
        &[original.root.logical_id()],
        &limits(),
        &mut request,
    )?;
    let request_work = request.usage().work;
    let mut one_below = Budget::new(Limits {
        work: request_work - 1,
        ..limits()
    })?;
    assert!(matches!(
        crate::request_model::validate(
            &cas.state,
            &task,
            context.logical_id(),
            &[original.root.logical_id()],
            &limits(),
            &mut one_below,
        ),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));

    let expression_id = scalar(cas, header, Operator::Free("x".into()), &[])?;
    let expression = cas.handle(expression_id);
    let step = crate::scalar_model::ProofStep {
        primitive: crate::rule::Primitive::Reflexivity,
        relation: crate::scalar_model::Relation::EqualOnDomain,
        left: expression.clone(),
        right: expression,
        premises: Vec::new(),
        path: Vec::new(),
        substitutions: Vec::new(),
        certificate: None,
    };
    let mut proof = ledger()?;
    crate::proof_check::preflight_step(cas, context.logical_id(), &step, &mut proof)?;
    let proof_work = proof.usage().work;
    let mut one_below = Budget::new(Limits {
        work: proof_work - 1,
        ..limits()
    })?;
    assert!(matches!(
        crate::proof_check::preflight_step(cas, context.logical_id(), &step, &mut one_below),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    Ok((request_work, proof_work))
}

fn check_selected_request_validation(
    cas: &Cas,
    base: &Handle,
    target: &Handle,
    context: &Handle,
) -> TestResult {
    let mut exact = Budget::new(Limits {
        work: 2,
        ..limits()
    })?;
    crate::derivative_check::variable(&cas.state, context.logical_id(), "x", &mut exact)?;
    assert_eq!(exact.usage().work, 2);
    let mut one_below = Budget::new(Limits {
        work: 1,
        ..limits()
    })?;
    assert!(matches!(
        crate::derivative_check::variable(&cas.state, context.logical_id(), "x", &mut one_below),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    for key in ["wrong", "missing"] {
        let fault = crate::derivative_check::variable(
            &cas.state,
            context.logical_id(),
            key,
            &mut ledger()?,
        )
        .expect_err("unselected or wrong-sort variable");
        assert!(matches!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedFragment)
        ));
    }
    let mut ancestry = Budget::new(Limits {
        work: 2,
        ..limits()
    })?;
    assert!(crate::header::embeds(
        &cas.state,
        base.logical_id(),
        target.logical_id(),
        &mut ancestry,
    )?);
    assert_eq!(ancestry.usage().work, 2);

    let selected = cas.state.context(context.logical_id(), &mut ledger()?)?;
    let mut request = Budget::new(Limits {
        work: 2,
        ..limits()
    })?;
    crate::request_model::validate_variables(
        selected,
        &crate::model::Operation::Jacobian(vec!["x".into()]),
        1,
        &mut request,
    )?;
    assert_eq!(request.usage().work, 2);
    let mut one_below = Budget::new(Limits {
        work: 1,
        ..limits()
    })?;
    assert!(matches!(
        crate::request_model::validate_variables(
            selected,
            &crate::model::Operation::Jacobian(vec!["x".into()]),
            1,
            &mut one_below,
        ),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    let mut duplicate = ledger()?;
    let duplicate_fault = crate::request_model::validate_variables(
        selected,
        &crate::model::Operation::Jacobian(vec!["x".into(), "x".into()]),
        1,
        &mut duplicate,
    )
    .expect_err("duplicate request variable");
    assert!(matches!(
        duplicate_fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::Scope)
    ));
    assert_eq!(duplicate.usage().work, 4);

    Ok(())
}

fn check_selected_coordinate_and_replacement(cas: &mut Cas, target: &Handle) -> TestResult {
    let product = crate::solving::CoordinateSpaceData {
        scalar_spaces: vec![None],
        header: target.clone(),
        coordinates: vec![crate::solving::Coordinate {
            key: "x".into(),
            field: Field::Real,
            role: crate::solving::CoordinateRole::Unknown,
        }],
    };
    let mut coordinates = Budget::new(Limits {
        work: 2,
        ..limits()
    })?;
    crate::solving::graph::check_coordinates(&cas.state, &product, &mut coordinates)?;
    assert_eq!(coordinates.usage().work, 2);
    let mut one_below = Budget::new(Limits {
        work: 1,
        ..limits()
    })?;
    assert!(matches!(
        crate::solving::graph::check_coordinates(&cas.state, &product, &mut one_below),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    let mut repeated_product = product.clone();
    repeated_product
        .coordinates
        .push(product.coordinates[0].clone());
    repeated_product.scalar_spaces.push(None);
    let mut duplicate = ledger()?;
    let duplicate_fault =
        crate::solving::graph::check_coordinates(&cas.state, &repeated_product, &mut duplicate)
            .expect_err("duplicate coordinate");
    assert!(matches!(
        duplicate_fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::Sort)
    ));
    assert_eq!(duplicate.usage().work, 4);

    let root_id = scalar(cas, target, Operator::Free("x".into()), &[])?;
    let root = cas.handle(root_id);
    let substitution = crate::substitution::Substitution {
        key: "x".into(),
        replacement: root.clone(),
    };
    let mut measured = ledger()?;
    let mut workspace = 0;
    cas.free_replacements(
        root.logical_id(),
        std::slice::from_ref(&substitution),
        &mut workspace,
        &mut measured,
    )?;
    let free_work = measured.usage().work;
    assert_eq!(free_work, 1_624);
    let mut exact = Budget::new(Limits {
        work: free_work,
        ..limits()
    })?;
    let mut workspace = 0;
    cas.free_replacements(
        root.logical_id(),
        std::slice::from_ref(&substitution),
        &mut workspace,
        &mut exact,
    )?;
    let mut one_below = Budget::new(Limits {
        work: free_work - 1,
        ..limits()
    })?;
    let mut workspace = 0;
    assert!(matches!(
        cas.free_replacements(
            root.logical_id(),
            std::slice::from_ref(&substitution),
            &mut workspace,
            &mut one_below,
        ),
        Err(crate::Fault {
            kind: crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    Ok(())
}

fn scalar(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    operands: &[LogicalId],
) -> TestResult<LogicalId> {
    Ok(cas.generated(
        header.logical_id(),
        operator,
        Sort::Value(AtomicSort::Scalar(Field::Real)),
        operands,
        &mut ledger()?,
    )?)
}

fn fixture_context(cas: &mut Cas, header: &Handle, positive: bool) -> TestResult<Handle> {
    let region = admit(
        cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
    )?;
    let mut assumptions = Vec::new();
    if positive {
        for key in ["L", "C"] {
            let term = scalar(cas, header, Operator::Free(key.into()), &[])?;
            let condition = admit(
                cas,
                Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind: PredicateKind::Positive,
                    arguments: vec![Reference::Existing(cas.handle(term))],
                },
            )?;
            assumptions.push(AssumptionDraft {
                key: key.into(),
                condition: Reference::Existing(condition),
            });
        }
    }
    admit(
        cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header.clone()),
            admissible: Reference::Existing(region),
            assumptions,
        }),
    )
}

fn matrix(cas: &mut Cas, context: &Handle, values: &[&str]) -> TestResult<Handle> {
    let mut budget = crate::testing::common::default_budget()?;
    let header = cas.context_header(context, &mut budget)?;
    let mut entries = Vec::new();
    for text in values {
        let value = crate::Rational::parse(text, &mut ledger()?)?;
        entries.push(scalar(cas, &header, Operator::Rational(value), &[])?);
    }
    Ok(cas.jacobian_rectangle(context, 2, 2, &entries, &mut ledger()?)?)
}

fn lc(cas: &mut Cas, context: &Handle) -> TestResult<Handle> {
    let mut budget = crate::testing::common::default_budget()?;
    let header = cas.context_header(context, &mut budget)?;
    let zero = scalar(
        cas,
        &header,
        Operator::Rational(crate::Rational::zero()),
        &[],
    )?;
    let one = scalar(
        cas,
        &header,
        Operator::Rational(crate::Rational::one()),
        &[],
    )?;
    let inductance = scalar(cas, &header, Operator::Free("L".into()), &[])?;
    let capacitance = scalar(cas, &header, Operator::Free("C".into()), &[])?;
    let upper = scalar(cas, &header, Operator::Div, &[one, capacitance])?;
    let reciprocal = scalar(cas, &header, Operator::Div, &[one, inductance])?;
    let lower = scalar(cas, &header, Operator::Neg, &[reciprocal])?;
    let physical =
        cas.jacobian_rectangle(context, 2, 2, &[zero, upper, lower, zero], &mut ledger()?)?;
    let state = matrix(cas, context, &["5", "0", "0", "1/10"])?;
    let inverse = matrix(cas, context, &["1/5", "0", "0", "10"])?;
    let time = matrix(cas, context, &["1/2000", "0", "0", "1/2000"])?;
    let right = product(cas, &physical, &state)?;
    let similar = product(cas, &inverse, &right)?;
    product(cas, &time, &similar)
}

fn product(cas: &mut Cas, left: &Handle, right: &Handle) -> TestResult<Handle> {
    let mut budget = crate::testing::common::default_budget()?;
    let header = cas.state.expression(left.logical_id(), &mut budget)?.header;
    let sort = cas
        .state
        .expression(left.logical_id(), &mut budget)?
        .sort
        .clone();
    let id = cas.generated(
        header,
        Operator::MatrixMultiply,
        sort,
        &[left.logical_id(), right.logical_id()],
        &mut ledger()?,
    )?;
    Ok(cas.handle(id))
}

pub(super) fn fixture(matrix: bool) -> TestResult<(Cas, SourceJacobian)> {
    let mut cas = Cas::new(limits())?;
    let header = declaration_header(&mut cas)?;
    let context = fixture_context(&mut cas, &header, matrix)?;
    let original = if matrix {
        lc(&mut cas, &context)?
    } else {
        let x = scalar(&mut cas, &header, Operator::Free("x".into()), &[])?;
        let y = scalar(&mut cas, &header, Operator::Free("y".into()), &[])?;
        let value = scalar(&mut cas, &header, Operator::Mul, &[x, y])?;
        cas.handle(value)
    };
    let sources = if matrix {
        vec!["L".into(), "C".into()]
    } else {
        vec!["x".into(), "y".into()]
    };
    let key = cas.source_jacobian_key(
        &context,
        &original,
        &SourceCoordinates {
            sources,
            fixed: Vec::new(),
        },
        &mut ledger()?,
    )?;
    let derivative = cas.source_jacobian(&key, &mut ledger()?)?;
    Ok((cas, derivative))
}

fn composition(cas: &mut Cas, original: &SourceJacobian) -> TestResult<super::ComposedJacobian> {
    let mut budget = crate::testing::common::default_budget()?;
    let context = &original.key.context;
    let header = cas.context_header(context, &mut budget)?;
    let mut values = Vec::new();
    for text in ["2", "3", "5", "7", "11", "13"] {
        let value = crate::Rational::parse(text, &mut ledger()?)?;
        let id = scalar(cas, &header, Operator::Rational(value), &[])?;
        values.push(cas.handle(id));
    }
    let map = cas.exact_reading_map(context, (2, 2), &values[..4], &values[4..], &mut ledger()?)?;
    let readings = super::JacobianReadings {
        variables: vec!["x".into(), "y".into()],
        map,
    };
    let coordinates = SourceCoordinates {
        sources: vec!["L".into(), "C".into()],
        fixed: Vec::new(),
    };
    Ok(cas.compose_reading_jacobian(
        context,
        original.key.original(),
        &coordinates,
        &readings,
        &mut ledger()?,
    )?)
}

fn proposals(cas: &Cas, witness: &VerifiedWitness) -> TestResult<Vec<ApplicationDraft>> {
    let mut positions = BTreeMap::new();
    let mut pending = vec![(witness.proof().logical_id(), false)];
    let mut result = Vec::new();
    while let Some((id, ready)) = pending.pop() {
        if positions.contains_key(&id) {
            continue;
        }
        let application = crate::proof_view::application(cas, id, &mut ledger()?)?;
        if !ready {
            pending.push((id, true));
            pending.extend(
                application
                    .premises
                    .iter()
                    .rev()
                    .map(|child| (*child, false)),
            );
            continue;
        }
        let mut premises = Vec::new();
        for premise in application.premises {
            premises.push(*positions.get(&premise).ok_or("earlier proof")?);
        }
        positions.insert(id, u32::try_from(result.len())?);
        result.push(ApplicationDraft {
            rule: application.rule,
            context: application.judgment.context,
            conclusion: application.judgment.statement,
            premises,
            substitutions: application.substitutions,
            certificate: application.certificate,
        });
    }
    Ok(result)
}

fn measured(cas: &mut Cas, witness: &VerifiedWitness) -> TestResult<Measurement> {
    let steps = proposals(cas, witness)?;
    let mut counts = BTreeMap::new();
    for step in &steps {
        *counts.entry(format!("{:?}", step.rule)).or_insert(0) += 1;
    }
    let mut proof = ledger()?;
    cas.check_proof(&witness.judgment().context, &steps, &mut proof)?;
    let mut replay = ledger()?;
    cas.replay_jacobian_fact(witness, &mut replay)?;
    Ok((
        [
            proof.usage().work,
            replay.usage().work,
            u64::try_from(witness.bytes.len())?,
        ],
        counts.into_iter().collect(),
    ))
}

fn expected_rules(index: usize) -> Vec<(String, u64)> {
    let entries: &[(&str, u64)] = match index {
        0 => &[
            ("DerivativeTransport", 2),
            ("DifferentiateProduct", 2),
            ("DifferentiateVariable", 4),
            ("Jacobian", 1),
            ("RationalIdentity", 2),
        ],
        1 => &[
            ("DerivativeTransport", 4),
            ("DifferentiateConstant", 6),
            ("DifferentiateQuotient", 4),
            ("DifferentiateVariable", 4),
            ("Jacobian", 1),
            ("RationalIdentity", 4),
        ],
        3 => &[
            ("DerivativeTransport", 18),
            ("DifferentiateAdd", 8),
            ("DifferentiateConstant", 12),
            ("DifferentiateProduct", 10),
            ("DifferentiateVariable", 4),
            ("Jacobian", 1),
            ("RationalIdentity", 17),
        ],
        _ => &[("Jets", 1)],
    };
    entries
        .iter()
        .map(|(name, count)| ((*name).into(), *count))
        .collect()
}

fn expected_measurements() -> Vec<Measurement> {
    let costs = [
        [146_937, 296_459, 1_733],
        [472_138, 910_947, 3_494],
        [242_557, 455_837, 1_801],
        [1_307_086, 2_592_651, 8_042],
        [47_429, 134_002, 828],
        [262_425, 529_854, 2_137],
    ];
    costs
        .into_iter()
        .enumerate()
        .map(|(index, cost)| (cost, expected_rules(index)))
        .collect()
}

/// Every retained witness has separately measured kernel checking, fresh replay and per-rule counts.
/// ´test:unit:source-jacobian-proof-and-replay-measurements´
#[test]
fn source_jacobian_proof_and_replay_measurements() -> TestResult {
    let (mut scalar_store, first) = fixture(false)?;
    let (mut matrix_store, second) = fixture(true)?;
    let composed = composition(&mut scalar_store, &first)?;
    let rows = vec![
        measured(&mut scalar_store, first.witness())?,
        measured(&mut matrix_store, second.witness())?,
        measured(
            &mut matrix_store,
            second.representation().ok_or("matrix representation")?,
        )?,
        measured(&mut scalar_store, composed.direct().witness())?,
        measured(&mut scalar_store, composed.map_representation())?,
        measured(&mut scalar_store, composed.equality())?,
    ];
    assert_eq!(rows, expected_measurements());
    Ok(())
}
