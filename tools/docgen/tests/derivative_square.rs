// SPDX-License-Identifier: AGPL-3.0-only
//! # Test index
//!
//! | Test | Area | Claim |
//! |------|------|-------|
//! | [`derivative_golden_cas_route`] | docgen | Original checked member derivatives and fresh replay match each retained CAS interval. |

use nrz_cas::domain::{
    AmbientDomain, AssumptionDraft, ContextDraft, HeaderDraft, RegionDraft, RegionExpr,
};
use nrz_cas::enclosure::{
    CoordinateBound, EnclosureCertificate, EnclosureGoal, EnclosureRequest, Interval,
    RefinementPolicy,
};
use nrz_cas::jacobians::SourceCoordinates;
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::syntax::{
    AtomicSort, Declaration, Draft, Environment, ExpressionDraft, Field, Operator, PredicateKind,
    Sort,
};
use nrz_cas::{Cas, Handle, Rational, Reference};
use nrz_docgen::golden;
use serde_json::{Value, json};

/// Errors remain visible to the test runner rather than becoming fixture success.
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Finite exact resources for producing and checking the retained intervals.
fn ledger() -> TestResult<Budget> {
    Ok(Budget::new(Limits {
        work: 2_000_000_000,
        literal_bytes: 4096,
        integer_exponent: 4096,
        arithmetic_steps: 50_000_000,
        ..Limits::default()
    })?)
}

/// Read the authored file through the same bounded public reader used by admission.
fn corpus() -> TestResult<golden::Payload> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../data/golden/scalar-derivatives.json");
    Ok(golden::read(
        std::fs::File::open(path)?,
        golden::Limits::default(),
        &mut ledger()?,
    )?)
}

/// Borrow one retained rational interval without interpreting its evidence.
fn bounds(values: &[Value]) -> TestResult<[&str; 2]> {
    Ok([
        values[0].as_str().ok_or("lower")?,
        values[1].as_str().ok_or("upper")?,
    ])
}

/// Construct the closed original member, then obtain its checked source derivative.
#[expect(
    clippy::too_many_lines,
    reason = "the fixture builds the complete checked original"
)]
fn original(
    fixed: bool,
    bounds: Option<[&str; 2]>,
    reciprocal: bool,
    foreign: bool,
) -> TestResult<(Cas, EnclosureRequest)> {
    let mut budget = ledger()?;
    let mut cas = Cas::new(budget.limits().clone())?;
    let real = Sort::Value(AtomicSort::Scalar(Field::Real));
    let environment = Environment {
        declarations: ["s", "p"]
            .into_iter()
            .map(|name| Declaration {
                key: name.into(),
                display_name: name.into(),
                sort: real.clone(),
            })
            .collect(),
        ..Environment::default()
    };
    let mut drafts = vec![
        Draft::Header(HeaderDraft::Core(environment)),
        Draft::Region(RegionDraft {
            header: Reference::Local(0),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
        Draft::Expression(ExpressionDraft {
            space: None,
            operator: Operator::Free("s".into()),
            sort: real.clone(),
            header: Reference::Local(0),
            scope: Vec::new(),
            binding: None,
            operands: Vec::new(),
        }),
        Draft::Expression(ExpressionDraft {
            space: None,
            operator: Operator::Free("p".into()),
            sort: real.clone(),
            header: Reference::Local(0),
            scope: Vec::new(),
            binding: None,
            operands: Vec::new(),
        }),
    ];
    let operand_index = if fixed { 3 } else { 2 };
    if reciprocal {
        drafts.push(Draft::Expression(ExpressionDraft {
            space: None,
            operator: Operator::Rational(Rational::one()),
            sort: real.clone(),
            header: Reference::Local(0),
            scope: Vec::new(),
            binding: None,
            operands: Vec::new(),
        }));
        drafts.push(Draft::Condition {
            header: Reference::Local(0),
            scope: Vec::new(),
            kind: PredicateKind::NonZero,
            arguments: vec![Reference::Local(operand_index)],
        });
    }
    let context_index = u32::try_from(drafts.len())?;
    drafts.push(Draft::Context(ContextDraft::Root {
        header: Reference::Local(0),
        admissible: Reference::Local(1),
        assumptions: if reciprocal {
            vec![AssumptionDraft {
                key: if foreign {
                    "foreign-nonzero"
                } else {
                    "operand-nonzero"
                }
                .into(),
                condition: Reference::Local(5),
            }]
        } else {
            Vec::new()
        },
    }));
    let target_index = drafts.len();
    drafts.push(Draft::Expression(ExpressionDraft {
        space: None,
        operator: if reciprocal {
            Operator::Div
        } else {
            Operator::IntegerPower(2)
        },
        sort: real.clone(),
        header: Reference::Local(0),
        scope: Vec::new(),
        binding: None,
        operands: if reciprocal {
            vec![Reference::Local(4), Reference::Local(operand_index)]
        } else {
            vec![Reference::Local(operand_index)]
        },
    }));
    if reciprocal {
        drafts.push(Draft::Expression(ExpressionDraft {
            space: None,
            operator: Operator::Derivative("s".into()),
            sort: real,
            header: Reference::Local(0),
            scope: Vec::new(),
            binding: None,
            operands: vec![Reference::Local(u32::try_from(target_index)?)],
        }));
    }
    let handles = cas.admit(&drafts, &mut budget)?;
    let target = if reciprocal {
        handles[target_index + 1].clone()
    } else {
        let key = cas.source_jacobian_key(
            &handles[context_index as usize],
            &handles[target_index],
            &SourceCoordinates {
                sources: vec!["s".into()],
                fixed: vec!["p".into()],
            },
            &mut budget,
        )?;
        let derivative = cas.source_jacobian(&key, &mut budget)?;
        let terms = cas.operands(derivative.matrix(), &mut budget)?;
        let [symbolic_target]: [Handle; 1] = terms.try_into().map_err(|_| "one derivative")?;
        symbolic_target
    };
    let coordinates = match bounds {
        Some([lower, upper]) => vec![CoordinateBound {
            coordinate: handles[if reciprocal && fixed { 3 } else { 2 }].clone(),
            interval: Interval::new(
                Rational::parse(lower, &mut budget)?,
                Rational::parse(upper, &mut budget)?,
                &mut budget,
            )?,
        }],
        None => Vec::new(),
    };
    Ok((
        cas,
        EnclosureRequest {
            target,
            context: handles[context_index as usize].clone(),
            coordinates,
            goal: EnclosureGoal::Width,
        },
    ))
}

/// Produce checked evidence even when the precision goal ends at `WidthLimit`,
/// then decode its certificate and replay against a fresh original graph.
/// # Panics
/// Panics only if replay changes the checked interval or its request identity.
fn reproduced(fixed: bool, bounds: Option<[&str; 2]>, reciprocal: bool) -> TestResult<Value> {
    let policy = RefinementPolicy {
        version: 1,
        precision: 4,
        grid_ceiling: 64,
        rounds: 2,
        reduction_ceiling: 16,
        term_ceiling: 64,
        checking_work: 50_000,
    };
    let (mut cas, request) = original(fixed, bounds, reciprocal, false)?;
    let report = cas.enclose(&request, policy, &mut ledger()?, &mut |_| false)?;
    let checked = report.checked.ok_or("checked derivative interval")?;
    assert_eq!(checked.request().target, request.target);
    assert_eq!(checked.request().context, request.context);
    let bytes = checked.certificate().to_bytes(&mut ledger()?)?;
    let certificate = EnclosureCertificate::from_bytes(&bytes, &mut ledger()?)?;
    let (mut fresh, expected) = original(fixed, bounds, reciprocal, false)?;
    let replay = fresh
        .check_enclosure(&expected, policy, &certificate, &mut ledger()?, &mut |_| {
            false
        })?
        .checked
        .ok_or("fresh replay")?;
    assert_eq!(replay.interval(), checked.interval());
    if reciprocal {
        let (mut foreign, changed) = original(fixed, bounds, true, true)?;
        assert!(
            foreign
                .check_enclosure(&changed, policy, &certificate, &mut ledger()?, &mut |_| {
                    false
                })
                .is_err()
        );
    }
    Ok(json!([
        checked.interval().lower().exact_string(&mut ledger()?)?,
        checked.interval().upper().exact_string(&mut ledger()?)?,
    ]))
}

/// Original checked member derivatives and fresh replay match each retained CAS interval.
/// # Panics
/// Panics only if a route interval, original request, or value refusal changes.
/// ´claim:docgen:derivative-golden-cas-route´
/// ´test:integration:derivative-golden-cas-route´
#[test]
fn derivative_golden_cas_route() -> TestResult {
    let payload = corpus()?;
    for row in payload.value()["entries"].as_array().ok_or("entries")? {
        let original_row = &row["original"];
        let fixed = original_row["operand"]["role"] == "fixed-parameter";
        let reciprocal = original_row["expression"]["operation"] == "reciprocal";
        let family = if reciprocal && fixed {
            &original_row["operand"]
        } else {
            &original_row["coordinate"]
        };
        let total = family["total"].as_array().ok_or("total")?;
        let nominal = family["nominal"].as_array().ok_or("nominal")?;
        if row["outcome"]["kind"] == "refusal" {
            if reciprocal {
                assert!(row["outcome"].get("range").is_none());
                continue;
            }
            assert_eq!(row["outcome"]["channel"], "value");
            let operand = Rational::parse(
                original_row["operand"]["total"][0]
                    .as_str()
                    .ok_or("maximum")?,
                &mut ledger()?,
            )?;
            let maximum = Rational::from_ratio((1_i64 << 53) - 1, 1, &mut ledger()?)?.mul(
                &Rational::from_ratio(2, 1, &mut ledger()?)?.pow(971, &mut ledger()?)?,
                &mut ledger()?,
            )?;
            let square = operand.mul(&operand, &mut ledger()?)?;
            assert!(square.compare(&maximum, &mut ledger()?)?.is_gt());
            assert!(row["outcome"].get("range").is_none());
            continue;
        }
        let total_bounds = bounds(total)?;
        let nominal_bounds = bounds(nominal)?;
        if reciprocal {
            let range = reproduced(fixed, Some(total_bounds), true)?;
            let low = reproduced(fixed, Some([total_bounds[0]; 2]), true)?;
            let high = reproduced(fixed, Some([total_bounds[1]; 2]), true)?;
            let nominal = reproduced(fixed, Some(nominal_bounds), true)?;
            let (infimum, supremum) = if !fixed && total_bounds[1].starts_with('-') {
                (high, low)
            } else {
                (low, high)
            };
            assert_eq!(range, row["outcome"]["range"]["routes"][0]["enclosure"]);
            assert_eq!(infimum, row["outcome"]["range"]["routes"][0]["infimum"]);
            assert_eq!(supremum, row["outcome"]["range"]["routes"][0]["supremum"]);
            assert_eq!(nominal, row["outcome"]["nominal"]["routes"][0]["interval"]);
            continue;
        }
        let range = reproduced(
            fixed,
            if fixed { None } else { Some(total_bounds) },
            reciprocal,
        )?;
        assert_eq!(range, row["outcome"]["range"]["routes"][0]["enclosure"]);
        let low = if fixed {
            None
        } else {
            Some([total_bounds[0]; 2])
        };
        assert_eq!(
            reproduced(fixed, low, reciprocal)?,
            row["outcome"]["range"]["routes"][0]["infimum"]
        );
        let high = if fixed {
            None
        } else {
            Some([total_bounds[1]; 2])
        };
        assert_eq!(
            reproduced(fixed, high, reciprocal)?,
            row["outcome"]["range"]["routes"][0]["supremum"]
        );
        assert_eq!(
            reproduced(
                fixed,
                if fixed { None } else { Some(nominal_bounds) },
                reciprocal
            )?,
            row["outcome"]["nominal"]["routes"][0]["interval"]
        );
    }
    Ok(())
}
