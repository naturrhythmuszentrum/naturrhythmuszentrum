// SPDX-License-Identifier: AGPL-3.0-only
//! # Test index
//!
//! | Test | Area | Claim |
//! |------|------|-------|
//! | [`derivative_golden_corpus_admission`] | docgen | Six authored rows pass bounded admission without a checker allowance change. |
//! | [`derivative_golden_cas_route`] | docgen | Original checked Square derivatives and fresh replay match each retained CAS interval. |

use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::{
    CoordinateBound, EnclosureCertificate, EnclosureGoal, EnclosureRequest, Interval,
    RefinementPolicy,
};
use nrz_cas::jacobians::SourceCoordinates;
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::syntax::{
    AtomicSort, Declaration, Draft, Environment, ExpressionDraft, Field, Operator, Sort,
};
use nrz_cas::{Cas, Handle, Rational, Reference};
use nrz_docgen::golden::{self, PayloadFormat};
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

/// Construct one original IntegerPower(2), then obtain its checked source derivative.
fn original(fixed: bool, bounds: Option<[&str; 2]>) -> TestResult<(Cas, EnclosureRequest)> {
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
    let drafts = [
        Draft::Header(HeaderDraft::Core(environment)),
        Draft::Region(RegionDraft {
            header: Reference::Local(0),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
        Draft::Context(ContextDraft::Root {
            header: Reference::Local(0),
            admissible: Reference::Local(1),
            assumptions: Vec::new(),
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
        Draft::Expression(ExpressionDraft {
            space: None,
            operator: Operator::IntegerPower(2),
            sort: real,
            header: Reference::Local(0),
            scope: Vec::new(),
            binding: None,
            operands: vec![Reference::Local(if fixed { 4 } else { 3 })],
        }),
    ];
    let handles: [Handle; 6] = cas
        .admit(&drafts, &mut budget)?
        .try_into()
        .map_err(|_| "original handles")?;
    let key = cas.source_jacobian_key(
        &handles[2],
        &handles[5],
        &SourceCoordinates {
            sources: vec!["s".into()],
            fixed: vec!["p".into()],
        },
        &mut budget,
    )?;
    let derivative = cas.source_jacobian(&key, &mut budget)?;
    let terms = cas.operands(derivative.matrix(), &mut budget)?;
    let [target]: [Handle; 1] = terms.try_into().map_err(|_| "one derivative")?;
    let coordinates = match bounds {
        Some([lower, upper]) => vec![CoordinateBound {
            coordinate: handles[3].clone(),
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
            context: handles[2].clone(),
            coordinates,
            goal: EnclosureGoal::Width,
        },
    ))
}

/// Produce checked evidence even when the precision goal ends at `WidthLimit`,
/// then decode its certificate and replay against a fresh original graph.
/// # Panics
/// Panics only if replay changes the checked interval or its request identity.
fn reproduced(fixed: bool, bounds: Option<[&str; 2]>) -> TestResult<Value> {
    let policy = RefinementPolicy {
        version: 1,
        precision: 4,
        grid_ceiling: 64,
        rounds: 2,
        reduction_ceiling: 16,
        term_ceiling: 64,
        checking_work: 50_000,
    };
    let (mut cas, request) = original(fixed, bounds)?;
    let report = cas.enclose(&request, policy, &mut ledger()?, &mut |_| false)?;
    let checked = report.checked.ok_or("checked derivative interval")?;
    assert_eq!(checked.request().target, request.target);
    assert_eq!(checked.request().context, request.context);
    let bytes = checked.certificate().to_bytes(&mut ledger()?)?;
    let certificate = EnclosureCertificate::from_bytes(&bytes, &mut ledger()?)?;
    let (mut fresh, expected) = original(fixed, bounds)?;
    let replay = fresh
        .check_enclosure(&expected, policy, &certificate, &mut ledger()?, &mut |_| {
            false
        })?
        .checked
        .ok_or("fresh replay")?;
    assert_eq!(replay.interval(), checked.interval());
    Ok(json!([
        checked.interval().lower().exact_string(&mut ledger()?)?,
        checked.interval().upper().exact_string(&mut ledger()?)?,
    ]))
}

/// Six authored rows pass bounded admission without a checker allowance change.
/// # Panics
/// Panics only if the authored file has a different identity or row count.
/// ´claim:docgen:derivative-golden-corpus-admission´
/// ´test:integration:derivative-golden-corpus-admission´
#[test]
fn derivative_golden_corpus_admission() -> TestResult {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    // The public document check admits authored rows on fresh per-entry profiles.
    assert_eq!(nrz_docgen::check(&root)?, Vec::new());
    let payload = corpus()?;
    assert_eq!(payload.format(), PayloadFormat::ScalarDerivatives);
    assert_eq!(
        payload.value()["entries"]
            .as_array()
            .ok_or("entries")?
            .len(),
        6
    );
    Ok(())
}

/// Original checked Square derivatives and fresh replay match each retained CAS interval.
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
        let total = original_row["coordinate"]["total"]
            .as_array()
            .ok_or("total")?;
        let nominal = original_row["coordinate"]["nominal"]
            .as_array()
            .ok_or("nominal")?;
        if row["outcome"]["kind"] == "refusal" {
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
        let range = reproduced(fixed, if fixed { None } else { Some(total_bounds) })?;
        assert_eq!(range, row["outcome"]["range"]["routes"][0]["enclosure"]);
        let low = if fixed {
            None
        } else {
            Some([total_bounds[0]; 2])
        };
        assert_eq!(
            reproduced(fixed, low)?,
            row["outcome"]["range"]["routes"][0]["infimum"]
        );
        let high = if fixed {
            None
        } else {
            Some([total_bounds[1]; 2])
        };
        assert_eq!(
            reproduced(fixed, high)?,
            row["outcome"]["range"]["routes"][0]["supremum"]
        );
        assert_eq!(
            reproduced(fixed, if fixed { None } else { Some(nominal_bounds) })?,
            row["outcome"]["nominal"]["routes"][0]["interval"]
        );
    }
    Ok(())
}
