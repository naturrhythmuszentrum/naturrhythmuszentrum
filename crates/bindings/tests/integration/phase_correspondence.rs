// SPDX-License-Identifier: AGPL-3.0-only
//! Original physical coordinates remain attached to guarded phase sources.

use std::rc::Rc;

use crate::testing::readings::{complex_case, ledger};
use nrz_bindings::{
    CheckedPhaseCorrespondence, Context, Declaration, Descriptor, Dimension, Evidence,
    ExponentPolicy, Kind, Limits, Measure, Registry, Role,
};
use nrz_cas::limits::Budget;
use nrz_cas::syntax::{AtomicSort, Draft, ExpressionDraft, Field, Operator, Sort};
use nrz_cas::{PhaseSource, Reference, check_phase_source};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Distinct original Real expressions retain the physical pair and source order.
/// ´test:integration:phase-real-pair-correspondence´
#[test]
fn phase_real_pair_correspondence() -> TestResult {
    let voltage = Descriptor::new(
        Kind::Named(
            "voltage".into(),
            Box::new(Dimension::integers([2, 1, -3, -1, 0, 0, 0])?),
        ),
        Measure::coherent(),
        Role::Difference,
    )?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["a", "b", "other"],
    )?;
    for (name, value) in [("a", 1), ("b", 2), ("other", 2)] {
        context.declare(
            name.into(),
            Declaration::Constant {
                descriptor: voltage.clone(),
                value: nrz_cas::Rational::from_ratio(value, 1, &mut ledger()?)?,
                evidence: Evidence::default(),
            },
        )?;
    }
    let checked = ["a", "b", "other"]
        .into_iter()
        .map(|name| -> Result<_, Box<dyn std::error::Error>> {
            Ok(Rc::new(context.check(
                &context.parse(&format!("phase:pair:{name}"), name)?,
            )?))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let owner = Rc::new(context.freeze()?);
    let attached =
        CheckedPhaseCorrespondence::real_pair(&owner, &checked[0], &checked[1], &mut ledger()?)?;
    attached.check_expected_real(&owner, &checked[0], &checked[1], &mut ledger()?)?;
    assert!(
        attached
            .check_expected_real(&owner, &checked[0], &checked[2], &mut ledger()?)
            .is_err()
    );
    assert!(
        attached
            .check_expected_real(&owner, &checked[1], &checked[0], &mut ledger()?)
            .is_err()
    );
    let mut measured = ledger()?;
    CheckedPhaseCorrespondence::real_pair(&owner, &checked[0], &checked[1], &mut measured)?;
    let work = measured.usage().work;
    let mut one_below = Budget::new(Limits {
        work: work - 1,
        ..Limits::default()
    })?;
    assert!(
        CheckedPhaseCorrespondence::real_pair(&owner, &checked[0], &checked[1], &mut one_below,)
            .is_err()
    );
    Ok(())
}

/// One Complex reading retains its exact `RealPart` and `ImagPart` source edges.
/// ´test:integration:phase-complex-reading-correspondence´
#[test]
fn phase_complex_reading_correspondence() -> TestResult {
    let mut case = complex_case(0, 1, true)?;
    let target = case.whole.node().clone();
    let header = case
        .fixture
        .cas
        .expression_header(&target, &mut ledger()?)?;
    let real = Sort::Value(AtomicSort::Scalar(Field::Real));
    let mut projected = Vec::new();
    for operator in [Operator::RealPart, Operator::ImagPart] {
        let draft = Draft::Expression(ExpressionDraft {
            header: Reference::Existing(header.clone()),
            space: None,
            operator,
            sort: real.clone(),
            scope: Vec::new(),
            binding: None,
            operands: vec![Reference::Existing(target.clone())],
        });
        projected.push(
            case.fixture
                .cas
                .admit(&[draft], &mut ledger()?)?
                .pop()
                .ok_or("projection")?,
        );
    }
    let source = check_phase_source(
        &case.fixture.cas,
        PhaseSource::ComplexTarget {
            target,
            a: projected[0].clone(),
            b: projected[1].clone(),
        },
        &mut ledger()?,
    )?;
    let whole = Rc::new(case.whole.clone());
    let attached = CheckedPhaseCorrespondence::complex_reading(
        &case.fixture.cas,
        &whole,
        &source,
        &mut ledger()?,
    )?;
    attached.check_expected_complex(&case.fixture.cas, &case.whole, &mut ledger()?)?;
    assert!(
        attached
            .check_expected_complex(&case.fixture.cas, &case.component, &mut ledger()?)
            .is_err()
    );
    Ok(())
}
