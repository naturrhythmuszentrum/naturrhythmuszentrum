// SPDX-License-Identifier: AGPL-3.0-only
//! Concrete quadrant evidence and independent receiving-store replay.

use crate::proof_model::{ApplicationDraft, Certificate, DomainContract, Statement};
use crate::rule::Primitive;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::{Fixture, prepared, term};
use crate::{FaultKind, InvalidCode, Rational};

fn equality(
    f: &Fixture,
    rule: Primitive,
    left: crate::Handle,
    right: crate::Handle,
    premises: Vec<u32>,
) -> ApplicationDraft {
    ApplicationDraft {
        rule,
        context: f.context.clone(),
        conclusion: Statement::Equality {
            left,
            right,
            domain: f.domain.clone(),
            domain_contract: DomainContract::DefinedAndEqual,
        },
        premises,
        substitutions: Vec::new(),
        certificate: Certificate::None,
    }
}

fn fixture() -> TestResult<Fixture> {
    let mut f = prepared("0", "0", true, false)?;
    let Statement::HalfPiWitness { u, .. } = &f.expected.statement else {
        return Err("original".into());
    };
    let original = u.clone();
    let sum = term(
        &mut f.cas,
        &f.header,
        crate::syntax::Operator::Add,
        &[original.clone(), original.clone()],
    )?;
    let function = term(
        &mut f.cas,
        &f.header,
        crate::syntax::Operator::Sine,
        std::slice::from_ref(&original),
    )?;
    f.steps.push(equality(
        &f,
        Primitive::AddZero,
        sum.clone(),
        original.clone(),
        vec![],
    ));
    f.steps.push(equality(
        &f,
        Primitive::Symmetry,
        original.clone(),
        sum,
        vec![4],
    ));
    f.expected.statement = Statement::Equality {
        left: function.clone(),
        right: function,
        domain: f.domain.clone(),
        domain_contract: DomainContract::DefinedAndEqual,
    };
    f.steps.push(ApplicationDraft {
        rule: Primitive::TrigReduction,
        context: f.context.clone(),
        conclusion: f.expected.statement.clone(),
        premises: vec![0, 3, 5],
        substitutions: Vec::new(),
        certificate: Certificate::None,
    });
    Ok(f)
}

/// A forged output and a dropped original equality cannot reuse the integer proof.
/// ´test:crate:trig-reduction-evidence-strength´
#[test]
fn trig_reduction_evidence_strength() -> TestResult {
    let mut f = fixture()?;
    let checked = f
        .cas
        .check_proof(&f.context, &f.steps, &mut default_budget()?)?;
    assert_eq!(checked.judgment(), &f.expected);
    let mut wrong = f.steps.clone();
    wrong[6].premises.pop();
    let fault = f
        .cas
        .check_proof(&f.context, &wrong, &mut default_budget()?)
        .err()
        .ok_or("dropped equality accepted")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule));
    let mut wrong = f.steps.clone();
    let Statement::Equality { right, .. } = &mut wrong[6].conclusion else {
        return Err("reduction conclusion".into());
    };
    *right = term(
        &mut f.cas,
        &f.header,
        crate::syntax::Operator::Rational(Rational::zero()),
        &[],
    )?;
    let fault = f
        .cas
        .check_proof(&f.context, &wrong, &mut default_budget()?)
        .err()
        .ok_or("forged quadrant accepted")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Rule));
    for (input, expected) in [
        ("-5", 3),
        ("0", 0),
        ("5", 1),
        ("1000000000000000000000001", 1),
    ] {
        let integer = Rational::parse(input, &mut default_budget()?)?;
        let (_, residue) = crate::trig::reduction::quadrant(&integer, &mut default_budget()?)?;
        assert_eq!(residue, expected);
    }
    Ok(())
}

/// The receiver reconstructs the original equality and all three premise joins.
/// ´test:crate:trig-reduction-receiving-store-replay´
#[test]
fn trig_reduction_receiving_store_replay() -> TestResult {
    let mut source = fixture()?;
    let checked = source
        .cas
        .check_proof(&source.context, &source.steps, &mut default_budget()?)?;
    let bytes = source
        .cas
        .export_witness(&checked, &mut default_budget()?)?;
    let mut receiver = fixture()?;
    let replayed = receiver
        .cas
        .replay(&bytes, &receiver.expected, &mut default_budget()?)?;
    assert_eq!(replayed.judgment(), &receiver.expected);
    Ok(())
}
