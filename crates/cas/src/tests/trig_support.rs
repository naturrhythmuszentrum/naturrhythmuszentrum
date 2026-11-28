// SPDX-License-Identifier: AGPL-3.0-only
//! Independent finite-support critical-index oracle and conditional evidence.

use crate::pi_bounds::PiBoundCertificate;
use crate::proof_model::{ApplicationDraft, Certificate, Statement};
use crate::rule::Primitive;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::prepared;
use crate::trig::support::{CriticalIndexRange, SupportInterval, WaveformSupport, range};
use crate::{FaultKind, InvalidCode, Rational};

fn value(text: &str) -> TestResult<Rational> {
    Ok(Rational::parse(text, &mut default_budget()?)?)
}

fn pi() -> TestResult<PiBoundCertificate> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [2, 1],
        sums: [value("74/375")?, value("1/239")?],
        lower: value("640/205")?,
        upper: value("640/203")?,
    })
}

fn cover(first: i64, last: i64) -> TestResult<CriticalIndexRange> {
    Ok(CriticalIndexRange {
        first: Rational::from_ratio(first, 1, &mut default_budget()?)?,
        last: Rational::from_ratio(last, 1, &mut default_budget()?)?,
    })
}

/// The lower theorem and adjacent-index inequalities independently expose a
/// missing sine extremum at Pi/2 and a missing cosine extremum at Pi.
/// ´test:crate:trig-support-extrema-pi-oracle´
#[test]
fn trig_support_extrema_pi_oracle() -> TestResult {
    let interval = SupportInterval {
        lower: Rational::zero(),
        upper: value("4")?,
        lower_closed: true,
        upper_closed: true,
    };
    let certificate = pi()?;
    certificate.check(&mut default_budget()?)?;
    range(
        &interval,
        &cover(0, 0)?,
        true,
        &certificate,
        &mut default_budget()?,
    )?;
    range(
        &interval,
        &cover(0, 1)?,
        false,
        &certificate,
        &mut default_budget()?,
    )?;
    for (candidate, sine) in [(cover(1, 0)?, true), (cover(0, 0)?, false)] {
        let fault = range(
            &interval,
            &candidate,
            sine,
            &certificate,
            &mut default_budget()?,
        )
        .err()
        .ok_or("missing critical index accepted")?;
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::DecisionBox));
    }
    let mut fixture = prepared("0", "0", true, false)?;
    let Statement::HalfPiWitness { u, .. } = &fixture.expected.statement else {
        return Err("original argument".into());
    };
    let statement = Statement::WaveformSupport(Box::new(WaveformSupport {
        argument: u.clone(),
        domain: fixture.domain.clone(),
        intervals: vec![interval],
        sine: vec![cover(0, 0)?],
        cosine: vec![cover(0, 1)?],
        pi: certificate,
    }));
    let steps = [
        fixture.steps[0].clone(),
        ApplicationDraft {
            rule: Primitive::TrigSupport,
            context: fixture.context.clone(),
            conclusion: statement.clone(),
            premises: vec![0],
            substitutions: Vec::new(),
            certificate: Certificate::None,
        },
    ];
    let checked = fixture
        .cas
        .check_proof(&fixture.context, &steps, &mut default_budget()?)?;
    assert_eq!(checked.judgment().statement, statement);
    let mut wrong = steps;
    let Statement::WaveformSupport(value) = &mut wrong[1].conclusion else {
        return Err("support".into());
    };
    value.sine[0] = cover(1, 0)?;
    let fault = fixture
        .cas
        .check_proof(&fixture.context, &wrong, &mut default_budget()?)
        .err()
        .ok_or("forged support accepted")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::DecisionBox));
    Ok(())
}
