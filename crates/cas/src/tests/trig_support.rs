// SPDX-License-Identifier: AGPL-3.0-only
//! Independent finite-support critical-index oracle and conditional evidence.

use crate::limits::{Budget, BudgetKind, Limits};
use crate::pi_bounds::PiBoundCertificate;
use crate::proof_model::{ApplicationDraft, Certificate, Statement};
use crate::rule::Primitive;
use crate::testing::common::{TestResult, default_budget};
use crate::testing::half_pi::prepared;
use crate::trig::support::{
    CriticalComponent, CriticalIndexRange, CriticalRow, CriticalRows, SupportInterval,
    WaveformSupport, check_critical_rows, range,
};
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

/// A checked cover yields each interior critical row once and rejects a smaller
/// requested inventory before construction.
/// ´test:unit:trig-support-critical-row-inventory´
#[test]
fn trig_support_critical_row_inventory() -> TestResult {
    let fixture = prepared("0", "0", true, false)?;
    let Statement::HalfPiWitness { u, .. } = &fixture.expected.statement else {
        return Err("original argument".into());
    };
    let support = WaveformSupport {
        argument: u.clone(),
        domain: fixture.domain.clone(),
        intervals: vec![SupportInterval {
            lower: Rational::zero(),
            upper: value("4")?,
            lower_closed: true,
            upper_closed: true,
        }],
        sine: vec![cover(0, 0)?],
        cosine: vec![cover(0, 1)?],
        pi: pi()?,
    };
    let rows = check_critical_rows(&fixture.cas, &support, 3, &mut default_budget()?)?;
    assert_eq!(rows.rows().len(), 3);
    assert_eq!(
        rows.rows()
            .iter()
            .map(|row| (row.quadrant(), row.component(), row.sign()))
            .collect::<Vec<_>>(),
        [
            (0, CriticalComponent::Cosine, 1),
            (1, CriticalComponent::Sine, 1),
            (2, CriticalComponent::Cosine, -1),
        ]
    );
    let mut budget = default_budget()?;
    let fault = check_critical_rows(&fixture.cas, &support, 2, &mut budget)
        .err()
        .ok_or("undersized row inventory accepted")?;
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::RegionCells,
            ..
        }
    ));
    assert!(budget.usage().work > 0);
    let mut limits = Limits::default();
    let per_row =
        u64::try_from(std::mem::size_of::<CriticalRow>())? + 4 * limits.component_bits.div_ceil(8);
    let row_capacity = u64::try_from(std::mem::size_of::<CriticalRows>())? + 3 * per_row;
    limits.output_bytes = row_capacity;
    assert_eq!(
        check_critical_rows(&fixture.cas, &support, 3, &mut Budget::new(limits.clone())?)?
            .rows()
            .len(),
        3
    );
    limits.output_bytes = row_capacity - 1;
    let fault = check_critical_rows(&fixture.cas, &support, 3, &mut Budget::new(limits)?)
        .err()
        .ok_or("one-below critical row output capacity accepted")?;
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            ..
        }
    ));
    let mut beyond_schedule = support;
    beyond_schedule.intervals[0].upper = value("24")?;
    beyond_schedule.sine[0] = cover(0, 7)?;
    beyond_schedule.cosine[0] = cover(0, 7)?;
    let fault = check_critical_rows(&fixture.cas, &beyond_schedule, 25, &mut default_budget()?)
        .err()
        .ok_or("unsupported quadrant entered the native row inventory")?;
    assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::DecisionBox));

    check_two_interval_rows(&fixture.cas, &beyond_schedule)?;
    Ok(())
}

fn check_two_interval_rows(cas: &crate::Cas, original: &WaveformSupport) -> TestResult {
    let mut two_intervals = original.clone();
    two_intervals.intervals = vec![
        SupportInterval {
            lower: value("-4")?,
            upper: value("-1")?,
            lower_closed: true,
            upper_closed: true,
        },
        SupportInterval {
            lower: value("2")?,
            upper: value("3")?,
            lower_closed: true,
            upper_closed: true,
        },
    ];
    two_intervals.sine = vec![cover(-1, -1)?, cover(1, 0)?];
    two_intervals.cosine = vec![cover(-1, -1)?, cover(-1, 0)?];
    let rows = check_critical_rows(cas, &two_intervals, 3, &mut default_budget()?)?;
    assert_eq!(
        rows.rows()
            .iter()
            .map(|row| (row.quadrant(), row.component(), row.sign()))
            .collect::<Vec<_>>(),
        [
            (-2, CriticalComponent::Cosine, -1),
            (-1, CriticalComponent::Sine, -1),
            (0, CriticalComponent::Cosine, 1),
        ]
    );
    Ok(())
}
