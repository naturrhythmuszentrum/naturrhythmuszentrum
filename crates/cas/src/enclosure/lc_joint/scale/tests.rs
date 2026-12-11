// SPDX-License-Identifier: AGPL-3.0-only
//! Original predicate and endpoint controls for conditional scale bands.
#![expect(
    clippy::many_single_char_names,
    reason = "the fixture mirrors the named LC scalar variables"
)]

use super::{Band, EnergyBound, Kind, Request, check, premise};
use crate::budget::{Budget, BudgetKind, Limits};
use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::enclosure::lc_joint::{Authority, Direction, Form, Recipe, original};
use crate::enclosure::lc_root;
use crate::graph::{Draft, ExpressionDraft};
use crate::model::{
    AtomicSort, Branch, Declaration, Environment, Field, Operator, PredicateKind, Sort,
};
use crate::{Cas, Handle, Rational, Reference};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn budget() -> Result<Budget, Box<dyn std::error::Error>> {
    Ok(Budget::new(Limits::blind_cubic())?)
}

fn term(
    cas: &mut Cas,
    header: &Handle,
    operator: Operator,
    operands: &[Handle],
) -> Result<Handle, Box<dyn std::error::Error>> {
    let [value]: [Handle; 1] = cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator,
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                binding: None,
                operands: operands.iter().cloned().map(Reference::Existing).collect(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "one term")?;
    Ok(value)
}

fn predicate(
    cas: &mut Cas,
    header: &Handle,
    kind: PredicateKind,
    operands: &[Handle],
) -> Result<Handle, Box<dyn std::error::Error>> {
    let [value]: [Handle; 1] = cas
        .admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                operator: Operator::Predicate(kind),
                sort: Sort::Value(AtomicSort::Boolean),
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                binding: None,
                operands: operands.iter().cloned().map(Reference::Existing).collect(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "one predicate")?;
    Ok(value)
}

fn rational(
    cas: &mut Cas,
    header: &Handle,
    number: i64,
) -> Result<Handle, Box<dyn std::error::Error>> {
    term(
        cas,
        header,
        Operator::Rational(Rational::from_ratio(number, 1, &mut budget()?)?),
        &[],
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "the fixture builds one closed positive LC root and all original faces"
)]
fn fixture(
    low: Option<i64>,
    high: Option<i64>,
    lower_owned: bool,
    upper_owned: bool,
    symbolic: bool,
) -> Result<(Cas, original::Question, lc_root::Receipt, Request), Box<dyn std::error::Error>> {
    let names = [
        "l", "c", "e", "v", "i", "pl", "pu", "tl", "tu", "al", "au", "lo", "hi",
    ];
    let mut environment = Environment::default();
    for name in names {
        environment.declarations.push(Declaration {
            key: name.into(),
            display_name: name.into(),
            sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
        });
    }
    let mut cas = Cas::new(Limits::default())?;
    let [header, region]: [Handle; 2] = cas
        .admit(
            &[
                Draft::Header(HeaderDraft::Core(environment)),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
            ],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "header")?;
    let [context]: [Handle; 1] = cas
        .admit(
            &[Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(region),
                assumptions: Vec::new(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "context")?;
    let mut values = Vec::new();
    for name in names {
        values.push(term(&mut cas, &header, Operator::Free(name.into()), &[])?);
    }
    let mut variables = values[..5].to_vec();
    variables.extend_from_slice(&values[11..13]);
    let endpoints: [Handle; 6] = values[5..11]
        .to_vec()
        .try_into()
        .map_err(|_| "root endpoints")?;
    let l = variables[0].clone();
    let c = variables[1].clone();
    let e = variables[2].clone();
    let v = variables[3].clone();
    let i = variables[4].clone();
    let product = term(&mut cas, &header, Operator::Mul, &[l.clone(), c.clone()])?;
    let half = term(
        &mut cas,
        &header,
        Operator::Rational(Rational::from_ratio(1, 2, &mut budget()?)?),
        &[],
    )?;
    let root = term(
        &mut cas,
        &header,
        Operator::GeneralPower(Branch::StrictReal),
        &[product.clone(), half],
    )?;
    let one = rational(&mut cas, &header, 1)?;
    let reciprocal = term(&mut cas, &header, Operator::Div, &[one, root.clone()])?;
    let square = term(
        &mut cas,
        &header,
        Operator::Mul,
        &[root.clone(), root.clone()],
    )?;
    let reverse = term(&mut cas, &header, Operator::Sub, &[square, product.clone()])?;
    let root_request = lc_root::Request {
        context: context.clone(),
        inputs: vec![l.clone(), c.clone()],
        constraints: Vec::new(),
        positions: [0, 1],
        endpoints,
        targets: [product, root, reciprocal, reverse],
        arithmetic: 1,
    };
    let receipt = cas.construct_lc_root(&root_request, &mut budget()?)?;
    let mut constraints = Vec::new();
    for value in [&l, &c, &e, &v, &i] {
        constraints.push(predicate(
            &mut cas,
            &header,
            PredicateKind::Positive,
            std::slice::from_ref(value),
        )?);
    }
    let two = rational(&mut cas, &header, 2)?;
    let twice_energy = term(&mut cas, &header, Operator::Mul, &[two, e])?;
    let v_square = term(&mut cas, &header, Operator::Mul, &[v.clone(), v.clone()])?;
    let cv_square = term(&mut cas, &header, Operator::Mul, &[c, v_square])?;
    constraints.push(predicate(
        &mut cas,
        &header,
        PredicateKind::Equal,
        &[cv_square, twice_energy.clone()],
    )?);
    let i_square = term(&mut cas, &header, Operator::Mul, &[i.clone(), i.clone()])?;
    let current_energy = term(&mut cas, &header, Operator::Mul, &[l, i_square])?;
    constraints.push(predicate(
        &mut cas,
        &header,
        PredicateKind::Equal,
        &[current_energy, twice_energy],
    )?);
    let low = if symbolic {
        values[11].clone()
    } else {
        rational(&mut cas, &header, low.unwrap_or(0))?
    };
    let high = if symbolic {
        values[12].clone()
    } else {
        rational(&mut cas, &header, high.unwrap_or(0))?
    };
    let lower_diff = term(&mut cas, &header, Operator::Sub, &[v.clone(), low.clone()])?;
    constraints.push(predicate(
        &mut cas,
        &header,
        if lower_owned {
            PredicateKind::NonNegative
        } else {
            PredicateKind::Positive
        },
        &[lower_diff],
    )?);
    let upper_diff = term(&mut cas, &header, Operator::Sub, &[high.clone(), v.clone()])?;
    constraints.push(predicate(
        &mut cas,
        &header,
        if upper_owned {
            PredicateKind::NonNegative
        } else {
            PredicateKind::Positive
        },
        &[upper_diff],
    )?);
    let current_lower = term(&mut cas, &header, Operator::Sub, &[i.clone(), low])?;
    constraints.push(predicate(
        &mut cas,
        &header,
        if lower_owned {
            PredicateKind::NonNegative
        } else {
            PredicateKind::Positive
        },
        &[current_lower],
    )?);
    let current_upper = term(&mut cas, &header, Operator::Sub, &[high, i.clone()])?;
    constraints.push(predicate(
        &mut cas,
        &header,
        if upper_owned {
            PredicateKind::NonNegative
        } else {
            PredicateKind::Positive
        },
        &[current_upper],
    )?);
    let question = original::Question {
        context,
        variables,
        constraints: constraints.clone(),
        predicates: constraints,
        denominators: Vec::new(),
        queries: vec![v, i],
        solve_problem: None,
        solve_domain: None,
    };
    let request = Request {
        energy: 2,
        voltage: 3,
        current: 4,
        positive_l: 0,
        positive_c: 1,
        positive_e: 2,
        positive_v: 3,
        positive_i: 4,
        voltage_law: 5,
        current_law: 6,
        bands: vec![Band {
            kind: Kind::Voltage,
            amplitude: 3,
            positive_amplitude: 3,
            energy_law: 5,
            lower: Some(7),
            upper: Some(8),
        }],
    };
    Ok((cas, question, receipt, request))
}

/// ´test:unit:lc-joint-scale-band-endpoint-ownership´
#[test]
fn band_endpoint_ownership() -> TestResult {
    for owned in [false, true] {
        let (mut cas, question, root, request) = fixture(Some(1), Some(3), owned, owned, false)?;
        let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
        assert_eq!(checked.bands[0].lower.owned, owned);
        assert_eq!(checked.bands[0].upper.as_ref().ok_or("upper")?.owned, owned);
        assert!(!checked.bands[0].excluded);
        let closure = premise(&cas, &root, &request, &mut budget()?)?;
        let forms = [Form::Leaf {
            authority: 0,
            recipe: Recipe::ScaleBand,
            premise: closure,
            variables: (0..u32::try_from(question.variables.len())?).collect(),
            constraints: (0..u32::try_from(question.constraints.len())?).collect(),
            direction: Direction::Projection,
        }];
        let receipt = cas.check_lc_joint(
            &question,
            &[Authority::ScaleBand {
                root: &root,
                request: &request,
            }],
            &forms,
            1,
            &mut budget()?,
        )?;
        let (expected, direction, relation) = receipt.claim(&cas, &mut budget()?)?;
        assert_eq!(expected, &question);
        assert_eq!(direction, Direction::Projection);
        assert_eq!(
            relation.scale.as_ref().ok_or("scale claim")?.bands,
            checked.bands
        );
    }
    let (cas, question, root, request) = fixture(Some(2), Some(2), true, true, false)?;
    assert!(!check(&cas, &question, &root, &request, &mut budget()?)?.bands[0].excluded);
    let (cas, question, root, request) = fixture(Some(2), Some(2), false, true, false)?;
    assert!(check(&cas, &question, &root, &request, &mut budget()?)?.bands[0].excluded);
    Ok(())
}

/// ´test:unit:lc-joint-scale-band-clipped-zero´
#[test]
fn band_crosses_zero() -> TestResult {
    let (cas, question, root, request) = fixture(Some(-1), Some(2), true, true, false)?;
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    assert_eq!(checked.bands[0].lower.expression, EnergyBound::Zero);
    assert!(!checked.bands[0].lower.owned);
    assert!(!checked.bands[0].excluded);
    Ok(())
}

/// ´test:unit:lc-joint-scale-band-negative-excludes´
#[test]
fn negative_band_excludes() -> TestResult {
    let (cas, question, root, request) = fixture(Some(-3), Some(-1), true, true, false)?;
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    assert!(checked.bands[0].excluded);
    assert!(matches!(
        checked.bands[0].upper.as_ref().ok_or("upper")?.expression,
        EnergyBound::Unresolved(_)
    ));
    Ok(())
}

/// ´test:unit:lc-joint-scale-band-unknown-order´
#[test]
fn symbolic_order_is_unresolved() -> TestResult {
    let (cas, question, root, request) = fixture(None, None, true, true, true)?;
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    assert!(checked.bands[0].unknown_order);
    assert!(!checked.bands[0].excluded);
    Ok(())
}

/// ´test:unit:lc-joint-scale-band-reversed-excludes´
#[test]
fn reversed_band_excludes() -> TestResult {
    let (cas, question, root, request) = fixture(Some(3), Some(2), true, true, false)?;
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    assert!(checked.bands[0].excluded);
    Ok(())
}

/// ´test:unit:lc-joint-scale-repeated-bands-retained´
#[test]
fn repeated_bands_are_retained() -> TestResult {
    let (cas, question, root, mut request) = fixture(Some(1), Some(3), true, false, false)?;
    request.bands.push(request.bands[0].clone());
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    assert_eq!(checked.bands.len(), 2);
    assert_eq!(checked.bands[0], checked.bands[1]);
    Ok(())
}

/// ´test:unit:lc-joint-current-band-uses-positive-rate´
#[test]
fn current_band_uses_positive_rate() -> TestResult {
    let (cas, question, root, mut request) = fixture(Some(1), Some(3), true, false, false)?;
    request.bands[0].kind = Kind::Current;
    request.bands[0].amplitude = 4;
    request.bands[0].positive_amplitude = 4;
    request.bands[0].energy_law = 6;
    request.bands[0].lower = Some(9);
    request.bands[0].upper = Some(10);
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    let root_request = root.request(&cas, &mut budget()?)?;
    let EnergyBound::Current { a, c, .. } = &checked.bands[0].lower.expression else {
        return Err("current band must retain the positive rate and capacitance".into());
    };
    assert_eq!(a, &root_request.targets[2]);
    assert_eq!(c, &question.variables[1]);
    assert!(!checked.bands[0].upper.as_ref().ok_or("upper")?.owned);
    Ok(())
}

/// ´test:unit:lc-joint-scale-wrong-energy-law-refuses´
#[test]
fn wrong_energy_law_refuses() -> TestResult {
    let (cas, mut question, root, mut request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    question.constraints.push(question.constraints[5].clone());
    question.predicates.push(question.predicates[5].clone());
    request.bands[0].energy_law = 11;
    let fault = check(&cas, &question, &root, &request, &mut budget()?)
        .expect_err("a duplicate law occurrence cannot replace the chart's cited law");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-scale-chart-law-refuses´
#[test]
fn wrong_chart_law_refuses() -> TestResult {
    let (cas, question, root, mut request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    request.bands.clear();
    request.voltage_law = request.current_law;
    let fault = check(&cas, &question, &root, &request, &mut budget()?)
        .expect_err("the positive-root premise alone cannot prove both amplitude laws");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-scale-positive-amplitude-refuses´
#[test]
fn wrong_positive_amplitude_refuses() -> TestResult {
    let (cas, question, root, mut request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    request.bands.clear();
    request.positive_v = request.positive_e;
    let fault = check(&cas, &question, &root, &request, &mut budget()?)
        .expect_err("a positive energy face cannot stand in for positive voltage");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-scale-unrecorded-endpoint-denominator´
#[test]
fn endpoint_denominator_requires_original_obligation() -> TestResult {
    let (mut cas, mut question, root, request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    let header_id = cas
        .state
        .context(
            cas.checked(&question.context, &mut budget()?)?,
            &mut budget()?,
        )?
        .header_id;
    let header = cas.handle(header_id);
    let one = rational(&mut cas, &header, 1)?;
    let inverse = term(
        &mut cas,
        &header,
        Operator::Div,
        &[one, question.variables[0].clone()],
    )?;
    let difference = term(
        &mut cas,
        &header,
        Operator::Sub,
        &[question.variables[3].clone(), inverse],
    )?;
    let lower = predicate(&mut cas, &header, PredicateKind::NonNegative, &[difference])?;
    question.constraints[7] = lower.clone();
    question.predicates[7] = lower;
    let fault = check(&cas, &question, &root, &request, &mut budget()?)
        .expect_err("endpoint division needs the original denominator obligation");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
    );
    question.denominators.push(question.variables[0].clone());
    check(&cas, &question, &root, &request, &mut budget()?)?;
    Ok(())
}

/// ´test:unit:lc-joint-scale-root-premise-embedding´
#[test]
fn root_premise_must_be_original() -> TestResult {
    let (mut cas, question, root, request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    let header_id = cas
        .state
        .context(
            cas.checked(&question.context, &mut budget()?)?,
            &mut budget()?,
        )?
        .header_id;
    let header = cas.handle(header_id);
    let extra = predicate(
        &mut cas,
        &header,
        PredicateKind::Positive,
        &[question.variables[5].clone()],
    )?;
    let mut root_request = root.request(&cas, &mut budget()?)?.clone();
    root_request.constraints.push(extra);
    let conditional = cas.construct_lc_root(&root_request, &mut budget()?)?;
    conditional.request(&cas, &mut budget()?)?;
    let fault = check(&cas, &question, &conditional, &request, &mut budget()?)
        .expect_err("a conditional root premise cannot be omitted from the original");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-scale-stale-root-refuses´
#[test]
fn stale_root_receipt_refuses() -> TestResult {
    let (mut cas, question, root, request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    cas.memo_owner = std::sync::Arc::new(());
    let fault = check(&cas, &question, &root, &request, &mut budget()?)
        .expect_err("a receipt from the preceding graph epoch cannot authorize scale transport");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
    );
    Ok(())
}

/// ´test:unit:lc-joint-scale-context-mismatch-refuses´
#[test]
fn root_context_mismatch_refuses() -> TestResult {
    let (mut cas, mut question, root, request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    let region_id = cas
        .state
        .context(
            cas.checked(&question.context, &mut budget()?)?,
            &mut budget()?,
        )?
        .admissible;
    let [local]: [Handle; 1] = cas
        .admit(
            &[Draft::Context(ContextDraft::Local {
                parent: Reference::Existing(question.context.clone()),
                region: Reference::Existing(cas.handle(region_id)),
                hypotheses: Vec::new(),
            })],
            &mut budget()?,
        )?
        .try_into()
        .map_err(|_| "one local context")?;
    question.context = local;
    let fault = check(&cas, &question, &root, &request, &mut budget()?)
        .expect_err("the root receipt must share the original context");
    assert_eq!(
        fault.kind,
        crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
    );
    Ok(())
}

/// ´test:unit:lc-joint-scale-root-variables-refuse´
#[test]
fn root_inputs_must_be_original_variables() -> TestResult {
    let (cas, question, root, request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    for missing in [0, 1] {
        let mut incomplete = question.clone();
        incomplete.variables[missing] = question.variables[5 + missing].clone();
        let fault = check(&cas, &incomplete, &root, &request, &mut budget()?)
            .expect_err("both root inputs must occur in the original inventory");
        assert_eq!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        );
    }
    Ok(())
}

/// ´test:unit:lc-joint-scale-zero-upper-excludes´
#[test]
fn zero_upper_excludes_owned_and_open() -> TestResult {
    for owned in [false, true] {
        let (cas, question, root, request) = fixture(Some(-1), Some(0), true, owned, false)?;
        let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
        assert!(checked.bands[0].excluded);
        assert_eq!(checked.bands[0].upper.as_ref().ok_or("upper")?.owned, owned);
    }
    Ok(())
}

/// ´test:unit:lc-joint-scale-current-negative-lower-clips´
#[test]
fn current_negative_lower_clips_to_zero() -> TestResult {
    let (cas, question, root, mut request) = fixture(Some(-1), Some(2), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    request.bands[0].kind = Kind::Current;
    request.bands[0].amplitude = 4;
    request.bands[0].positive_amplitude = 4;
    request.bands[0].energy_law = 6;
    request.bands[0].lower = Some(9);
    request.bands[0].upper = Some(10);
    let checked = check(&cas, &question, &root, &request, &mut budget()?)?;
    assert_eq!(checked.bands[0].lower.expression, EnergyBound::Zero);
    assert!(!checked.bands[0].lower.owned);
    assert!(!checked.bands[0].excluded);
    Ok(())
}

/// ´test:unit:lc-joint-scale-root-positions-retained´
#[test]
fn checked_root_positions_are_retained() -> TestResult {
    let (mut cas, question, root, request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    let mut root_request = root.request(&cas, &mut budget()?)?.clone();
    root_request.constraints = vec![
        question.constraints[0].clone(),
        question.constraints[2].clone(),
    ];
    let conditional = cas.construct_lc_root(&root_request, &mut budget()?)?;
    let checked = check(&cas, &question, &conditional, &request, &mut budget()?)?;
    assert_eq!(checked.positives, [0, 1, 2, 3, 4]);
    assert_eq!(checked.root_premises, [0, 2]);
    let forms = [Form::Leaf {
        authority: 0,
        recipe: Recipe::ScaleBand,
        premise: premise(&cas, &conditional, &request, &mut budget()?)?,
        variables: (0..u32::try_from(question.variables.len())?).collect(),
        constraints: (0..u32::try_from(question.constraints.len())?).collect(),
        direction: Direction::Projection,
    }];
    let receipt = cas.check_lc_joint(
        &question,
        &[Authority::ScaleBand {
            root: &conditional,
            request: &request,
        }],
        &forms,
        1,
        &mut budget()?,
    )?;
    let (_, direction, relation) = receipt.claim(&cas, &mut budget()?)?;
    assert_eq!(direction, Direction::Projection);
    let retained = relation.scale.as_ref().ok_or("scale claim")?;
    assert_eq!(retained.positives, checked.positives);
    assert_eq!(retained.root_premises, checked.root_premises);
    Ok(())
}

/// ´test:unit:lc-joint-scale-closure-admission-bytes´
#[test]
fn closure_admission_bytes_have_one_below_refusal() -> TestResult {
    const ROOT_TRANSCRIPT_BYTES: usize = 5_619;
    const CLOSURE_BYTES: u64 = 5_701;
    let (cas, question, root, mut request) = fixture(Some(1), Some(3), true, true, false)?;
    check(&cas, &question, &root, &request, &mut budget()?)?;
    request.bands.push(request.bands[0].clone());
    let transcript = root
        .certificate(&cas, &mut budget()?)?
        .to_bytes(&mut budget()?)?;
    assert_eq!(transcript.len(), ROOT_TRANSCRIPT_BYTES);
    let expected = u64::try_from(transcript.len())? + 40 + 21 * u64::try_from(request.bands.len())?;
    assert_eq!(expected, CLOSURE_BYTES);
    let closure = premise(&cas, &root, &request, &mut budget()?)?;
    assert_eq!(u64::try_from(closure.len())?, expected);
    let exact = Limits {
        witness_bytes: expected,
        ..Limits::blind_cubic()
    };
    assert_eq!(
        u64::try_from(premise(&cas, &root, &request, &mut Budget::new(exact)?)?.len())?,
        expected
    );
    let below = Limits {
        witness_bytes: expected - 1,
        ..Limits::blind_cubic()
    };
    let fault = premise(&cas, &root, &request, &mut Budget::new(below)?)
        .expect_err("one byte below the closure must refuse");
    assert!(matches!(fault.kind, crate::FaultKind::Exhausted {
        budget: BudgetKind::WitnessBytes,
        limit,
        needed,
        ..
    } if limit == expected - 1 && needed == expected));
    Ok(())
}
