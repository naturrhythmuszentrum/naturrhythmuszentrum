// SPDX-License-Identifier: AGPL-3.0-only
//! Independently specified exact angle coordinates survive closed-node admission.

use std::rc::Rc;

use nrz_bindings::{
    CheckedTrigAllocation, CheckedTrigLowering, Context, Declaration, Descriptor, Evidence,
    ExponentPolicy, Kind, Measure, Registry, Role, Scale, TrigAllocationError, TrigApplication,
    TrigBuiltin,
};
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::syntax::{Constant, Operator};
use nrz_cas::{ExactConstant, Rational, SincosBinaryFormat, SincosWidthClaim};

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn budget() -> TestResult<Budget> {
    Ok(Budget::new(Limits::default())?)
}

fn rational(numerator: i64, denominator: u64) -> TestResult<Rational> {
    Ok(Rational::from_ratio(
        numerator,
        denominator,
        &mut budget()?,
    )?)
}

fn angle(name: &str, numerator: i64, denominator: u64) -> TestResult<Descriptor> {
    let pi = ExactConstant::named(Constant::Pi, &mut budget()?)?;
    let scale = pi.mul(&rational(numerator, denominator)?.into(), &mut budget()?)?;
    Ok(Descriptor::new(
        Kind::Angle,
        Measure::new(name, Scale::Expression(scale), Rational::zero())?,
        Role::Difference,
    )?)
}

fn constant(context: &mut Context, key: &str, descriptor: &Descriptor, value: i64) -> TestResult {
    context.declare(
        key.into(),
        Declaration::Constant {
            descriptor: descriptor.clone(),
            value: rational(value, 1)?,
            evidence: Evidence::default(),
        },
    )?;
    Ok(())
}

/// Degree, turn and coherent inputs reach closed nodes in exact radian coordinates once.
/// ´test:integration:trig-lowering-exact-angle-coordinates´
#[test]
fn trig_lowering_exact_angle_coordinates() -> TestResult {
    let degree = angle("degree", 1, 180)?;
    let turn = angle("turn", 2, 1)?;
    let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["degree90", "turn1", "radian2", "ratio1"],
    )?;
    constant(&mut context, "degree90", &degree, 90)?;
    constant(&mut context, "turn1", &turn, 1)?;
    constant(&mut context, "radian2", &radian, 2)?;
    constant(&mut context, "ratio1", &Descriptor::ratio(), 1)?;
    let checked = ["degree90", "turn1", "radian2", "ratio1"]
        .into_iter()
        .map(|name| -> TestResult<_> {
            Ok(Rc::new(context.check(
                &context.parse(&format!("trig:coordinate:{name}"), name)?,
            )?))
        })
        .collect::<Result<Vec<_>, _>>()?;
    let owner = Rc::new(context.freeze()?);
    let pi = ExactConstant::named(Constant::Pi, &mut budget()?)?;
    let expected = [
        pi.div(&rational(2, 1)?.into(), &mut budget()?)?,
        pi.mul(&rational(2, 1)?.into(), &mut budget()?)?,
        rational(2, 1)?.into(),
    ];
    for (index, want) in expected.iter().enumerate() {
        let lowered = CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &checked[index]),
            &mut budget()?,
        )?;
        let cas = owner.cas()?;
        assert_eq!(
            cas.expression(lowered.node(), &mut budget()?)?.0,
            &Operator::Sine
        );
        assert_eq!(
            cas.operands(lowered.node(), &mut budget()?)?,
            [lowered.coordinate().clone()]
        );
        assert_eq!(
            ExactConstant::from_expression(&cas, lowered.coordinate(), &mut budget()?)?,
            *want
        );
        assert_eq!(lowered.original().root, checked[index].original().root);
        assert_eq!(lowered.source_descriptor(), checked[index].descriptor());
        assert!(lowered.source_conversion().shift.is_zero());
        lowered.check_expected(
            &owner,
            TrigBuiltin::Sine,
            &checked[index],
            &Descriptor::ratio(),
            &mut budget()?,
        )?;
    }
    let fraction = degree.conversion_to(&turn)?;
    assert_eq!(fraction.scale.as_rational(), Some(&rational(1, 360)?));
    assert!(fraction.shift.is_zero());
    let inverse = CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Arctangent, &checked[3]),
        &mut budget()?,
    )?;
    assert_eq!(inverse.result_descriptor(), &radian);
    assert_eq!(
        owner.cas()?.expression(inverse.node(), &mut budget()?)?.0,
        &Operator::Arctangent
    );
    Ok(())
}

/// Same-original sine/cosine and its exact width pair; a foreign cosine refuses.
/// # Panics
/// Panics if one checked operation can be relabeled with another original.
/// ´test:integration:trig-allocation-original-pairing´
#[test]
fn trig_allocation_original_pairing() -> TestResult {
    let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["angle", "other"],
    )?;
    constant(&mut context, "angle", &radian, 1)?;
    constant(&mut context, "other", &radian, 1)?;
    let original = Rc::new(context.check(&context.parse("trig:allocation:angle", "angle")?)?);
    let foreign = Rc::new(context.check(&context.parse("trig:allocation:other", "other")?)?);
    let owner = Rc::new(context.freeze()?);
    let sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut budget()?,
    )?);
    let cosine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Cosine, &original),
        &mut budget()?,
    )?);
    let foreign_cosine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Cosine, &foreign),
        &mut budget()?,
    )?);
    let claim = SincosWidthClaim {
        format: SincosBinaryFormat::Binary32,
        degree: 0,
        pi_lower: rational(314, 100)?,
        pi_upper: rational(315, 100)?,
        quarter_upper: rational(4, 5)?,
        input_magnitude: rational(16, 1)?,
        input_diameter: Rational::zero(),
        rho: rational(9, 10)?,
        sine_tail: rational(1, 5)?,
        cosine_tail: rational(1, 2)?,
        proposed_width: rational(4, 1)?,
        target: rational(4, 1)?,
    };
    let limits = Limits {
        work: 100_000_000,
        component_bits: 32_768,
        intermediate_bits: 65_536,
        output_bytes: 65_536,
        ..Limits::default()
    };
    let checked = CheckedTrigAllocation::new(
        Rc::clone(&sine),
        Rc::clone(&cosine),
        &owner,
        &original,
        1,
        2,
        claim.clone(),
        &mut Budget::new(limits.clone())?,
    )?;
    assert_eq!(
        checked.sine().original().root,
        checked.cosine().original().root
    );
    assert_eq!(checked.width().checkpoints().len(), 16);
    assert!(matches!(
        CheckedTrigAllocation::new(
            Rc::clone(&sine),
            foreign_cosine,
            &owner,
            &original,
            1,
            2,
            claim.clone(),
            &mut Budget::new(limits.clone())?,
        ),
        Err(TrigAllocationError::Lowering(_))
    ));
    assert!(matches!(
        CheckedTrigAllocation::new(
            sine,
            cosine,
            &owner,
            &original,
            1,
            1,
            claim,
            &mut Budget::new(limits)?,
        ),
        Err(TrigAllocationError::RevisionMismatch)
    ));
    Ok(())
}
