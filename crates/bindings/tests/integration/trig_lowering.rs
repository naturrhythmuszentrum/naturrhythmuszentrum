// SPDX-License-Identifier: AGPL-3.0-only
//! Independently specified exact angle coordinates survive closed-node admission.

use std::rc::Rc;

use nrz_bindings::{
    CheckedTrigLowering, Context, Declaration, Descriptor, Evidence, ExponentPolicy, Kind, Measure,
    Registry, Role, Scale, TrigApplication, TrigBuiltin,
};
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::syntax::{Constant, Operator};
use nrz_cas::{ExactConstant, Rational};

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
