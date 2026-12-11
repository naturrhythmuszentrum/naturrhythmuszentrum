// SPDX-License-Identifier: AGPL-3.0-only
//! Original waveform inventory stays separate from the root's amplitude coordinates.

use nrz_bindings::{
    AdmissionError, BindingSymbols, Budget, Descriptor, LcInput, LcInterval, LcQuantity,
    LcRelation, LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken,
    LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition, LcWaveformRatioCheck,
    LcWaveformRole, Measure, Role, Scale,
};
use nrz_cas::{ExactConstant, Rational, limits::Limits, syntax::Constant};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn position(
    role: LcWaveformRole,
    source: Option<usize>,
) -> Result<LcWaveformPosition, Box<dyn std::error::Error>> {
    let descriptor = match role {
        LcWaveformRole::Inductance => LcQuantity::Inductance.descriptor()?,
        LcWaveformRole::Capacitance => LcQuantity::Capacitance.descriptor()?,
        LcWaveformRole::InitialVoltage => Descriptor::new(
            LcQuantity::VoltageAmplitude.descriptor()?.kind().clone(),
            Measure::new(
                "two volts",
                Scale::Exact(Rational::from_ratio(
                    2,
                    1,
                    &mut Budget::new(Limits::default())?,
                )?),
                Rational::zero(),
            )?,
            Role::Difference,
        )?,
        LcWaveformRole::InitialCurrent => LcQuantity::CurrentAmplitude.descriptor()?,
        LcWaveformRole::ElementRatio => LcQuantity::AmplitudeRatio.descriptor()?,
        _ => unreachable!("fixture role"),
    };
    Ok(LcWaveformPosition::new(
        role, 0, None, None, source, descriptor,
    )?)
}

/// A root with L,C and signed initial positions retains the signed pair independently.
/// ´test:integration:lc-waveform-original-inventory´
#[test]
fn lc_waveform_original_inventory() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        position(LcWaveformRole::Inductance, None)?,
        position(LcWaveformRole::Capacitance, None)?,
        position(LcWaveformRole::InitialVoltage, Some(4))?,
        position(LcWaveformRole::InitialCurrent, Some(7))?,
        position(LcWaveformRole::ElementRatio, None)?,
    ];
    let zero = LcInterval::exact(ExactConstant::zero(), &mut budget)?;
    let minus_one = LcInterval::exact(
        ExactConstant::from(Rational::from_ratio(-1, 1, &mut budget)?),
        &mut budget,
    )?;
    let occurrences = [
        LcWaveformOccurrence {
            position: 2,
            source: 4,
            support: zero.clone(),
        },
        LcWaveformOccurrence {
            position: 3,
            source: 7,
            support: minus_one,
        },
        LcWaveformOccurrence {
            position: 2,
            source: 9,
            support: zero,
        },
    ];
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
    ];
    let declaration = LcWaveformDeclaration::new(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &[],
        &mut budget,
    )?;
    assert!(declaration.root().shares_allocation(&root));
    assert_eq!(declaration.occurrences().len(), 3);
    assert_eq!(
        declaration.positions()[2].descriptor().measure().name(),
        "two volts"
    );
    assert_eq!(
        declaration.positions()[3].role(),
        LcWaveformRole::InitialCurrent
    );
    assert_eq!(
        declaration.positions()[4].role(),
        LcWaveformRole::ElementRatio
    );
    let separate = LcWaveformDeclaration::new(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &[],
        &mut budget,
    )?;
    assert!(!declaration.shares_allocation(&separate));
    let wrong = [
        embeddings[0],
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
    ];
    assert!(matches!(
        LcWaveformDeclaration::new(&root, &positions, &occurrences, &wrong, &[], &mut budget),
        Err(AdmissionError::ValueMismatch)
    ));
    Ok(())
}

/// A separate symbol with an equal descriptor cannot replace the original occurrence.
/// ´test:integration:lc-waveform-sealed-source-comparison´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one original fixture and its exact refusal twins"
)]
fn lc_waveform_sealed_source_comparison() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        position(LcWaveformRole::Inductance, None)?,
        position(LcWaveformRole::Capacitance, None)?,
        position(LcWaveformRole::InitialVoltage, Some(4))?,
    ];
    let occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 4,
        support: LcInterval::exact(ExactConstant::zero(), &mut budget)?,
    }];
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
    ];
    let original = BindingSymbols::declare(
        positions[2].descriptor(),
        [1, 1],
        [false, false],
        &mut budget,
    )?;
    let substituted = BindingSymbols::declare(
        positions[2].descriptor(),
        [1, 1],
        [false, false],
        &mut budget,
    )?;
    let conversion = positions[2]
        .descriptor()
        .conversion_to(&LcQuantity::VoltageAmplitude.descriptor()?)?;
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols: original,
        snapshot: None,
        original_key: None,
        conversion,
    };
    let before_declaration = budget.usage().work;
    let declaration = LcWaveformDeclaration::new(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&binding),
        &mut budget,
    )?;
    assert_eq!(budget.usage().work - before_declaration, 28);
    let mut declaration_below = Budget::new(Limits {
        work: 27,
        ..Limits::default()
    })?;
    assert!(
        LcWaveformDeclaration::new(
            &root,
            &positions,
            &occurrences,
            &embeddings,
            std::slice::from_ref(&binding),
            &mut declaration_below,
        )
        .is_err()
    );
    let before_token = budget.usage().work;
    let token = LcWaveformDeclarationToken::admit(
        &declaration,
        std::slice::from_ref(&binding),
        &mut budget,
    )?;
    assert_eq!(budget.usage().work - before_token, 8);
    let mut token_below = Budget::new(Limits {
        work: 7,
        ..Limits::default()
    })?;
    assert!(
        LcWaveformDeclarationToken::admit(
            &declaration,
            std::slice::from_ref(&binding),
            &mut token_below,
        )
        .is_err()
    );
    token.check_originals(&declaration, std::slice::from_ref(&binding), &mut budget)?;
    let shared = token.share(&mut budget)?;
    token.check_same(&shared, &mut budget)?;
    let changed = LcWaveformBinding {
        symbols: substituted,
        ..binding
    };
    assert_eq!(
        token.check_binding(&declaration, &changed, &mut budget),
        Err(AdmissionError::ValueMismatch)
    );
    assert_eq!(
        token.check_originals(&declaration, &[changed], &mut budget),
        Err(AdmissionError::ValueMismatch)
    );
    let foreign = LcWaveformDeclaration::new(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &[],
        &mut budget,
    )?;
    assert_eq!(
        token.check_originals(&foreign, &[], &mut budget),
        Err(AdmissionError::ValueMismatch)
    );
    Ok(())
}

/// A waveform sample is joined to a root observation only by its explicit embedding.
/// ´test:integration:lc-waveform-explicit-time-embedding´
#[test]
fn lc_waveform_explicit_time_embedding() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let root = LcRelation::new("epoch".into(), 1, vec![], &mut budget)?;
    let positions = [
        position(LcWaveformRole::Inductance, None)?,
        position(LcWaveformRole::Capacitance, None)?,
        LcWaveformPosition::new(
            LcWaveformRole::Time,
            0,
            Some(3),
            Some(8),
            None,
            LcQuantity::Time(0).descriptor()?,
        )?,
    ];
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 2,
            quantity: LcQuantity::Time(0),
            root_input: None,
        },
    ];
    let joined = LcWaveformDeclaration::new(&root, &positions, &[], &embeddings, &[], &mut budget)?;
    assert_eq!(joined.embeddings()[2].quantity, LcQuantity::Time(0));
    let wrong = [
        embeddings[0],
        embeddings[1],
        LcWaveformEmbedding {
            position: 2,
            quantity: LcQuantity::Time(1),
            root_input: None,
        },
    ];
    assert_eq!(
        LcWaveformDeclaration::new(&root, &positions, &[], &wrong, &[], &mut budget).err(),
        Some(AdmissionError::ValueMismatch),
    );
    Ok(())
}

/// A supplied R is compared with the same original L and C, including at rest.
/// ´test:integration:lc-waveform-element-ratio-conjunction´
#[expect(
    clippy::too_many_lines,
    reason = "the repeated exact spellings share one original ratio fixture"
)]
#[test]
fn lc_waveform_element_ratio_conjunction() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let exact = |value, budget: &mut Budget| -> Result<LcInterval, Box<dyn std::error::Error>> {
        Ok(LcInterval::exact(
            ExactConstant::from(Rational::from_ratio(value, 1, budget)?),
            budget,
        )?)
    };
    let root = LcRelation::new(
        "epoch".into(),
        0,
        vec![
            LcInput::new(
                LcQuantity::Inductance,
                &LcQuantity::Inductance.descriptor()?,
                exact(4, &mut budget)?,
                &mut budget,
            )?,
            LcInput::new(
                LcQuantity::Capacitance,
                &LcQuantity::Capacitance.descriptor()?,
                exact(1, &mut budget)?,
                &mut budget,
            )?,
            LcInput::new(
                LcQuantity::Energy,
                &LcQuantity::Energy.descriptor()?,
                exact(0, &mut budget)?,
                &mut budget,
            )?,
        ],
        &mut budget,
    )?;
    let positions = [
        position(LcWaveformRole::Inductance, None)?,
        position(LcWaveformRole::Capacitance, None)?,
        position(LcWaveformRole::ElementRatio, Some(3))?,
    ];
    let embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: Some(0),
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: Some(1),
        },
    ];
    let twice = [LcWaveformOccurrence {
        position: 2,
        source: 3,
        support: exact(2, &mut budget)?,
    }];
    let three = [LcWaveformOccurrence {
        position: 2,
        source: 3,
        support: exact(3, &mut budget)?,
    }];
    let uncertain = [LcWaveformOccurrence {
        position: 2,
        source: 3,
        support: LcInterval::new(
            Some(ExactConstant::from(Rational::from_ratio(
                1,
                1,
                &mut budget,
            )?)),
            Some(ExactConstant::from(Rational::from_ratio(
                3,
                1,
                &mut budget,
            )?)),
            &mut budget,
        )?,
    }];
    let admitted =
        LcWaveformDeclaration::new(&root, &positions, &twice, &embeddings, &[], &mut budget)?;
    assert_eq!(
        admitted.check_element_ratio(&mut budget)?,
        LcWaveformRatioCheck::Exact(ExactConstant::from(Rational::from_ratio(
            2,
            1,
            &mut budget
        )?))
    );
    let incompatible =
        LcWaveformDeclaration::new(&root, &positions, &three, &embeddings, &[], &mut budget)?;
    assert_eq!(
        incompatible.check_element_ratio(&mut budget)?,
        LcWaveformRatioCheck::Empty
    );
    let unresolved =
        LcWaveformDeclaration::new(&root, &positions, &uncertain, &embeddings, &[], &mut budget)?;
    assert_eq!(
        unresolved.check_element_ratio(&mut budget)?,
        LcWaveformRatioCheck::Unresolved
    );
    let four = ExactConstant::from(Rational::from_ratio(4, 1, &mut budget)?);
    let repeated_embeddings = [
        LcWaveformEmbedding {
            position: 0,
            quantity: LcQuantity::Inductance,
            root_input: Some(0),
        },
        LcWaveformEmbedding {
            position: 1,
            quantity: LcQuantity::Capacitance,
            root_input: Some(2),
        },
    ];
    let two = ExactConstant::from(Rational::from_ratio(2, 1, &mut budget)?);
    let eight = ExactConstant::from(Rational::from_ratio(8, 1, &mut budget)?);
    let root_two = two.positive().ok_or("positive two")?.sqrt(&mut budget)?;
    let root_eight = eight
        .positive()
        .ok_or("positive eight")?
        .sqrt(&mut budget)?;
    let alternate_four = root_two.mul(&root_eight, &mut budget)?;
    let rephrased_root = LcRelation::new(
        "epoch".into(),
        0,
        vec![
            LcInput::new(
                LcQuantity::Inductance,
                &LcQuantity::Inductance.descriptor()?,
                LcInterval::exact(four.clone(), &mut budget)?,
                &mut budget,
            )?,
            LcInput::new(
                LcQuantity::Inductance,
                &LcQuantity::Inductance.descriptor()?,
                LcInterval::exact(alternate_four, &mut budget)?,
                &mut budget,
            )?,
            LcInput::new(
                LcQuantity::Capacitance,
                &LcQuantity::Capacitance.descriptor()?,
                exact(1, &mut budget)?,
                &mut budget,
            )?,
        ],
        &mut budget,
    )?;
    let rephrased = LcWaveformDeclaration::new(
        &rephrased_root,
        &positions,
        &[],
        &repeated_embeddings,
        &[],
        &mut budget,
    )?;
    assert_ne!(
        rephrased.check_element_ratio(&mut budget)?,
        LcWaveformRatioCheck::Empty
    );
    let pi = ExactConstant::named(Constant::Pi, &mut budget)?;
    let difference = pi.sub(&four, &mut budget)?;
    assert!(difference.positive().is_none());
    assert!(difference.negated(&mut budget)?.positive().is_none());
    let undecided_root = LcRelation::new(
        "epoch".into(),
        0,
        vec![
            LcInput::new(
                LcQuantity::Inductance,
                &LcQuantity::Inductance.descriptor()?,
                LcInterval::exact(pi, &mut budget)?,
                &mut budget,
            )?,
            LcInput::new(
                LcQuantity::Inductance,
                &LcQuantity::Inductance.descriptor()?,
                LcInterval::exact(four, &mut budget)?,
                &mut budget,
            )?,
            LcInput::new(
                LcQuantity::Capacitance,
                &LcQuantity::Capacitance.descriptor()?,
                exact(1, &mut budget)?,
                &mut budget,
            )?,
        ],
        &mut budget,
    )?;
    let undecided = LcWaveformDeclaration::new(
        &undecided_root,
        &positions,
        &[],
        &repeated_embeddings,
        &[],
        &mut budget,
    )?;
    assert_eq!(
        undecided.check_element_ratio(&mut budget)?,
        LcWaveformRatioCheck::Unresolved
    );
    Ok(())
}
