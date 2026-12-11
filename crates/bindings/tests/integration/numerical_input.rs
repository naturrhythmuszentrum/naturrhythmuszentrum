// SPDX-License-Identifier: AGPL-3.0-only
//! Semantic input maps retain the original checked source and exact waveform join.

use std::rc::Rc;

use crate::testing::readings::{Fixture, matrix, real};
use nrz_bindings::readings::{CoordinateFamily, EntryMeaning};
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};

use nrz_bindings::{
    AdmissionError, BinaryOp, BindingSymbols, Budget, CheckedNumericalInput, Context, Declaration,
    Descriptor, Evidence, ExponentPolicy, LcQuantity, LcRelation, LcWaveformBinding,
    LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformEmbedding, LcWaveformOccurrence,
    LcWaveformPosition, LcWaveformRole, NumericalInputNode, NumericalInputRequest,
    ReferenceDefinition, Registry,
};
use nrz_cas::limits::Limits;

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn selected_reading_symbols(
    descriptor: &Descriptor,
    budget: &mut Budget,
) -> Result<BindingSymbols, Box<dyn std::error::Error>> {
    let mut source = Fixture::new(&[("z", matrix(1, 1)), ("v", real())])?;
    let entry = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("selected", descriptor)?,
        None,
        budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        budget,
    )?;
    let reading = source.define(
        &family,
        "v",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, budget)?,
        vec![entry],
    )?;
    Ok(BindingSymbols::from_reading(
        Rc::new(source.cas),
        &reading,
        budget,
    )?)
}

/// A checked original free coordinate still needs its exact declaration-bound symbol.
/// ´test:integration:numerical-input-original-leaf´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture keeps one original and one declaration together"
)]
fn numerical_input_original_leaf() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let descriptor = LcQuantity::VoltageAmplitude.descriptor()?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v0"],
    )?;
    context.declare(
        "v0".into(),
        Declaration::Input {
            descriptor: descriptor.clone(),
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let original = Rc::new(context.check(&context.parse("waveform:v0", "v0")?)?);
    let other_original = Rc::new(context.check(&context.parse("waveform:v0:other", "v0")?)?);
    let owner = Rc::new(context.freeze()?);
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        LcWaveformPosition::new(
            LcWaveformRole::Inductance,
            0,
            None,
            None,
            None,
            LcQuantity::Inductance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::Capacitance,
            0,
            None,
            None,
            None,
            LcQuantity::Capacitance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::InitialVoltage,
            0,
            None,
            None,
            Some(0),
            descriptor.clone(),
        )?,
    ];
    let occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 0,
        support: nrz_bindings::LcInterval::unbounded(),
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
    let symbols = BindingSymbols::declare(&descriptor, [1, 1], [false, false], &mut budget)?;
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: Some(owner.id().clone()),
        original_key: Some("v0".into()),
        conversion: descriptor.conversion_to(&LcQuantity::VoltageAmplitude.descriptor()?)?,
    };
    let before_declaration = budget.usage().work;
    let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&binding),
        std::slice::from_ref(&original),
        &mut budget,
    )?);
    assert_eq!(budget.usage().work - before_declaration, 35);
    let mut below = Budget::new(Limits {
        work: 34,
        ..Limits::default()
    })?;
    assert!(
        LcWaveformDeclaration::new_with_requested(
            &root,
            &positions,
            &occurrences,
            &embeddings,
            std::slice::from_ref(&binding),
            std::slice::from_ref(&original),
            &mut below,
        )
        .is_err()
    );
    let token = LcWaveformDeclarationToken::admit(
        &declaration,
        std::slice::from_ref(&binding),
        &mut budget,
    )?;
    assert!(matches!(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&other_original),
                requested: 0,
                declaration: Rc::clone(&declaration),
                token: &token,
                leaves: std::slice::from_ref(&binding),
                nodes: &[NumericalInputNode::Leaf(0)],
            },
            &mut budget
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let checked = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner: Rc::clone(&owner),
            original: Rc::clone(&original),
            requested: 0,
            declaration: Rc::clone(&declaration),
            token: &token,
            leaves: std::slice::from_ref(&binding),
            nodes: &[NumericalInputNode::Leaf(0)],
        },
        &mut budget,
    )?;
    checked.check_leaf(0, &binding, &mut budget)?;
    assert_eq!(checked.nodes(), [NumericalInputNode::Leaf(0)]);
    let substituted = LcWaveformBinding {
        symbols: BindingSymbols::declare(&descriptor, [1, 1], [false, false], &mut budget)?,
        ..binding.clone()
    };
    assert_eq!(
        checked.check_leaf(0, &substituted, &mut budget),
        Err(AdmissionError::ValueMismatch)
    );
    assert!(matches!(
        checked.authenticate_reading_sources(&mut budget),
        Err(AdmissionError::ValueMismatch)
    ));
    let source_binding = LcWaveformBinding {
        symbols: selected_reading_symbols(&descriptor, &mut budget)?,
        ..binding
    };
    let source_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&source_binding),
        std::slice::from_ref(&original),
        &mut budget,
    )?);
    let source_token = LcWaveformDeclarationToken::admit(
        &source_declaration,
        std::slice::from_ref(&source_binding),
        &mut budget,
    )?;
    let source_map = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner: Rc::clone(&owner),
            original: Rc::clone(&original),
            requested: 0,
            declaration: Rc::clone(&source_declaration),
            token: &source_token,
            leaves: std::slice::from_ref(&source_binding),
            nodes: &[NumericalInputNode::Leaf(0)],
        },
        &mut budget,
    )?;
    assert_eq!(
        source_map
            .authenticate_reading_sources(&mut budget)?
            .source_count(),
        1
    );
    assert!(matches!(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&source_declaration),
                token: &source_token,
                leaves: std::slice::from_ref(&source_binding),
                nodes: &[NumericalInputNode::Leaf(0), NumericalInputNode::Leaf(0)],
            },
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));

    let mut constant_context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v0"],
    )?;
    constant_context.declare(
        "v0".into(),
        Declaration::Constant {
            descriptor: descriptor.clone(),
            value: nrz_cas::Rational::one(),
            evidence: Evidence::default(),
        },
    )?;
    let constant_original =
        Rc::new(constant_context.check(&constant_context.parse("waveform:constant", "v0")?)?);
    let constant_owner = Rc::new(constant_context.freeze()?);
    let constant_binding = LcWaveformBinding {
        snapshot: Some(constant_owner.id().clone()),
        ..source_binding.clone()
    };
    let constant_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&constant_binding),
        std::slice::from_ref(&constant_original),
        &mut budget,
    )?);
    let constant_token = LcWaveformDeclarationToken::admit(
        &constant_declaration,
        std::slice::from_ref(&constant_binding),
        &mut budget,
    )?;
    assert!(matches!(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&constant_owner),
                original: constant_original,
                requested: 0,
                declaration: constant_declaration,
                token: &constant_token,
                leaves: std::slice::from_ref(&constant_binding),
                nodes: &[NumericalInputNode::Leaf(0)],
            },
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    for changed in [
        LcWaveformBinding {
            original_key: Some("not-v0".into()),
            ..source_binding.clone()
        },
        LcWaveformBinding {
            snapshot: Some(constant_owner.id().clone()),
            ..source_binding.clone()
        },
    ] {
        let changed_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
            &root,
            &positions,
            &occurrences,
            &embeddings,
            std::slice::from_ref(&changed),
            std::slice::from_ref(&original),
            &mut budget,
        )?);
        let changed_token = LcWaveformDeclarationToken::admit(
            &changed_declaration,
            std::slice::from_ref(&changed),
            &mut budget,
        )?;
        assert!(matches!(
            CheckedNumericalInput::new(
                NumericalInputRequest {
                    owner: Rc::clone(&owner),
                    original: Rc::clone(&original),
                    requested: 0,
                    declaration: changed_declaration,
                    token: &changed_token,
                    leaves: std::slice::from_ref(&changed),
                    nodes: &[NumericalInputNode::Leaf(0)],
                },
                &mut budget,
            ),
            Err(AdmissionError::ValueMismatch)
        ));
    }
    let wrong_selection = LcWaveformBinding {
        selection: 1,
        ..source_binding.clone()
    };
    let selected_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&wrong_selection),
        std::slice::from_ref(&original),
        &mut budget,
    )?);
    let selected_token = LcWaveformDeclarationToken::admit(
        &selected_declaration,
        std::slice::from_ref(&wrong_selection),
        &mut budget,
    )?;
    let selected_map = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner,
            original,
            requested: 0,
            declaration: selected_declaration,
            token: &selected_token,
            leaves: std::slice::from_ref(&wrong_selection),
            nodes: &[NumericalInputNode::Leaf(0)],
        },
        &mut budget,
    )?;
    assert!(matches!(
        selected_map.authenticate_reading_sources(&mut budget),
        Err(AdmissionError::ValueMismatch)
    ));
    Ok(())
}

/// A signed product keeps both original sources when their symbols have distinct owners.
/// ´test:integration:numerical-input-signed-product´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the two-source declaration and syntax are one fixture"
)]
fn numerical_input_signed_product() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let ratio = LcQuantity::AmplitudeRatio.descriptor()?;
    let coherent_current = LcQuantity::CurrentAmplitude.descriptor()?;
    let current = coherent_current.clone();
    let mut registry = Registry::new(ExponentPolicy::Rational);
    registry.register_binary(
        BinaryOp::Multiply,
        ratio.kind().clone(),
        current.kind().clone(),
        LcQuantity::VoltageAmplitude.descriptor()?.kind().clone(),
    )?;
    registry.register_binary(
        BinaryOp::Divide,
        ratio.kind().clone(),
        ratio.kind().clone(),
        nrz_bindings::Kind::Ratio,
    )?;
    registry.register_binary(
        BinaryOp::Multiply,
        current.kind().clone(),
        current.kind().clone(),
        nrz_bindings::Kind::Named(
            "squared current".into(),
            Box::new(nrz_bindings::Dimension::integers([0, 0, 0, 2, 0, 0, 0])?),
        ),
    )?;
    let mut context = Context::with_real_symbols(registry, Limits::default(), &["r", "i0", "i1"])?;
    for (name, descriptor) in [("r", &ratio), ("i0", &current), ("i1", &current)] {
        context.declare(
            name.into(),
            Declaration::Input {
                descriptor: descriptor.clone(),
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
    }
    let original = Rc::new(context.check(&context.parse("waveform:phase", "-(r*i0)")?)?);
    let unsupported = Rc::new(context.check(&context.parse("waveform:division", "r/r")?)?);
    let same_kind = Rc::new(context.check(&context.parse("waveform:product", "i0*i1")?)?);
    let owner = Rc::new(context.freeze()?);
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
    let positions = [
        LcWaveformPosition::new(
            LcWaveformRole::Inductance,
            0,
            None,
            None,
            None,
            LcQuantity::Inductance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::Capacitance,
            0,
            None,
            None,
            None,
            LcQuantity::Capacitance.descriptor()?,
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::ElementRatio,
            0,
            None,
            None,
            Some(0),
            ratio.clone(),
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::InitialCurrent,
            0,
            None,
            None,
            Some(1),
            current.clone(),
        )?,
    ];
    let occurrences = [
        LcWaveformOccurrence {
            position: 2,
            source: 0,
            support: nrz_bindings::LcInterval::unbounded(),
        },
        LcWaveformOccurrence {
            position: 3,
            source: 1,
            support: nrz_bindings::LcInterval::unbounded(),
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
    let leaves = [
        LcWaveformBinding {
            occurrence: 0,
            selection: 0,
            symbols: selected_reading_symbols(&ratio, &mut budget)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some("r".into()),
            conversion: ratio.conversion_to(&LcQuantity::AmplitudeRatio.descriptor()?)?,
        },
        LcWaveformBinding {
            occurrence: 1,
            selection: 0,
            symbols: selected_reading_symbols(&current, &mut budget)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some("i0".into()),
            conversion: current.conversion_to(&LcQuantity::CurrentAmplitude.descriptor()?)?,
        },
    ];
    assert_ne!(leaves[0].symbols.value(), leaves[1].symbols.value());
    let first_root = leaves[0]
        .symbols
        .value()
        .reading()
        .ok_or("first reading")?
        .family()
        .root();
    let second_root = leaves[1]
        .symbols
        .value()
        .reading()
        .ok_or("second reading")?
        .family()
        .root();
    assert_eq!(first_root.logical_id(), second_root.logical_id());
    assert_ne!(first_root, second_root);
    let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        &leaves,
        &[Rc::clone(&original), Rc::clone(&unsupported)],
        &mut budget,
    )?);
    let token = LcWaveformDeclarationToken::admit(&declaration, &leaves, &mut budget)?;
    assert!(matches!(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&declaration),
                token: &token,
                leaves: &leaves,
                nodes: &[
                    NumericalInputNode::Leaf(1),
                    NumericalInputNode::Leaf(0),
                    NumericalInputNode::Mul(0, 1),
                    NumericalInputNode::Neg(2),
                ],
            },
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    assert!(matches!(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&unsupported),
                requested: 1,
                declaration: Rc::clone(&declaration),
                token: &token,
                leaves: &leaves,
                nodes: &[
                    NumericalInputNode::Leaf(0),
                    NumericalInputNode::Leaf(0),
                    NumericalInputNode::Mul(0, 1),
                ],
            },
            &mut budget,
        ),
        Err(AdmissionError::UnsupportedRecipe)
    ));
    let checked = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner: Rc::clone(&owner),
            original: Rc::clone(&original),
            requested: 0,
            declaration: Rc::clone(&declaration),
            token: &token,
            leaves: &leaves,
            nodes: &[
                NumericalInputNode::Leaf(0),
                NumericalInputNode::Leaf(1),
                NumericalInputNode::Mul(0, 1),
                NumericalInputNode::Neg(2),
            ],
        },
        &mut budget,
    )?;
    checked.check_leaf(0, &leaves[0], &mut budget)?;
    checked.check_leaf(1, &leaves[1], &mut budget)?;
    assert_eq!(
        checked
            .authenticate_reading_sources(&mut budget)?
            .source_count(),
        2
    );
    let same_positions = [
        positions[0].clone(),
        positions[1].clone(),
        positions[3].clone(),
        LcWaveformPosition::new(
            LcWaveformRole::CurrentSample,
            0,
            Some(0),
            None,
            Some(1),
            current.clone(),
        )?,
    ];
    let same_occurrences = [
        LcWaveformOccurrence {
            position: 2,
            source: 1,
            support: nrz_bindings::LcInterval::unbounded(),
        },
        LcWaveformOccurrence {
            position: 3,
            source: 2,
            support: nrz_bindings::LcInterval::unbounded(),
        },
    ];
    let same_leaves = [
        LcWaveformBinding {
            occurrence: 0,
            selection: 0,
            symbols: selected_reading_symbols(&current, &mut budget)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some("i0".into()),
            conversion: current.conversion_to(&coherent_current)?,
        },
        LcWaveformBinding {
            occurrence: 1,
            selection: 0,
            symbols: selected_reading_symbols(&current, &mut budget)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some("i1".into()),
            conversion: current.conversion_to(&coherent_current)?,
        },
    ];
    let same_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &same_positions,
        &same_occurrences,
        &embeddings,
        &same_leaves,
        std::slice::from_ref(&same_kind),
        &mut budget,
    )?);
    let same_token =
        LcWaveformDeclarationToken::admit(&same_declaration, &same_leaves, &mut budget)?;
    let mut same_request = |leaves: &[LcWaveformBinding], nodes: &[NumericalInputNode]| {
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&same_kind),
                requested: 0,
                declaration: Rc::clone(&same_declaration),
                token: &same_token,
                leaves,
                nodes,
            },
            &mut budget,
        )
    };
    assert!(matches!(
        same_request(
            &same_leaves,
            &[
                NumericalInputNode::Leaf(1),
                NumericalInputNode::Leaf(0),
                NumericalInputNode::Mul(0, 1),
            ],
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let same_checked = same_request(
        &same_leaves,
        &[
            NumericalInputNode::Leaf(0),
            NumericalInputNode::Leaf(1),
            NumericalInputNode::Mul(0, 1),
        ],
    )?;
    assert_eq!(
        same_checked
            .authenticate_reading_sources(&mut budget)?
            .source_count(),
        2
    );
    let mut aliased = same_leaves.clone();
    aliased[1].symbols = aliased[0].symbols.clone();
    let aliased_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &same_positions,
        &same_occurrences,
        &embeddings,
        &aliased,
        std::slice::from_ref(&same_kind),
        &mut budget,
    )?);
    let aliased_token =
        LcWaveformDeclarationToken::admit(&aliased_declaration, &aliased, &mut budget)?;
    let aliased_checked = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner,
            original: same_kind,
            requested: 0,
            declaration: aliased_declaration,
            token: &aliased_token,
            leaves: &aliased,
            nodes: &[
                NumericalInputNode::Leaf(0),
                NumericalInputNode::Leaf(1),
                NumericalInputNode::Mul(0, 1),
            ],
        },
        &mut budget,
    )?;
    assert!(matches!(
        aliased_checked.authenticate_reading_sources(&mut budget),
        Err(AdmissionError::ValueMismatch)
    ));
    Ok(())
}
