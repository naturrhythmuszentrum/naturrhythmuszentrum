// SPDX-License-Identifier: AGPL-3.0-only
//! A selected physical reading reaches a coherent original point through one live map.

use std::rc::Rc;

use crate::reading_testing::{Fixture, matrix, real};
use nrz_bindings::Limits;
use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_bindings::readings::{
    CoordinateFamily, EntryMeaning, Representation, RepresentationDefinition,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedNumericalInput, Context, Declaration, Evidence, ExponentPolicy,
    LcQuantity, LcRelation, LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken,
    LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition, LcWaveformRole,
    NumericalInputNode, NumericalInputRequest, ReferenceDefinition, Registry,
};
use nrz_matrix::{
    DependencyPolicy, EntryTicket, Extent, Heap, HeapLimits, NumericalInputFailure,
    PreparedNumericalInput, ReadingAdapter, ReadingCoverage, ReadingRegion,
};
use nrz_scalar::{ArithmeticContext, Scalar};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// A point map retains its selected source through an equal-valued new version.
/// ´test:integration:prepared-numerical-input-point´
#[test]
fn prepared_numerical_input_point() -> TestResult {
    point::<f32>(false)?;
    point::<f64>(false)
}

/// A checked rational node refuses before the exact import route is admitted.
/// ´test:integration:prepared-numerical-input-rational-transition´
#[test]
fn prepared_numerical_input_rational_transition() -> TestResult {
    point::<f32>(true)?;
    point::<f64>(true)
}

#[expect(
    clippy::too_many_lines,
    reason = "the original, graph and live reading are one fixture"
)]
fn point<P: Scalar + 'static>(rational: bool) -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let quantity = LcQuantity::VoltageAmplitude.descriptor()?;
    let mut source = Fixture::new(&[("z", matrix(1, 1)), ("v", real())])?;
    let entry = EntryMeaning::new(
        quantity.clone(),
        ReferenceDefinition::unit("voltage", &quantity)?,
        None,
        &mut budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        &mut budget,
    )?;
    let reading = source.define(
        &family,
        "v",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![entry],
    )?;
    let family_symbol = source.symbol("v")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: family_symbol,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )?;
    let adapter = ReadingAdapter::new(
        representation,
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        &mut budget,
    )?;
    let coverage = ReadingCoverage::new(
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        vec![adapter],
        Vec::new(),
        &mut budget,
    )?;
    let graph = Rc::new(source.cas);
    let symbols = BindingSymbols::from_reading(Rc::clone(&graph), &reading, &mut budget)?;
    let mut heap = Heap::new(HeapLimits::default())?;
    let imported = heap.import_readings(
        graph,
        coverage,
        Vec::new(),
        &[ReadingRegion {
            extent: Extent::new(1, 1)?,
            values: vec![P::ONE],
        }],
        DependencyPolicy::Entries,
        &mut budget,
    )?;
    let selected = heap.select_reading(&imported.bindings()[0], &mut budget)?;

    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v0"],
    )?;
    context.declare(
        "v0".into(),
        Declaration::Input {
            descriptor: quantity.clone(),
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let original_text = if rational { "2*v0" } else { "v0" };
    let original = Rc::new(context.check(&context.parse("waveform:point", original_text)?)?);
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
            quantity.clone(),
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
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: Some(owner.id().clone()),
        original_key: Some("v0".into()),
        conversion: quantity.conversion_to(&quantity.coherent())?,
    };
    let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&binding),
        std::slice::from_ref(&original),
        &mut budget,
    )?);
    let token = LcWaveformDeclarationToken::admit(
        &declaration,
        std::slice::from_ref(&binding),
        &mut budget,
    )?;
    let nodes = if rational {
        vec![
            NumericalInputNode::Rational(nrz_bindings::Rational::from_ratio(
                2,
                1,
                &mut budget,
            )?),
            NumericalInputNode::Leaf(0),
            NumericalInputNode::Mul(0, 1),
        ]
    } else {
        vec![NumericalInputNode::Leaf(0)]
    };
    let semantic = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner,
            original: Rc::clone(&original),
            requested: 0,
            declaration,
            token: &token,
            leaves: std::slice::from_ref(&binding),
            nodes: &nodes,
        },
        &mut budget,
    )?
    .authenticate_reading_sources(&mut budget)?;
    let arithmetic = ArithmeticContext::new()?;
    let semantic = Rc::new(semantic);
    let selected = [selected];
    if rational {
        let mut refusal = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            PreparedNumericalInput::new(
                &heap,
                Rc::clone(&semantic),
                Rc::clone(&original),
                std::slice::from_ref(&binding),
                &selected,
                &arithmetic,
                &mut refusal,
            ),
            Err(NumericalInputFailure::Original)
        ));
        assert_eq!(refusal.usage().work, 1);
        let mut one_below = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(matches!(
            PreparedNumericalInput::new(
                &heap,
                semantic,
                original,
                std::slice::from_ref(&binding),
                &selected,
                &arithmetic,
                &mut one_below,
            ),
            Err(NumericalInputFailure::Exact(_))
        ));
        return Ok(());
    }
    let preparation_bytes = if std::mem::size_of::<P>() == 4 {
        952
    } else {
        968
    };
    let native_bytes = if std::mem::size_of::<P>() == 4 {
        960
    } else {
        984
    };
    let direct_bytes = if std::mem::size_of::<P>() == 4 {
        944
    } else {
        952
    };
    let mut map_budget = Budget::new(Limits {
        work: 272,
        output_bytes: preparation_bytes,
        ..Limits::default()
    })?;
    let equal_but_new = Rc::new((*original).clone());
    assert!(matches!(
        PreparedNumericalInput::new(
            &heap,
            Rc::clone(&semantic),
            equal_but_new,
            std::slice::from_ref(&binding),
            &selected,
            &arithmetic,
            &mut Budget::new(Limits::default())?,
        ),
        Err(NumericalInputFailure::Original)
    ));
    let map = PreparedNumericalInput::new(
        &heap,
        Rc::clone(&semantic),
        Rc::clone(&original),
        std::slice::from_ref(&binding),
        &selected,
        &arithmetic,
        &mut map_budget,
    )?;
    assert_eq!(map_budget.usage().work, 272);
    assert_eq!(map.direct_bytes(), direct_bytes);
    let mut below_work = Budget::new(Limits {
        work: 271,
        ..Limits::default()
    })?;
    assert!(
        PreparedNumericalInput::new(
            &heap,
            Rc::clone(&semantic),
            Rc::clone(&original),
            std::slice::from_ref(&binding),
            &selected,
            &arithmetic,
            &mut below_work
        )
        .is_err()
    );
    let mut below_bytes = Budget::new(Limits {
        output_bytes: preparation_bytes - 1,
        ..Limits::default()
    })?;
    assert!(
        PreparedNumericalInput::new(
            &heap,
            Rc::clone(&semantic),
            Rc::clone(&original),
            std::slice::from_ref(&binding),
            &selected,
            &arithmetic,
            &mut below_bytes
        )
        .is_err()
    );
    let mut native_budget = Budget::new(Limits {
        work: 3,
        output_bytes: native_bytes,
        ..Limits::default()
    })?;
    let value = map.apply(&heap, &arithmetic, &mut native_budget)?;
    assert_eq!(native_budget.usage().work, 3);
    assert_eq!(value.lower().get(), P::ONE);
    assert_eq!(value.upper().get(), P::ONE);
    let mut native_below_work = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    assert!(
        map.apply(&heap, &arithmetic, &mut native_below_work)
            .is_err()
    );
    let mut native_below_bytes = Budget::new(Limits {
        output_bytes: native_bytes - 1,
        ..Limits::default()
    })?;
    assert!(
        map.apply(&heap, &arithmetic, &mut native_below_bytes)
            .is_err()
    );
    heap.replace_reading_entries(&imported.bindings()[0], &[P::ONE], &mut budget)?;
    let mut stale_budget = Budget::new(Limits::default())?;
    assert!(map.apply(&heap, &arithmetic, &mut stale_budget).is_err());
    Ok(())
}
