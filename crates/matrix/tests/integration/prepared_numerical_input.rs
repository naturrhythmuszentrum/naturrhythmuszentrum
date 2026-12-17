// SPDX-License-Identifier: AGPL-3.0-only
//! A selected physical reading reaches a coherent original point through one live map.

use std::rc::Rc;

use crate::reading_testing::{Fixture, matrix, real};
use nrz_bindings::Limits;
use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_bindings::readings::algebra::{
    CriticalIndexRange, SupportInterval, WaveformSupport, pi_bounds::PiBoundCertificate,
};
use nrz_bindings::readings::{
    CoordinateFamily, EntryMeaning, Representation, RepresentationDefinition,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedNumericalInput, CheckedNumericalInputSources, Context,
    Declaration, Evidence, ExponentPolicy, LcQuantity, LcRelation, LcWaveformBinding,
    LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformEmbedding, LcWaveformOccurrence,
    LcWaveformPosition, LcWaveformRole, Measure, NumericalInputNode, NumericalInputRequest,
    Rational, ReferenceDefinition, Registry, Role, Scale,
};
use nrz_matrix::{
    Binding, DependencyPolicy, EntryTicket, ExecutionAccount, ExecutionLimits, Extent, Heap,
    HeapError, HeapLimits, NumericalInputFailure, OperationDraft, OperationError,
    PreparedNumericalInput, ReadingAdapter, ReadingCoverage, ReadingRegion, RetainedSincos,
    SincosPreparationSpec,
};
use nrz_scalar::{ArithmeticContext, Finite, PiBudget, PiLimits, Scalar, SincosOutput};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// A selected milliampere point enters the live inventory, but its numerical-only
/// marker denies ordinary operation binding with `MissingBinding` before descriptor checking.
/// ´test:integration:prepared-numerical-input-milliampere-selection´
#[test]
fn prepared_numerical_input_milliampere_selection() -> TestResult {
    milliampere_selection::<f32>()?;
    milliampere_selection::<f64>()
}

fn milliampere_selection<P: Scalar + 'static>() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let coherent = LcQuantity::CurrentAmplitude.descriptor()?;
    let milliampere = nrz_bindings::Descriptor::new(
        coherent.kind().clone(),
        Measure::new(
            "mA",
            Scale::Exact(Rational::from_ratio(1, 1000, &mut budget)?),
            Rational::zero(),
        )?,
        Role::Difference,
    )?;
    let mut source = Fixture::new(&[("z", matrix(1, 1)), ("i", real())])?;
    let entry = EntryMeaning::new(
        milliampere.clone(),
        ReferenceDefinition::unit("milliampere", &milliampere)?,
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
        "i",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![entry],
    )?;
    let family_symbol = source.symbol("i")?;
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
    let limits = ExecutionLimits::default();
    let operation = OperationDraft::copy(vec![crate::binding_testing::shape(1, 1, &coherent)?])
        .check(limits)?;
    assert!(matches!(
        Binding::<P, P>::from_symbols(operation, vec![selected], limits).validate(&mut heap),
        Err(OperationError::Heap(HeapError::MissingBinding))
    ));
    Ok(())
}

/// A point map retains its selected source through an equal-valued new version.
/// ´test:integration:prepared-numerical-input-point´
#[test]
fn prepared_numerical_input_point() -> TestResult {
    point::<f32>(false, false, TrigCase::Absent)?;
    point::<f64>(false, false, TrigCase::Absent)
}

/// A milliampere source passes through one leaf conversion and one root conversion.
/// ´test:integration:prepared-numerical-input-milliampere-conversion´
#[test]
fn prepared_numerical_input_milliampere_conversion() -> TestResult {
    point::<f32>(true, false, TrigCase::Absent)?;
    point::<f64>(true, false, TrigCase::Absent)
}

/// A checked exact rational node is imported once and retained for native use.
/// ´test:integration:prepared-numerical-input-rational-import´
#[test]
fn prepared_numerical_input_rational_import() -> TestResult {
    point::<f32>(false, true, TrigCase::Absent)?;
    point::<f64>(false, true, TrigCase::Absent)
}

/// A checked composite angle keeps its selected leaf and original in one retained law.
/// ´test:integration:retained-sincos-composite-input´
#[test]
fn retained_sincos_composite_input() -> TestResult {
    point::<f32>(false, true, TrigCase::Outside)?;
    point::<f64>(false, true, TrigCase::Outside)?;
    point::<f32>(false, true, TrigCase::Inside)?;
    point::<f64>(false, true, TrigCase::Inside)
}

/// The trigonometric fixture's support relationship.
#[derive(Clone, Copy)]
enum TrigCase {
    /// Exercise a numerical map without sine/cosine.
    Absent,
    /// The coherent root belongs to the certified support.
    Inside,
    /// The coherent root lies outside the certified support.
    Outside,
}

trait TrigFormat: Scalar + 'static {
    fn spec<'a>(
        semantic: Rc<CheckedNumericalInputSources>,
        bindings: &'a [LcWaveformBinding],
        selections: &'a [nrz_matrix::ValueBinding<Self>],
    ) -> SincosPreparationSpec<'a>;
    fn evaluate(
        law: &RetainedSincos,
        heap: &Heap,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<SincosOutput<Self>, nrz_matrix::PreparedTrigFailure>;
    fn bare(
        law: &RetainedSincos,
        value: Self,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<Self>, nrz_matrix::PreparedTrigFailure>;
}

impl TrigFormat for f32 {
    fn spec<'a>(
        semantic: Rc<CheckedNumericalInputSources>,
        bindings: &'a [LcWaveformBinding],
        selections: &'a [nrz_matrix::ValueBinding<Self>],
    ) -> SincosPreparationSpec<'a> {
        SincosPreparationSpec::Composite32 {
            pi_goals: &[0.000_000_3_f32],
            semantic,
            bindings,
            selections,
            max_degree: 12,
            sine_target: Some(0.01),
            cosine_target: Some(0.01),
        }
    }
    fn evaluate(
        law: &RetainedSincos,
        heap: &Heap,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<SincosOutput<Self>, nrz_matrix::PreparedTrigFailure> {
        law.evaluate_composite_f32(heap, context, account)
    }
    fn bare(
        law: &RetainedSincos,
        value: Self,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<Self>, nrz_matrix::PreparedTrigFailure> {
        law.evaluate_f32(0, value, context)
    }
}

impl TrigFormat for f64 {
    fn spec<'a>(
        semantic: Rc<CheckedNumericalInputSources>,
        bindings: &'a [LcWaveformBinding],
        selections: &'a [nrz_matrix::ValueBinding<Self>],
    ) -> SincosPreparationSpec<'a> {
        SincosPreparationSpec::Composite64 {
            pi_goals: &[5e-16_f64],
            semantic,
            bindings,
            selections,
            max_degree: 12,
            sine_target: Some(0.01),
            cosine_target: Some(0.01),
        }
    }
    fn evaluate(
        law: &RetainedSincos,
        heap: &Heap,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<SincosOutput<Self>, nrz_matrix::PreparedTrigFailure> {
        law.evaluate_composite_f64(heap, context, account)
    }
    fn bare(
        law: &RetainedSincos,
        value: Self,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<Self>, nrz_matrix::PreparedTrigFailure> {
        law.evaluate_f64(0, value, context)
    }
}

#[expect(
    clippy::too_many_lines,
    reason = "the original, graph and live reading are one fixture"
)]
fn point<P: TrigFormat>(milliampere: bool, rational: bool, trig_case: TrigCase) -> TestResult {
    let trig = !matches!(trig_case, TrigCase::Absent);
    let outside = matches!(trig_case, TrigCase::Outside);
    let mut budget = Budget::new(Limits::default())?;
    let (quantity, source_name, original_name, role) = if trig {
        (
            LcQuantity::InitialPhase.descriptor()?,
            "phi",
            "phi",
            LcWaveformRole::InitialAngle,
        )
    } else if milliampere {
        let coherent = LcQuantity::CurrentAmplitude.descriptor()?;
        (
            nrz_bindings::Descriptor::new(
                coherent.kind().clone(),
                Measure::new(
                    "mA",
                    Scale::Exact(Rational::from_ratio(1, 1000, &mut budget)?),
                    Rational::zero(),
                )?,
                Role::Difference,
            )?,
            "i",
            "i0",
            LcWaveformRole::InitialCurrent,
        )
    } else {
        (
            LcQuantity::VoltageAmplitude.descriptor()?,
            "v",
            "v0",
            LcWaveformRole::InitialVoltage,
        )
    };
    let mut source = Fixture::new(&[("z", matrix(1, 1)), (source_name, real())])?;
    let entry = EntryMeaning::new(
        quantity.clone(),
        ReferenceDefinition::unit(source_name, &quantity)?,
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
        source_name,
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![entry],
    )?;
    let family_symbol = source.symbol(source_name)?;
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
    let symbols = if milliampere {
        BindingSymbols::from_numerical_point_reading(Rc::clone(&graph), &reading, &mut budget)?
    } else {
        BindingSymbols::from_reading(Rc::clone(&graph), &reading, &mut budget)?
    };
    let mut heap = Heap::new(HeapLimits::default())?;
    let imported = heap.import_readings(
        graph,
        coverage,
        Vec::new(),
        &[ReadingRegion {
            extent: Extent::new(1, 1)?,
            values: vec![if outside {
                P::from_f64_nearest(2.0)
            } else {
                P::ONE
            }],
        }],
        DependencyPolicy::Entries,
        &mut budget,
    )?;
    let selected = heap.select_reading(&imported.bindings()[0], &mut budget)?;

    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &[original_name],
    )?;
    context.declare(
        original_name.into(),
        Declaration::Input {
            descriptor: quantity.clone(),
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let original_text = if trig {
        "2*phi"
    } else if rational {
        "2*v0"
    } else if milliampere {
        "1*i0"
    } else {
        original_name
    };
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
        LcWaveformPosition::new(role, 0, None, None, Some(0), quantity.clone())?,
    ];
    let occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 0,
        support: nrz_bindings::LcInterval::unbounded(),
    }];
    let mut embeddings = vec![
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
    if trig {
        embeddings.push(LcWaveformEmbedding {
            position: 2,
            quantity: LcQuantity::InitialPhase,
            root_input: None,
        });
    }
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: Some(owner.id().clone()),
        original_key: Some(original_name.into()),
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
    let nodes = if rational || milliampere {
        vec![
            NumericalInputNode::Rational(Rational::from_ratio(
                if rational { 2 } else { 1 },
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
            owner: Rc::clone(&owner),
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
    if trig {
        let coordinate = nrz_bindings::CheckedTrigLowering::new(
            &owner,
            nrz_bindings::TrigApplication::builtin(nrz_bindings::TrigBuiltin::Sine, &original),
            &mut budget,
        )?
        .coordinate()
        .clone();
        let mut pi_terms = Budget::new(Limits::default())?;
        let zero = Rational::zero();
        let support = WaveformSupport {
            argument: coordinate.clone(),
            domain: coordinate,
            intervals: vec![SupportInterval {
                lower: zero.clone(),
                upper: Rational::from_ratio(3, 1, &mut pi_terms)?,
                lower_closed: true,
                upper_closed: true,
            }],
            sine: vec![CriticalIndexRange {
                first: zero.clone(),
                last: zero.clone(),
            }],
            cosine: vec![CriticalIndexRange {
                first: zero,
                last: Rational::from_ratio(1, 1, &mut pi_terms)?,
            }],
            pi: PiBoundCertificate {
                version: 1,
                terms: [2, 1],
                sums: [
                    Rational::parse("74/375", &mut pi_terms)?,
                    Rational::parse("1/239", &mut pi_terms)?,
                ],
                lower: Rational::parse("640/205", &mut pi_terms)?,
                upper: Rational::parse("640/203", &mut pi_terms)?,
            },
        };
        let wrong_original = Rc::new((*original).clone());
        let wrong = PreparedNumericalInput::new(
            &heap,
            Rc::clone(&semantic),
            wrong_original,
            std::slice::from_ref(&binding),
            &selected,
            &arithmetic,
            &mut budget,
        );
        assert!(matches!(wrong, Err(NumericalInputFailure::Original)));
        let mut account = ExecutionAccount::new(Budget::new(Limits {
            work: 4_000_000_000,
            arithmetic_steps: 40_000_000,
            component_bits: 32_768,
            intermediate_bits: 65_536,
            output_bytes: 4_194_304,
            staged_payload_bytes: 64_000_000,
            ..Limits::default()
        })?)?;
        let mut pi_budget = PiBudget::new(PiLimits {
            work: 2_000_000,
            steps: 100,
            staged_bytes: 4096,
            output_bytes: 8192,
        });
        let before_residence = heap.residence(&mut account, 1000)?;
        let attempted = heap.prepare_retained_sincos(
            &owner,
            &original,
            support,
            P::spec(
                Rc::clone(&semantic),
                std::slice::from_ref(&binding),
                &selected,
            ),
            &mut pi_budget,
            &arithmetic,
            &mut account,
        );
        if outside {
            assert!(matches!(
                attempted,
                Err(nrz_matrix::RetainedSincosError::Prepared(
                    nrz_matrix::PreparedTrigFailure::SupportMismatch
                ))
            ));
            let after_residence = heap.residence(&mut account, 1000)?;
            assert_eq!(
                format!("{before_residence:?}"),
                format!("{after_residence:?}")
            );
            return Ok(());
        }
        let law = attempted?;
        assert!(matches!(
            P::bare(&law, P::from_f64_nearest(2.0), &arithmetic),
            Err(nrz_matrix::PreparedTrigFailure::InputMapMismatch)
        ));
        let foreign_heap = Heap::new(HeapLimits::default())?;
        assert!(matches!(
            P::evaluate(&law, &foreign_heap, &arithmetic, &mut account),
            Err(nrz_matrix::PreparedTrigFailure::Ownership(_))
        ));
        let mut foreign_account = ExecutionAccount::new(Budget::new(Limits {
            work: 4_000_000_000,
            ..Limits::default()
        })?)?;
        assert!(matches!(
            P::evaluate(&law, &heap, &arithmetic, &mut foreign_account),
            Err(nrz_matrix::PreparedTrigFailure::Ownership(_))
        ));
        let result = P::evaluate(&law, &heap, &arithmetic, &mut account)?;
        assert!(result.sine.lower().get() > P::from_f64_nearest(0.8));
        assert!(result.sine.upper().get() < P::ONE);
        assert!(result.cosine.lower().get() > P::from_f64_nearest(-0.5));
        assert!(result.cosine.upper().get() < P::from_f64_nearest(-0.3));
        heap.replace_reading_entries(&imported.bindings()[0], &[P::ONE], &mut budget)?;
        assert!(matches!(
            P::evaluate(&law, &heap, &arithmetic, &mut account),
            Err(nrz_matrix::PreparedTrigFailure::Input(
                NumericalInputFailure::Live(_)
            ))
        ));
        let extra = heap.retain_retained_sincos(&law, &mut account)?;
        heap.release_retained_sincos(extra, &mut account)
            .map_err(|(error, _)| error)?;
        heap.release_retained_sincos(law, &mut account)
            .map_err(|(error, _)| error)?;
        assert!(matches!(
            heap.reconcile_detached(&mut account, 1000, None),
            nrz_matrix::ScanOutcome::Complete
        ));
        return Ok(());
    }
    if rational {
        let preparation_bytes = if std::mem::size_of::<P>() == 4 {
            1037
        } else {
            1121
        };
        let native_bytes = if std::mem::size_of::<P>() == 4 {
            1060
        } else {
            1168
        };
        let direct_bytes = if std::mem::size_of::<P>() == 4 {
            1028
        } else {
            1104
        };
        let mut map_budget = Budget::new(Limits {
            work: 351,
            output_bytes: preparation_bytes,
            ..Limits::default()
        })?;
        let map = PreparedNumericalInput::new(
            &heap,
            Rc::clone(&semantic),
            Rc::clone(&original),
            std::slice::from_ref(&binding),
            &selected,
            &arithmetic,
            &mut map_budget,
        )?;
        assert_eq!(map_budget.usage().work, 351);
        assert_eq!(map.direct_bytes(), direct_bytes);
        let mut below_work = Budget::new(Limits {
            work: 350,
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
            work: 7,
            output_bytes: native_bytes,
            ..Limits::default()
        })?;
        let value = map.apply(&heap, &arithmetic, &mut native_budget)?;
        assert_eq!(native_budget.usage().work, 7);
        assert!(value.contains(Finite::new(P::from_f64_nearest(2.0))?));
        let mut native_below_work = Budget::new(Limits {
            work: 6,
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
        return Ok(());
    }
    if milliampere {
        let preparation_bytes = if std::mem::size_of::<P>() == 4 {
            1042
        } else {
            1126
        };
        let native_bytes = if std::mem::size_of::<P>() == 4 {
            1060
        } else {
            1168
        };
        let direct_bytes = if std::mem::size_of::<P>() == 4 {
            1028
        } else {
            1104
        };
        let mut map_budget = Budget::new(Limits {
            work: 475,
            output_bytes: preparation_bytes,
            ..Limits::default()
        })?;
        let map = PreparedNumericalInput::new(
            &heap,
            Rc::clone(&semantic),
            Rc::clone(&original),
            std::slice::from_ref(&binding),
            &selected,
            &arithmetic,
            &mut map_budget,
        )?;
        assert_eq!(map_budget.usage().work, 475);
        assert_eq!(map.direct_bytes(), direct_bytes);
        let mut below_work = Budget::new(Limits {
            work: 474,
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
            work: 7,
            output_bytes: native_bytes,
            ..Limits::default()
        })?;
        let value = map.apply(&heap, &arithmetic, &mut native_budget)?;
        assert_eq!(native_budget.usage().work, 7);
        assert!(value.contains(Finite::new(P::from_f64_nearest(0.001))?));
        let mut native_below_work = Budget::new(Limits {
            work: 6,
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
        return Ok(());
    }
    let preparation_bytes = if std::mem::size_of::<P>() == 4 {
        1020
    } else {
        1088
    };
    let native_bytes = if std::mem::size_of::<P>() == 4 {
        1028
    } else {
        1104
    };
    let direct_bytes = if std::mem::size_of::<P>() == 4 {
        1012
    } else {
        1072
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
