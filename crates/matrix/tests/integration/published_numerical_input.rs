// SPDX-License-Identifier: AGPL-3.0-only
//! A published map seals original syntax and a uniform tile envelope before pins exist.

use std::rc::Rc;

use crate::reading_testing::{Fixture, matrix, real};
use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_bindings::readings::algebra::{
    CriticalIndexRange, FaultKind, SupportInterval, WaveformSupport, limits::BudgetKind,
    pi_bounds::PiBoundCertificate,
};
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedNumericalInput, CheckedNumericalInputEntries,
    CheckedNumericalInputSources, CheckedTrigLowering, CompanionKind, Context, Declaration,
    Evidence, ExponentPolicy, LcQuantity, LcRelation, LcWaveformBinding, LcWaveformDeclaration,
    LcWaveformDeclarationToken, LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition,
    LcWaveformRole, Limits, NumericalInputEntry, NumericalInputNode, NumericalInputRequest,
    Rational, ReferenceDefinition, Registry, TrigApplication, TrigBuiltin,
};
use nrz_matrix::{
    ExecutionAccount, Heap, HeapLimits, NumericalInputEnvelope, NumericalInputFailure,
    PreparedPublishedEntryRow, PreparedPublishedNumericalInput, SincosPreparationSpec,
};
use nrz_scalar::{ArithmeticContext, Enclosure, Finite, PiBudget, PiLimits, Scalar};

type TestResult = Result<(), Box<dyn std::error::Error>>;

trait PublishedFormat: Scalar + 'static {
    fn spec<'a>(
        semantic: Rc<CheckedNumericalInputSources>,
        bindings: &'a [LcWaveformBinding],
        envelopes: &'a [NumericalInputEnvelope<Self>],
    ) -> SincosPreparationSpec<'a>;
}

impl PublishedFormat for f32 {
    fn spec<'a>(
        semantic: Rc<CheckedNumericalInputSources>,
        bindings: &'a [LcWaveformBinding],
        envelopes: &'a [NumericalInputEnvelope<Self>],
    ) -> SincosPreparationSpec<'a> {
        SincosPreparationSpec::Published32 {
            pi_goals: &[0.000_000_3],
            semantic,
            bindings,
            envelopes,
            max_degree: 12,
            sine_target: Some(1.0),
            cosine_target: None,
        }
    }
}

impl PublishedFormat for f64 {
    fn spec<'a>(
        semantic: Rc<CheckedNumericalInputSources>,
        bindings: &'a [LcWaveformBinding],
        envelopes: &'a [NumericalInputEnvelope<Self>],
    ) -> SincosPreparationSpec<'a> {
        SincosPreparationSpec::Published64 {
            pi_goals: &[5e-16],
            semantic,
            bindings,
            envelopes,
            max_degree: 12,
            sine_target: Some(1.0),
            cosine_target: None,
        }
    }
}

/// A checked original, companion source and imported constant seal one tile envelope.
/// ´test:integration:published-numerical-input-envelope´
#[test]
fn published_numerical_input_envelope() -> TestResult {
    prepare::<f32>()?;
    prepare::<f64>()
}

#[expect(
    clippy::too_many_lines,
    reason = "the fixture builds independent source and original graphs"
)]
fn prepare<P: PublishedFormat>() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let quantity = LcQuantity::InitialPhase.descriptor()?;
    let mut source = Fixture::new(&[
        ("z", matrix(1, 1)),
        ("phi", real()),
        ("p", matrix(1, 1)),
        ("r", matrix(1, 1)),
        ("e", matrix(1, 1)),
        ("q", matrix(1, 1)),
    ])?;
    let entry = EntryMeaning::new(
        quantity.clone(),
        ReferenceDefinition::unit("phi", &quantity)?,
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
        "phi",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![entry],
    )?;
    let mut companions = Vec::new();
    for (input, output, kind) in [
        ("p", "r", CompanionKind::DeterministicBound),
        ("e", "q", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &source.cas,
            &source.context,
            &source.symbol(input)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        let symbol = source.symbol(output)?;
        companions.push(CompanionReading::define(
            &mut source.cas,
            &symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )?);
    }
    let graph = Rc::new(source.cas);
    let symbols = BindingSymbols::from_reading(Rc::clone(&graph), &reading, &mut budget)?
        .with_reading_companions(&[&companions[0], &companions[1]], &mut budget)?;
    assert!(symbols.error().is_some());
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["phi"],
    )?;
    context.declare(
        "phi".into(),
        Declaration::Input {
            descriptor: quantity.clone(),
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let original = Rc::new(context.check(&context.parse("waveform:published", "2*phi")?)?);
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
            LcWaveformRole::InitialAngle,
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
        LcWaveformEmbedding {
            position: 2,
            quantity: LcQuantity::InitialPhase,
            root_input: None,
        },
    ];
    let binding = LcWaveformBinding {
        occurrence: 0,
        selection: 0,
        symbols,
        snapshot: Some(owner.id().clone()),
        original_key: Some("phi".into()),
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
    let nodes = [
        NumericalInputNode::Rational(Rational::from_ratio(2, 1, &mut budget)?),
        NumericalInputNode::Leaf(0),
        NumericalInputNode::Mul(0, 1),
    ];
    let entries = Rc::new(CheckedNumericalInputEntries::new(
        [1, 1],
        &owner,
        &[Rc::clone(&original)],
        vec![NumericalInputRequest {
            owner: Rc::clone(&owner),
            original: Rc::clone(&original),
            requested: 0,
            declaration: Rc::clone(&declaration),
            token: &token,
            leaves: std::slice::from_ref(&binding),
            nodes: &nodes,
        }],
        &[NumericalInputEntry {
            cell: 0,
            component: 0,
            row: 0,
        }],
        &[std::slice::from_ref(&binding)],
        std::slice::from_ref(&binding.symbols),
        &[&[0]],
        &mut budget,
    )?);
    let semantic = Rc::new(
        CheckedNumericalInput::new(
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
        .authenticate_reading_sources(&mut budget)?,
    );
    let arithmetic = ArithmeticContext::new()?;
    let envelopes = [NumericalInputEnvelope {
        domain: Enclosure::new(P::ZERO, P::ONE)?,
        diameter: P::from_f64_nearest(0.125),
    }];
    let mut resources = Budget::new(Limits::default())?;
    let map = PreparedPublishedNumericalInput::new(
        Rc::clone(&semantic),
        Rc::clone(&original),
        std::slice::from_ref(&binding),
        &envelopes,
        &arithmetic,
        &mut resources,
    )?;
    let mut row_budget = Budget::new(Limits::default())?;
    let row = PreparedPublishedEntryRow::new(
        Rc::clone(&entries),
        0,
        Rc::clone(&original),
        std::slice::from_ref(&binding),
        &envelopes,
        &arithmetic,
        &mut row_budget,
    )?;
    assert!(Rc::ptr_eq(row.entries(), &entries));
    assert_eq!(row.row_ordinal(), 0);
    assert_eq!(row.leaves().len(), 1);
    assert_eq!(row_budget.usage().work, resources.usage().work);
    assert_eq!(
        row.direct_bytes(),
        map.direct_bytes()
            + u64::try_from(
                std::mem::size_of::<PreparedPublishedEntryRow<P>>()
                    - std::mem::size_of::<PreparedPublishedNumericalInput<P>>()
            )?
    );
    let mut scratch = Vec::with_capacity(row.point_scratch_slots()?);
    let point = row.evaluate_point(&arithmetic, &mut scratch, |_, _| {
        Ok((P::from_f64_nearest(0.25), P::ZERO))
    })?;
    assert!(point.contains(Finite::new(P::from_f64_nearest(0.5))?));
    assert!(std::ptr::eq(map.original(), original.as_ref()));
    assert!(map.coherent_envelope().domain.lower().get() <= P::ZERO);
    assert!(map.coherent_envelope().domain.upper().get() >= P::from_u8(2));
    assert!(map.coherent_envelope().diameter > P::ZERO);
    assert!(map.direct_bytes() > 0);
    let output_pin = map.direct_bytes();
    assert_eq!(resources.usage().work, 351);
    assert_eq!(
        output_pin,
        if std::mem::size_of::<P>() == 4 {
            487
        } else {
            595
        }
    );
    assert_eq!(
        output_pin - 1,
        if std::mem::size_of::<P>() == 4 {
            486
        } else {
            594
        }
    );
    let mut short_work = Budget::new(Limits {
        work: 350,
        ..Limits::default()
    })?;
    let refused = PreparedPublishedNumericalInput::new(
        Rc::clone(&semantic),
        Rc::clone(&original),
        std::slice::from_ref(&binding),
        &envelopes,
        &arithmetic,
        &mut short_work,
    );
    assert!(matches!(
        refused,
        Err(NumericalInputFailure::Exact(fault)) if matches!(fault.kind,
            FaultKind::Exhausted { budget: BudgetKind::Work, .. })
    ));
    let mut short_bytes = Budget::new(Limits {
        output_bytes: output_pin - 1,
        ..Limits::default()
    })?;
    let refused = PreparedPublishedNumericalInput::new(
        Rc::clone(&semantic),
        Rc::clone(&original),
        std::slice::from_ref(&binding),
        &envelopes,
        &arithmetic,
        &mut short_bytes,
    );
    assert!(
        matches!(
            &refused,
            Err(NumericalInputFailure::Exact(fault)) if matches!(fault.kind,
                FaultKind::Exhausted { budget: BudgetKind::OutputBytes, .. })
        ),
        "one-below map output limit accepted"
    );
    let coordinate = CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut budget,
    )?
    .coordinate()
    .clone();
    let zero = Rational::zero();
    let support = WaveformSupport {
        argument: coordinate.clone(),
        domain: coordinate,
        intervals: vec![SupportInterval {
            lower: zero.clone(),
            upper: Rational::from_ratio(3, 1, &mut budget)?,
            lower_closed: true,
            upper_closed: true,
        }],
        sine: vec![CriticalIndexRange {
            first: zero.clone(),
            last: zero.clone(),
        }],
        cosine: vec![CriticalIndexRange {
            first: zero,
            last: Rational::from_ratio(1, 1, &mut budget)?,
        }],
        pi: PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::parse("74/375", &mut budget)?,
                Rational::parse("1/239", &mut budget)?,
            ],
            lower: Rational::parse("640/205", &mut budget)?,
            upper: Rational::parse("640/203", &mut budget)?,
        },
    };
    let mut heap = Heap::new(HeapLimits::default())?;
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
    let law_envelopes = [NumericalInputEnvelope {
        domain: Enclosure::new(P::from_f64_nearest(0.1), P::from_f64_nearest(0.2))?,
        diameter: P::from_f64_nearest(0.01),
    }];
    let law = heap.prepare_retained_sincos(
        &owner,
        &original,
        support,
        P::spec(
            Rc::clone(&semantic),
            std::slice::from_ref(&binding),
            &law_envelopes,
        ),
        &mut pi_budget,
        &arithmetic,
        &mut account,
    )?;
    heap.release_retained_sincos(law, &mut account)
        .map_err(|(error, _)| error)?;
    Ok(())
}
