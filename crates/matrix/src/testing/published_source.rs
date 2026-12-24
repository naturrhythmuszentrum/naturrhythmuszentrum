// SPDX-License-Identifier: AGPL-3.0-only
//! Shared checked published-source fixtures for matrix tests.
#![allow(clippy::redundant_pub_crate)]

use crate::reading_testing::{Fixture, matrix, real};
use crate::{EntryTicket, ReadingAdapter, ReadingCoverage};
use nrz_bindings::Limits;
use nrz_bindings::readings::algebra::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_bindings::readings::algebra::syntax::{
    AtomicSort, Declaration as AlgebraDeclaration, Environment, Field, Sort,
};
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
    Representation, RepresentationDefinition,
};
use nrz_bindings::{
    BindingSymbols, Budget, CheckedDeclarations, CheckedExpression, CheckedNumericalInput,
    CheckedNumericalInputSources, CompanionKind, Context, Declaration, Descriptor, Evidence,
    ExponentPolicy, Kind, LcQuantity, LcRelation, LcWaveformBinding, LcWaveformDeclaration,
    LcWaveformDeclarationToken, LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition,
    LcWaveformRole, Measure, NumericalInputNode, NumericalInputRequest, ReferenceDefinition,
    Registry, Role, Scale,
};
use std::rc::Rc;

/// Two original arguments under one checked declarations owner.
pub(crate) fn original_pair() -> TestResult<(
    Rc<CheckedDeclarations>,
    Rc<CheckedExpression>,
    Rc<CheckedExpression>,
)> {
    let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let scaled = scaled_current(&mut Budget::new(limits())?)?;
    let mut context = Context::with_cas_limits(
        Registry::new(ExponentPolicy::Rational),
        limits(),
        Environment {
            declarations: ["angle", "scaled"]
                .into_iter()
                .map(|key| AlgebraDeclaration {
                    key: key.into(),
                    display_name: key.into(),
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                })
                .collect(),
            ..Environment::default()
        },
        limits(),
    )?;
    context.declare(
        "angle".into(),
        Declaration::Input {
            descriptor: radian,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    context.declare(
        "scaled".into(),
        Declaration::Input {
            descriptor: scaled,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let single = Rc::new(context.check(&context.parse("entry:single", "angle")?)?);
    let composite =
        Rc::new(context.check(&context.parse("entry:triple", "scaled+scaled+scaled")?)?);
    Ok((Rc::new(context.freeze()?), single, composite))
}

/// Two distinct angle originals under one checked declarations owner.
pub(crate) fn angle_pair() -> TestResult<(
    Rc<CheckedDeclarations>,
    Rc<CheckedExpression>,
    Rc<CheckedExpression>,
)> {
    let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let mut context = Context::with_cas_limits(
        Registry::new(ExponentPolicy::Rational),
        limits(),
        Environment {
            declarations: vec![AlgebraDeclaration {
                key: "angle".into(),
                display_name: "angle".into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            }],
            ..Environment::default()
        },
        limits(),
    )?;
    context.declare(
        "angle".into(),
        Declaration::Input {
            descriptor: radian,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let single = Rc::new(context.check(&context.parse("entry:single-angle", "angle")?)?);
    let triple =
        Rc::new(context.check(&context.parse("entry:triple-angle", "angle+angle+angle")?)?);
    Ok((Rc::new(context.freeze()?), single, triple))
}

fn scaled_current(budget: &mut Budget) -> TestResult<Descriptor> {
    Ok(Descriptor::new(
        LcQuantity::CurrentAmplitude.descriptor()?.kind().clone(),
        Measure::new(
            "mA",
            Scale::Exact(nrz_bindings::Rational::from_ratio(1, 1000, budget)?),
            nrz_bindings::Rational::zero(),
        )?,
        Role::Difference,
    )?)
}

pub(crate) fn limits() -> Limits {
    Limits {
        work: 4_000_000_000,
        arithmetic_steps: 40_000_000,
        component_bits: 32_768,
        intermediate_bits: 65_536,
        output_bytes: 4_194_304,
        staged_payload_bytes: 64_000_000,
        ..Limits::default()
    }
}

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;
pub(crate) type SourceFixture = (
    LcWaveformBinding,
    Rc<CheckedNumericalInputSources>,
    Rc<nrz_bindings::readings::algebra::Cas>,
    ReadingCoverage<usize>,
);

/// Checked source and the inputs needed to seal its row in an entry table.
pub(crate) struct EntrySourceFixture {
    /// Existing published-source fixture.
    pub(crate) source: SourceFixture,
    /// Checked declaration for this row.
    pub(crate) declaration: Rc<LcWaveformDeclaration>,
    /// Original-source authentication token.
    pub(crate) token: LcWaveformDeclarationToken,
    /// Ordered row leaves.
    pub(crate) leaves: Vec<LcWaveformBinding>,
    /// Checked row schedule.
    pub(crate) nodes: Vec<NumericalInputNode>,
}

/// Build one entry-table source without duplicating waveform fixture construction.
pub(crate) fn entry_source(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    leaf_count: usize,
) -> TestResult<EntrySourceFixture> {
    source_with_leaves_and_nodes(owner, original, true, leaf_count, None, false)
}

/// Build one entry row using a checked scale conversion to coherent current.
pub(crate) fn scaled_entry_source(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    leaf_count: usize,
) -> TestResult<EntrySourceFixture> {
    source_with_leaves_and_nodes(owner, original, true, leaf_count, None, true)
}

pub(crate) fn source(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
) -> TestResult<SourceFixture> {
    source_with_leaves(owner, original, companions_required, 1)
}

pub(crate) fn source_with_leaves(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
    leaf_count: usize,
) -> TestResult<SourceFixture> {
    Ok(source_with_leaves_and_nodes(
        owner,
        original,
        companions_required,
        leaf_count,
        None,
        false,
    )?
    .source)
}

pub(crate) fn source_with_nodes(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    nodes: Vec<NumericalInputNode>,
) -> TestResult<SourceFixture> {
    Ok(source_with_leaves_and_nodes(owner, original, true, 1, Some(nodes), false)?.source)
}

#[expect(
    clippy::too_many_lines,
    reason = "the reading and companion fixture builds one checked source graph"
)]
fn source_with_leaves_and_nodes(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    companions_required: bool,
    leaf_count: usize,
    nodes_override: Option<Vec<NumericalInputNode>>,
    scaled: bool,
) -> TestResult<EntrySourceFixture> {
    let mut budget = Budget::new(limits())?;
    let quantity = if scaled {
        scaled_current(&mut budget)?
    } else {
        LcQuantity::InitialPhase.descriptor()?
    };
    let mut source = Fixture::with_limits(
        &[
            ("z", matrix(1, 1)),
            ("angle", real()),
            ("p", matrix(1, 1)),
            ("r", matrix(1, 1)),
            ("e", matrix(1, 1)),
            ("q", matrix(1, 1)),
        ],
        limits(),
    )?;
    let entry = EntryMeaning::new(
        quantity.clone(),
        ReferenceDefinition::unit("angle", &quantity)
            .map_err(|error| std::io::Error::other(format!("reference: {error:?}")))?,
        None,
        &mut budget,
    )
    .map_err(|error| std::io::Error::other(format!("entry meaning: {error:?}")))?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        &mut budget,
    )
    .map_err(|error| std::io::Error::other(format!("family: {error:?}")))?;
    let reading = source
        .define(
            &family,
            "angle",
            SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
            AffineMap::identity(1, &mut budget)?,
            vec![entry],
        )
        .map_err(|error| std::io::Error::other(format!("reading: {error:?}")))?;
    let represented = source.symbol("angle")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: represented,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )
    .map_err(|error| std::io::Error::other(format!("representation: {error:?}")))?;
    let adapter = ReadingAdapter::new(
        representation,
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        &mut budget,
    )
    .map_err(|error| std::io::Error::other(format!("adapter: {error:?}")))?;
    let coverage = ReadingCoverage::new(
        vec![EntryTicket {
            region: 0,
            index: 0,
        }],
        vec![adapter],
        Vec::new(),
        &mut budget,
    )
    .map_err(|error| std::io::Error::other(format!("coverage: {error:?}")))?;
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
        )
        .map_err(|error| std::io::Error::other(format!("companion parameters: {error:?}")))?;
        let output_symbol = source.symbol(output)?;
        companions.push(
            CompanionReading::define(
                &mut source.cas,
                &output_symbol,
                &parameters,
                std::slice::from_ref(&reading),
                &mut budget,
            )
            .map_err(|error| std::io::Error::other(format!("companion reading: {error:?}")))?,
        );
    }
    let graph = Rc::new(source.cas);
    let symbols = if scaled {
        BindingSymbols::from_numerical_point_reading(Rc::clone(&graph), &reading, &mut budget)
    } else {
        BindingSymbols::from_reading(Rc::clone(&graph), &reading, &mut budget)
    }
    .map_err(|error| std::io::Error::other(format!("binding symbols: {error:?}")))?;
    let symbols = if companions_required {
        symbols
            .with_reading_companions(&[&companions[0], &companions[1]], &mut budget)
            .map_err(|error| std::io::Error::other(format!("binding companions: {error:?}")))?
    } else {
        symbols
    };
    let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)
        .map_err(|error| std::io::Error::other(format!("root: {error:?}")))?;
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
            if scaled {
                LcWaveformRole::InitialCurrent
            } else {
                LcWaveformRole::InitialAngle
            },
            0,
            None,
            None,
            Some(0),
            quantity.clone(),
        )
        .map_err(|error| std::io::Error::other(format!("angle position: {error:?}")))?,
    ];
    let occurrences = (0..leaf_count)
        .map(|_| LcWaveformOccurrence {
            position: 2,
            source: 0,
            support: nrz_bindings::LcInterval::unbounded(),
        })
        .collect::<Vec<_>>();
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
    let mut embeddings = embeddings.to_vec();
    if !scaled {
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
        original_key: Some(if scaled { "scaled" } else { "angle" }.into()),
        conversion: quantity.conversion_to(&quantity.coherent())?,
    };
    let leaves = (0..leaf_count)
        .map(|occurrence| {
            let mut leaf = binding.clone();
            leaf.occurrence = occurrence;
            leaf
        })
        .collect::<Vec<_>>();
    let declaration = Rc::new(
        LcWaveformDeclaration::new_with_requested(
            &root,
            &positions,
            &occurrences,
            &embeddings,
            &leaves,
            std::slice::from_ref(original),
            &mut budget,
        )
        .map_err(|error| std::io::Error::other(format!("declaration: {error:?}")))?,
    );
    let token = LcWaveformDeclarationToken::admit(&declaration, &leaves, &mut budget)
        .map_err(|error| std::io::Error::other(format!("token: {error:?}")))?;
    let nodes = nodes_override.unwrap_or(match leaf_count {
        1 => vec![NumericalInputNode::Leaf(0)],
        3 => vec![
            NumericalInputNode::Leaf(0),
            NumericalInputNode::Leaf(1),
            NumericalInputNode::Add(0, 1),
            NumericalInputNode::Leaf(2),
            NumericalInputNode::Add(2, 3),
        ],
        _ => return Err("unsupported fixture leaf count".into()),
    });
    let semantic = Rc::new(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(owner),
                original: Rc::clone(original),
                requested: 0,
                declaration: Rc::clone(&declaration),
                token: &token,
                leaves: &leaves,
                nodes: &nodes,
            },
            &mut budget,
        )
        .map_err(|error| std::io::Error::other(format!("checked map: {error:?}")))?
        .authenticate_reading_sources(&mut budget)
        .map_err(|error| std::io::Error::other(format!("sources: {error:?}")))?,
    );
    Ok(EntrySourceFixture {
        source: (binding, semantic, graph, coverage),
        declaration,
        token,
        leaves,
        nodes,
    })
}
