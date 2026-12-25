// SPDX-License-Identifier: AGPL-3.0-only
//! Semantic input maps retain the original checked source and exact waveform join.

use std::rc::Rc;

use crate::testing::readings::{Fixture, matrix, real};
use nrz_bindings::readings::{CoordinateFamily, EntryMeaning};
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};

use nrz_bindings::{
    AdmissionError, BinaryOp, BindingSymbols, Budget, CheckedNumericalInput,
    CheckedNumericalInputEntries, CheckedSincosInterval, CheckedSincosNamedPointEntries,
    CheckedTrigLowering, Context, Declaration, Descriptor, Evidence, ExponentPolicy, LcQuantity,
    LcRelation, LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken,
    LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition, LcWaveformRole, Measure,
    NamedPointSupport, NumericalInputEntry, NumericalInputNode, NumericalInputRequest,
    ReferenceDefinition, Registry, Role, Scale, SincosEntryRow, TrigApplication, TrigBuiltin,
};
use nrz_cas::{
    FaultKind,
    limits::{BudgetKind, Limits},
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

/// Empty tile capacity retains no source rows, while a positive tile needs selections.
/// ´test:integration:numerical-input-entry-table-shape´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "empty and refused component declarations share one checked owner fixture"
)]
fn numerical_input_entry_table_shape() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let descriptor = LcQuantity::InitialPhase.descriptor()?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v0"],
    )?;
    context.declare(
        "v0".into(),
        Declaration::Input {
            descriptor,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let original = Rc::new(context.check(&context.parse("entry:original", "v0")?)?);
    let foreign = Rc::new(context.check(&context.parse("entry:foreign", "v0")?)?);
    let owner = Rc::new(context.freeze()?);
    let sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut budget,
    )?);
    let component_lowerings = || vec![vec![Rc::clone(&sine)], vec![Rc::clone(&sine)]];
    let originals = [Rc::clone(&original), Rc::clone(&original)];
    let before = budget.usage().work;
    let empty = CheckedNumericalInputEntries::new(
        [0, 2],
        &owner,
        &originals,
        Vec::new(),
        &[],
        &[],
        &[],
        &[],
        &mut budget,
    )?;
    assert_eq!(empty.shape(), [0, 2]);
    assert!(empty.row(0, 0).is_none());
    let receiver = CheckedSincosNamedPointEntries::new(
        &owner,
        Rc::new(empty),
        &[TrigBuiltin::Sine],
        component_lowerings(),
        Vec::new(),
        &mut budget,
    )?;
    assert_eq!(receiver.outputs().len(), 5);
    let required = budget.usage().work - before;
    let voltage = LcQuantity::VoltageAmplitude.descriptor()?;
    let mut voltage_context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v"],
    )?;
    voltage_context.declare(
        "v".into(),
        Declaration::Input {
            descriptor: voltage,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let voltage_original =
        Rc::new(voltage_context.check(&voltage_context.parse("entry:voltage", "v")?)?);
    let voltage_owner = Rc::new(voltage_context.freeze()?);
    let voltage_input = Rc::new(CheckedNumericalInputEntries::new(
        [0, 1],
        &voltage_owner,
        &[Rc::clone(&voltage_original)],
        Vec::new(),
        &[],
        &[],
        &[],
        &[],
        &mut budget,
    )?);
    assert!(
        CheckedTrigLowering::new(
            &voltage_owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &voltage_original),
            &mut budget
        )
        .is_err()
    );
    assert!(matches!(
        CheckedSincosNamedPointEntries::new(
            &voltage_owner,
            voltage_input,
            &[TrigBuiltin::Sine],
            vec![vec![Rc::clone(&sine)]],
            Vec::new(),
            &mut budget
        ),
        Err(nrz_bindings::NamedPointError::Correspondence)
    ));
    for symbol in receiver.outputs() {
        let target = symbol.named_point_target().ok_or("missing entry target")?;
        assert!(matches!(target.support(), NamedPointSupport::Indexed(_)));
        assert!(target.support_at(0, 0).is_none());
        assert!(target.original(0, 0).is_none());
        assert!(target.lowering(0, 0).is_none());
    }
    assert!(receiver.input().component_original(1).is_some());
    assert_eq!(required, 15_498);
    let attempt = |allowance: u64| {
        let mut bounded = Budget::new(Limits {
            work: allowance,
            ..Limits::default()
        })
        .expect("bounded budget");
        bounded
            .work(7, nrz_cas::Location::new("entry table prior spend"))
            .expect("prior spend");
        let result = (|| -> TestResult {
            let table = CheckedNumericalInputEntries::new(
                [0, 2],
                &owner,
                &originals,
                Vec::new(),
                &[],
                &[],
                &[],
                &[],
                &mut bounded,
            )?;
            CheckedSincosNamedPointEntries::new(
                &owner,
                Rc::new(table),
                &[TrigBuiltin::Sine],
                component_lowerings(),
                Vec::new(),
                &mut bounded,
            )?;
            Ok(())
        })();
        (result, bounded.usage().work)
    };
    attempt(required + 7).0?;
    let (Err(refusal), spent) = attempt(required + 6) else {
        panic!("expected empty-capacity Work refusal");
    };
    let Some(nrz_bindings::NamedPointError::Admission(AdmissionError::Algebra(fault))) =
        refusal.downcast_ref::<nrz_bindings::NamedPointError>()
    else {
        panic!("expected named-point child Work fault");
    };
    assert!(matches!(
        fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            limit: 15_504,
            needed: 15_505,
            ..
        }
    ));
    assert_eq!(spent, 15_503);
    assert!(
        CheckedNumericalInputEntries::new(
            [1, 2],
            &owner,
            &originals,
            Vec::new(),
            &[],
            &[],
            &[],
            &[],
            &mut budget,
        )
        .is_err()
    );
    assert!(
        CheckedNumericalInputEntries::new(
            [0, 0],
            &owner,
            &[],
            Vec::new(),
            &[],
            &[],
            &[],
            &[],
            &mut budget,
        )
        .is_err()
    );
    assert!(
        CheckedNumericalInputEntries::new(
            [0, 2],
            &owner,
            &[foreign],
            Vec::new(),
            &[],
            &[],
            &[],
            &[],
            &mut budget,
        )
        .is_err()
    );
    let mut other_context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v0"],
    )?;
    other_context.declare(
        "v0".into(),
        Declaration::Input {
            descriptor: LcQuantity::VoltageAmplitude.descriptor()?,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let other_owner_original =
        Rc::new(other_context.check(&other_context.parse("entry:other-owner", "v0")?)?);
    let _other_owner = other_context.freeze()?;
    assert!(
        CheckedNumericalInputEntries::new(
            [0, 2],
            &owner,
            &[Rc::clone(&original), other_owner_original],
            Vec::new(),
            &[],
            &[],
            &[],
            &[],
            &mut budget,
        )
        .is_err()
    );
    Ok(())
}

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
    let graph = Rc::new(source.cas);
    if descriptor == &descriptor.coherent() {
        Ok(BindingSymbols::from_reading(graph, &reading, budget)?)
    } else {
        Ok(BindingSymbols::from_numerical_point_reading(
            graph, &reading, budget,
        )?)
    }
}

fn selected_reading_pair(
    descriptor: &Descriptor,
    budget: &mut Budget,
) -> Result<[BindingSymbols; 2], Box<dyn std::error::Error>> {
    let mut source = Fixture::new(&[("z", matrix(2, 1)), ("v0", real()), ("v1", real())])?;
    let meaning = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("selected pair", descriptor)?,
        None,
        budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![meaning.clone(), meaning.clone()],
        budget,
    )?;
    let first = source.define(
        &family,
        "v0",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, budget)?,
        vec![meaning.clone()],
    )?;
    let second = source.define(
        &family,
        "v1",
        SelectionSpec::Entry(EntryIndex { row: 1, column: 0 }),
        AffineMap::identity(1, budget)?,
        vec![meaning],
    )?;
    let graph = Rc::new(source.cas);
    Ok([
        BindingSymbols::from_reading(Rc::clone(&graph), &first, budget)?,
        BindingSymbols::from_reading(graph, &second, budget)?,
    ])
}

/// Distinct checked rows and explicit broadcasts share one indexed receiver.
/// ´test:integration:numerical-input-entry-roles´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "distinct rows, broadcasts and role refusals use the same checked source fixture"
)]
fn numerical_input_entry_roles() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let descriptor = LcQuantity::InitialPhase.descriptor()?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["R"],
    )?;
    context.declare(
        "R".into(),
        Declaration::Input {
            descriptor: descriptor.clone(),
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let original = Rc::new(context.check(&context.parse("entry:ratio", "R")?)?);
    let other_original = Rc::new(context.check(&context.parse("entry:other", "R")?)?);
    let composite = Rc::new(context.check(&context.parse("entry:composite", "R+R")?)?);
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
            LcWaveformRole::Phase,
            0,
            Some(0),
            None,
            Some(0),
            descriptor.clone(),
        )?,
    ];
    let occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 0,
        support: nrz_bindings::LcInterval::exact(
            nrz_cas::ExactConstant::from(nrz_cas::Rational::zero()),
            &mut budget,
        )?,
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
    let bindings = [0, 1].map(|_| -> Result<_, Box<dyn std::error::Error>> {
        Ok(LcWaveformBinding {
            occurrence: 0,
            selection: 0,
            symbols: selected_reading_symbols(&descriptor, &mut budget)
                .map_err(|error| format!("selected reading: {error}"))?,
            snapshot: Some(owner.id().clone()),
            original_key: Some("R".into()),
            conversion: descriptor.conversion_to(&descriptor)?,
        })
    });
    let [first, second] = bindings;
    let first = first?;
    let second = second?;
    let declaration = |binding: &LcWaveformBinding, budget: &mut Budget| {
        LcWaveformDeclaration::new_with_requested(
            &root,
            &positions,
            &occurrences,
            &embeddings,
            std::slice::from_ref(binding),
            std::slice::from_ref(&original),
            budget,
        )
    };
    let declarations = [
        Rc::new(
            declaration(&first, &mut budget)
                .map_err(|error| format!("first declaration: {error}"))?,
        ),
        Rc::new(
            declaration(&second, &mut budget)
                .map_err(|error| format!("second declaration: {error}"))?,
        ),
    ];
    let tokens = [
        LcWaveformDeclarationToken::admit(
            &declarations[0],
            std::slice::from_ref(&first),
            &mut budget,
        )
        .map_err(|error| format!("first token: {error}"))?,
        LcWaveformDeclarationToken::admit(
            &declarations[1],
            std::slice::from_ref(&second),
            &mut budget,
        )
        .map_err(|error| format!("second token: {error}"))?,
    ];
    let nodes = [NumericalInputNode::Leaf(0)];
    let requests = || {
        [&first, &second]
            .into_iter()
            .enumerate()
            .map(|(index, binding)| NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&declarations[index]),
                token: &tokens[index],
                leaves: std::slice::from_ref(binding),
                nodes: &nodes,
            })
            .collect::<Vec<_>>()
    };
    let selected = [
        NumericalInputEntry {
            cell: 0,
            component: 0,
            row: 0,
        },
        NumericalInputEntry {
            cell: 1,
            component: 0,
            row: 1,
        },
        NumericalInputEntry {
            cell: 0,
            component: 1,
            row: 1,
        },
        NumericalInputEntry {
            cell: 1,
            component: 1,
            row: 0,
        },
    ];
    let expected = [
        std::slice::from_ref(&first),
        std::slice::from_ref(&second),
        std::slice::from_ref(&second),
        std::slice::from_ref(&first),
    ];
    let families = [first.symbols.clone(), second.symbols.clone()];
    let ordinals: [&[usize]; 2] = [&[0], &[1]];
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &selected,
            &expected,
            &[first.symbols.clone(), first.symbols.clone()],
            &ordinals,
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let unused_family = selected_reading_symbols(&descriptor, &mut budget)?;
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &selected,
            &expected,
            &[first.symbols.clone(), second.symbols.clone(), unused_family],
            &ordinals,
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let many_declarations = (0..12)
        .map(|_| declaration(&first, &mut budget).map(Rc::new))
        .collect::<Result<Vec<_>, _>>()?;
    let many_tokens = many_declarations
        .iter()
        .map(|declaration| {
            LcWaveformDeclarationToken::admit(
                declaration,
                std::slice::from_ref(&first),
                &mut budget,
            )
        })
        .collect::<Result<Vec<_>, _>>()?;
    let many_requests = || {
        many_declarations
            .iter()
            .zip(&many_tokens)
            .map(|(declaration, token)| NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(declaration),
                token,
                leaves: std::slice::from_ref(&first),
                nodes: &nodes,
            })
            .collect::<Vec<_>>()
    };
    let many_entries = (0..12)
        .map(|cell| NumericalInputEntry {
            cell,
            component: 0,
            row: cell,
        })
        .collect::<Vec<_>>();
    let many_expected = vec![std::slice::from_ref(&first); 12];
    let many_ordinals = vec![&[0_usize][..]; 12];
    let duplicate_ordinals = (0..12)
        .map(|row| {
            if row < 6 {
                &[0_usize][..]
            } else {
                &[1_usize][..]
            }
        })
        .collect::<Vec<_>>();
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [12, 1],
            &owner,
            &[Rc::clone(&original)],
            many_requests(),
            &many_entries,
            &many_expected,
            &[first.symbols.clone(), first.symbols.clone()],
            &duplicate_ordinals,
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let mut cumulative = Budget::new(Limits {
        output_bytes: 4_000,
        ..Limits::default()
    })?;
    cumulative.work(7, nrz_cas::Location::new("entry cumulative prior spend"))?;
    let Err(AdmissionError::Algebra(cumulative_fault)) = CheckedNumericalInputEntries::new(
        [12, 1],
        &owner,
        &[Rc::clone(&original)],
        many_requests(),
        &many_entries,
        &many_expected,
        std::slice::from_ref(&first.symbols),
        &many_ordinals,
        &mut cumulative,
    ) else {
        panic!("expected cumulative OutputBytes refusal");
    };
    assert!(matches!(
        cumulative_fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            limit: 4_000,
            ..
        }
    ));
    assert_eq!(cumulative.usage().work, 15_382);
    let mut repeated_token = requests();
    repeated_token[1].declaration = Rc::clone(&declarations[0]);
    repeated_token[1].token = &tokens[0];
    repeated_token[1].leaves = std::slice::from_ref(&first);
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            repeated_token,
            &selected,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &selected,
            &expected,
            &families,
            &[&[0], &[0]],
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &selected,
            &expected[..3],
            &families,
            &ordinals,
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let mut exchanged = selected;
    exchanged[0].row = 1;
    exchanged[1].row = 0;
    assert!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &exchanged,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        )
        .is_err()
    );
    let mut reordered = selected;
    reordered.swap(1, 2);
    assert!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &reordered,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        )
        .is_err()
    );
    let mut unused = selected;
    for entry in &mut unused {
        entry.row = 0;
    }
    assert!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &unused,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        )
        .is_err()
    );
    assert!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&other_original)],
            requests(),
            &selected,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        )
        .is_err()
    );
    let mut foreign_token = requests();
    foreign_token[0].token = &tokens[1];
    assert!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            foreign_token,
            &selected,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        )
        .is_err()
    );
    let mut measured = Budget::new(Limits::default())?;
    let measured_table = CheckedNumericalInputEntries::new(
        [2, 2],
        &owner,
        &[Rc::clone(&original), Rc::clone(&original)],
        requests(),
        &selected,
        &expected,
        &families,
        &ordinals,
        &mut measured,
    )?;
    let row_backing = std::mem::size_of::<LcWaveformBinding>()
        + std::mem::size_of::<Option<nrz_cas::Handle>>()
        + std::mem::size_of::<NumericalInputNode>()
        + std::mem::size_of::<nrz_cas::Handle>()
        + std::mem::size_of::<usize>();
    let direct_bytes = std::mem::size_of::<CheckedNumericalInputEntries>()
        + 2 * std::mem::size_of::<Rc<nrz_bindings::CheckedExpression>>()
        + 2 * std::mem::size_of::<nrz_bindings::CheckedNumericalInputSources>()
        + 4 * std::mem::size_of::<usize>()
        + 2 * std::mem::size_of::<BindingSymbols>()
        + 2 * row_backing;
    assert_eq!(direct_bytes, 1_240);
    assert_eq!(measured_table.retained_bytes(), direct_bytes);
    assert_eq!(direct_bytes + 2 + 2, 1_244); // Used-row and family-citation flags coexist.
    let row_work = measured.usage().work;
    assert_eq!(row_work, 5_117);
    let trial = |work: u64, bytes: u64| {
        let mut bounded = Budget::new(Limits {
            work,
            output_bytes: bytes,
            ..Limits::default()
        })
        .expect("bounded budget");
        bounded
            .work(7, nrz_cas::Location::new("entry row prior spend"))
            .expect("prior spend");
        let result = CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &selected,
            &expected,
            &families,
            &ordinals,
            &mut bounded,
        )
        .map(|_| ());
        (result, bounded.usage().work)
    };
    trial(5_124, 1_244).0?;
    let (Err(AdmissionError::Algebra(work_fault)), spent) = trial(5_123, 1_244) else {
        panic!("expected table Work refusal");
    };
    assert!(matches!(
        work_fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            limit: 5_123,
            needed: 5_124,
            ..
        }
    ));
    assert_eq!(spent, 5_122);
    let (Err(AdmissionError::Algebra(byte_fault)), spent) = trial(5_124, 1_243) else {
        panic!("expected table OutputBytes refusal");
    };
    assert!(matches!(
        byte_fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            limit: 1_243,
            needed: 1_244,
            ..
        }
    ));
    assert_eq!(spent, 5_112);
    let inputs = Rc::new(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &selected,
            &expected,
            &families,
            &ordinals,
            &mut budget,
        )
        .map_err(|error| format!("entry table: {error}"))?,
    );
    let sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut budget,
    )?);
    let cosine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Cosine, &original),
        &mut budget,
    )?);
    let component_lowerings = || {
        vec![
            vec![Rc::clone(&sine), Rc::clone(&cosine)],
            vec![Rc::clone(&sine), Rc::clone(&cosine)],
        ]
    };
    let rows = || {
        vec![
            SincosEntryRow {
                original: Rc::clone(&original),
                support: NamedPointSupport::Singleton,
            },
            SincosEntryRow {
                original: Rc::clone(&original),
                support: NamedPointSupport::DeclaredInterval {
                    lower: nrz_cas::Rational::zero(),
                    upper: nrz_cas::Rational::zero(),
                    lower_closed: true,
                    upper_closed: true,
                },
            },
        ]
    };
    let equal_other = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &other_original),
        &mut budget,
    )?);
    let mut other_instance = component_lowerings();
    other_instance[0][0] = equal_other;
    assert!(matches!(
        CheckedSincosNamedPointEntries::new(
            &owner,
            Rc::clone(&inputs),
            &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
            other_instance,
            rows(),
            &mut budget,
        ),
        Err(nrz_bindings::NamedPointError::Correspondence)
    ));
    let mut swapped = component_lowerings();
    swapped[0].swap(0, 1);
    assert!(
        CheckedSincosNamedPointEntries::new(
            &owner,
            Rc::clone(&inputs),
            &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
            swapped,
            rows(),
            &mut budget,
        )
        .is_err()
    );
    let mut open = rows();
    if let NamedPointSupport::DeclaredInterval { lower_closed, .. } = &mut open[1].support {
        *lower_closed = false;
    }
    assert!(
        CheckedSincosNamedPointEntries::new(
            &owner,
            Rc::clone(&inputs),
            &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
            component_lowerings(),
            open,
            &mut budget,
        )
        .is_err()
    );
    let mut reversed = rows();
    reversed[1].support = NamedPointSupport::DeclaredInterval {
        lower: nrz_cas::Rational::one(),
        upper: nrz_cas::Rational::zero(),
        lower_closed: true,
        upper_closed: true,
    };
    assert!(matches!(
        CheckedSincosNamedPointEntries::new(
            &owner,
            Rc::clone(&inputs),
            &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
            component_lowerings(),
            reversed,
            &mut budget,
        ),
        Err(nrz_bindings::NamedPointError::Correspondence)
    ));
    let mut wider = rows();
    wider[1].support = NamedPointSupport::DeclaredInterval {
        lower: nrz_cas::Rational::from_ratio(-1, 1, &mut budget)?,
        upper: nrz_cas::Rational::one(),
        lower_closed: true,
        upper_closed: true,
    };
    let wider_roles = CheckedSincosNamedPointEntries::new(
        &owner,
        Rc::clone(&inputs),
        &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
        component_lowerings(),
        wider,
        &mut budget,
    )?;
    assert!(matches!(
        wider_roles.outputs()[0].named_point_target().ok_or("wider target")?.support_at(1, 0),
        Some(NamedPointSupport::DeclaredInterval { lower, upper, .. })
            if lower == &nrz_cas::Rational::from_ratio(-1, 1, &mut budget)?
                && upper == &nrz_cas::Rational::one()
    ));
    let mut measured_roles = Budget::new(Limits::default())?;
    let measured_role = CheckedSincosNamedPointEntries::new(
        &owner,
        Rc::clone(&inputs),
        &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
        component_lowerings(),
        rows(),
        &mut measured_roles,
    )?;
    assert_eq!(measured_role.retained_bytes(), 16_584);
    let role_work = measured_roles.usage().work;
    let component_count = component_lowerings().len();
    let expected_role_work = 31_203 + component_count as u64;
    let role_peak = 17_720
        + component_count * std::mem::size_of::<Rc<[Rc<CheckedTrigLowering>]>>()
        + (component_count + 1) * 2 * std::mem::size_of::<usize>();
    assert_eq!(role_work, expected_role_work);
    assert_eq!(role_peak, 17_800);
    let role_trial = |work: u64, bytes: u64| {
        let mut bounded = Budget::new(Limits {
            work,
            output_bytes: bytes,
            ..Limits::default()
        })
        .expect("bounded budget");
        bounded
            .work(7, nrz_cas::Location::new("entry roles prior spend"))
            .expect("prior spend");
        let result = CheckedSincosNamedPointEntries::new(
            &owner,
            Rc::clone(&inputs),
            &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
            component_lowerings(),
            rows(),
            &mut bounded,
        )
        .map(|_| ());
        (result, bounded.usage().work)
    };
    role_trial(expected_role_work + 7, role_peak as u64).0?;
    let (Err(nrz_bindings::NamedPointError::Admission(AdmissionError::Algebra(work_fault))), spent) =
        role_trial(expected_role_work + 6, role_peak as u64)
    else {
        panic!("expected role Work refusal");
    };
    assert!(matches!(
        work_fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::Work,
            limit: 31_211,
            needed: 31_212,
            ..
        }
    ));
    assert_eq!(spent, 31_210);
    let (Err(nrz_bindings::NamedPointError::Algebra(byte_fault)), spent) =
        role_trial(expected_role_work + 7, role_peak as u64 - 1)
    else {
        panic!("expected role OutputBytes refusal");
    };
    assert!(matches!(
        byte_fault.kind,
        FaultKind::Exhausted {
            budget: BudgetKind::OutputBytes,
            limit: 17_799,
            needed: 17_800,
            ..
        }
    ));
    assert_eq!(spent, 26);
    let receiver = CheckedSincosNamedPointEntries::new(
        &owner,
        inputs,
        &[TrigBuiltin::Sine, TrigBuiltin::Cosine],
        component_lowerings(),
        rows(),
        &mut budget,
    )?;
    assert_eq!(receiver.outputs().len(), 10);
    let target = receiver.outputs()[0].named_point_target().ok_or("target")?;
    for symbol in receiver.outputs().iter().skip(1) {
        let other = symbol.named_point_target().ok_or("role target")?;
        assert!(std::ptr::eq(target.support(), other.support()));
    }
    assert!(matches!(
        target.support_at(0, 0),
        Some(NamedPointSupport::Singleton)
    ));
    assert!(matches!(
        target.support_at(1, 0),
        Some(NamedPointSupport::DeclaredInterval { .. })
    ));
    assert_eq!(target.witness_row(0, 1), Some(1));
    assert!(target.lowering(1, 1).is_some());
    assert!(target.support_at(2, 0).is_none());
    let lower = receiver.outputs()[3]
        .named_point_target()
        .ok_or("lower target")?;
    assert!(lower.original(1, 0).is_none());
    assert!(lower.lowering(1, 0).is_none());
    assert!(
        matches!(lower.endpoint_literal(1, 0), Some((radians, TrigBuiltin::Sine))
        if radians == &nrz_cas::Rational::zero())
    );
    assert!(lower.endpoint_literal(0, 0).is_none());
    let upper_cosine = receiver.outputs()[9]
        .named_point_target()
        .ok_or("upper target")?;
    assert!(matches!(
        upper_cosine.endpoint_literal(1, 0),
        Some((_, TrigBuiltin::Cosine))
    ));
    let composite_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &occurrences,
        &embeddings,
        std::slice::from_ref(&first),
        std::slice::from_ref(&composite),
        &mut budget,
    )?);
    let composite_token = LcWaveformDeclarationToken::admit(
        &composite_declaration,
        std::slice::from_ref(&first),
        &mut budget,
    )?;
    let composite_nodes = [NumericalInputNode::Leaf(0), NumericalInputNode::Add(0, 0)];
    let composite_input = Rc::new(CheckedNumericalInputEntries::new(
        [1, 1],
        &owner,
        &[Rc::clone(&composite)],
        vec![NumericalInputRequest {
            owner: Rc::clone(&owner),
            original: Rc::clone(&composite),
            requested: 0,
            declaration: Rc::clone(&composite_declaration),
            token: &composite_token,
            leaves: std::slice::from_ref(&first),
            nodes: &composite_nodes,
        }],
        &[NumericalInputEntry {
            cell: 0,
            component: 0,
            row: 0,
        }],
        &[std::slice::from_ref(&first)],
        std::slice::from_ref(&first.symbols),
        &[&[0]],
        &mut budget,
    )?);
    let composite_sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &composite),
        &mut budget,
    )?);
    let composite_source = Rc::new(
        CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&composite),
                requested: 0,
                declaration: composite_declaration,
                token: &composite_token,
                leaves: std::slice::from_ref(&first),
                nodes: &composite_nodes,
            },
            &mut budget,
        )?
        .authenticate_reading_sources(&mut budget)?,
    );
    assert!(composite_source.direct_leaf().is_none());
    assert!(matches!(
        CheckedSincosInterval::new(
            &owner,
            composite_source,
            &composite,
            std::slice::from_ref(&first),
            std::slice::from_ref(&composite_sine),
            [1, 1],
            &[(0, 0)],
            nrz_cas::Rational::zero(),
            nrz_cas::Rational::zero(),
            true,
            true,
            &mut budget,
        ),
        Err(nrz_bindings::NamedPointError::Correspondence)
    ));
    assert!(
        CheckedSincosNamedPointEntries::new(
            &owner,
            composite_input,
            &[TrigBuiltin::Sine],
            vec![vec![composite_sine]],
            vec![SincosEntryRow {
                original: Rc::clone(&composite),
                support: NamedPointSupport::DeclaredInterval {
                    lower: nrz_cas::Rational::zero(),
                    upper: nrz_cas::Rational::zero(),
                    lower_closed: true,
                    upper_closed: true,
                },
            }],
            &mut budget,
        )
        .is_err()
    );
    let pair = selected_reading_pair(&descriptor, &mut budget)?;
    let repeated_occurrences = [
        occurrences[0].clone(),
        LcWaveformOccurrence {
            position: 2,
            source: 1,
            support: occurrences[0].support.clone(),
        },
    ];
    let repeated_leaves = [
        LcWaveformBinding {
            symbols: pair[0].clone(),
            ..first.clone()
        },
        LcWaveformBinding {
            occurrence: 1,
            selection: 1,
            symbols: pair[1].clone(),
            ..first.clone()
        },
    ];
    let repeated_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &positions,
        &repeated_occurrences,
        &embeddings,
        &repeated_leaves,
        std::slice::from_ref(&composite),
        &mut budget,
    )?);
    let repeated_token =
        LcWaveformDeclarationToken::admit(&repeated_declaration, &repeated_leaves, &mut budget)?;
    let repeated_map = CheckedNumericalInput::new(
        NumericalInputRequest {
            owner: Rc::clone(&owner),
            original: composite,
            requested: 0,
            declaration: repeated_declaration,
            token: &repeated_token,
            leaves: &repeated_leaves,
            nodes: &[
                NumericalInputNode::Leaf(0),
                NumericalInputNode::Leaf(1),
                NumericalInputNode::Add(0, 1),
            ],
        },
        &mut budget,
    )?;
    assert!(matches!(
        repeated_map.authenticate_reading_sources(&mut budget),
        Err(AdmissionError::ValueMismatch)
    ));
    Ok(())
}

/// A phase law preserves all three source leaves across ordered tile entries.
/// ´test:integration:numerical-input-entry-phase-law´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the phase law keeps its original and three source declarations together"
)]
fn numerical_input_entry_phase_law() -> TestResult {
    let mut budget = Budget::new(Limits::default())?;
    let angle = LcQuantity::InitialPhase.descriptor()?;
    let frequency = LcQuantity::AngularFrequency.descriptor()?;
    let time = LcQuantity::Time(0).descriptor()?;
    let mut registry = Registry::new(ExponentPolicy::Rational);
    registry.register_binary(
        BinaryOp::Multiply,
        frequency.kind().clone(),
        time.kind().clone(),
        angle.kind().clone(),
    )?;
    let mut context =
        Context::with_real_symbols(registry, Limits::default(), &["alpha", "a", "t"])?;
    for (name, descriptor) in [("alpha", &angle), ("a", &frequency), ("t", &time)] {
        context.declare(
            name.into(),
            Declaration::Input {
                descriptor: descriptor.clone(),
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
    }
    let original = Rc::new(
        context
            .check(&context.parse("entry:phase-law", "alpha+a*t")?)
            .map_err(|error| format!("phase original: {error}"))?,
    );
    let owner = Rc::new(context.freeze()?);
    let root = LcRelation::new("epoch".into(), 1, vec![], &mut budget)?;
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
            angle.clone(),
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::AngularFrequency,
            0,
            None,
            None,
            Some(1),
            frequency.clone(),
        )?,
        LcWaveformPosition::new(
            LcWaveformRole::Time,
            0,
            Some(0),
            None,
            Some(2),
            time.clone(),
        )?,
    ];
    let occurrences = [2, 3, 4].map(|position| LcWaveformOccurrence {
        position,
        source: position - 2,
        support: nrz_bindings::LcInterval::unbounded(),
    });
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
        LcWaveformEmbedding {
            position: 3,
            quantity: LcQuantity::AngularFrequency,
            root_input: None,
        },
        LcWaveformEmbedding {
            position: 4,
            quantity: LcQuantity::Time(0),
            root_input: None,
        },
    ];
    let make_bindings = |budget: &mut Budget| -> Result<_, Box<dyn std::error::Error>> {
        [("alpha", &angle), ("a", &frequency), ("t", &time)]
            .into_iter()
            .enumerate()
            .map(
                |(occurrence, (name, descriptor))| -> Result<_, Box<dyn std::error::Error>> {
                    Ok(LcWaveformBinding {
                        occurrence,
                        selection: 0,
                        symbols: selected_reading_symbols(descriptor, budget)?,
                        snapshot: Some(owner.id().clone()),
                        original_key: Some(name.into()),
                        conversion: descriptor.conversion_to(descriptor)?,
                    })
                },
            )
            .collect::<Result<Vec<_>, _>>()
    };
    let first = make_bindings(&mut budget)?;
    let second = make_bindings(&mut budget)?;
    for (index, binding) in first.iter().enumerate() {
        assert_eq!(
            binding.symbols.value().descriptor(),
            positions[index + 2].descriptor(),
            "phase leaf {index}"
        );
    }
    let declared = |bindings: &[LcWaveformBinding],
                    budget: &mut Budget|
     -> Result<_, Box<dyn std::error::Error>> {
        Ok(Rc::new(
            LcWaveformDeclaration::new_with_requested(
                &root,
                &positions,
                &occurrences,
                &embeddings,
                bindings,
                std::slice::from_ref(&original),
                budget,
            )
            .map_err(|error| format!("phase declaration: {error}"))?,
        ))
    };
    let first_declaration = declared(&first, &mut budget)?;
    let second_declaration = declared(&second, &mut budget)?;
    let first_token = LcWaveformDeclarationToken::admit(&first_declaration, &first, &mut budget)
        .map_err(|error| format!("first phase token: {error}"))?;
    let second_token = LcWaveformDeclarationToken::admit(&second_declaration, &second, &mut budget)
        .map_err(|error| format!("second phase token: {error}"))?;
    let nodes = [
        NumericalInputNode::Leaf(0),
        NumericalInputNode::Leaf(1),
        NumericalInputNode::Leaf(2),
        NumericalInputNode::Mul(1, 2),
        NumericalInputNode::Add(0, 3),
    ];
    let requests = || {
        vec![
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&first_declaration),
                token: &first_token,
                leaves: &first,
                nodes: &nodes,
            },
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&second_declaration),
                token: &second_token,
                leaves: &second,
                nodes: &nodes,
            },
        ]
    };
    let entries = [
        NumericalInputEntry {
            cell: 0,
            component: 0,
            row: 0,
        },
        NumericalInputEntry {
            cell: 1,
            component: 0,
            row: 1,
        },
        NumericalInputEntry {
            cell: 0,
            component: 1,
            row: 1,
        },
        NumericalInputEntry {
            cell: 1,
            component: 1,
            row: 0,
        },
    ];
    let expected = [&first[..], &second[..], &second[..], &first[..]];
    let families = first
        .iter()
        .chain(&second)
        .map(|leaf| leaf.symbols.clone())
        .collect::<Vec<_>>();
    let mut reversed_leaves = first.clone();
    reversed_leaves.swap(0, 1);
    let wrong_expected = [&reversed_leaves[..], &second[..], &second[..], &first[..]];
    assert!(matches!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            requests(),
            &entries,
            &wrong_expected,
            &families,
            &[&[0, 1, 2], &[3, 4, 5]],
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    ));
    let table = CheckedNumericalInputEntries::new(
        [2, 2],
        &owner,
        &[Rc::clone(&original), Rc::clone(&original)],
        requests(),
        &entries,
        &expected,
        &families,
        &[&[0, 1, 2], &[3, 4, 5]],
        &mut budget,
    )
    .map_err(|error| format!("phase table: {error}"))?;
    assert_eq!(table.row_ordinal(0, 1), Some(1));
    assert_eq!(table.row(1, 1).ok_or("broadcast row")?.source_count(), 3);
    let sine = Rc::new(CheckedTrigLowering::new(
        &owner,
        TrigApplication::builtin(TrigBuiltin::Sine, &original),
        &mut budget,
    )?);
    let roles = CheckedSincosNamedPointEntries::new(
        &owner,
        Rc::new(table),
        &[TrigBuiltin::Sine],
        vec![vec![Rc::clone(&sine)], vec![sine]],
        vec![
            SincosEntryRow {
                original: Rc::clone(&original),
                support: NamedPointSupport::Singleton,
            },
            SincosEntryRow {
                original,
                support: NamedPointSupport::Singleton,
            },
        ],
        &mut budget,
    )?;
    assert_eq!(roles.outputs().len(), 5);
    Ok(())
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
    let authenticated = source_map.authenticate_reading_sources(&mut budget)?;
    assert_eq!(authenticated.source_count(), 1);
    let (selected_root, retained_leaf) = authenticated.direct_leaf().ok_or("direct leaf")?;
    assert!(authenticated.direct_leaf_coordinate().is_some());
    authenticated.authenticate_receiving_direct_leaf(
        &owner,
        &source_binding,
        selected_root,
        &mut budget,
    )?;
    assert_eq!(
        authenticated.authenticate_receiving_direct_leaf(
            &owner,
            &substituted,
            selected_root,
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    );
    assert_eq!(
        authenticated.authenticate_receiving_direct_leaf(
            &owner,
            &source_binding,
            source_binding
                .symbols
                .value()
                .reading()
                .ok_or("reading")?
                .node(),
            &mut budget,
        ),
        Err(AdmissionError::ValueMismatch)
    );
    assert_eq!(retained_leaf.original_key.as_deref(), Some("v0"));
    assert_eq!(
        selected_root,
        retained_leaf
            .symbols
            .value()
            .reading()
            .ok_or("selected reading")?
            .family()
            .root()
    );
    let order = [
        nrz_bindings::NumericalInputEntry {
            cell: 0,
            component: 0,
            row: 0,
        },
        nrz_bindings::NumericalInputEntry {
            cell: 1,
            component: 0,
            row: 0,
        },
        nrz_bindings::NumericalInputEntry {
            cell: 0,
            component: 1,
            row: 0,
        },
        nrz_bindings::NumericalInputEntry {
            cell: 1,
            component: 1,
            row: 0,
        },
    ];
    let nodes = [NumericalInputNode::Leaf(0)];
    let request = || NumericalInputRequest {
        owner: Rc::clone(&owner),
        original: Rc::clone(&original),
        requested: 0,
        declaration: Rc::clone(&source_declaration),
        token: &source_token,
        leaves: std::slice::from_ref(&source_binding),
        nodes: &nodes,
    };
    let table = CheckedNumericalInputEntries::new(
        [2, 2],
        &owner,
        &[Rc::clone(&original), Rc::clone(&original)],
        vec![request()],
        &order,
        &[std::slice::from_ref(&source_binding); 4],
        std::slice::from_ref(&source_binding.symbols),
        &[&[0]],
        &mut budget,
    )?;
    assert_eq!(table.row_ordinal(1, 0), Some(0));
    assert!(table.row(1, 1).is_some());
    let mut wrong_order = order;
    wrong_order.swap(1, 2);
    assert!(
        CheckedNumericalInputEntries::new(
            [2, 2],
            &owner,
            &[Rc::clone(&original), Rc::clone(&original)],
            vec![request()],
            &wrong_order,
            &[std::slice::from_ref(&source_binding); 4],
            std::slice::from_ref(&source_binding.symbols),
            &[&[0]],
            &mut budget,
        )
        .is_err()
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
    let scaled = Descriptor::new(
        descriptor.kind().clone(),
        Measure::new(
            "double volts",
            Scale::Exact(nrz_cas::Rational::from_ratio(2, 1, &mut budget)?),
            nrz_cas::Rational::zero(),
        )?,
        Role::Difference,
    )?;
    let converted_positions = [
        positions[0].clone(),
        positions[1].clone(),
        LcWaveformPosition::new(
            LcWaveformRole::InitialVoltage,
            0,
            None,
            None,
            Some(0),
            scaled.clone(),
        )?,
    ];
    let mut converted_context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        Limits::default(),
        &["v0"],
    )?;
    converted_context.declare(
        "v0".into(),
        Declaration::Input {
            descriptor: scaled.clone(),
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let converted_original =
        Rc::new(converted_context.check(&converted_context.parse("converted:v0", "v0")?)?);
    let converted_owner = Rc::new(converted_context.freeze()?);
    let converted_binding = LcWaveformBinding {
        symbols: selected_reading_symbols(&scaled, &mut budget)?,
        conversion: scaled.conversion_to(&descriptor)?,
        snapshot: Some(converted_owner.id().clone()),
        ..source_binding.clone()
    };
    let converted_declaration = Rc::new(
        LcWaveformDeclaration::new_with_requested(
            &root,
            &converted_positions,
            &occurrences,
            &embeddings,
            std::slice::from_ref(&converted_binding),
            std::slice::from_ref(&converted_original),
            &mut budget,
        )
        .map_err(|error| format!("converted declaration: {error}"))?,
    );
    let converted_token = LcWaveformDeclarationToken::admit(
        &converted_declaration,
        std::slice::from_ref(&converted_binding),
        &mut budget,
    )
    .map_err(|error| format!("converted token: {error}"))?;
    let converted_nodes = [NumericalInputNode::Leaf(0)];
    let converted = CheckedNumericalInputEntries::new(
        [1, 1],
        &converted_owner,
        &[Rc::clone(&converted_original)],
        vec![NumericalInputRequest {
            owner: Rc::clone(&converted_owner),
            original: Rc::clone(&converted_original),
            requested: 0,
            declaration: converted_declaration,
            token: &converted_token,
            leaves: std::slice::from_ref(&converted_binding),
            nodes: &converted_nodes,
        }],
        &[NumericalInputEntry {
            cell: 0,
            component: 0,
            row: 0,
        }],
        &[std::slice::from_ref(&converted_binding)],
        std::slice::from_ref(&converted_binding.symbols),
        &[&[0]],
        &mut budget,
    )
    .map_err(|error| format!("converted table: {error}"))?;
    assert_eq!(converted.row_count(), 1);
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
    let leaf_original = Rc::new(context.check(&context.parse("waveform:leaf", "i0")?)?);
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
    let leaf_positions = [
        positions[0].clone(),
        positions[1].clone(),
        positions[3].clone(),
    ];
    let leaf_occurrences = [LcWaveformOccurrence {
        position: 2,
        source: 1,
        support: nrz_bindings::LcInterval::unbounded(),
    }];
    let leaf_binding = LcWaveformBinding {
        occurrence: 0,
        ..leaves[1].clone()
    };
    let leaf_declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
        &root,
        &leaf_positions,
        &leaf_occurrences,
        &embeddings,
        std::slice::from_ref(&leaf_binding),
        std::slice::from_ref(&leaf_original),
        &mut budget,
    )?);
    let leaf_token = LcWaveformDeclarationToken::admit(
        &leaf_declaration,
        std::slice::from_ref(&leaf_binding),
        &mut budget,
    )?;
    let product_nodes = [
        NumericalInputNode::Leaf(0),
        NumericalInputNode::Leaf(1),
        NumericalInputNode::Mul(0, 1),
        NumericalInputNode::Neg(2),
    ];
    let leaf_nodes = [NumericalInputNode::Leaf(0)];
    let ragged = CheckedNumericalInputEntries::new(
        [1, 2],
        &owner,
        &[Rc::clone(&original), Rc::clone(&leaf_original)],
        vec![
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&original),
                requested: 0,
                declaration: Rc::clone(&declaration),
                token: &token,
                leaves: &leaves,
                nodes: &product_nodes,
            },
            NumericalInputRequest {
                owner: Rc::clone(&owner),
                original: Rc::clone(&leaf_original),
                requested: 0,
                declaration: Rc::clone(&leaf_declaration),
                token: &leaf_token,
                leaves: std::slice::from_ref(&leaf_binding),
                nodes: &leaf_nodes,
            },
        ],
        &[
            NumericalInputEntry {
                cell: 0,
                component: 0,
                row: 0,
            },
            NumericalInputEntry {
                cell: 0,
                component: 1,
                row: 1,
            },
        ],
        &[&leaves, std::slice::from_ref(&leaf_binding)],
        &[leaves[0].symbols.clone(), leaves[1].symbols.clone()],
        &[&[0, 1], &[1]],
        &mut budget,
    )?;
    assert_eq!(ragged.row(0, 0).ok_or("product row")?.source_count(), 2);
    assert_eq!(ragged.row(0, 1).ok_or("leaf row")?.source_count(), 1);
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
