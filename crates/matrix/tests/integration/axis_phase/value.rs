// SPDX-License-Identifier: AGPL-3.0-only
//! A single selected angle group is declared before the exact sign attempt.

use super::phasor::BlockCase;
use super::{Case, TestResult};
use crate::reading_testing::{Fixture, matrix, real};
use nrz_bindings::readings::algebra::{
    Cas, FaultKind,
    limits::BudgetKind,
    readings::{AffineMap, EntryIndex, SelectionSpec},
};
use nrz_bindings::readings::{
    CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily, EntryMeaning,
    Representation, RepresentationDefinition,
};
use nrz_bindings::{
    Budget, CompanionKind, Descriptor, Kind, Limits, Measure, ReferenceDefinition, Role,
};
use nrz_matrix::{
    AxisPhaseValueDeclaration, CompanionAdapter, EntryTicket, LiveBindingError, LiveDecisionError,
    PublishedAxisPhase, ReadingAdapter, ReadingCoverage,
};
use nrz_scalar::Scalar;
use std::rc::Rc;

type Output = (
    Rc<Cas>,
    ReadingCoverage<usize>,
    [CompanionAdapter<usize>; 2],
);

fn output_with_kind(kind: Kind) -> TestResult<Output> {
    let mut budget = Budget::new(Limits::default())?;
    let mut source = Fixture::new(&[
        ("z", matrix(1, 1)),
        ("phase", real()),
        ("selected", real()),
        ("p", matrix(1, 1)),
        ("r", matrix(1, 1)),
        ("e", matrix(1, 1)),
        ("q", matrix(1, 1)),
    ])?;
    let angle = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
    let meaning = EntryMeaning::new(
        angle.clone(),
        ReferenceDefinition::unit("phase", &angle)?,
        None,
        &mut budget,
    )?;
    let root = source.symbol("z")?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &root,
        vec![meaning.clone()],
        &mut budget,
    )
    .map_err(|error| format!("family: {error:?}"))?;
    let reading = source
        .define(
            &family,
            "phase",
            SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
            AffineMap::identity(1, &mut budget)?,
            vec![meaning],
        )
        .map_err(|error| format!("reading: {error:?}"))?;
    let selected = source.symbol("selected")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: selected,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )
    .map_err(|error| format!("representation: {error:?}"))?;
    let ticket = EntryTicket {
        region: 0,
        index: 0,
    };
    let adapter = ReadingAdapter::new(representation, vec![ticket.clone()], &mut budget)?;
    let mut companions = Vec::new();
    for (region, parameter, output, kind) in [
        (1, "p", "r", CompanionKind::DeterministicBound),
        (2, "e", "q", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &source.cas,
            &source.context,
            &source.symbol(parameter)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )
        .map_err(|error| format!("parameters {parameter}: {error:?}"))?;
        let symbol = source.symbol(output)?;
        let companion = CompanionReading::define(
            &mut source.cas,
            &symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )
        .map_err(|error| format!("companion {output}: {error:?}"))?;
        companions.push(CompanionAdapter::new(
            companion,
            vec![EntryTicket { region, index: 0 }],
            vec![adapter.clone()],
            &mut budget,
        )?);
    }
    let coverage = ReadingCoverage::new(vec![ticket], vec![adapter], vec![], &mut budget)?;
    Ok((
        Rc::new(source.cas),
        coverage,
        companions.try_into().map_err(|_| "phase radii")?,
    ))
}

fn output() -> TestResult<Output> {
    output_with_kind(Kind::Angle)
}

fn malformed_meanings<P: Scalar + 'static>() -> TestResult {
    let case = Case::<P>::new(4000, "75", "0.25")?;
    let branches = case.plan.case().phases().clone();
    let (graph, coverage, companions) = output()?;
    let (ratio_graph, ratio_coverage, ratio_companions) = output_with_kind(Kind::Ratio)?;
    assert!(matches!(
        AxisPhaseValueDeclaration::new(
            case.plan.clone(),
            &branches,
            ratio_graph,
            ratio_coverage,
            ratio_companions,
            &mut super::ledger()?,
        ),
        Err(LiveDecisionError::Recipe)
    ));
    let (_, _, second_companions) = output()?;
    let mut second_target = companions;
    second_target[0] = second_companions[0].clone();
    assert!(matches!(
        AxisPhaseValueDeclaration::new(
            case.plan,
            &branches,
            graph,
            coverage,
            second_target,
            &mut super::ledger()?,
        ),
        Err(LiveDecisionError::Recipe)
    ));
    Ok(())
}

fn declare<P: Scalar + 'static>() -> TestResult {
    let case = Case::<P>::new(4000, "75", "0.25")?;
    let (graph, coverage, companions) = output()?;
    let branches = case.plan.case().phases().clone();
    let mut exact = Budget::new(Limits {
        work: 3,
        ..Limits::default()
    })?;
    let declaration = AxisPhaseValueDeclaration::new(
        case.plan.clone(),
        &branches,
        Rc::clone(&graph),
        coverage.clone(),
        companions.clone(),
        &mut exact,
    )?;
    assert_eq!(exact.usage().work, 3);
    assert_eq!(declaration.retained_payload_bytes(), 19_470);
    let mut exact_bytes = Budget::new(Limits {
        output_bytes: 19_470,
        ..Limits::default()
    })?;
    AxisPhaseValueDeclaration::new(
        case.plan.clone(),
        &branches,
        Rc::clone(&graph),
        coverage.clone(),
        companions.clone(),
        &mut exact_bytes,
    )?;
    let mut below_bytes = Budget::new(Limits {
        output_bytes: 19_469,
        ..Limits::default()
    })?;
    assert!(matches!(AxisPhaseValueDeclaration::new(
        case.plan.clone(), &branches, Rc::clone(&graph), coverage.clone(),
        companions.clone(), &mut below_bytes,
    ), Err(LiveDecisionError::Algebra(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::OutputBytes, needed: 19_470, .. })));
    assert_eq!(below_bytes.usage().work, 3);
    let mut below = Budget::new(Limits {
        work: 2,
        ..Limits::default()
    })?;
    assert!(matches!(AxisPhaseValueDeclaration::new(
        case.plan.clone(), &branches, Rc::clone(&graph), coverage.clone(),
        companions.clone(), &mut below,
    ), Err(LiveDecisionError::Algebra(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::Work, needed: 3, .. })));
    let mut reversed_companions = companions.clone();
    reversed_companions.swap(0, 1);
    assert!(matches!(
        AxisPhaseValueDeclaration::new(
            case.plan.clone(),
            &branches,
            Rc::clone(&graph),
            coverage.clone(),
            reversed_companions,
            &mut super::ledger()?,
        ),
        Err(LiveDecisionError::Recipe)
    ));
    malformed_meanings::<P>()?;
    let foreign_graph = Rc::new(Cas::new(Limits::default())?);
    assert!(matches!(
        AxisPhaseValueDeclaration::new(
            case.plan.clone(),
            &branches,
            foreign_graph,
            coverage.clone(),
            companions.clone(),
            &mut super::ledger()?,
        ),
        Err(LiveDecisionError::Algebra(_))
    ));
    let mut wrong = branches;
    wrong.swap(0, 1);
    let mut ledger = Budget::new(Limits::default())?;
    assert!(matches!(
        AxisPhaseValueDeclaration::new(case.plan, &wrong, graph, coverage, companions, &mut ledger,),
        Err(LiveDecisionError::Recipe)
    ));
    Ok(())
}

/// Both formats bind one common phase output and refuse substituted branches or graphs before execution.
/// ´test:integration:lc-axis-phase-value-declaration-barrier´
#[test]
fn lc_axis_phase_value_declaration_barrier() -> TestResult {
    declare::<f32>()?;
    declare::<f64>()
}

/// A foreign original question spends the entry charge before identity refusal.
fn foreign_entry<P: Scalar + 'static>(
    case: &mut BlockCase<P>,
    selection: &PublishedAxisPhase<P>,
    frequency: i64,
) -> TestResult {
    let (other_frequency, other_reactance) = if frequency == 1000 {
        (4000, 75)
    } else {
        (1000, -75)
    };
    let foreign = BlockCase::<P>::new(other_frequency, other_reactance, "0.25", false)?;
    let (graph, coverage, companions) = output()?;
    let declaration = AxisPhaseValueDeclaration::new(
        foreign.plan.clone(),
        foreign.plan.case().phases(),
        graph,
        coverage,
        companions,
        &mut super::ledger()?,
    )?;
    let mut below = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(case.physical.heap.publish_axis_phase_value(
        &declaration, selection, &case.context, &mut below,
    ), Err(LiveDecisionError::Algebra(fault)) if matches!(fault.kind,
        FaultKind::Exhausted { budget: BudgetKind::Work, needed: 1, .. })));
    let mut exact = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        case.physical.heap.publish_axis_phase_value(
            &declaration,
            selection,
            &case.context,
            &mut exact,
        ),
        Err(LiveDecisionError::Recipe)
    ));
    assert_eq!(exact.usage().work, 1);
    Ok(())
}

fn publish<P: Scalar + 'static>() -> TestResult {
    for (frequency, reactance, lower, upper) in [(1000, -75, "-76", "-74"), (4000, 75, "74", "76")]
    {
        let mut case = BlockCase::<P>::new(frequency, reactance, "0.25", false)?;
        let (graph, coverage, companions) = output()?;
        let declaration = AxisPhaseValueDeclaration::new(
            case.plan.clone(),
            case.plan.case().phases(),
            graph,
            coverage,
            companions,
            &mut super::ledger()?,
        )?;
        let selection = case.publish(lower, upper, &mut super::ledger()?)?;
        foreign_entry(&mut case, &selection, frequency)?;
        let mut below = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(matches!(case.physical.heap.publish_axis_phase_value(
            &declaration, &selection, &case.context, &mut below,
        ), Err(LiveDecisionError::Algebra(fault)) if matches!(fault.kind,
            FaultKind::Exhausted { budget: BudgetKind::Work, needed: 1, .. })));
        let mut one = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        assert!(matches!(case.physical.heap.publish_axis_phase_value(
            &declaration, &selection, &case.context, &mut one,
        ), Err(LiveDecisionError::Algebra(fault)) if matches!(fault.kind,
            FaultKind::Exhausted { budget: BudgetKind::Work, needed: 2, .. })));
        assert_eq!(one.usage().work, 1);
        let before = case.physical.heap.provenance_usage();
        let mut no_payload = Budget::new(Limits {
            staged_payload_bytes: 0,
            ..Limits::default()
        })?;
        let refusal = case.physical.heap.publish_axis_phase_value(
            &declaration,
            &selection,
            &case.context,
            &mut no_payload,
        );
        assert!(matches!(refusal, Err(LiveDecisionError::Binding(failure))
        if matches!(failure.as_ref(), LiveBindingError::Exact(fault)
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::StagedPayloadBytes, ..
            }))));
        assert_eq!(case.physical.heap.provenance_usage(), before);
        let published = case.physical.heap.publish_axis_phase_value(
            &declaration,
            &selection,
            &case.context,
            &mut super::ledger()?,
        )?;
        drop(selection);
        let phase = published.phase(&case.physical.heap, &case.context, &mut super::ledger()?)?;
        assert_eq!(phase.lower().get() < P::ZERO, reactance < 0);
        let [reading] = published.readings().bindings() else {
            return Err("one selected phase".into());
        };
        assert!(
            reading
                .axis_phase_case()
                .is_some_and(|original| original.same_question(case.plan.case()))
        );
        let output = reading.clone();
        drop(published);
        case.physical
            .heap
            .reading_entries(&output)
            .map_err(|error| format!("published phase read: {error:?}"))?;
        let source = &case.physical.bindings[0];
        let entries = case
            .physical
            .heap
            .reading_entries(source)
            .map_err(|error| format!("original impedance read: {error:?}"))?;
        case.physical
            .heap
            .replace_reading_entries(source, &entries, &mut super::ledger()?)
            .map_err(|error| format!("original impedance rewrite: {error:?}"))?;
        assert!(case.physical.heap.reading_entries(&output).is_err());
    }
    Ok(())
}

/// A decided original phasor publishes one live angle group in both formats.
/// ´test:integration:lc-axis-phase-value-published-twins´
#[test]
fn lc_axis_phase_value_published_twins() -> TestResult {
    publish::<f32>()?;
    publish::<f64>()
}

fn absent<P: Scalar + 'static>() -> TestResult {
    for (radius, lower, upper, undefined) in [("0", "0", "0", true), ("0.25", "-1/4", "1/4", false)]
    {
        let mut case = BlockCase::<P>::new(2000, 0, radius, false)?;
        let (graph, coverage, companions) = output()?;
        let declaration = AxisPhaseValueDeclaration::new(
            case.plan.clone(),
            case.plan.case().phases(),
            graph,
            coverage,
            companions,
            &mut super::ledger()?,
        )?;
        let selection = case.publish(lower, upper, &mut super::ledger()?)?;
        let before = case.physical.heap.provenance_usage();
        let result = case.physical.heap.publish_axis_phase_value(
            &declaration,
            &selection,
            &case.context,
            &mut super::ledger()?,
        );
        assert!(if undefined {
            matches!(result, Err(LiveDecisionError::UndefinedPhase))
        } else {
            matches!(result, Err(LiveDecisionError::UndecidedPhase))
        });
        assert_eq!(case.physical.heap.provenance_usage(), before);
    }
    Ok(())
}

/// Zero and zero-straddling decisions retain named outcomes without a heap angle value.
/// ´test:integration:lc-axis-phase-value-absent-outcomes´
#[test]
fn lc_axis_phase_value_absent_outcomes() -> TestResult {
    absent::<f32>()?;
    absent::<f64>()
}
