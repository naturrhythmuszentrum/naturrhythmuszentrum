// SPDX-License-Identifier: AGPL-3.0-only
//! Deterministic original L/C declarations produce every driven row after one retained spectrum.

mod fixture;
mod lifecycle;
mod resources;
use crate::integration::axis_phase::fixture as axis;
use crate::reading_testing::{TestResult, ledger};
use nrz_bindings::{
    AxisPhaseImpedance, Budget, Descriptor, Kind, LcDrivenImpedance, Limits, Measure,
    ReferenceDefinition, Role,
    readings::{
        EntryMeaning,
        algebra::{Fault, FaultKind, Rational, limits::BudgetKind},
    },
};
use nrz_matrix::{
    AxisPhasePlan, Heap, LcDrivenContinuations, LcDrivenError, LcDrivenLimits, LcDrivenPoint,
    LcDrivenStatus, LcDrivenStratum, LcImpedancePublication, LcSpectralBatch,
    LcSpectralBatchLimits, LcSpectralSchema, LcSpectrum, PhasorError, PhasorSolveDeclaration,
    PhasorSolvePublicationDeclaration, PublishedLcImpedance,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, NumericLiteral, Scalar};

/// One declared deterministic experiment with a shared original L/C binding.
struct Case<P: Scalar> {
    /// Numerical source and output owner.
    heap: Heap,
    /// Original physical L/C source plan shared by every point.
    spectrum: LcSpectrum<P>,
    /// Actual one-attempt invariant schedule with stable caller row identities.
    batch: LcSpectralBatch<P>,
    /// All exact driven output symbols and equations precede execution.
    rows: Vec<fixture::Row<P>>,
    /// Point-varying producer declarations, each retaining the same bound invariant owner.
    outputs: Vec<LcImpedancePublication<P>>,
    /// Original exact sign case and rational enclosure for each point.
    axes: Vec<axis::Fixture>,
    /// Both phase alternatives share one original certified constant region.
    phases: Vec<AxisPhasePlan<P>>,
    /// Original admitted arithmetic environment.
    context: ArithmeticContext,
}

/// Declare all original exact models, finite keys and complete output groups before the root attempt.
fn setup<P: Scalar + 'static>(uncertain: bool) -> TestResult<Case<P>> {
    let context = ArithmeticContext::new()?;
    let physical = crate::spectral_testing::Fixture::new(["5", "1/10", "1/2000"])?;
    let (mut heap, inputs) = inputs::<P>(&physical, uncertain, &context)?;
    let schema = LcSpectralSchema::new(
        &physical.graph,
        physical.law.clone(),
        LiteralLimits::default(),
        &mut ledger()?,
    )?;
    let spectrum = schema.bind(&heap, inputs, &mut ledger()?)?;
    let batch = LcSpectralBatch::prepare(
        &schema,
        &heap,
        &[
            (41, spectrum.clone()),
            (9, spectrum.clone()),
            (73, spectrum.clone()),
        ],
        LcSpectralBatchLimits {
            points: 3,
            bindings: 1,
            key_bytes: 4096,
        },
        &context,
        &mut ledger()?,
    )?;
    let pi = crate::integration::pi_conversion::pi::<P>(&context, &mut ledger()?)?;
    let mut rows = Vec::new();
    let mut outputs = Vec::new();
    let mut axes = Vec::new();
    let mut phases = Vec::new();
    for (frequency, reactance) in [(1000, -75), (2000, 0), (4000, 75)] {
        let row = fixture::Row::new(
            &mut heap,
            reactance,
            &mut crate::phasor_solve_testing::resources::fresh_budget()?,
        )
        .map_err(|cause| format!("row {frequency} original declaration setup: {cause:?}"))?;
        let original = axis::fixture(frequency)?;
        let association = AxisPhaseImpedance::new(
            original.case.clone(),
            row.definition.clone(),
            &mut ledger()?,
        )?;
        let definition = LcDrivenImpedance::new(
            physical.law.clone(),
            [
                Rational::parse("1/40", &mut ledger()?)?,
                Rational::parse("1/100000", &mut ledger()?)?,
            ],
            (
                meaning(Kind::angular_frequency()?)?,
                Rational::from_ratio(frequency, 1, &mut ledger()?)?,
            ),
            meaning(Kind::Angle)?,
            association,
            &mut ledger()?,
        )?;
        outputs.push(LcImpedancePublication::new(
            spectrum.clone(),
            definition,
            std::rc::Rc::clone(&row.graph),
            row.impedance.clone(),
            row.radii.clone(),
            LiteralLimits::new(32, 32, 1024),
            &mut ledger()?,
        )?);
        phases.push(AxisPhasePlan::new(
            original.case.clone(),
            &pi,
            LiteralLimits::new(32, 32, 1024),
            &context,
            &mut ledger()?,
        )?);
        rows.push(row);
        axes.push(original);
    }
    Ok(Case {
        heap,
        spectrum,
        batch,
        rows,
        outputs,
        axes,
        phases,
        context,
    })
}

/// Declare exact source coordinates with separate numerical-only radii in the original physical frame.
fn inputs<P: Scalar + 'static>(
    physical: &crate::spectral_testing::Fixture,
    uncertain: bool,
    context: &ArithmeticContext,
) -> TestResult<(Heap, [nrz_matrix::ReadingBinding<P>; 2])> {
    let mut values = Vec::new();
    for text in ["1/40", "1/100000"] {
        let decoded =
            NumericLiteral::new(text, LiteralLimits::new(32, 32, 1024))?.decode::<P>(context)?;
        let error = decoded
            .enclosure()
            .displacement_from(decoded.center(), context)?
            .get();
        values.push([
            decoded.center().get(),
            if uncertain { error + error } else { error },
            error,
        ]);
    }
    physical.import(values.try_into().map_err(|_| "two original inputs")?)
}

/// The exact one-radian and angular-frequency references retain distinct named physical kinds.
fn meaning(kind: Kind) -> TestResult<EntryMeaning> {
    let descriptor = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
    let reference = ReferenceDefinition::unit("original driven coherent reference", &descriptor)?;
    Ok(EntryMeaning::new(
        descriptor,
        reference,
        None,
        &mut ledger()?,
    )?)
}

/// Every point-varying publication consumes the actual root already produced by this same schedule.
fn produce<P: Scalar + 'static>(
    case: &mut Case<P>,
    budget: &mut Budget,
) -> TestResult<Vec<PublishedLcImpedance<P>>> {
    case.batch.execute(&case.heap, &case.context, budget)?;
    let mut result = Vec::new();
    for (row, output) in case.outputs.iter().enumerate() {
        let invariant = case.batch.result(row, &case.heap, &case.context, budget)?;
        result.push(case.heap.publish_lc_impedance_reusing(
            output,
            invariant,
            &case.context,
            budget,
        )?);
    }
    Ok(result)
}

/// Original exact expression production precedes all sign/current continuations in both formats.
/// ´test:integration:lc-original-driven-impedance-table´
#[test]
fn lc_original_driven_impedance_table() -> TestResult {
    nominal::<f32>()?;
    nominal::<f64>()
}

/// A checked current declaration accepts only its named later impedance output.
/// ´test:integration:lc-original-driven-current-forward-attachment´
#[test]
fn lc_original_driven_current_forward_attachment() -> TestResult {
    forward_current::<f32>()?;
    forward_current::<f64>()
}

fn forward_current<P: Scalar + 'static>() -> TestResult {
    let mut case = setup::<P>(false)?;
    let mut budget = ledger()?;
    let declaration = case.rows[0].declare_current(case.outputs[0].clone(), &mut budget)?;
    let wrong = case.rows[0].declare_current(case.outputs[1].clone(), &mut budget);
    assert!(matches!(
        wrong,
        Err(refusal) if matches!(
            refusal.downcast_ref::<nrz_matrix::PhasorError>(),
            Some(nrz_matrix::PhasorError::Identity)
        )
    ));
    case.batch.execute(&case.heap, &case.context, &mut budget)?;
    let root = case
        .batch
        .result(0, &case.heap, &case.context, &mut budget)?;
    let output = case.heap.publish_lc_impedance_reusing(
        &case.outputs[0],
        root,
        &case.context,
        &mut budget,
    )?;
    let mut attach_below = Budget::new(Limits {
        work: 5_301,
        ..Limits::default()
    })?;
    let refusal = declaration
        .attach(&output, &mut attach_below)
        .expect_err("one-below attach Work");
    assert!(exhausted(&refusal, BudgetKind::Work, 5_302));
    let mut attach_exact = Budget::new(Limits {
        work: 5_302,
        ..Limits::default()
    })?;
    let current = declaration.attach(&output, &mut attach_exact)?;
    assert_eq!(attach_exact.usage().work, 5_302);
    case.heap
        .publish_phasor_solve(&current, &case.context, &mut budget)?;
    let other_root = case
        .batch
        .result(1, &case.heap, &case.context, &mut budget)?;
    let other = case.heap.publish_lc_impedance_reusing(
        &case.outputs[1],
        other_root,
        &case.context,
        &mut budget,
    )?;
    assert!(matches!(
        declaration.attach(&other, &mut budget),
        Err(nrz_matrix::PhasorError::Identity)
    ));
    Ok(())
}

/// A checked sign case must be the one retained by the original impedance declaration.
/// ´test:integration:lc-original-driven-sign-owner-bind-barrier´
#[test]
fn lc_original_driven_sign_owner_bind_barrier() -> TestResult {
    sign_owner::<f32>()?;
    sign_owner::<f64>()
}

fn sign_owner<P: Scalar + 'static>() -> TestResult {
    let case = setup::<P>(false)?;
    let mut autonomous_below = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        LcDrivenPoint::<P>::autonomous(41, &mut autonomous_below),
        Err(LcDrivenError::Resources(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed: 1, .. })
    ));
    let mut autonomous_exact = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    LcDrivenPoint::<P>::autonomous(41, &mut autonomous_exact)?;
    assert_eq!(autonomous_exact.usage().work, 1);
    let declaration = case.rows[0].declare_current(case.outputs[0].clone(), &mut ledger()?)?;
    let enclosure = axis::enclosure(&case.axes[0], "-76", "-74")?;
    let mut below = Budget::new(Limits {
        work: 0,
        ..Limits::default()
    })?;
    assert!(matches!(
        LcDrivenPoint::declared(41, case.outputs[0].clone(), declaration.clone(), case.phases[0].clone(), enclosure.clone(), &mut below),
        Err(LcDrivenError::Resources(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed: 1, .. })
    ));
    assert_eq!(below.usage().work, 0);
    let mut exact = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        LcDrivenPoint::declared(
            41,
            case.outputs[0].clone(),
            declaration.clone(),
            case.phases[1].clone(),
            enclosure.clone(),
            &mut exact
        ),
        Err(LcDrivenError::Identity)
    ));
    assert_eq!(exact.usage().work, 1);
    let foreign_current = case.rows[1].declare_current(case.outputs[1].clone(), &mut ledger()?)?;
    let mut wrong_producer = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    assert!(matches!(
        LcDrivenPoint::declared(
            41,
            case.outputs[0].clone(),
            foreign_current,
            case.phases[0].clone(),
            enclosure.clone(),
            &mut wrong_producer
        ),
        Err(LcDrivenError::Identity)
    ));
    assert_eq!(wrong_producer.usage().work, 1);
    let mut success = Budget::new(Limits {
        work: 1,
        ..Limits::default()
    })?;
    LcDrivenPoint::declared(
        41,
        case.outputs[0].clone(),
        declaration,
        case.phases[0].clone(),
        enclosure,
        &mut success,
    )?;
    assert_eq!(success.usage().work, 1);
    Ok(())
}

/// Observe both checked current declaration stages before numerical execution.
/// ´test:integration:lc-original-driven-current-declaration-boundaries´
#[test]
fn lc_original_driven_current_declaration_boundaries() -> TestResult {
    declaration_boundaries::<f32>()?;
    declaration_boundaries::<f64>()
}

#[expect(
    clippy::too_many_lines,
    reason = "the boundary fixture measures both stages and their refusal twins"
)]
fn declaration_boundaries<P: Scalar + 'static>() -> TestResult {
    let fixture = setup::<P>(false)?;
    let (transfer, voltage, coverage, companions) = fixture.rows[0].current_parts(&mut ledger()?)?;
    let (_, foreign_voltage, _, _) = fixture.rows[1].current_parts(&mut ledger()?)?;
    assert!(matches!(
        PhasorSolveDeclaration::new(
            fixture.outputs[0].clone(),
            transfer.clone(),
            foreign_voltage,
            LiteralLimits::default(),
            &mut ledger()?,
        ),
        Err(PhasorError::Identity)
    ));
    let witness_bytes = coverage
        .readings()
        .iter()
        .chain(
            companions
                .iter()
                .flat_map(nrz_matrix::CompanionAdapter::targets),
        )
        .map(|adapter| adapter.representation().witness().exported_byte_len())
        .sum::<usize>();
    assert_eq!(witness_bytes, 86_983);
    assert_eq!(
        coverage.readings().len()
            + companions
                .iter()
                .map(|item| item.targets().len())
                .sum::<usize>(),
        14
    );
    let mut solve_budget = ledger()?;
    let solve = PhasorSolveDeclaration::new(
        fixture.outputs[0].clone(),
        transfer.clone(),
        voltage.clone(),
        LiteralLimits::default(),
        &mut solve_budget,
    )?;
    assert_eq!(solve_budget.usage().work, 22);
    assert_eq!(solve.retained_payload_bytes(), 232);
    let mut solve_work_below = Budget::new(Limits {
        work: 21,
        ..Limits::default()
    })?;
    let refusal = PhasorSolveDeclaration::new(
        fixture.outputs[0].clone(),
        transfer.clone(),
        voltage.clone(),
        LiteralLimits::default(),
        &mut solve_work_below,
    )
    .expect_err("one-below solve Work");
    assert!(exhausted(&refusal, BudgetKind::Work, 22));
    assert_eq!(solve_work_below.usage().work, 20);
    let mut solve_work_exact = Budget::new(Limits {
        work: 22,
        ..Limits::default()
    })?;
    PhasorSolveDeclaration::new(
        fixture.outputs[0].clone(),
        transfer.clone(),
        voltage.clone(),
        LiteralLimits::default(),
        &mut solve_work_exact,
    )?;
    assert_eq!(solve_work_exact.usage().work, 22);
    let mut solve_bytes_below = Budget::new(Limits {
        output_bytes: 231,
        ..Limits::default()
    })?;
    let refusal = PhasorSolveDeclaration::new(
        fixture.outputs[0].clone(),
        transfer.clone(),
        voltage.clone(),
        LiteralLimits::default(),
        &mut solve_bytes_below,
    )
    .expect_err("one-below solve bytes");
    assert!(exhausted(&refusal, BudgetKind::OutputBytes, 232));
    assert_eq!(solve_bytes_below.usage().work, 22);
    let mut solve_bytes_exact = Budget::new(Limits {
        output_bytes: 232,
        ..Limits::default()
    })?;
    PhasorSolveDeclaration::new(
        fixture.outputs[0].clone(),
        transfer,
        voltage,
        LiteralLimits::default(),
        &mut solve_bytes_exact,
    )?;
    let mut output_budget = ledger()?;
    let output = PhasorSolvePublicationDeclaration::new(
        solve.clone(),
        coverage.clone(),
        companions.clone(),
        &mut output_budget,
    )?;
    assert!(matches!(
        PhasorSolvePublicationDeclaration::new(
            solve.clone(),
            coverage.clone(),
            companions[..7].to_vec(),
            &mut ledger()?,
        ),
        Err(PhasorError::Identity)
    ));
    assert_eq!(output_budget.usage().work, 9_549);
    assert_eq!(output.retained_payload_bytes(), 95_319);
    let mut output_work_below = Budget::new(Limits {
        work: 9_548,
        ..Limits::default()
    })?;
    let refusal = PhasorSolvePublicationDeclaration::new(
        solve.clone(),
        coverage.clone(),
        companions.clone(),
        &mut output_work_below,
    )
    .expect_err("one-below current Work");
    assert!(exhausted(&refusal, BudgetKind::Work, 9_549));
    assert_eq!(output_work_below.usage().work, 9_548);
    let mut output_work_exact = Budget::new(Limits {
        work: 9_549,
        ..Limits::default()
    })?;
    PhasorSolvePublicationDeclaration::new(
        solve.clone(),
        coverage.clone(),
        companions.clone(),
        &mut output_work_exact,
    )?;
    assert_eq!(output_work_exact.usage().work, 9_549);
    let mut output_bytes_below = Budget::new(Limits {
        output_bytes: 95_318,
        ..Limits::default()
    })?;
    let refusal = PhasorSolvePublicationDeclaration::new(
        solve.clone(),
        coverage.clone(),
        companions.clone(),
        &mut output_bytes_below,
    )
    .expect_err("one-below current bytes");
    assert!(exhausted(&refusal, BudgetKind::OutputBytes, 95_319));
    assert_eq!(output_bytes_below.usage().work, 9_549);
    let mut output_bytes_exact = Budget::new(Limits {
        output_bytes: 95_319,
        ..Limits::default()
    })?;
    PhasorSolvePublicationDeclaration::new(solve, coverage, companions, &mut output_bytes_exact)?;
    Ok(())
}

/// Preserve the precise caller allowance cause through each existing binding wrapper.
fn exhausted(error: &PhasorError, kind: BudgetKind, needed: u64) -> bool {
    let mut layer: Option<&(dyn std::error::Error + 'static)> = Some(error);
    while let Some(error) = layer {
        if let Some(fault) = error.downcast_ref::<Fault>()
            && matches!(fault.kind, FaultKind::Exhausted { budget, needed: amount, .. } if budget == kind && amount == needed)
        {
            return true;
        }
        layer = error.source();
    }
    false
}

/// Declared current rows attach only after the autonomous root and original impedance strata.
/// ´test:integration:lc-original-driven-declared-continuations´
#[test]
fn lc_original_driven_declared_continuations() -> TestResult {
    declared_continuations::<f32>()?;
    declared_continuations::<f64>()
}

fn declared_continuations<P: Scalar + 'static>() -> TestResult {
    let Case {
        mut heap,
        batch,
        rows,
        outputs,
        axes,
        phases,
        context,
        ..
    } = setup::<P>(false)?;
    let mut budget = crate::phasor_solve_testing::resources::fresh_budget()?;
    let points = declared_points(&rows, &outputs, &axes, &phases, &mut budget)?;
    let mut driven = LcDrivenContinuations::prepare(
        batch,
        points,
        &heap,
        &context,
        LcDrivenLimits {
            points: 3,
            table_bytes: 32_768,
        },
        &mut budget,
    )?;
    driven.execute(&mut heap, &context, &mut budget)?;
    for index in 0..3 {
        assert_eq!(
            driven.impedance_status(index),
            Some(LcDrivenStatus::Successful)
        );
    }
    assert_eq!(
        driven.statuses(1),
        Some([
            LcDrivenStatus::Successful,
            LcDrivenStatus::DomainUnavailable,
            LcDrivenStatus::Undefined,
        ])
    );
    for index in [0, 2] {
        assert_eq!(
            driven.statuses(index),
            Some([LcDrivenStatus::Successful; 3])
        );
        driven.current(index, &heap, &context, &mut budget)?;
    }
    Ok(())
}

/// A refused impedance writer blocks only its row's later outputs.
/// ´test:integration:lc-original-driven-impedance-refusal-locality´
#[test]
fn lc_original_driven_impedance_refusal_locality() -> TestResult {
    occupied_output::<f32>(false)?;
    occupied_output::<f64>(false)
}

/// A refused current writer preserves its own impedance and phase decision.
/// ´test:integration:lc-original-driven-current-refusal-independence´
#[test]
fn lc_original_driven_current_refusal_independence() -> TestResult {
    occupied_output::<f32>(true)?;
    occupied_output::<f64>(true)
}

/// A spent producer allowance records its cause and blocks the pending suffix.
/// ´test:integration:lc-original-driven-impedance-exhaustion-stops-suffix´
#[test]
fn lc_original_driven_impedance_exhaustion_stops_suffix() -> TestResult {
    impedance_exhaustion::<f32>()?;
    impedance_exhaustion::<f64>()
}

fn impedance_exhaustion<P: Scalar + 'static>() -> TestResult {
    let Case {
        mut heap,
        batch,
        rows,
        outputs,
        axes,
        phases,
        context,
        ..
    } = setup::<P>(false)?;
    let mut budget = crate::phasor_solve_testing::resources::fresh_budget()?;
    let points = declared_points(&rows, &outputs, &axes, &phases, &mut budget)?;
    let mut driven = LcDrivenContinuations::prepare(
        batch,
        points,
        &heap,
        &context,
        LcDrivenLimits {
            points: 3,
            table_bytes: 32_768,
        },
        &mut budget,
    )?;
    driven.execute(&mut heap, &context, &mut budget)?;
    let root_receipt = driven
        .usage(LcDrivenStratum::Invariant)
        .ok_or("invariant receipt")?;
    let root_work = root_receipt[1].work - root_receipt[0].work;

    let Case {
        mut heap,
        batch,
        rows,
        outputs,
        axes,
        phases,
        context,
        ..
    } = setup::<P>(false)?;
    let mut preparation = crate::phasor_solve_testing::resources::fresh_budget()?;
    let points = declared_points(&rows, &outputs, &axes, &phases, &mut preparation)?;
    let mut driven = LcDrivenContinuations::prepare(
        batch,
        points,
        &heap,
        &context,
        LcDrivenLimits {
            points: 3,
            table_bytes: 32_768,
        },
        &mut preparation,
    )?;
    let mut short = Budget::new(Limits {
        work: root_work + 2,
        ..Limits::default()
    })?;
    driven.execute(&mut heap, &context, &mut short)?;
    assert_eq!(
        driven.impedance_status(0),
        Some(LcDrivenStatus::ResourceRefused)
    );
    for row in [1, 2] {
        assert_eq!(driven.impedance_status(row), Some(LcDrivenStatus::Blocked));
        assert_eq!(driven.statuses(row), Some([LcDrivenStatus::Blocked; 3]));
    }
    Ok(())
}

fn occupied_output<P: Scalar + 'static>(current: bool) -> TestResult {
    let Case {
        mut heap,
        batch,
        rows,
        outputs,
        axes,
        phases,
        context,
        ..
    } = setup::<P>(false)?;
    let mut budget = crate::phasor_solve_testing::resources::fresh_budget()?;
    let short = LiteralLimits::new(1, 1, 1);
    let mut points = declared_points(&rows, &outputs, &axes, &phases, &mut budget)?;
    if current {
        let (transfer, voltage, coverage, companions) = rows[0].current_parts(&mut budget)?;
        let solve =
            PhasorSolveDeclaration::new(outputs[0].clone(), transfer, voltage, short, &mut budget)?;
        let declaration =
            PhasorSolvePublicationDeclaration::new(solve, coverage, companions, &mut budget)?;
        points[0] = LcDrivenPoint::declared(
            41,
            outputs[0].clone(),
            declaration,
            phases[0].clone(),
            axis::enclosure(&axes[0], "-76", "-74")?,
            &mut budget,
        )?;
    }
    let mut driven = LcDrivenContinuations::prepare(
        batch,
        points,
        &heap,
        &context,
        LcDrivenLimits {
            points: 3,
            table_bytes: 32_768,
        },
        &mut budget,
    )?;
    if !current {
        rows[1].occupy_impedance_root(&mut heap, &mut budget)?;
    }
    driven.execute(&mut heap, &context, &mut budget)?;
    if current {
        assert_eq!(driven.impedance_status(0), Some(LcDrivenStatus::Successful));
        assert_eq!(
            driven.statuses(0),
            Some([
                LcDrivenStatus::Successful,
                LcDrivenStatus::NumericallyFailed,
                LcDrivenStatus::Successful,
            ])
        );
        driven.impedance(0, &heap, &context, &mut budget)?;
    } else {
        assert_eq!(
            driven.impedance_status(1),
            Some(LcDrivenStatus::BindingRefused)
        );
        assert_eq!(driven.statuses(1), Some([LcDrivenStatus::Blocked; 3]));
        for peer in [0, 2] {
            assert_eq!(
                driven.impedance_status(peer),
                Some(LcDrivenStatus::Successful)
            );
            assert_eq!(driven.statuses(peer), Some([LcDrivenStatus::Successful; 3]));
        }
    }
    Ok(())
}

/// Bind refuses a physically uncertain L/C assignment before the root attempt.
/// ´test:integration:lc-original-driven-assignment-bind-barrier´
#[test]
fn lc_original_driven_assignment_bind_barrier() -> TestResult {
    assignment_barrier::<f32>()?;
    assignment_barrier::<f64>()
}

fn assignment_barrier<P: Scalar + 'static>() -> TestResult {
    let Case {
        heap,
        batch,
        rows,
        outputs,
        axes,
        phases,
        context,
        ..
    } = setup::<P>(true)?;
    let mut budget = crate::phasor_solve_testing::resources::fresh_budget()?;
    let points = declared_points(&rows, &outputs, &axes, &phases, &mut budget)?;
    assert!(matches!(
        LcDrivenContinuations::prepare(
            batch,
            points,
            &heap,
            &context,
            LcDrivenLimits {
                points: 3,
                table_bytes: 32_768
            },
            &mut budget,
        ),
        Err(LcDrivenError::Identity)
    ));
    Ok(())
}

fn declared_points<P: Scalar + 'static>(
    rows: &[fixture::Row<P>],
    outputs: &[LcImpedancePublication<P>],
    axes: &[axis::Fixture],
    phases: &[AxisPhasePlan<P>],
    budget: &mut Budget,
) -> TestResult<Vec<LcDrivenPoint<P>>> {
    let mut points = Vec::new();
    for (index, key) in [41, 9, 73].into_iter().enumerate() {
        let current = rows[index].declare_current(outputs[index].clone(), budget)?;
        let bounds = [["-76", "-74"], ["0", "0"], ["74", "76"]][index];
        points.push(LcDrivenPoint::declared(
            key,
            outputs[index].clone(),
            current,
            phases[index].clone(),
            axis::enclosure(&axes[index], bounds[0], bounds[1])?,
            budget,
        )?);
    }
    Ok(points)
}

/// Independent reactance/current oracles cover all rows; the exact resonant block remains successful.
fn nominal<P: Scalar + 'static>() -> TestResult {
    let mut case = setup::<P>(false)?;
    let mut budget = crate::phasor_solve_testing::resources::fresh_budget()?;
    let impedance = produce(&mut case, &mut budget)?;
    let mut decisions = Vec::new();
    for (row, ((output, expected), bounds)) in impedance
        .iter()
        .zip([-75, 0, 75])
        .zip([["-76", "-74"], ["0", "0"], ["74", "76"]])
        .enumerate()
    {
        let values = case
            .heap
            .reading_entries(&output.readings().bindings()[0])?;
        let radius = case
            .heap
            .reading_companion_entries(&output.readings().bindings()[2], 2)?;
        assert!(
            crate::kernel_oracle::Rational::new(expected, 1)?
                .covered(values[1].to_f64(), radius[0].to_f64())?
        );
        if expected == 0 {
            assert_eq!(values, [P::ZERO; 4]);
        }
        assert!(
            output.readings().bindings()[0]
                .lc_driven_impedance()
                .is_some()
        );
        let frozen = case.heap.freeze_phasor_axis_phase_input(
            output.definition().impedance(),
            &fixture::operand(output.readings().bindings(), &mut budget)?,
            &mut budget,
        )?;
        let prepared = case.heap.prepare_axis_phase(
            frozen,
            &mut case.axes[row].case.attempts(1),
            &axis::enclosure(&case.axes[row], bounds[0], bounds[1])?,
            &case.phases[row],
            &case.context,
            &mut budget,
        )?;
        decisions.push(case.heap.publish_axis_phase(prepared, &mut budget)?);
    }
    for (row, (source, decision)) in impedance.iter().zip(&decisions).enumerate() {
        let current = case.rows[row].current(source.readings().bindings(), &mut budget)?;
        let result = case
            .heap
            .publish_phasor_solve(&current, &case.context, &mut budget);
        if row == 1 {
            assert!(matches!(
                result,
                Err(nrz_matrix::PhasorError::ZeroImpedance)
            ));
            assert!(matches!(
                decision.phase(&case.heap, &case.context, &mut budget),
                Err(nrz_matrix::LiveDecisionError::UndefinedPhase)
            ));
        } else {
            let result = result?;
            let value = case
                .heap
                .reading_entries(&result.readings().bindings()[0])?[1];
            let radius = result.evaluation().totals(&case.heap, &case.context)?[1];
            let sign = if row == 0 { 1 } else { -1 };
            assert!(
                crate::reciprocal_testing::oracle::Rational::new(sign, 25)?
                    .covered(value.to_f64(), radius.to_f64())?
            );
            decision.phase(&case.heap, &case.context, &mut budget)?;
        }
    }
    let root = case
        .batch
        .result(1, &case.heap, &case.context, &mut budget)?;
    assert!(
        crate::reciprocal_testing::oracle::Rational::new(2000, 1)?.covered(
            root.imaginary_rates(&case.heap, &case.context)?[0]
                .center
                .to_f64(),
            root.imaginary_rates(&case.heap, &case.context)?[0]
                .total
                .to_f64()
        )?
    );
    Ok(())
}
