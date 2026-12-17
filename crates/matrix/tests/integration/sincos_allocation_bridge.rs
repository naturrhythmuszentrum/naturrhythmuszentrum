// SPDX-License-Identifier: AGPL-3.0-only
//! Cross-owner conditional native-width replay for the selected scalar schedule.

use std::{cmp::Ordering, rc::Rc};

use nrz_bindings::readings::algebra::{
    CriticalIndexRange, SupportInterval, WaveformSupport, pi_bounds::PiBoundCertificate,
};
use nrz_bindings::{
    Budget, CheckedTrigLowering, Context, Declaration, Descriptor, Evidence, ExponentPolicy, Kind,
    Limits, Measure, Rational, Registry, Role, SincosBinaryFormat, SincosWidthClaim,
    TrigApplication, TrigBuiltin, TrigLoweringError, check_sincos_native_width, decode_binary64,
};
use nrz_matrix::{PreparedTrigAllocation, PreparedTrigFailure, TrigNativeDomain, TrigSourceRow};
use nrz_scalar::{
    ArithmeticContext, PiBudget, PiLimits, Precision, Scalar, SincosInputStratum, SincosProgram,
};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn budget() -> Result<Budget, Box<dyn std::error::Error>> {
    Ok(Budget::new(Limits::default())?)
}

fn rational(numerator: i64, denominator: u64) -> Result<Rational, Box<dyn std::error::Error>> {
    Ok(Rational::from_ratio(
        numerator,
        denominator,
        &mut budget()?,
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

fn replay<P: Scalar>(
    goal: P,
    bits: u32,
    diameter: P,
    expected_degree: usize,
    nonzero: bool,
) -> TestResult {
    let context = ArithmeticContext::new()?;
    let mut pi_budget = PiBudget::new(PiLimits {
        work: 1_000_000,
        steps: 100,
        staged_bytes: 4096,
        output_bytes: 8192,
    });
    let program = SincosProgram::prepare_allocated(
        &[goal],
        12,
        bits,
        P::from_u8(16),
        diameter,
        &context,
        &mut pi_budget,
    )?;
    assert_eq!(program.target_bits(), bits);
    assert_eq!(program.degree(), expected_degree);
    let mut budget = Budget::new(Limits {
        work: 1_000_000_000_000_000,
        arithmetic_steps: 20_000_000,
        component_bits: 32_768,
        intermediate_bits: 65_536,
        output_bytes: 65_536,
        ..Limits::default()
    })?;
    let exact = |value: P, budget: &mut Budget| decode_binary64(value.to_f64().to_bits(), budget);
    let pi = program.pi_evidence().enclosure();
    let (rho, sine_tail, cosine_tail) = program.allocation_radii().expect("frozen radii");
    let (magnitude, diameter) = program.input_bounds().expect("frozen input stratum");
    let width = program.allocation_width().expect("selected native width");
    let claim = SincosWidthClaim {
        format: match P::PRECISION {
            Precision::F32 => SincosBinaryFormat::Binary32,
            Precision::F64 => SincosBinaryFormat::Binary64,
        },
        degree: u32::try_from(program.degree())?,
        pi_lower: exact(pi.lower().get(), &mut budget)?,
        pi_upper: exact(pi.upper().get(), &mut budget)?,
        quarter_upper: exact(program.quarter_guard_upper(&context)?, &mut budget)?,
        input_magnitude: exact(magnitude, &mut budget)?,
        input_diameter: exact(diameter, &mut budget)?,
        rho: exact(rho, &mut budget)?,
        sine_tail: exact(sine_tail, &mut budget)?,
        cosine_tail: exact(cosine_tail, &mut budget)?,
        proposed_width: decode_binary64(width.to_bits(), &mut budget)?,
        target: rational(1, 1_u64 << program.target_bits())?,
    };
    assert_eq!(
        claim
            .target
            .compare(&rational(1, 1_u64 << bits)?, &mut budget)?,
        Ordering::Equal
    );
    if nonzero {
        assert_eq!(
            claim
                .input_diameter
                .compare(&Rational::zero(), &mut budget)?,
            Ordering::Greater
        );
    }
    let checked = check_sincos_native_width(claim, &mut budget)?;
    assert_eq!(checked.claim().degree, u32::try_from(program.degree())?);
    assert_eq!(checked.checkpoints().len(), 16 + 6 * program.degree());
    Ok(())
}

/// Independently replay the actual selected f32/f64 binary claims in exact rational arithmetic.
/// # Panics
/// Panics if one selected native bound lacks matching exact transfer evidence.
/// ´test:integration:sincos-selected-native-replay´
#[test]
fn sincos_selected_native_replay() -> TestResult {
    replay(0.000_000_3_f32, 10, 0.0_f32, 3, false)?;
    replay(5e-16_f64, 35, 0.0_f64, 6, false)?;
    replay(0.000_000_3_f32, 10, 0.000_000_01_f32, 3, true)?;
    Ok(())
}
/// A prepared pair retains both originals, every source row and the selected native program.
/// # Panics
/// Panics if foreign originals, a widened row or a wrong application row gain authority.
/// ´test:integration:trig-prepared-allocation-composition´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "both binary formats share one original-domain control"
)]
fn trig_prepared_allocation_composition() -> TestResult {
    #[expect(
        clippy::too_many_lines,
        reason = "the two source rows and refusal controls share fixtures"
    )]
    fn run<P: Scalar + 'static>(goal: P) -> TestResult {
        let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
        let mut context = Context::with_real_symbols(
            Registry::new(ExponentPolicy::Rational),
            Limits::default(),
            &["angle", "other", "fixed"],
        )?;
        for key in ["angle", "other"] {
            context.declare(
                key.into(),
                Declaration::Input {
                    descriptor: radian.clone(),
                    nonzero: false,
                    evidence: Evidence::default(),
                },
            )?;
        }
        constant(&mut context, "fixed", &radian, 1)?;
        let original = Rc::new(context.check(&context.parse("trig:prepared:angle", "angle")?)?);
        let foreign = Rc::new(context.check(&context.parse("trig:prepared:other", "other")?)?);
        let fixed = Rc::new(context.check(&context.parse("trig:prepared:fixed", "fixed")?)?);
        let owner = Rc::new(context.freeze()?);
        let sine = Rc::new(CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &original),
            &mut budget()?,
        )?);
        let cosine = Rc::new(CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Cosine, &original),
            &mut budget()?,
        )?);
        let foreign_cosine = Rc::new(CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Cosine, &foreign),
            &mut budget()?,
        )?);
        let fixed_sine = Rc::new(CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &fixed),
            &mut budget()?,
        )?);
        let fixed_cosine = Rc::new(CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Cosine, &fixed),
            &mut budget()?,
        )?);
        let arithmetic = ArithmeticContext::new()?;
        let center = P::ONE / P::from_u8(3);
        let imported = nrz_scalar::Enclosure::new(center.next_down(), center.next_up())?;
        let imported_diameter = (imported.upper().get() - imported.lower().get()).next_up();
        let strata = [
            SincosInputStratum {
                magnitude: P::ONE,
                diameter: P::ZERO,
            },
            SincosInputStratum {
                magnitude: P::from_u8(16),
                diameter: P::ZERO,
            },
            SincosInputStratum {
                magnitude: P::ONE,
                diameter: imported_diameter,
            },
        ];
        let program = SincosProgram::prepare_allocated_strata(
            &[goal],
            12,
            &strata,
            Some(P::ONE),
            Some(P::ONE / P::from_u8(2)),
            &mut PiBudget::new(PiLimits {
                work: 2_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            }),
            &arithmetic,
        )?;
        let domains = [
            TrigSourceRow::Represented(TrigNativeDomain {
                lower: P::ZERO,
                upper: P::ONE,
            }),
            TrigSourceRow::Represented(TrigNativeDomain {
                lower: P::from_u8(2),
                upper: P::from_u8(16),
            }),
            TrigSourceRow::ImportedPoint {
                exact: Rc::new(rational(1, 3)?),
                enclosure: imported,
            },
        ];
        let limits = Limits {
            work: 2_000_000_000,
            component_bits: 32_768,
            intermediate_bits: 65_536,
            output_bytes: 262_144,
            ..Limits::default()
        };
        let support_limits = Limits {
            work: 2_000_000_000,
            component_bits: 32_768,
            intermediate_bits: 65_536,
            output_bytes: 262_144,
            ..Limits::default()
        };
        let support_budget = || Budget::new(support_limits.clone());
        assert!(matches!(
            PreparedTrigAllocation::new(
                Rc::clone(&sine),
                foreign_cosine,
                &owner,
                &original,
                program,
                &domains,
                &mut Budget::new(limits.clone())?,
            ),
            Err(PreparedTrigFailure::Lowering(
                TrigLoweringError::SourceMismatch
            ))
        ));
        let mut proof_budget = Budget::new(limits.clone())?;
        let prepared = PreparedTrigAllocation::new(
            Rc::clone(&sine),
            Rc::clone(&cosine),
            &owner,
            &original,
            program,
            &domains,
            &mut proof_budget,
        )?;
        let mut pi_terms = budget()?;
        let support = WaveformSupport {
            argument: prepared.originals().0.coordinate().clone(),
            domain: prepared.originals().0.coordinate().clone(),
            intervals: vec![SupportInterval {
                lower: rational(0, 1)?,
                upper: rational(16, 1)?,
                lower_closed: true,
                upper_closed: true,
            }],
            sine: vec![CriticalIndexRange {
                first: rational(0, 1)?,
                last: rational(5, 1)?,
            }],
            cosine: vec![CriticalIndexRange {
                first: rational(0, 1)?,
                last: rational(5, 1)?,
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
        let rows = prepared.certify_support(&support, 25, &mut support_budget()?)?;
        assert_eq!(rows.rows().len(), 12);
        assert_eq!(rows.rows()[0].quadrant(), 0);
        assert!(rows.retained_heap_bytes() >= std::mem::size_of_val(rows.rows()) as u64);
        let mut split_support = support.clone();
        split_support.intervals = vec![
            SupportInterval {
                lower: rational(0, 1)?,
                upper: rational(1, 1)?,
                lower_closed: true,
                upper_closed: true,
            },
            SupportInterval {
                lower: rational(1, 1)?,
                upper: rational(16, 1)?,
                lower_closed: true,
                upper_closed: true,
            },
        ];
        split_support.sine = vec![
            CriticalIndexRange {
                first: rational(0, 1)?,
                last: rational(-1, 1)?,
            },
            CriticalIndexRange {
                first: rational(0, 1)?,
                last: rational(5, 1)?,
            },
        ];
        split_support.cosine = vec![
            CriticalIndexRange {
                first: rational(0, 1)?,
                last: rational(0, 1)?,
            },
            CriticalIndexRange {
                first: rational(1, 1)?,
                last: rational(5, 1)?,
            },
        ];
        assert_eq!(
            prepared
                .certify_support(&split_support, 25, &mut support_budget()?)?
                .rows()
                .len(),
            12
        );
        split_support.intervals[0].upper_closed = false;
        split_support.intervals[1].lower_closed = false;
        assert!(matches!(
            prepared.certify_support(&split_support, 25, &mut support_budget()?),
            Err(PreparedTrigFailure::SupportMismatch)
        ));
        let mut narrow_support = support.clone();
        narrow_support.intervals[0].upper = rational(1, 1)?;
        assert!(matches!(
            prepared.certify_support(&narrow_support, 25, &mut support_budget()?),
            Err(PreparedTrigFailure::SupportMismatch)
        ));
        let mut foreign_support = support;
        foreign_support.argument = CheckedTrigLowering::new(
            &owner,
            TrigApplication::builtin(TrigBuiltin::Sine, &foreign),
            &mut budget()?,
        )?
        .coordinate()
        .clone();
        assert!(matches!(
            prepared.certify_support(&foreign_support, 25, &mut support_budget()?),
            Err(PreparedTrigFailure::SupportMismatch)
        ));
        let boundary_strata = [
            strata[0],
            strata[1],
            SincosInputStratum {
                magnitude: P::ONE,
                diameter: imported.upper().get() - imported.lower().get(),
            },
        ];
        assert_eq!(
            boundary_strata[2].diameter,
            imported.upper().get() - imported.lower().get(),
            "exact-width input reaches the runtime upward-diameter guard"
        );
        let boundary_program = SincosProgram::prepare_allocated_strata(
            &[goal],
            12,
            &boundary_strata,
            Some(P::ONE),
            Some(P::ONE / P::from_u8(2)),
            &mut PiBudget::new(PiLimits {
                work: 2_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            }),
            &arithmetic,
        )?;
        assert!(matches!(
            PreparedTrigAllocation::new(
                Rc::clone(&sine),
                Rc::clone(&cosine),
                &owner,
                &original,
                boundary_program,
                &domains,
                &mut Budget::new(limits.clone())?,
            ),
            Err(PreparedTrigFailure::InputMapMismatch)
        ));
        for row in 0..3 {
            assert_eq!(
                prepared
                    .checked_width(row)
                    .expect("exact replay for every row")
                    .checkpoints()
                    .len(),
                16 + 6 * program.degree(),
            );
        }
        let work_used = proof_budget.usage().work;
        let expected_work = match P::PRECISION {
            Precision::F32 => 13_845_129,
            Precision::F64 => 1_010_474_179,
        };
        assert_eq!(work_used, expected_work);
        assert_eq!(
            prepared.search_usage(),
            program.search_usage().expect("scalar receipt")
        );
        assert!(matches!(
            PreparedTrigAllocation::new(
                fixed_sine,
                fixed_cosine,
                &owner,
                &fixed,
                program,
                &domains,
                &mut Budget::new(limits.clone())?,
            ),
            Err(PreparedTrigFailure::InputMapMismatch)
        ));
        let mut one_below_budget = Budget::new(Limits {
            work: work_used - 1,
            ..limits
        })?;
        let one_below_error = PreparedTrigAllocation::new(
            Rc::clone(&sine),
            Rc::clone(&cosine),
            &owner,
            &original,
            program,
            &domains,
            &mut one_below_budget,
        )
        .expect_err("one-below matrix Work");
        assert!(matches!(
            one_below_error,
            PreparedTrigFailure::Exact(ref fault)
                if matches!(fault.kind, nrz_bindings::readings::algebra::FaultKind::Exhausted {
                    budget: nrz_bindings::readings::algebra::limits::BudgetKind::Work,
                    ..
                })
        ));
        let refused_prefix = match P::PRECISION {
            Precision::F32 => 13_845_097,
            Precision::F64 => 1_010_474_147,
        };
        assert_eq!(one_below_budget.usage().work, refused_prefix);
        for (row, value) in [(0, P::ONE), (1, P::from_u8(16))] {
            let ordinary = program.evaluate_stratum(
                row,
                nrz_scalar::Enclosure::singleton(nrz_scalar::Finite::new(value)?),
                &arithmetic,
            )?;
            assert_eq!(
                prepared.apply(&owner, &original, row, value, &arithmetic)?,
                ordinary
            );
        }
        prepared.apply_imported_point(&owner, &original, 2, &arithmetic)?;
        assert!(matches!(
            prepared.apply(&owner, &original, 2, center, &arithmetic),
            Err(PreparedTrigFailure::InputMapMismatch)
        ));
        assert!(matches!(
            prepared.apply(&owner, &foreign, 0, P::ONE, &arithmetic),
            Err(PreparedTrigFailure::SourceMismatch)
        ));
        assert!(matches!(
            prepared.apply(&owner, &original, 0, P::from_u8(16), &arithmetic),
            Err(PreparedTrigFailure::OutsideDomain)
        ));
        let changed = [
            TrigSourceRow::Represented(TrigNativeDomain {
                lower: P::ZERO,
                upper: P::from_u8(16),
            }),
            domains[1].clone(),
            domains[2].clone(),
        ];
        assert!(matches!(
            PreparedTrigAllocation::new(
                sine,
                cosine,
                &owner,
                &original,
                *prepared.program(),
                &changed,
                &mut Budget::new(limits)?,
            ),
            Err(PreparedTrigFailure::InputMapMismatch)
        ));
        let mut bad_import = domains.clone();
        bad_import[2] = TrigSourceRow::ImportedPoint {
            exact: Rc::new(rational(1, 3)?),
            enclosure: nrz_scalar::Enclosure::singleton(nrz_scalar::Finite::new(center)?),
        };
        assert!(matches!(
            PreparedTrigAllocation::new(
                Rc::clone(prepared.originals().0),
                Rc::clone(prepared.originals().1),
                &owner,
                &original,
                *prepared.program(),
                &bad_import,
                &mut Budget::new(Limits {
                    work: 2_000_000_000,
                    component_bits: 32_768,
                    intermediate_bits: 65_536,
                    output_bytes: 65_536,
                    ..Limits::default()
                })?,
            ),
            Err(PreparedTrigFailure::InputMapMismatch)
        ));
        Ok(())
    }
    run(0.000_000_3_f32)?;
    run(5e-16_f64)?;
    Ok(())
}
