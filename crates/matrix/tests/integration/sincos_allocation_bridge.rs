// SPDX-License-Identifier: AGPL-3.0-only
//! Cross-owner conditional native-width replay for the selected scalar schedule.

use nrz_bindings::{
    Budget, Limits, SincosBinaryFormat, SincosWidthClaim, check_sincos_native_width,
    decode_binary64,
};
use nrz_scalar::{ArithmeticContext, PiBudget, PiLimits, Precision, Scalar, SincosProgram};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn replay<P: Scalar>(goal: P) -> TestResult {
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
        0,
        P::from_u8(16),
        P::ZERO,
        &context,
        &mut pi_budget,
    )?;
    let mut budget = Budget::new(Limits {
        work: 1_000_000_000,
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
        target: nrz_bindings::Rational::one(),
    };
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
    replay(0.000_000_3_f32)?;
    replay(5e-16_f64)?;
    Ok(())
}
