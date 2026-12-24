// SPDX-License-Identifier: AGPL-3.0-only
//! Exact admission of one evaluated native phase row and its original chart.
//!
//! The scalar program supplies the actual stages. The shared CAS replay checks
//! their complete pointwise width. A later source-map proof must still show
//! that the native inputs enclose the named original point or chart corner.

use std::cmp::Ordering;

use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::proof::{Statement, VerifiedWitness};
use nrz_cas::{
    Cas, CheckedPhaseChart, CheckedPhaseWidth, Location, PhaseBinaryFormat, PhaseChart,
    PhaseRowPremise, PhaseWidthClaim, PhaseWidthRecipe, Rational, check_phase_native_width,
};
use nrz_scalar::{
    ArithmeticContext, Enclosure, PhaseChartProgram, PhaseRecipe, PhaseShift, PiBudget,
    PiEnclosure, Precision, Scalar,
};
use num_bigint::BigUint;

use super::{CheckedPhaseMeaning, PhaseCorrespondenceError};

/// Resource location of the native-to-original phase attachment.
const AT: Location = Location::new("bindings authenticated native phase row");

/// Inputs for one actual scalar evaluation, with its checked constant owner.
///
/// The caller must separately prove that `a` and `b` enclose the original
/// point or sealed closure corner in the retained phase statement.
#[derive(Clone, Copy, Debug)]
pub struct PhaseNativeRequest<'a, P: Scalar> {
    /// Checked original sign chart and its proof roots.
    pub chart: &'a CheckedPhaseChart,
    /// Frozen scalar program, row and signed coefficient imports.
    pub program: &'a PhaseChartProgram<'a, P>,
    /// The sealed rational Pi theorem used to construct the program.
    pub pi: PiEnclosure<P>,
    /// Original first-coordinate native import.
    pub a: Enclosure<P>,
    /// Original second-coordinate native import.
    pub b: Enclosure<P>,
    /// Additional original b sign for positive-real axis or b denominator.
    pub row_sign: Option<&'a VerifiedWitness>,
    /// Admitted native arithmetic environment.
    pub arithmetic: &'a ArithmeticContext,
}

/// One native point row with checked constants, stages and original chart.
///
/// This retains a numerical phase enclosure conditional on the separate
/// original-source-to-native input map. It grants no general atan2 operation.
#[derive(Clone, Debug)]
pub struct CheckedPhaseNativeRow {
    /// Original physical consumer and exact principal phase statement.
    meaning: CheckedPhaseMeaning,
    /// Exact chart whose guarded recipe produced the native result.
    chart: PhaseChart,
    /// Independent exact replay of all native transfer widths.
    width: CheckedPhaseWidth,
    /// Decoded native input enclosures in original coordinate order.
    inputs: [[Rational; 2]; 2],
    /// Decoded native output enclosure.
    output: [Rational; 2],
}

impl CheckedPhaseNativeRow {
    /// Bound original physical and principal statement.
    #[must_use]
    pub const fn meaning(&self) -> &CheckedPhaseMeaning {
        &self.meaning
    }

    /// Exact original sign chart of this row.
    #[must_use]
    pub const fn chart(&self) -> PhaseChart {
        self.chart
    }

    /// Replayed pointwise numerical width.
    #[must_use]
    pub const fn width(&self) -> &CheckedPhaseWidth {
        &self.width
    }

    /// Exact decoded native inputs, pending the separate source-map proof.
    #[must_use]
    pub const fn inputs(&self) -> &[[Rational; 2]; 2] {
        &self.inputs
    }

    /// Exact decoded outward phase result.
    #[must_use]
    pub const fn output(&self) -> &[Rational; 2] {
        &self.output
    }
}

/// Independently decode one finite scalar endpoint through the existing owner.
fn decode<P: Scalar>(value: P, budget: &mut Budget) -> Result<Rational, PhaseCorrespondenceError> {
    Ok(crate::decode_binary64(value.to_f64().to_bits(), budget)?)
}

/// Decode both actual endpoints of one outward native interval.
pub(super) fn endpoints<P: Scalar>(
    value: Enclosure<P>,
    budget: &mut Budget,
) -> Result<[Rational; 2], PhaseCorrespondenceError> {
    Ok([
        decode(value.lower().get(), budget)?,
        decode(value.upper().get(), budget)?,
    ])
}

/// Exact upper absolute magnitude of both decoded native endpoints.
fn magnitude(
    interval: &[Rational; 2],
    budget: &mut Budget,
) -> Result<Rational, PhaseCorrespondenceError> {
    let zero = Rational::zero();
    let lower = if interval[0].compare(&zero, budget)? == Ordering::Less {
        interval[0].negated(budget)?
    } else {
        interval[0].clone()
    };
    let upper = if interval[1].compare(&zero, budget)? == Ordering::Less {
        interval[1].negated(budget)?
    } else {
        interval[1].clone()
    };
    Ok(if lower.compare(&upper, budget)? == Ordering::Greater {
        lower
    } else {
        upper
    })
}

/// Positive lower absolute magnitude of an actual one-sign denominator.
fn floor(
    interval: &[Rational; 2],
    budget: &mut Budget,
) -> Result<Rational, PhaseCorrespondenceError> {
    let zero = Rational::zero();
    if interval[0].compare(&zero, budget)? == Ordering::Greater {
        Ok(interval[0].clone())
    } else if interval[1].compare(&zero, budget)? == Ordering::Less {
        Ok(interval[1].negated(budget)?)
    } else {
        Err(PhaseCorrespondenceError::Consumer)
    }
}

/// A checked rational upper root factor from the actual positive root input.
fn root_factor(
    alpha: &Rational,
    budget: &mut Budget,
) -> Result<Rational, PhaseCorrespondenceError> {
    let one = Rational::one();
    if alpha.compare(&Rational::zero(), budget)? != Ordering::Greater {
        return Err(PhaseCorrespondenceError::Consumer);
    }
    if alpha.compare(&one, budget)? == Ordering::Less {
        Ok(one.div(alpha, budget)?)
    } else {
        Ok(one)
    }
}

/// Convert the scalar theorem's exact fixed denominator without float rounding.
fn pi_source<P: Scalar>(
    pi: PiEnclosure<P>,
    budget: &mut Budget,
) -> Result<[Rational; 2], PhaseCorrespondenceError> {
    let bounds = pi.rational_bounds();
    let denominator = BigUint::from(1_u8) << nrz_scalar::PiBounds::denominator_power();
    Ok([
        Rational::new(
            false,
            &BigUint::from(bounds.lower_numerator()),
            &denominator,
            budget,
        )?,
        Rational::new(
            false,
            &BigUint::from(bounds.upper_numerator()),
            &denominator,
            budget,
        )?,
    ])
}

/// Match a frozen numerical recipe to a retained exact original chart.
const fn recipe(
    chart: PhaseChart,
    selected: PhaseRecipe,
) -> Result<PhaseWidthRecipe, PhaseCorrespondenceError> {
    match (chart, selected) {
        (PhaseChart::PositiveReal, PhaseRecipe::PositiveRealAxis) => {
            Ok(PhaseWidthRecipe::PositiveRealAxis)
        }
        (PhaseChart::NegativeRealAxis, PhaseRecipe::NegativeRealAxis) => {
            Ok(PhaseWidthRecipe::NegativeRealAxis)
        }
        (PhaseChart::PositiveImaginaryAxis, PhaseRecipe::PositiveImaginaryAxis) => {
            Ok(PhaseWidthRecipe::PositiveImaginaryAxis)
        }
        (PhaseChart::NegativeImaginaryAxis, PhaseRecipe::NegativeImaginaryAxis) => {
            Ok(PhaseWidthRecipe::NegativeImaginaryAxis)
        }
        (PhaseChart::PositiveReal, PhaseRecipe::ADenominator(PhaseShift::None)) => {
            Ok(PhaseWidthRecipe::ADenominator)
        }
        (PhaseChart::UpperLeft, PhaseRecipe::ADenominator(PhaseShift::PositivePi))
        | (PhaseChart::LowerLeft, PhaseRecipe::ADenominator(PhaseShift::NegativePi)) => {
            Ok(PhaseWidthRecipe::ADenominatorPi)
        }
        (PhaseChart::UpperLeft, PhaseRecipe::BDenominator { positive_b: true })
        | (PhaseChart::LowerLeft, PhaseRecipe::BDenominator { positive_b: false })
        | (PhaseChart::PositiveReal, PhaseRecipe::BDenominator { .. }) => {
            Ok(PhaseWidthRecipe::BDenominatorHalfPi)
        }
        _ => Err(PhaseCorrespondenceError::Consumer),
    }
}

impl CheckedPhaseMeaning {
    /// Authenticate one native point row against its original chart and Pi owner.
    ///
    /// The result is a checked numerical row. Admission of a phase of the
    /// original source additionally needs a checked original-to-native input
    /// map for this point or corner; this method does not invent that map.
    /// # Errors
    /// Refuses a foreign chart or sign, changed constant import, unresolved
    /// native guard, short exact width, or exhausted resources.
    #[expect(
        clippy::too_many_lines,
        reason = "the native and original evidence joins remain visible"
    )]
    pub fn authenticate_native<P: Scalar>(
        &self,
        cas: &Cas,
        request: PhaseNativeRequest<'_, P>,
        pi_budget: &mut PiBudget,
        budget: &mut Budget,
    ) -> Result<CheckedPhaseNativeRow, PhaseCorrespondenceError> {
        budget.work(1, AT)?;
        let Statement::PhaseArgument(argument) = &self.argument.judgment().statement else {
            return Err(PhaseCorrespondenceError::Source);
        };
        let chart = request.chart.chart();
        let member = argument
            .charts
            .iter()
            .find(|member| member.chart == chart)
            .ok_or(PhaseCorrespondenceError::Source)?;
        request.chart.check_expected(
            cas,
            self.correspondence.source(),
            &member.context,
            chart,
            budget,
        )?;
        let _authenticated = cas.export_witness(&self.argument, budget)?;
        let selected = request.program.row().recipe;
        let width_recipe = recipe(chart, selected)?;
        let additional = match selected {
            PhaseRecipe::PositiveRealAxis => Some(PhaseRowPremise::PositiveRealAxis),
            PhaseRecipe::BDenominator { positive_b: true } if chart == PhaseChart::PositiveReal => {
                Some(PhaseRowPremise::PositiveBDenominator)
            }
            PhaseRecipe::BDenominator { positive_b: false }
                if chart == PhaseChart::PositiveReal =>
            {
                Some(PhaseRowPremise::NegativeBDenominator)
            }
            _ => None,
        };
        if let Some(additional) = additional {
            request.chart.check_row_premise(
                cas,
                self.correspondence.source(),
                &member.context,
                additional,
                request.row_sign.ok_or(PhaseCorrespondenceError::Source)?,
                budget,
            )?;
        } else if request.row_sign.is_some() {
            return Err(PhaseCorrespondenceError::Source);
        }
        if request.program.pi_import() != request.pi.enclosure()
            || request.program.half_pi_import() != request.pi.half_enclosure(pi_budget)?
        {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        let evaluated =
            request
                .program
                .evaluate_traced(request.a, request.b, request.arithmetic)?;
        let trace = evaluated.trace();
        let inputs = [endpoints(request.a, budget)?, endpoints(request.b, budget)?];
        let native_scaled = trace.scaled();
        let scaled = [
            endpoints(native_scaled[0], budget)?,
            endpoints(native_scaled[1], budget)?,
        ];
        let row = request.program.row();
        let ratio = trace.ratio_stages();
        if ratio.is_some()
            != matches!(
                width_recipe,
                PhaseWidthRecipe::ADenominator
                    | PhaseWidthRecipe::ADenominatorPi
                    | PhaseWidthRecipe::BDenominatorHalfPi
            )
        {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        let mut denominator_floors = [Rational::one(), Rational::one(), Rational::one()];
        let mut root_floors = [Rational::one(), Rational::one()];
        let mut root_factors = [Rational::one(), Rational::one()];
        let mut root_magnitudes = [Rational::one(), Rational::one()];
        if let Some(ratio) = ratio {
            for (index, value) in ratio.denominators().into_iter().enumerate() {
                denominator_floors[index] = floor(&endpoints(value, budget)?, budget)?;
            }
            for (index, value) in ratio.radicands().into_iter().enumerate() {
                root_floors[index] = endpoints(value, budget)?[0].clone();
                root_factors[index] = root_factor(&root_floors[index], budget)?;
            }
            let sixteen = Rational::from_ratio(16, 1, budget)?;
            for (index, value) in ratio.roots().into_iter().enumerate() {
                if magnitude(&endpoints(value, budget)?, budget)?.compare(&sixteen, budget)?
                    == Ordering::Greater
                {
                    return Err(PhaseCorrespondenceError::Consumer);
                }
                root_magnitudes[index] = sixteen.clone();
            }
            let reduced = endpoints(ratio.reduced(), budget)?;
            if magnitude(&reduced, budget)?.compare(&decode(row.reduced_cap, budget)?, budget)?
                == Ordering::Greater
            {
                return Err(PhaseCorrespondenceError::Consumer);
            }
        }
        let mut coefficient_imports = Vec::new();
        let active = request.program.coefficients().as_slice();
        let copied = u64::try_from(active.len().saturating_mul(size_of::<[Rational; 2]>()))
            .map_err(|_| PhaseCorrespondenceError::Consumer)?;
        budget.check(BudgetKind::OutputBytes, copied, AT)?;
        budget.work(copied, AT)?;
        coefficient_imports
            .try_reserve_exact(active.len())
            .map_err(|_| PhaseCorrespondenceError::Consumer)?;
        for &value in active {
            coefficient_imports.push(endpoints(value, budget)?);
        }
        let output = endpoints(evaluated.value(), budget)?;
        let claim = PhaseWidthClaim {
            format: match P::PRECISION {
                Precision::F32 => PhaseBinaryFormat::Binary32,
                Precision::F64 => PhaseBinaryFormat::Binary64,
            },
            recipe: width_recipe,
            degree: u32::try_from(
                active
                    .len()
                    .checked_sub(1)
                    .ok_or(PhaseCorrespondenceError::Consumer)?,
            )
            .map_err(|_| PhaseCorrespondenceError::Consumer)?,
            radius: Rational::from_ratio(
                i64::from(row.radius_numerator),
                u64::from(row.radius_denominator),
                budget,
            )?,
            ratio_bound: decode(row.ratio_cap, budget)?,
            pi: endpoints(request.program.pi_import(), budget)?,
            half_pi: endpoints(request.program.half_pi_import(), budget)?,
            pi_source: pi_source(request.pi, budget)?,
            coefficient_imports,
            inputs: [
                magnitude(&scaled[0], budget)?,
                magnitude(&scaled[1], budget)?,
            ],
            discrepancies: [
                scaled[0][1].sub(&scaled[0][0], budget)?,
                scaled[1][1].sub(&scaled[1][0], budget)?,
            ],
            denominator_floors,
            root_floors,
            root_factors,
            root_magnitudes,
            tail: decode(request.program.tail_radius(), budget)?,
            proposed_width: decode(row.endpoint_error, budget)?,
            target: decode(row.target, budget)?,
        };
        let width = check_phase_native_width(claim, budget)?;
        let output_width = output[1].sub(&output[0], budget)?;
        if output_width.compare(width.checked_width(), budget)? == Ordering::Greater {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        Ok(CheckedPhaseNativeRow {
            meaning: self.clone(),
            chart,
            width,
            inputs,
            output,
        })
    }
}
