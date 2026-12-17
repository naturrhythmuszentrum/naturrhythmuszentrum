// SPDX-License-Identifier: AGPL-3.0-only
//! Outward implicit differentiation and full original covariance contraction retain local scope.

use super::{AT, Error, Heap, Input, Moments};
use crate::{CovarianceRepresentation, HeapError, JointLimits};
use nrz_bindings::{Budget, readings::algebra::limits::BudgetKind};
use nrz_scalar::{ArithmeticContext, DecodedLiteral, Enclosure, Finite, Scalar};

/// All root partials and all four source covariance entries are enclosed before publication.
pub(super) fn evaluate<P: Scalar + 'static>(
    heap: &Heap,
    input: &Input<P>,
    constants: &[DecodedLiteral<P>; 3],
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<Moments<P>, Error> {
    let scratch = u64::try_from(
        24 * size_of::<Enclosure<P>>()
            + size_of::<crate::StatisticalView<'_, P>>()
            + 4 * size_of::<crate::RegionView<'_, P>>(),
    )
    .map_err(|_| HeapError::ExtentOverflow)?;
    budget.check(BudgetKind::StagedPayloadBytes, scratch, AT)?;
    let partials = partials(heap, &input.derivative, constants, context, budget)?;
    let view = heap.statistical(input.companion)?;
    let terms = match view.model().representation() {
        CovarianceRepresentation::Factor(factor) => factor.columns().max(1),
        CovarianceRepresentation::Dense(_) => 1,
    };
    let work = terms
        .checked_mul(32)
        .and_then(|value| value.checked_add(12))
        .ok_or(HeapError::ExtentOverflow)?;
    budget.work(
        u64::try_from(work).map_err(|_| HeapError::ExtentOverflow)?,
        AT,
    )?;
    let mut variance = Enclosure::singleton(Finite::ZERO);
    for (row, &left) in input.columns.iter().enumerate() {
        for (column, &right) in input.columns.iter().enumerate() {
            let covariance =
                view.model()
                    .covariance(left, right, context, JointLimits::new(2, 4, work))?;
            let term = partials[row]
                .mul(covariance, context)?
                .mul(partials[column], context)?;
            variance = variance.add(term, context)?;
        }
    }
    Ok(Moments { partials, variance })
}

/// Contract native covariance with the one already retained numerical root.
pub(super) fn evaluate_retained<P: Scalar + 'static>(
    heap: &Heap,
    input: &Input<P>,
    constants: &[DecodedLiteral<P>; 3],
    root: super::super::SpectralValue<P>,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<Moments<P>, Error> {
    let scratch = u64::try_from(
        24 * size_of::<Enclosure<P>>()
            + size_of::<crate::StatisticalView<'_, P>>()
            + 4 * size_of::<crate::RegionView<'_, P>>(),
    )
    .map_err(|_| HeapError::ExtentOverflow)?;
    budget.check(BudgetKind::StagedPayloadBytes, scratch, AT)?;
    budget.work(2, AT)?;
    let magnitude = retained_magnitude(root, context)?;
    let partials = retained_partials(
        heap,
        &input.derivative,
        constants,
        magnitude,
        context,
        budget,
    )?;
    let view = heap.statistical(input.companion)?;
    let terms = match view.model().representation() {
        CovarianceRepresentation::Factor(factor) => factor.columns().max(1),
        CovarianceRepresentation::Dense(_) => 1,
    };
    let work = terms
        .checked_mul(32)
        .and_then(|value| value.checked_add(12))
        .ok_or(HeapError::ExtentOverflow)?;
    budget.work(
        u64::try_from(work).map_err(|_| HeapError::ExtentOverflow)?,
        AT,
    )?;
    let mut variance = Enclosure::singleton(Finite::ZERO);
    for (row, &left) in input.columns.iter().enumerate() {
        for (column, &right) in input.columns.iter().enumerate() {
            let covariance =
                view.model()
                    .covariance(left, right, context, JointLimits::new(2, 4, work))?;
            let term = partials[row]
                .mul(covariance, context)?
                .mul(partials[column], context)?;
            variance = variance.add(term, context)?;
        }
    }
    Ok(Moments { partials, variance })
}

/// Reconstruct only the retained root's numerical channel; no root evaluator is entered here.
fn retained_magnitude<P: Scalar + 'static>(
    root: super::super::SpectralValue<P>,
    context: &ArithmeticContext,
) -> Result<Enclosure<P>, Error> {
    let magnitude = Enclosure::singleton(Finite::new(root.center)?)
        .add(Enclosure::new(-root.error, root.error)?, context)?;
    if magnitude.lower().get() <= P::ZERO {
        return Err(Error::NotSeparated);
    }
    Ok(magnitude)
}

/// Differentiate the checked positive characteristic root using the evaluated operator partials.
pub(in crate::binding::live::spectral) fn partials<P: Scalar + 'static>(
    heap: &Heap,
    derivative: &crate::ReciprocalDerivativeEvaluation<P>,
    constants: &[DecodedLiteral<P>; 3],
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<[Enclosure<P>; 2], Error> {
    differentiate(heap, derivative, constants, None, context, budget)
}

/// The caller authenticates this enclosure to the same original live spectral plan.
pub(in crate::binding::live::spectral) fn retained_partials<P: Scalar + 'static>(
    heap: &Heap,
    derivative: &crate::ReciprocalDerivativeEvaluation<P>,
    constants: &[DecodedLiteral<P>; 3],
    magnitude: Enclosure<P>,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<[Enclosure<P>; 2], Error> {
    differentiate(
        heap,
        derivative,
        constants,
        Some(magnitude),
        context,
        budget,
    )
}

/// Both entry points retain the original represented operating point and exact operator partials.
fn differentiate<P: Scalar + 'static>(
    heap: &Heap,
    derivative: &crate::ReciprocalDerivativeEvaluation<P>,
    constants: &[DecodedLiteral<P>; 3],
    retained: Option<Enclosure<P>>,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<[Enclosure<P>; 2], Error> {
    let point = derivative.operating_point(heap, context, budget)?;
    let values = derivative.values(heap, context, budget)?;
    let [inductance, capacitance] = point else {
        return Err(Error::Identity);
    };
    let [_, lower_l, upper_l, _, _, lower_c, upper_c, _] = values else {
        return Err(Error::Identity);
    };
    budget.work(24, AT)?;
    let upper = constants[0]
        .enclosure()
        .div(Enclosure::singleton(Finite::new(*capacitance)?), context)?;
    let lower = constants[1]
        .enclosure()
        .div(Enclosure::singleton(Finite::new(*inductance)?), context)?;
    let magnitude = match retained {
        Some(value) => value,
        None => upper.mul(lower, context)?.sqrt(context)?,
    };
    let twice = Enclosure::singleton(Finite::new(P::ONE + P::ONE)?);
    let denominator = twice
        .mul(magnitude, context)?
        .mul(constants[2].enclosure(), context)?;
    let mut result = [Enclosure::singleton(Finite::ZERO); 2];
    for (slot, (down, up)) in [(lower_l, upper_l), (lower_c, upper_c)]
        .into_iter()
        .enumerate()
    {
        result[slot] = lower
            .mul(*up, context)?
            .sub(upper.mul(*down, context)?, context)?
            .div(denominator, context)?;
    }
    Ok(result)
}

#[cfg(test)]
mod retained_tests {
    use super::{Error, retained_magnitude};
    use crate::binding::live::spectral::SpectralValue;
    use nrz_scalar::ArithmeticContext;

    /// A retained enclosure crossing zero refuses without another root evaluation.
    /// ´test:unit:lc-retained-statistical-denominator-refusal´
    #[test]
    fn lc_retained_statistical_denominator_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let context = ArithmeticContext::new()?;
        assert!(matches!(
            retained_magnitude(
                SpectralValue {
                    center: 1.0_f32,
                    total: 1.0,
                    error: 1.0
                },
                &context
            ),
            Err(Error::NotSeparated)
        ));
        assert!(matches!(
            retained_magnitude(
                SpectralValue {
                    center: 1.0_f64,
                    total: 1.0,
                    error: 1.0
                },
                &context
            ),
            Err(Error::NotSeparated)
        ));
        Ok(())
    }
}
