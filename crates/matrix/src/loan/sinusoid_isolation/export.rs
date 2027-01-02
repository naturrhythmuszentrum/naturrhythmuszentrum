// SPDX-License-Identifier: AGPL-3.0-only
//! Directed import followed by exact comparisons of the actual binary images.
use super::{IsolationKind, IsolationStatus, LoanError, charge};
use nrz_bindings::{Budget, IsolationFace, OwnedSinusoidIsolation, Rational};
use nrz_scalar::{ArithmeticContext, Finite, Scalar};
use std::cmp::Ordering;

/// Lift either binary format losslessly through its exact binary64 representation.
pub(super) fn exact<P: Scalar>(
    value: Finite<P>,
    budget: &mut Budget,
) -> Result<Rational, LoanError> {
    let bits = value.get().to_f64().to_bits();
    let field = (bits >> 52) & 2047;
    let mantissa = (bits & ((1_u64 << 52) - 1)) + if field == 0 { 0 } else { 1_u64 << 52 };
    if mantissa == 0 {
        return Ok(Rational::zero());
    }
    let exponent = i64::try_from(field.max(1)).map_err(|_| LoanError::CountOverflow)? - 1075;
    let sign = if bits >> 63 == 0 { 1 } else { -1 };
    let integer = Rational::from_ratio(
        sign * i64::try_from(mantissa).map_err(|_| LoanError::CountOverflow)?,
        1,
        budget,
    )?;
    let base = Rational::from_ratio(2, 1, budget)?;
    let mut remaining = exponent;
    let mut result = integer;
    while remaining != 0 {
        let step = remaining.clamp(-256, 256);
        result = result.mul(&base.pow(step, budget)?, budget)?;
        remaining -= step;
    }
    Ok(result)
}

/// A failed finite conversion is numerical absence. Exact refusal remains charged.
pub(super) fn import<P: Scalar>(
    r: &Rational,
    ctx: &ArithmeticContext,
    ledger: &mut Budget,
) -> Result<Option<nrz_scalar::Enclosure<P>>, LoanError> {
    match crate::prepared_numerical_input::import_rational(r, ctx, 0, ledger) {
        Ok(value) => Ok(Some(value)),
        Err(crate::NumericalInputFailure::Exact(error)) => Err(error.into()),
        Err(_) => Ok(None),
    }
}

/// Enclose one exact time face with the correct sign of the retained pi factor.
pub(super) fn directed<P: Scalar>(
    bounds: [&Rational; 2],
    epsilon: &Rational,
    face: &IsolationFace,
    upper: bool,
    ctx: &ArithmeticContext,
    ledger: &mut Budget,
) -> Result<Option<(P, P)>, LoanError> {
    let eval =
        |factor: &Rational, ledger: &mut Budget| face.a.add(&face.b.mul(factor, ledger)?, ledger);
    let mut lo = eval(bounds[0], ledger)?;
    let mut hi = eval(bounds[1], ledger)?;
    if face.b.is_negative() {
        std::mem::swap(&mut lo, &mut hi);
    }
    let Some(interval) = import::<P>(if upper { &hi } else { &lo }, ctx, ledger)? else {
        return Ok(None);
    };
    let x = if upper {
        interval.upper()
    } else {
        interval.lower()
    };
    let actual = exact(x, ledger)?;
    let delta = if upper {
        actual.sub(&lo, ledger)?
    } else {
        hi.sub(&actual, ledger)?
    };
    if delta.is_negative() {
        return Err(LoanError::CoverageMismatch);
    }
    let Some(error) = import::<P>(&delta, ctx, ledger)? else {
        return Ok(None);
    };
    let radius = error.upper();
    if exact(radius, ledger)?.compare(epsilon, ledger)? == Ordering::Greater {
        return Ok(None);
    }
    Ok(Some((x.get(), radius.get())))
}

/// Root-free and pending faces are geometry. Both event types require the width check.
pub(in crate::loan) fn faces<P: Scalar>(
    question: &OwnedSinusoidIsolation,
    row: &IsolationStatus,
    ctx: &ArithmeticContext,
    ledger: &mut Budget,
) -> Result<Option<[P; 4]>, LoanError> {
    charge(ledger, 4)?;
    let window = &question
        .certificate()
        .nodes
        .get(row.node)
        .ok_or(LoanError::WrongLoan)?
        .window;
    let (left, right) = match row.kind {
        IsolationKind::Endpoint(upper, ..) => {
            let z = if upper { &window.upper } else { &window.lower };
            (z, z)
        }
        IsolationKind::Inactive => return Ok(None),
        _ => (&window.lower, &window.upper),
    };
    // The exported face uses the authenticated pi interval even on retry.
    let pi = &question.certificate().pi;
    let bounds = [&pi.lower, &pi.upper];
    let epsilon = &question.limits()[1];
    let Some((l, el)) = directed::<P>(bounds, epsilon, left, false, ctx, ledger)? else {
        return Ok(None);
    };
    let Some((u, eu)) = directed::<P>(bounds, epsilon, right, true, ctx, ledger)? else {
        return Ok(None);
    };
    if matches!(
        row.kind,
        IsolationKind::Endpoint(..) | IsolationKind::Isolated(_)
    ) {
        let length = exact(
            Finite::new(u).map_err(|_| LoanError::CoverageMismatch)?,
            ledger,
        )?
        .sub(
            &exact(
                Finite::new(l).map_err(|_| LoanError::CoverageMismatch)?,
                ledger,
            )?,
            ledger,
        )?;
        if length.compare(&question.limits()[0], ledger)? == Ordering::Greater {
            return Ok(None);
        }
    }
    Ok(Some([l, u, el, eu]))
}
