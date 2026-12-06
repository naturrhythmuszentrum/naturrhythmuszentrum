// SPDX-License-Identifier: AGPL-3.0-only
//! Exact analytic tail checking for the shared sine/cosine Taylor schedule.
//!
//! This theorem is conditional on a reduced Real argument bounded by the
//! claimed rational radius. It gives no original-expression or native rounding
//! authority by itself; the existing trig guards and scalar schedule own those.

use std::cmp::Ordering;

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::number::Rational;

/// Resource and invalid-claim location for the finite Taylor theorem.
const AT: Location = Location::new("trigonometric Taylor remainder");

/// Registered analytic theorem for the shared reduced sine/cosine polynomials.
pub(crate) const SCHEMA: crate::emptiness::LemmaSchema = crate::emptiness::LemmaSchema {
    name: "enclosure.sincos-taylor",
    label: "thm:cas:enclosure-sincos-taylor",
    version: 1,
    standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
    statement: "For every defined Real r with abs(r)<=rho<1, the signed sine and cosine Taylor polynomials through degree m in r squared have absolute remainders bounded by the checked next-term rational tails.",
    premises: "A nonnegative rational rho below one, finite polynomial degree m, and rational upper bounds at least rho^(2m+3)/(2m+3)! for sine and rho^(2m+2)/(2m+2)! for cosine. The original reduction and native arithmetic remain separate premises.",
};

/// Untrusted finite tail assertion, before exact replay.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SincosTaylorClaim {
    /// Degree m of both signed Taylor polynomials in the shared squared residual.
    pub degree: u32,
    /// Rational upper bound on the magnitude of the reduced argument.
    pub radius: Rational,
    /// Proposed absolute sine remainder bound.
    pub sine_tail: Rational,
    /// Proposed absolute cosine remainder bound.
    pub cosine_tail: Rational,
}

/// Checked conditional analytic theorem with private construction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedSincosTaylor {
    /// Exact assertion independently replayed under the caller's limits.
    claim: SincosTaylorClaim,
}

impl CheckedSincosTaylor {
    /// Borrow the checked claim; the original reduction guard remains external.
    #[must_use]
    pub const fn claim(&self) -> &SincosTaylorClaim {
        &self.claim
    }

    /// Closed theorem schema and semantic version.
    #[must_use]
    pub const fn formal_schema(&self) -> &'static crate::emptiness::LemmaSchema {
        &SCHEMA
    }
}

/// Reconstruct one absolute next term by exact rational arithmetic.
fn next_term(radius: &Rational, power: u64, budget: &mut Budget) -> Result<Rational, Fault> {
    let mut term = Rational::one();
    for factor in 1..=power {
        budget.work(1, AT)?;
        let divisor = Rational::from_ratio(
            i64::try_from(factor).map_err(|_| Fault::capacity(BudgetKind::PolynomialDegree, AT))?,
            1,
            budget,
        )?;
        term = term.mul(radius, budget)?.div(&divisor, budget)?;
    }
    Ok(term)
}

/// Independently check the two alternating remainder bounds.
///
/// All rational operations and loop visits spend on the supplied cumulative
/// ledger, including a refused bound. A caller binds the returned conditional
/// theorem to a separately checked reduction and original argument before use.
///
/// # Errors
/// Refuses a radius outside [0,1), a degree or rational resource limit, or a
/// claimed tail below the exact next term.
pub fn check_sincos_taylor(
    claim: SincosTaylorClaim,
    budget: &mut Budget,
) -> Result<CheckedSincosTaylor, Fault> {
    budget.work(1, AT)?;
    budget.check(BudgetKind::PolynomialDegree, u64::from(claim.degree), AT)?;
    for value in [&claim.radius, &claim.sine_tail, &claim.cosine_tail] {
        value.check(budget, AT)?;
    }
    let valid_radius = claim.radius.compare(&Rational::zero(), budget)? != Ordering::Less
        && claim.radius.compare(&Rational::one(), budget)? == Ordering::Less;
    let nonnegative_tails = claim.sine_tail.compare(&Rational::zero(), budget)? != Ordering::Less
        && claim.cosine_tail.compare(&Rational::zero(), budget)? != Ordering::Less;
    if !valid_radius {
        return Err(Fault::invalid(InvalidCode::SincosTaylorRadius, AT));
    }
    if !nonnegative_tails {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    let sine = next_term(&claim.radius, 2 * u64::from(claim.degree) + 3, budget)?;
    let cosine = next_term(&claim.radius, 2 * u64::from(claim.degree) + 2, budget)?;
    if claim.sine_tail.compare(&sine, budget)? == Ordering::Less
        || claim.cosine_tail.compare(&cosine, budget)? == Ordering::Less
    {
        return Err(Fault::invalid(InvalidCode::EndpointMismatch, AT));
    }
    Ok(CheckedSincosTaylor { claim })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::error::FaultKind;

    fn claim() -> Result<SincosTaylorClaim, Fault> {
        let budget = &mut Budget::new(Limits::default())?;
        Ok(SincosTaylorClaim {
            degree: 1,
            radius: Rational::from_ratio(1, 2, budget)?,
            sine_tail: Rational::from_ratio(1, 3840, budget)?,
            cosine_tail: Rational::from_ratio(1, 384, budget)?,
        })
    }

    /// Exact next terms pass; a smaller tail, bad radius or one-below Work refuses.
    /// # Panics
    /// Panics if a forged analytic tail or exhausted attempt is admitted.
    /// ´test:unit:trig-taylor-remainder-boundaries´
    #[test]
    fn trig_taylor_remainder_boundaries() -> Result<(), Box<dyn std::error::Error>> {
        let original = claim()?;
        for sine in [true, false] {
            let mut forged = original.clone();
            for denominator in [0, if sine { 3841 } else { 385 }] {
                let mut construction = Budget::new(Limits::default())?;
                let tail = if denominator == 0 {
                    Rational::zero()
                } else {
                    Rational::from_ratio(1, denominator, &mut construction)?
                };
                if sine {
                    forged.sine_tail = tail;
                } else {
                    forged.cosine_tail = tail;
                }
                let fault =
                    check_sincos_taylor(forged.clone(), &mut Budget::new(Limits::default())?)
                        .expect_err("inward tail");
                assert_eq!(
                    fault.kind,
                    FaultKind::Invalid(InvalidCode::EndpointMismatch)
                );
            }
        }
        let mut budget = Budget::new(Limits::default())?;
        let checked = check_sincos_taylor(original.clone(), &mut budget)?;
        assert_eq!(checked.claim(), &original);
        assert_eq!(checked.formal_schema().version, 1);
        let work = budget.usage().work;
        assert_eq!(work, 12_714);
        let limits = Limits {
            work: work - 1,
            ..Limits::default()
        };
        let mut short = Budget::new(limits)?;
        let fault = check_sincos_taylor(original.clone(), &mut short).expect_err("one below");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(short.usage().work, 12_682);
        for radius in [
            Rational::one(),
            Rational::from_ratio(-1, 2, &mut Budget::new(Limits::default())?)?,
        ] {
            let mut wrong_radius = original.clone();
            wrong_radius.radius = radius;
            let fault = check_sincos_taylor(wrong_radius, &mut Budget::new(Limits::default())?)
                .expect_err("radius outside theorem range");
            assert_eq!(
                fault.kind,
                FaultKind::Invalid(InvalidCode::SincosTaylorRadius)
            );
        }
        let limits = Limits {
            polynomial_degree: 0,
            ..Limits::default()
        };
        let fault = check_sincos_taylor(original, &mut Budget::new(limits)?)
            .expect_err("degree above resource ceiling");
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::PolynomialDegree,
                ..
            }
        ));
        Ok(())
    }
}
