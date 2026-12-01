// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded production of explicit power identities; replay never invokes this search.
//!
//! # Transitive selected-root closure
//!
//! Selected-root relation collection follows every root atom in the initial formal numerator and every atom introduced by its specialized defining equation. A retained queue also records visited atoms, so shared parents and each equation's own root are expanded once. Every reached selection still needs its exact regional existence fact, checked coefficient map and strict denominators. Term scans, atom comparisons, queue growth and equation evaluation use the existing Work and scratch bounds. The reducer makes one ordered pass through the supplied relations, while only a zero remainder proves a consequence. In particular, the Real cubic `x³+x+1` derives the missing `s²=31/108` equation while checking `u³v³+1/27`, without using the separately emitted equality. Closure asserts no irreducibility or general ideal-membership completeness, and a selected root of `t³−8` does not by itself make `t−2` reducible. Crate tests cover this omission, exact traversal Work, shared parents, shifted/repeated and reducible/irreducible equations, distinct components, missing existence/relations, cycles, sibling regions and strict divisors (´test:crate:nested-root-remainder-without-lemma´), (´test:crate:root-closure-work-boundary´), (´test:crate:root-closure-defining-polynomial-twins´), (´test:crate:root-closure-selected-component-twins´), (´test:crate:root-closure-missing-inner-existence´), (´test:crate:root-closure-missing-defining-relation´), (´test:crate:root-closure-cyclic-relation-refused´), (´test:crate:root-closure-sibling-region-refused´), (´test:crate:root-closure-strict-denominator-mutation´).

use super::storage::{invalid, reserve, vector};
use super::{nonzero::Factors, polynomial::Polynomial};
use crate::{
    budget::Budget,
    error::Fault,
    graph::{Handle, State},
};

/// An ordered finite combination of zero guard polynomials.
type Multiples = Vec<(Polynomial, Polynomial)>;

/// Unsealed data for f^k minus a product of scoped units as a guard combination.
pub(crate) struct Consequence {
    /// Positive power of the queried polynomial.
    pub(crate) exponent: u32,
    /// Exact ordered cofactors and zero guards.
    pub(crate) multiples: Multiples,
    /// Independently reconstructible nonzero product.
    pub(crate) product: Polynomial,
    /// Checked factors, including repetitions and the final nonzero scalar.
    pub(crate) factors: Vec<Polynomial>,
}

/// Leading reductions retain every cofactor without claiming a canonical ideal basis.
fn reduction(
    power: &Polynomial,
    relations: &[Polynomial],
    budget: &mut Budget,
) -> Result<(Polynomial, Multiples), Fault> {
    let mut remainder = power.copy(budget)?;
    let mut multiples = vector(relations.len(), budget)?;
    for relation in relations {
        let (cofactor, reduced) = super::gcd::division(&remainder, relation, budget)?;
        if !cofactor.zero(budget)? {
            reserve(&mut multiples, 1, budget)?;
            multiples.push((cofactor, relation.copy(budget)?));
            remainder = reduced;
        }
    }
    Ok((remainder, multiples))
}

/// Try a single matching monomial when the default polynomial order gives an unhelpful remainder.
fn pivot(
    power: &Polynomial,
    relations: &[Polynomial],
    factors: &Factors,
    exponent: u32,
    budget: &mut Budget,
) -> Result<Option<Consequence>, Fault> {
    let Some(leading) = power.terms.first() else {
        return Ok(None);
    };
    for relation in relations {
        for term in &relation.terms {
            let Some(quotient) = super::gcd::quotient_term(leading, term, budget)? else {
                continue;
            };
            let mut terms = vector(1, budget)?;
            terms.push(quotient);
            let cofactor = Polynomial::new(power.variables, power.ground, terms, budget)?;
            let product = power.sub(&cofactor.mul(relation, budget)?, budget)?;
            if let Some(inventory) = factors.decompose(&product, budget)? {
                let mut multiples = vector(1, budget)?;
                multiples.push((cofactor, relation.copy(budget)?));
                return Ok(Some(Consequence {
                    exponent,
                    multiples,
                    product,
                    factors: inventory,
                }));
            }
        }
    }
    Ok(None)
}

/// Only contained guards in the queried frame enter this finite producer search.
pub(crate) fn search(
    state: &State,
    source: &Handle,
    polynomial: &Polynomial,
    region: &Handle,
    budget: &mut Budget,
) -> Result<Option<Consequence>, Fault> {
    let relations = super::regional::zeros(state, source, polynomial, region, budget)?;
    if relations.is_empty() {
        return Ok(None);
    }
    let mut factors = Factors::new(polynomial);
    super::regional::factors(state, source, region, &mut factors, budget)?;
    let mut bound = 0;
    for relation in &relations {
        bound = bound.max(relation.total_degree(budget)?.unwrap_or(0));
    }
    let bound = u32::try_from(bound).map_err(|_| invalid())?;
    let mut power = polynomial.one(budget)?;
    for exponent in 1..=bound {
        power = power.mul(polynomial, budget)?;
        let (product, multiples) = reduction(&power, &relations, budget)?;
        if !multiples.is_empty()
            && let Some(inventory) = factors.decompose(&product, budget)?
        {
            return Ok(Some(Consequence {
                exponent,
                multiples,
                product,
                factors: inventory,
            }));
        }
        if let Some(found) = pivot(&power, &relations, &factors, exponent, budget)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::reduction;
    use crate::budget::Budget;
    use crate::limits::Limits;
    use crate::number::Rational;
    use crate::solving::coefficients::polynomial::{Polynomial, Term};
    use crate::solving::coefficients::scalar::{Ground, Scalar};
    use crate::testing::common::TestResult;

    /// One pass preserves the supplied relation order, including a nonzero remainder.
    /// ´test:unit:coefficient-consequence-single-pass-zero-relations´
    #[test]
    fn coefficient_consequence_single_pass_zero_relations() -> TestResult {
        fn polynomial(terms: &[([u32; 2], &str)], budget: &mut Budget) -> TestResult<Polynomial> {
            let terms = terms
                .iter()
                .map(|(powers, coefficient)| {
                    Ok(Term {
                        powers: powers.to_vec(),
                        coefficient: Scalar::Rational(Rational::parse(coefficient, budget)?),
                    })
                })
                .collect::<Result<Vec<_>, crate::Fault>>()?;
            Ok(Polynomial::new(2, Ground::Rational, terms, budget)?)
        }
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let x = polynomial(&[([1, 0], "1")], &mut budget)?;
        let y = polynomial(&[([0, 1], "1")], &mut budget)?;
        let x_minus_y = polynomial(&[([1, 0], "1"), ([0, 1], "-1")], &mut budget)?;
        let (remainder, multiples) = reduction(&x, &[y, x_minus_y], &mut budget)?;
        assert!(!remainder.zero(&mut budget)?);
        assert_eq!(multiples.len(), 1);
        Ok(())
    }

    /// Ordered cofactors retain the original nonzero remainder of a long pass.
    /// ´test:unit:coefficient-consequence-ordered-long-remainder´
    #[test]
    fn coefficient_consequence_ordered_long_remainder() -> TestResult {
        fn polynomial(terms: &[(usize, i64)], budget: &mut Budget) -> TestResult<Polynomial> {
            let terms = terms
                .iter()
                .map(|(variable, coefficient)| {
                    let mut powers = vec![0; 6];
                    if *variable < 6 {
                        powers[*variable] = 1;
                    }
                    Ok(Term {
                        powers,
                        coefficient: Scalar::Rational(Rational::parse(
                            &coefficient.to_string(),
                            budget,
                        )?),
                    })
                })
                .collect::<Result<Vec<_>, crate::Fault>>()?;
            Ok(Polynomial::new(6, Ground::Rational, terms, budget)?)
        }
        // Variables are w, x, y, W, X, Y in descending order.
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let p = polynomial(&[(0, 1), (2, -1), (3, 1), (5, -1)], &mut budget)?;
        let relations = [
            polynomial(&[(1, 1), (6, -1)], &mut budget)?,
            polynomial(&[(0, 1), (1, -1)], &mut budget)?,
            polynomial(&[(1, 1), (2, -1)], &mut budget)?,
            polynomial(&[(5, 1), (6, -1)], &mut budget)?,
            polynomial(&[(4, 1), (6, -1)], &mut budget)?,
            polynomial(&[(3, 1), (4, -1)], &mut budget)?,
        ];
        let expected = polynomial(&[(4, 1), (6, -1)], &mut budget)?;
        let (remainder, multiples) = reduction(&p, &relations, &mut budget)?;
        assert!(remainder.equals(&expected, &mut budget)?);
        assert!(!multiples.is_empty());
        Ok(())
    }

    /// Ordered unit cofactors leave the independent nonzero residual unchanged.
    /// ´test:unit:coefficient-consequence-ordered-cofactor-identity´
    #[test]
    fn coefficient_consequence_ordered_cofactor_identity() -> TestResult {
        fn polynomial(terms: &[(usize, i64)], budget: &mut Budget) -> TestResult<Polynomial> {
            let terms = terms
                .iter()
                .map(|(variable, coefficient)| {
                    let mut powers = vec![0; 4];
                    powers[*variable] = 1;
                    Ok(Term {
                        powers,
                        coefficient: Scalar::Rational(Rational::parse(
                            &coefficient.to_string(),
                            budget,
                        )?),
                    })
                })
                .collect::<Result<Vec<_>, crate::Fault>>()?;
            Ok(Polynomial::new(4, Ground::Rational, terms, budget)?)
        }
        // Variables are w, x, y, z. The identity is p=(w-x)+(x-y)+z.
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let p = polynomial(&[(0, 1), (2, -1), (3, 1)], &mut budget)?;
        let first = polynomial(&[(0, 1), (1, -1)], &mut budget)?;
        let second = polynomial(&[(1, 1), (2, -1)], &mut budget)?;
        let z = polynomial(&[(3, 1)], &mut budget)?;
        let one = p.one(&mut budget)?;
        let (residual, multiples) = reduction(
            &p,
            &[first.copy(&mut budget)?, second.copy(&mut budget)?],
            &mut budget,
        )?;
        assert!(residual.equals(&z, &mut budget)?);
        assert_eq!(multiples.len(), 2);
        assert!(multiples[0].0.equals(&one, &mut budget)?);
        assert!(multiples[0].1.equals(&first, &mut budget)?);
        assert!(multiples[1].0.equals(&one, &mut budget)?);
        assert!(multiples[1].1.equals(&second, &mut budget)?);
        let reconstructed = multiples
            .iter()
            .try_fold(residual, |sum, (cofactor, relation)| {
                sum.add(&cofactor.mul(relation, &mut budget)?, &mut budget)
            })?;
        assert!(reconstructed.equals(&p, &mut budget)?);
        Ok(())
    }
}
