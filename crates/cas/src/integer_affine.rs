// SPDX-License-Identifier: AGPL-3.0-only
//! Exact affine coefficient maps over scoped Integer expression atoms.
#![expect(
    clippy::redundant_pub_crate,
    reason = "the affine engine is internal to the registered Integer checker"
)]

use crate::budget::Budget;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId};
use crate::model::Operator;
use crate::number::Rational;
use std::collections::{BTreeMap, BTreeSet};

/// Location of exact affine arithmetic failures.
const AT: Location = Location::new("symbolic Integer affine arithmetic");

/// Refuse a false or malformed affine derivation.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Rule, AT)
}

/// The atom inventory is kept even when a coefficient cancels to zero.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Linear {
    /// Exact affine constant.
    pub(crate) constant: Rational,
    /// Coefficient of each retained graph atom.
    pub(crate) coefficients: BTreeMap<LogicalId, Rational>,
    /// Canonical atom inventory, including canceled atoms.
    pub(crate) atoms: Vec<LogicalId>,
}

impl Linear {
    /// Construct a constant affine form.
    pub(crate) const fn constant(value: Rational) -> Self {
        Self {
            constant: value,
            coefficients: BTreeMap::new(),
            atoms: Vec::new(),
        }
    }

    /// Construct the affine form of one graph atom.
    fn atom(id: LogicalId) -> Self {
        Self {
            constant: Rational::zero(),
            coefficients: BTreeMap::from([(id, Rational::one())]),
            atoms: vec![id],
        }
    }

    /// Charge a copy of all retained affine entries.
    fn copy_charge(&self, budget: &mut Budget) -> Result<(), Fault> {
        budget.work(
            u64::try_from(
                self.coefficients
                    .len()
                    .saturating_add(self.atoms.len())
                    .saturating_add(1),
            )
            .map_err(|_| invalid())?,
            AT,
        )?;
        budget.work(self.constant.component_bits().0.saturating_add(1), AT)?;
        for coefficient in self.coefficients.values() {
            budget.work(coefficient.component_bits().0.saturating_add(1), AT)?;
        }
        Ok(())
    }

    /// Scale every coefficient and the constant exactly.
    pub(crate) fn scaled(&self, weight: &Rational, budget: &mut Budget) -> Result<Self, Fault> {
        weight.check(budget, AT)?;
        self.copy_charge(budget)?;
        let mut coefficients = BTreeMap::new();
        for (id, coefficient) in &self.coefficients {
            budget.work(1, AT)?;
            let product = coefficient.mul(weight, budget)?;
            if !product.is_zero() {
                coefficients.insert(*id, product);
            }
        }
        Ok(Self {
            constant: self.constant.mul(weight, budget)?,
            coefficients,
            atoms: self.atoms.clone(),
        })
    }

    /// Add affine forms while retaining their atom inventory.
    pub(crate) fn plus(&self, other: &Self, budget: &mut Budget) -> Result<Self, Fault> {
        self.copy_charge(budget)?;
        other.copy_charge(budget)?;
        let mut coefficients = self.coefficients.clone();
        for (id, coefficient) in &other.coefficients {
            budget.work(1, AT)?;
            let value = coefficients.get(id).map_or_else(
                || Ok(coefficient.clone()),
                |old| old.add(coefficient, budget),
            )?;
            if value.is_zero() {
                coefficients.remove(id);
            } else {
                coefficients.insert(*id, value);
            }
        }
        let mut atoms = self.atoms.clone();
        let mut seen: BTreeSet<_> = atoms.iter().copied().collect();
        for id in &other.atoms {
            budget.work(1, AT)?;
            if seen.insert(*id) {
                atoms.push(*id);
            }
        }
        Ok(Self {
            constant: self.constant.add(&other.constant, budget)?,
            coefficients,
            atoms,
        })
    }

    /// Subtract an affine form while retaining atoms.
    pub(crate) fn minus(&self, other: &Self, budget: &mut Budget) -> Result<Self, Fault> {
        self.plus(
            &other.scaled(&Rational::one().negated(budget)?, budget)?,
            budget,
        )
    }
}

/// Treat an unsupported Integer constructor as one atom with a separate proof obligation.
pub(crate) fn read(cas: &Cas, term: &Handle, budget: &mut Budget) -> Result<Linear, Fault> {
    read_id(cas, cas.checked(term, budget)?, budget)
}

/// Read an Integer graph node into its exact affine form.
fn read_id(cas: &Cas, id: LogicalId, budget: &mut Budget) -> Result<Linear, Fault> {
    budget.work(1, AT)?;
    let expression = cas.state.expression(id, budget)?;
    match &expression.operator {
        Operator::Rational(value) if value.is_integer() && expression.operands.is_empty() => {
            Ok(Linear::constant(value.clone()))
        }
        Operator::Add if expression.operands.len() == 2 => {
            let left = read_id(cas, expression.operands[0], budget)?;
            let right = read_id(cas, expression.operands[1], budget)?;
            left.plus(&right, budget)
        }
        Operator::Sub if expression.operands.len() == 2 => {
            let left = read_id(cas, expression.operands[0], budget)?;
            let right = read_id(cas, expression.operands[1], budget)?;
            left.minus(&right, budget)
        }
        Operator::Neg if expression.operands.len() == 1 => {
            read_id(cas, expression.operands[0], budget)?
                .scaled(&Rational::one().negated(budget)?, budget)
        }
        Operator::Mul if expression.operands.len() == 2 => {
            let left = cas.state.expression(expression.operands[0], budget)?;
            let right = cas.state.expression(expression.operands[1], budget)?;
            if let Operator::Rational(weight) = &left.operator
                && weight.is_integer()
            {
                return read_id(cas, expression.operands[1], budget)?.scaled(weight, budget);
            }
            if let Operator::Rational(weight) = &right.operator
                && weight.is_integer()
            {
                return read_id(cas, expression.operands[0], budget)?.scaled(weight, budget);
            }
            Ok(Linear::atom(id))
        }
        _ => Ok(Linear::atom(id)),
    }
}

/// Exact map equality checks both the constant and every nonzero coefficient.
pub(crate) fn equal(left: &Linear, right: &Linear) -> Result<(), Fault> {
    if left.constant == right.constant && left.coefficients == right.coefficients {
        Ok(())
    } else {
        Err(invalid())
    }
}
