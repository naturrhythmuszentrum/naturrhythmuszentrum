// SPDX-License-Identifier: AGPL-3.0-only
//! Retained symbolic Integer family claims and guarded residue associations.
//!
//! These are typed proposition records. Constructing one supplies no proof; a
//! registered application must reconstruct its meaning from checked premises.

use crate::budget::Budget;
use crate::budget::BudgetKind;
use crate::domain_model::AmbientDomain;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::Cas;
use crate::graph::Handle;
use crate::model::{AtomicSort, Operator, Sort};
use crate::number::Rational;
use std::cmp::Ordering;
use std::collections::BTreeSet;

/// Typed role-checking location.
const AT: Location = Location::new("integer family roles");

/// Refuse a malformed Integer family role without treating syntax as proof.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::Sort, AT)
}

/// Read an exact Integer literal from a checked expression, if present.
pub(crate) fn literal(
    cas: &Cas,
    term: &Handle,
    budget: &mut Budget,
) -> Result<Option<Rational>, Fault> {
    let expression = cas.state.expression(cas.checked(term, budget)?, budget)?;
    Ok(match &expression.operator {
        Operator::Rational(value) if value.is_integer() && expression.operands.is_empty() => {
            value.check(budget, AT)?;
            Some(value.clone())
        }
        _ => None,
    })
}

/// Exact universal frame for one symbolic Integer family.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Frame {
    /// Context retaining the complete header and qualified hypotheses.
    pub context: Handle,
    /// Ordered Integer declaration expressions that are universal family parameters.
    pub binders: Vec<Handle>,
    /// Exact retained domain under that context.
    pub domain: Handle,
}

/// One guarded residue and its Integer quotient term.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ResidueEdge {
    /// Exact guard region, contained in the family's domain.
    pub guard: Handle,
    /// Exact Integer literal residue in the canonical nonnegative interval.
    pub residue: Rational,
    /// Integer quotient witness on this guard.
    pub quotient: Handle,
}

/// One typed symbolic Integer proposition under a complete universal frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Statement {
    /// Retained family parameters, domain, header and hypotheses.
    pub frame: Frame,
    /// Mathematical claim, reconstructed from its source application.
    pub claim: Claim,
}

/// Closed proposition shapes used by the Euclidean and affine registrations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Claim {
    /// This Integer expression is defined throughout the family frame.
    Defined(Handle),
    /// Exact Integer equality throughout the frame.
    Equality {
        /// Left Integer expression.
        left: Handle,
        /// Right Integer expression.
        right: Handle,
    },
    /// Inclusive Integer order throughout the frame.
    Le {
        /// Lesser Integer expression.
        left: Handle,
        /// Greater Integer expression.
        right: Handle,
    },
    /// Euclidean quotient and remainder terms with their complete theorem.
    EuclideanDivision {
        /// Original Integer source term.
        k: Handle,
        /// Positive exact Integer literal modulus.
        modulus: Rational,
        /// Retained `IntegerEuclideanQuotient` syntax term.
        quotient: Handle,
        /// Retained `IntegerEuclideanRemainder` syntax term.
        remainder: Handle,
    },
    /// Supplied quotient, remainder, equation and independent bounds.
    ResidueWitness {
        /// Original Integer source term.
        k: Handle,
        /// Positive exact Integer literal modulus.
        modulus: Rational,
        /// Supplied Integer quotient.
        quotient: Handle,
        /// Supplied Integer remainder.
        remainder: Handle,
    },
    /// Exhaustive disjoint guarded residue graph.
    ResidueCover {
        /// Original Integer source term.
        k: Handle,
        /// Positive exact Integer literal modulus.
        modulus: Rational,
        /// Distinct sorted residue associations with their exact guards.
        edges: Vec<ResidueEdge>,
    },
}

/// A symbolic Integer proposition obtained from a sealed checked proof.
///
/// The borrowed witness retains the proof closure, its qualified hypotheses
/// and every residual condition. This view never interprets syntax as proof.
#[derive(Debug)]
pub struct ProofView<'a> {
    /// Sealed source retaining the conditions and complete proof closure.
    witness: &'a crate::proof_model::VerifiedWitness,
    /// Exact universal family frame asserted by the checked proof.
    pub frame: &'a Frame,
    /// Typed Integer proposition asserted throughout that frame.
    pub claim: &'a Claim,
}

impl ProofView<'_> {
    /// The complete checked judgment, including its residual conditions.
    #[must_use]
    pub const fn judgment(&self) -> &crate::proof_model::Judgment {
        self.witness.judgment()
    }

    /// The qualified hypotheses used by the proof closure.
    #[must_use]
    pub fn hypotheses(&self) -> &[crate::domain_model::HypothesisRef] {
        self.witness.hypotheses()
    }
}

/// Borrow the Integer claim only from a sealed verified witness.
#[must_use]
pub fn checked_view(witness: &crate::proof_model::VerifiedWitness) -> Option<ProofView<'_>> {
    let crate::proof_model::Statement::Integer(statement) = &witness.judgment().statement else {
        return None;
    };
    Some(ProofView {
        witness,
        frame: &statement.frame,
        claim: &statement.claim,
    })
}

/// Finite untrusted mode parameters for `integer.affine@1`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AffineMode {
    /// An exact Integer literal or binder/declaration leaf.
    DefinedLeaf,
    /// Addition of two independently defined Integer children.
    DefinedSum,
    /// Multiplication by an exact signed Integer literal.
    DefinedMultiple,
    /// Exact cancellation of affine coefficient maps with independent definedness.
    Equality,
    /// Nonnegative exact weighted combination of ordered Integer inequalities.
    Le {
        /// Exact view selected from each inequality source proof.
        views: Vec<LeSource>,
        /// One nonnegative Integer weight per ordered inequality premise.
        weights: Vec<Rational>,
        /// Nonnegative Integer residual constant.
        constant: Rational,
    },
    /// Replace an equal term only at the explicit graph operand paths.
    EqualityTransport {
        /// Paths from the source statement's operand roots to replacement occurrences.
        paths: Vec<Vec<u32>>,
    },
    /// Simultaneous capture-avoiding substitution of family binder slots.
    Substitute,
    /// Restrict the exact family domain by an independently checked implication.
    Restrict,
}

/// A source-proof projection for one ordered affine inequality premise.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LeSource {
    /// The source proves a direct inclusive Integer inequality.
    Direct,
    /// The source Euclidean division proves `0 <= remainder`.
    DivisionLower,
    /// The source Euclidean division proves `remainder <= modulus - 1`.
    DivisionUpper,
}

impl Statement {
    /// Exact number of graph roles before allocating an object-reference vector.
    pub(crate) fn object_count(&self) -> Result<usize, Fault> {
        let frame = self
            .frame
            .binders
            .len()
            .checked_add(2)
            .ok_or_else(invalid)?;
        frame
            .checked_add(self.claim.role_count()?)
            .ok_or_else(invalid)
    }

    /// Every graph object needed for portable replay, including all guard associations.
    #[must_use]
    pub fn objects(&self) -> Vec<&Handle> {
        let mut result = Vec::with_capacity(2 + self.frame.binders.len());
        result.push(&self.frame.context);
        result.extend(&self.frame.binders);
        result.push(&self.frame.domain);
        match &self.claim {
            Claim::Defined(term) => result.push(term),
            Claim::Equality { left, right } | Claim::Le { left, right } => {
                result.extend([left, right]);
            }
            Claim::EuclideanDivision {
                k,
                quotient,
                remainder,
                ..
            }
            | Claim::ResidueWitness {
                k,
                quotient,
                remainder,
                ..
            } => result.extend([k, quotient, remainder]),
            Claim::ResidueCover { k, edges, .. } => {
                result.push(k);
                for edge in edges {
                    result.extend([&edge.guard, &edge.quotient]);
                }
            }
        }
        result
    }
}

impl Claim {
    /// Exact number of graph roles in this proposition.
    pub(crate) fn role_count(&self) -> Result<usize, Fault> {
        Ok(match self {
            Self::Defined(_) => 1,
            Self::Equality { .. } | Self::Le { .. } => 2,
            Self::EuclideanDivision { .. } | Self::ResidueWitness { .. } => 3,
            Self::ResidueCover { edges, .. } => edges
                .len()
                .checked_mul(2)
                .and_then(|count| count.checked_add(1))
                .ok_or_else(invalid)?,
        })
    }
}

/// Prepay the independent association and path inventories of Integer payloads.
pub(crate) fn measure(
    statement: &Statement,
    certificate: &crate::proof_model::Certificate,
    budget: &mut Budget,
) -> Result<usize, Fault> {
    let objects = statement.object_count()?;
    budget.check(
        BudgetKind::ProofNodes,
        u64::try_from(objects).map_err(|_| invalid())?,
        AT,
    )?;
    if let Claim::ResidueCover { edges, .. } = &statement.claim {
        budget.check(
            BudgetKind::RegionNodes,
            u64::try_from(edges.len()).map_err(|_| invalid())?,
            AT,
        )?;
        budget.work(u64::try_from(edges.len()).map_err(|_| invalid())?, AT)?;
    }
    if let crate::proof_model::Certificate::IntegerAffine(mode) = certificate {
        match mode.as_ref() {
            AffineMode::Le {
                views,
                weights,
                constant,
            } => {
                if views.len() != weights.len() {
                    return Err(invalid());
                }
                budget.check(
                    BudgetKind::ProofNodes,
                    u64::try_from(weights.len()).map_err(|_| invalid())?,
                    AT,
                )?;
                constant.check(budget, AT)?;
                budget.work(constant.component_bits().0.saturating_add(1), AT)?;
                for weight in weights {
                    weight.check(budget, AT)?;
                    budget.work(weight.component_bits().0.saturating_add(1), AT)?;
                }
            }
            AffineMode::EqualityTransport { paths } => {
                budget.check(
                    BudgetKind::ProofNodes,
                    u64::try_from(paths.len()).map_err(|_| invalid())?,
                    AT,
                )?;
                for path in paths {
                    budget.check(
                        BudgetKind::Depth,
                        u64::try_from(path.len()).map_err(|_| invalid())?,
                        AT,
                    )?;
                    budget.work(u64::try_from(path.len()).map_err(|_| invalid())?, AT)?;
                }
            }
            _ => {}
        }
    }
    Ok(objects)
}

/// Check typed roles without inferring any mathematical premise from syntax.
#[expect(
    clippy::too_many_lines,
    reason = "closed Integer claim roles are checked together"
)]
pub(crate) fn validate(cas: &Cas, value: &Statement, budget: &mut Budget) -> Result<(), Fault> {
    let frame = cas
        .state
        .context(cas.checked(&value.frame.context, budget)?, budget)?;
    let domain = cas
        .state
        .region(cas.checked(&value.frame.domain, budget)?, budget)?;
    budget.work(
        u64::try_from(value.frame.binders.len()).map_err(|_| invalid())?,
        AT,
    )?;
    if frame.admissible != cas.checked(&value.frame.domain, budget)?
        || domain.header != frame.header_id
        || !domain.scope.is_empty()
        || domain.ambient != AmbientDomain::Assignments
    {
        return Err(invalid());
    }
    let mut binders = BTreeSet::new();
    for binder in &value.frame.binders {
        let id = cas.checked(binder, budget)?;
        if !binders.insert(id) {
            return Err(invalid());
        }
        let term = cas.state.expression(id, budget)?;
        if term.header != frame.header_id
            || term.sort != Sort::Value(AtomicSort::Integer)
            || !term.scope.is_empty()
            || term.binding.is_some()
            || term.space.is_some()
            || !matches!(term.operator, Operator::Free(_))
        {
            return Err(invalid());
        }
    }
    let integer = |term: &Handle, budget: &mut Budget| -> Result<(), Fault> {
        let term = cas.state.expression(cas.checked(term, budget)?, budget)?;
        if term.header != frame.header_id
            || term.sort != Sort::Value(AtomicSort::Integer)
            || !term.scope.is_empty()
            || term.space.is_some()
        {
            return Err(invalid());
        }
        Ok(())
    };
    match &value.claim {
        Claim::Defined(term) => integer(term, budget)?,
        Claim::Equality { left, right } | Claim::Le { left, right } => {
            integer(left, budget)?;
            integer(right, budget)?;
        }
        Claim::EuclideanDivision {
            k,
            modulus,
            quotient,
            remainder,
        } => {
            positive(modulus, budget)?;
            for term in [k, quotient, remainder] {
                integer(term, budget)?;
            }
            for (term, operator) in [
                (quotient, Operator::IntegerEuclideanQuotient),
                (remainder, Operator::IntegerEuclideanRemainder),
            ] {
                let node = cas.state.expression(cas.checked(term, budget)?, budget)?;
                if node.operator != operator
                    || node.operands.len() != 2
                    || node.operands[0] != cas.checked(k, budget)?
                {
                    return Err(invalid());
                }
                let m = cas.state.expression(node.operands[1], budget)?;
                if !matches!(&m.operator, Operator::Rational(number) if number == modulus) {
                    return Err(invalid());
                }
            }
        }
        Claim::ResidueWitness {
            k,
            modulus,
            quotient,
            remainder,
        } => {
            positive(modulus, budget)?;
            for term in [k, quotient, remainder] {
                integer(term, budget)?;
            }
        }
        Claim::ResidueCover { k, modulus, edges } => {
            positive(modulus, budget)?;
            integer(k, budget)?;
            let mut previous: Option<&Rational> = None;
            for edge in edges {
                integer(&edge.quotient, budget)?;
                let guard = cas
                    .state
                    .region(cas.checked(&edge.guard, budget)?, budget)?;
                if guard.header != frame.header_id {
                    return Err(invalid());
                }
                if guard.ambient != domain.ambient || guard.scope != domain.scope {
                    return Err(invalid());
                }
                edge.residue.check(budget, AT)?;
                if let Some(prior) = previous
                    && prior.compare(&edge.residue, budget)? != Ordering::Less
                {
                    return Err(invalid());
                }
                if !edge.residue.is_integer()
                    || edge.residue.is_negative()
                    || edge.residue.compare(modulus, budget)? != Ordering::Less
                {
                    return Err(invalid());
                }
                previous = Some(&edge.residue);
            }
        }
    }
    Ok(())
}

/// Check the exact positive literal modulus parameter.
fn positive(value: &Rational, budget: &Budget) -> Result<(), Fault> {
    value.check(budget, AT)?;
    if !value.is_integer() || value.is_zero() || value.is_negative() {
        return Err(invalid());
    }
    Ok(())
}
