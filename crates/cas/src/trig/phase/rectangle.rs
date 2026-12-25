// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional rectangular outer cover of an original phase sign partition.

use std::{cmp::Ordering, mem::size_of, rc::Rc};

use crate::{
    budget::{Budget, BudgetKind},
    error::{Fault, InvalidCode, Location},
    number::Rational,
};

use super::{CheckedPhaseCover, PhaseChart, PhaseSource};

/// Resource location for exact rectangular chart clipping.
const AT: Location = Location::new("phase rectangular chart cover");

/// Refuse unsupported or changed original chart geometry.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::PhaseChartMismatch, AT)
}
/// Bound copied numerator and denominator limbs at machine-word width.
fn rational_backing(value: &Rational) -> Result<u64, Fault> {
    let (numerator, denominator) = value.component_bits();
    let components: [u64; 2] = (numerator, denominator).into();
    components.into_iter().try_fold(0_u64, |sum, bits| {
        let words = bits
            .checked_add(63)
            .and_then(|n| n.checked_div(64))
            .ok_or_else(invalid)?;
        sum.checked_add(words.checked_mul(8).ok_or_else(invalid)?)
            .ok_or_else(invalid)
    })
}

/// Bound the four copied exact endpoints of one rectangle.
fn bounds_backing(bounds: &[[Rational; 2]; 2]) -> Result<u64, Fault> {
    bounds.iter().flatten().try_fold(0_u64, |sum, value| {
        sum.checked_add(rational_backing(value)?)
            .ok_or_else(invalid)
    })
}

/// Disposition of one closed numerical face in the original chart.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseRectangleFace {
    /// The chart owns points on this face when the original domain contains them.
    Owned,
    /// The face supplies a numerical limit but no chart membership.
    Limit,
}

/// One chart intersection and the closure used for numerical evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PhaseRectangleRow {
    /// Ordinal in the checked original cover.
    pub chart_ordinal: usize,
    /// Closed first and second coordinate ranges.
    pub bounds: [[Rational; 2]; 2],
    /// Lower and upper faces of each coordinate, in coordinate order.
    pub faces: [[PhaseRectangleFace; 2]; 2],
}

/// A checked, conditional outer rectangle and all required chart rows.
///
/// The parent bounds require later live source authentication. This record
/// asserts no feasibility or independence of points inside that rectangle.
#[derive(Debug)]
pub struct CheckedPhaseRectangleCover {
    /// Original checked sign partition.
    cover: Rc<CheckedPhaseCover>,
    /// Conditional outer source rectangle.
    parent: [[Rational; 2]; 2],
    /// Required clipped chart rows.
    rows: Vec<PhaseRectangleRow>,
}

impl CheckedPhaseRectangleCover {
    /// Original chart partition.
    #[must_use]
    pub const fn cover(&self) -> &Rc<CheckedPhaseCover> {
        &self.cover
    }

    /// Conditional parent outer bounds.
    #[must_use]
    pub const fn parent(&self) -> &[[Rational; 2]; 2] {
        &self.parent
    }

    /// Every required chart intersection, in original chart order.
    #[must_use]
    pub fn rows(&self) -> &[PhaseRectangleRow] {
        &self.rows
    }

    /// Source publication must establish these parent bounds before use.
    #[must_use]
    pub const fn is_conditional(&self) -> bool {
        true
    }
}

/// Join a negative-real outer box to its complete original chart partition.
///
/// Wrapper Work is 1 + P + S + F, with P=4 parent endpoints, S supplied
/// rows, and F=4*S face records. Rational checks retain their child spend.
/// The only supported geometry has a strictly negative first coordinate.
/// Other geometry remains unresolved by this route.
///
/// # Errors
/// Refuses reversed bounds, possible origin, omitted or changed chart rows,
/// changed faces, or exhausted cumulative Work and storage limits.
#[expect(
    clippy::too_many_lines,
    reason = "the finite chart and face joins stay visible in one check"
)]
pub fn check_phase_rectangle_cover(
    cover: Rc<CheckedPhaseCover>,
    source: &PhaseSource,
    parent: [[Rational; 2]; 2],
    supplied: &[PhaseRectangleRow],
    budget: &mut Budget,
) -> Result<CheckedPhaseRectangleCover, Fault> {
    let count = u64::try_from(supplied.len()).map_err(|_| invalid())?;
    let work = count
        .checked_mul(5)
        .and_then(|n| n.checked_add(5))
        .ok_or_else(invalid)?;
    budget.work(work, AT)?;
    if supplied.len() > 3 || cover.source() != source {
        return Err(invalid());
    }
    let zero = Rational::zero();
    if parent[0][0].compare(&parent[0][1], budget)? == Ordering::Greater
        || parent[1][0].compare(&parent[1][1], budget)? == Ordering::Greater
        || parent[0][1].compare(&zero, budget)? != Ordering::Less
    {
        return Err(invalid());
    }
    let low = parent[1][0].compare(&zero, budget)?;
    let high = parent[1][1].compare(&zero, budget)?;
    let mut expected = Vec::new();
    expected
        .try_reserve_exact(supplied.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (ordinal, chart) in cover.charts().iter().enumerate() {
        let kind = chart.chart();
        let needed = match kind {
            PhaseChart::UpperLeft => high == Ordering::Greater,
            PhaseChart::LowerLeft => low == Ordering::Less,
            PhaseChart::NegativeRealAxis => low != Ordering::Greater && high != Ordering::Less,
            _ => false,
        };
        if !needed {
            continue;
        }
        let (b, b_faces) = match kind {
            PhaseChart::UpperLeft => (
                [
                    if low == Ordering::Greater {
                        parent[1][0].clone()
                    } else {
                        zero.clone()
                    },
                    parent[1][1].clone(),
                ],
                [
                    if low == Ordering::Greater {
                        PhaseRectangleFace::Owned
                    } else {
                        PhaseRectangleFace::Limit
                    },
                    PhaseRectangleFace::Owned,
                ],
            ),
            PhaseChart::LowerLeft => (
                [
                    parent[1][0].clone(),
                    if high == Ordering::Less {
                        parent[1][1].clone()
                    } else {
                        zero.clone()
                    },
                ],
                [
                    PhaseRectangleFace::Owned,
                    if high == Ordering::Less {
                        PhaseRectangleFace::Owned
                    } else {
                        PhaseRectangleFace::Limit
                    },
                ],
            ),
            PhaseChart::NegativeRealAxis => (
                [zero.clone(), zero.clone()],
                [PhaseRectangleFace::Owned, PhaseRectangleFace::Owned],
            ),
            _ => return Err(invalid()),
        };
        expected.push(PhaseRectangleRow {
            chart_ordinal: ordinal,
            bounds: [parent[0].clone(), b],
            faces: [[PhaseRectangleFace::Owned; 2], b_faces],
        });
    }
    let required = usize::from(high == Ordering::Greater)
        + usize::from(low == Ordering::Less)
        + usize::from(low != Ordering::Greater && high != Ordering::Less);
    if expected.len() != required || expected != supplied {
        return Err(invalid());
    }
    let bytes = size_of::<CheckedPhaseRectangleCover>()
        .checked_add(
            expected
                .capacity()
                .checked_mul(size_of::<PhaseRectangleRow>())
                .ok_or_else(invalid)?,
        )
        .ok_or_else(invalid)?;
    let backing = expected
        .iter()
        .try_fold(bounds_backing(&parent)?, |sum, row| {
            sum.checked_add(bounds_backing(&row.bounds)?)
                .ok_or_else(invalid)
        })?;
    let bytes = u64::try_from(bytes)
        .map_err(|_| invalid())?
        .checked_add(backing)
        .ok_or_else(invalid)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(CheckedPhaseRectangleCover {
        cover,
        parent,
        rows: expected,
    })
}
