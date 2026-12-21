// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded native classification and exact-extremum image of one support interval.

use super::CRITICAL_ROWS;
use nrz_bindings::readings::algebra::{CriticalComponent, CriticalRows};
use nrz_scalar::{
    Enclosure, Scalar, SincosCriticalGuard, SincosCriticalStatus, SincosFailure, SincosOutput,
};

/// A conditional row cannot be assigned to an interval by its frozen native bounds.
#[derive(Debug, thiserror::Error)]
pub(in crate::loan) enum CriticalImageFailure {
    /// The checked row order and its frozen native guards differ.
    #[error("sine/cosine critical guard inventory mismatch")]
    Inventory,
    /// The exact critical argument may touch a support face or lie on either side.
    #[error("sine/cosine critical membership unresolved at row {row}")]
    UnresolvedMembership {
        /// Position in the checked critical-row inventory.
        row: usize,
    },
    /// An endpoint image cannot be represented in the selected native format.
    #[error(transparent)]
    Native(#[from] SincosFailure),
}

/// Original ownership of the two supplied support faces.
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct Faces {
    /// Whether the original lower endpoint belongs to the support.
    pub(in crate::loan) lower_closed: bool,
    /// Whether the original upper endpoint belongs to the support.
    pub(in crate::loan) upper_closed: bool,
}

/// The functions requested by this original application.
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct Selection {
    /// Whether sine has an output target.
    pub(in crate::loan) sine: bool,
    /// Whether cosine has an output target.
    pub(in crate::loan) cosine: bool,
}

/// Image of the requested functions over one original support interval.
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct CriticalImage<P: Scalar> {
    /// Sine image, absent when sine is unrequested.
    pub(in crate::loan) sine: Option<Enclosure<P>>,
    /// Cosine image, absent when cosine is unrequested.
    pub(in crate::loan) cosine: Option<Enclosure<P>>,
}

/// One interval's row decisions in the checked inventory order.
///
/// `None` means that the row belongs to an unrequested function and cannot
/// refuse this interval. Inactive capacity is initialized to the same value.
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct CriticalClassifications {
    /// One status per selected checked row, followed by inert capacity.
    statuses: [Option<SincosCriticalStatus>; CRITICAL_ROWS],
    /// Original quadrant identity for each active checked row.
    quadrants: [i8; CRITICAL_ROWS],
    /// Number of checked rows actually visited.
    count: usize,
}

impl CriticalClassifications {
    /// Borrow the active classification prefix without exposing inactive capacity.
    pub(in crate::loan) fn active(&self) -> &[Option<SincosCriticalStatus>] {
        &self.statuses[..self.count]
    }
}

/// Classify only requested extrema using already imported and frozen guards.
///
/// The caller authenticates the source endpoints and prepays the bounded stage
/// allowance before this allocation-free native operation.
/// # Errors
/// Refuses a changed row inventory or unresolved critical membership.
pub(in crate::loan) fn classify<P: Scalar>(
    rows: &CriticalRows,
    guards: &[Option<SincosCriticalGuard<P>>; CRITICAL_ROWS],
    lower: Enclosure<P>,
    upper: Enclosure<P>,
    faces: Faces,
    selection: Selection,
) -> Result<CriticalClassifications, CriticalImageFailure> {
    if rows.rows().len() > CRITICAL_ROWS {
        return Err(CriticalImageFailure::Inventory);
    }
    let mut statuses = [None; CRITICAL_ROWS];
    let mut quadrants = [0; CRITICAL_ROWS];
    for (index, row) in rows.rows().iter().enumerate() {
        let guard = guards[index].ok_or(CriticalImageFailure::Inventory)?;
        if guard.quadrant() != row.quadrant() {
            return Err(CriticalImageFailure::Inventory);
        }
        quadrants[index] = row.quadrant();
        let requested = match row.component() {
            CriticalComponent::Sine => selection.sine,
            CriticalComponent::Cosine => selection.cosine,
        };
        if !requested {
            continue;
        }
        let status = guard.classify(lower, upper, faces.lower_closed, faces.upper_closed);
        if status == SincosCriticalStatus::Unresolved {
            return Err(CriticalImageFailure::UnresolvedMembership { row: index });
        }
        statuses[index] = Some(status);
    }
    Ok(CriticalClassifications {
        statuses,
        quadrants,
        count: rows.rows().len(),
    })
}

/// Combine endpoint enclosures and every included exact extremum by native min/max.
///
/// Each endpoint result is already under the frozen point schedule. Native min/max
/// adds no arithmetic rounding. The caller retains the original disconnected
/// components separately and may export their outer hull later.
/// # Errors
/// Refuses a foreign classification prefix or malformed native enclosure.
pub(in crate::loan) fn image<P: Scalar>(
    rows: &CriticalRows,
    decisions: &CriticalClassifications,
    lower: SincosOutput<P>,
    upper: SincosOutput<P>,
    selection: Selection,
) -> Result<CriticalImage<P>, CriticalImageFailure> {
    if decisions.active().len() != rows.rows().len() {
        return Err(CriticalImageFailure::Inventory);
    }
    let mut sine_image = selection
        .sine
        .then(|| hull(lower.sine, upper.sine))
        .transpose()?;
    let mut cosine_image = selection
        .cosine
        .then(|| hull(lower.cosine, upper.cosine))
        .transpose()?;
    for (index, (row, status)) in rows.rows().iter().zip(decisions.active()).enumerate() {
        if decisions.quadrants[index] != row.quadrant() {
            return Err(CriticalImageFailure::Inventory);
        }
        if *status != Some(SincosCriticalStatus::Included) {
            continue;
        }
        let extremum = if row.sign() < 0 { -P::ONE } else { P::ONE };
        match row.component() {
            CriticalComponent::Sine => {
                let current = sine_image.ok_or(CriticalImageFailure::Inventory)?;
                sine_image = Some(with_extremum(current, extremum)?);
            }
            CriticalComponent::Cosine => {
                let current = cosine_image.ok_or(CriticalImageFailure::Inventory)?;
                cosine_image = Some(with_extremum(current, extremum)?);
            }
        }
    }
    Ok(CriticalImage {
        sine: sine_image,
        cosine: cosine_image,
    })
}

/// Smallest outer interval containing both endpoint images.
fn hull<P: Scalar>(left: Enclosure<P>, right: Enclosure<P>) -> Result<Enclosure<P>, SincosFailure> {
    Ok(Enclosure::new(
        minimum(left.lower().get(), right.lower().get()),
        maximum(left.upper().get(), right.upper().get()),
    )?)
}

/// Add an exactly known extremum without a new floating operation.
fn with_extremum<P: Scalar>(
    image: Enclosure<P>,
    extremum: P,
) -> Result<Enclosure<P>, SincosFailure> {
    Ok(Enclosure::new(
        minimum(image.lower().get(), extremum),
        maximum(image.upper().get(), extremum),
    )?)
}

/// Native minimum is exact on the already finite endpoint set.
fn minimum<P: Scalar>(left: P, right: P) -> P {
    if left <= right { left } else { right }
}

/// Native maximum is exact on the already finite endpoint set.
fn maximum<P: Scalar>(left: P, right: P) -> P {
    if left >= right { left } else { right }
}
