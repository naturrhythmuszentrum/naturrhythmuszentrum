// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional native imports of a checked original phase corner.

use std::{cmp::Ordering, mem::size_of, rc::Rc};

use nrz_cas::{
    Location, Rational,
    limits::{Budget, BudgetKind},
};
use nrz_scalar::{Enclosure, Scalar};

use super::{
    CheckedPhasePreparationAuthority, CheckedPhaseSupport, PhaseCorrespondenceError,
    native::endpoints,
};

/// Caller-ledger location of one exact decoded native corner.
const AT: Location = Location::new("bindings phase endpoint import");

/// One source-bound original corner and its actual outward native imports.
#[derive(Debug)]
pub struct PhaseEndpointRequest<P: Scalar> {
    /// Checked conditional rectangle and original chart identity.
    pub support: Rc<CheckedPhaseSupport>,
    /// Corner ordinal: lower/lower, lower/upper, upper/lower, upper/upper.
    pub corner: usize,
    /// Actual native input enclosures in original coordinate order.
    pub native: [Enclosure<P>; 2],
    /// Original-to-native import discrepancy for each coordinate.
    pub discrepancy: [Rational; 2],
}

/// Exact decoded corner containment, conditional on live source publications.
#[derive(Debug)]
pub struct CheckedPhaseEndpointPair<P: Scalar> {
    /// Original source, chart and declared support condition.
    support: Rc<CheckedPhaseSupport>,
    /// Original rectangle corner ordinal.
    corner: usize,
    /// Actual native input enclosures.
    native: [Enclosure<P>; 2],
    /// Declared import discrepancies.
    discrepancy: [Rational; 2],
}

impl<P: Scalar> CheckedPhaseEndpointPair<P> {
    /// Check exact outward containment of the selected original closure corner.
    ///
    /// Wrapper Work is one entry plus two coordinate visits. Exact binary
    /// decoding and rational arithmetic retain their reached child charges.
    /// The original rectangle remains conditional on later matrix validation.
    ///
    /// # Errors
    /// Refuses a foreign chart/corner, negative discrepancy, short enclosure
    /// or insufficient cumulative Work and output storage.
    pub fn new(
        request: PhaseEndpointRequest<P>,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(3, AT)?;
        request
            .support
            .authority()
            .check_chart_join(request.support.chart())?;
        if request.corner >= 4 {
            return Err(PhaseCorrespondenceError::Source);
        }
        let bounds = request.support.bounds();
        for index in 0..2 {
            let selected = usize::from(request.corner & if index == 0 { 2 } else { 1 } != 0);
            let original = &bounds[index][selected];
            let error = &request.discrepancy[index];
            if error.compare(&Rational::zero(), budget)? == Ordering::Less
                || (request.support.sources().is_none()
                    && request.support.complex_source().is_none()
                    && !error.is_zero())
            {
                return Err(PhaseCorrespondenceError::Source);
            }
            let native = endpoints(request.native[index], budget)?;
            let lower = original.sub(error, budget)?;
            let upper = original.add(error, budget)?;
            if native[0].compare(&lower, budget)? == Ordering::Greater
                || native[1].compare(&upper, budget)? == Ordering::Less
            {
                return Err(PhaseCorrespondenceError::Source);
            }
        }
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            support: request.support,
            corner: request.corner,
            native: request.native,
            discrepancy: request.discrepancy,
        })
    }

    /// Check the exact original authority and source-bound corner identity.
    ///
    /// # Errors
    /// Refuses another support or chart before publication.
    pub fn check_expected(
        &self,
        authority: &Rc<CheckedPhasePreparationAuthority>,
        support: &Rc<CheckedPhaseSupport>,
        corner: usize,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        budget.work(2, AT)?;
        if !Rc::ptr_eq(&self.support, support) || self.corner != corner {
            return Err(PhaseCorrespondenceError::Source);
        }
        self.support.check_expected(authority, budget)
    }

    /// Original checked source, chart and conditional bounds.
    #[must_use]
    pub const fn support(&self) -> &Rc<CheckedPhaseSupport> {
        &self.support
    }

    /// Original rectangle corner ordinal.
    #[must_use]
    pub const fn corner(&self) -> usize {
        self.corner
    }

    /// Actual native input enclosures in original order.
    #[must_use]
    pub const fn native(&self) -> &[Enclosure<P>; 2] {
        &self.native
    }

    /// Original-to-native discrepancy bounds.
    #[must_use]
    pub const fn discrepancy(&self) -> &[Rational; 2] {
        &self.discrepancy
    }
}
