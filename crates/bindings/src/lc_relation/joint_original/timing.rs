// SPDX-License-Identifier: AGPL-3.0-only
//! Rebuild the independently owned timing inventory before constructing syntax.

use super::{LcJointOriginalError, LcJointOriginalRequest, LcJointOriginalSource};
use crate::Budget;
use crate::lc_relation::{LcQuantity, LcRelationError};
use nrz_cas::enclosure::lc_affine_fibre::TimingRequest;

/// Authenticate the complete original input order through the existing timing adapter.
pub(super) fn rebuild(
    request: &LcJointOriginalRequest<'_>,
    budget: &mut Budget,
) -> Result<TimingRequest, LcJointOriginalError> {
    let LcJointOriginalSource::Plain(source) = &request.source else {
        return Err(LcJointOriginalError::Unsupported);
    };
    if source.relation().inputs().iter().any(|input| {
        !matches!(
            input.quantity(),
            LcQuantity::Rate
                | LcQuantity::AngularFrequency
                | LcQuantity::InitialPhase
                | LcQuantity::Time(_)
                | LcQuantity::Phase(_)
        )
    }) {
        return Err(LcJointOriginalError::Unsupported);
    }
    if request.turn_domains.len() != source.time_boxes().len() {
        return Err(LcRelationError::Observation.into());
    }
    if request
        .turn_domains
        .iter()
        .any(|domain| domain[1] == i64::MAX)
    {
        return Err(LcJointOriginalError::Unsupported);
    }
    let timing = source.affine_timing_request(
        request.turns,
        request.turn_domains,
        request.source_versions,
        request.pi.clone(),
        budget,
    )?;
    if timing.source_order.len() != source.relation().inputs().len()
        || timing.observations.len() != request.turn_domains.len()
        || timing
            .observations
            .iter()
            .any(|row| row.lift_domain[1] == i64::MAX)
    {
        return Err(LcJointOriginalError::Unsupported);
    }
    Ok(timing)
}
