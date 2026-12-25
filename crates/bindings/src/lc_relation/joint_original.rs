// SPDX-License-Identifier: AGPL-3.0-only
//! Deterministic original timing questions for a receiving CAS store.

mod graph;
mod storage;
mod timing;

use super::{LcRelation, LcSampleTimes, LcSharedClockPhase, LcSharedTiming};
use crate::Budget;
use nrz_cas::{
    Cas, Rational,
    enclosure::{CheckedJointQuestion, UnionQuestion},
    pi_bounds::PiBoundCertificate,
};
use std::rc::Rc;

/// A borrowed original source; only independent plain timing is admitted.
#[derive(Debug)]
pub enum LcJointOriginalSource<'a> {
    /// Independent timestamp declarations.
    Plain(&'a LcSampleTimes),
    /// A relation without an independent timing owner.
    Relation(&'a LcRelation),
    /// A shared phase-clock source requires a different graph correspondence.
    SharedClockPhase(&'a LcSharedClockPhase),
    /// Combined shared timing requires a different graph correspondence.
    SharedTiming(&'a LcSharedTiming),
}

/// A borrowed complete plain-timing source and its explicit future reference.
#[derive(Debug)]
pub struct LcJointOriginalRequest<'a> {
    /// Original independent timing declaration.
    pub source: LcJointOriginalSource<'a>,
    /// One selected turn per observation.
    pub turns: &'a [i64],
    /// Complete inclusive finite turn domains.
    pub turn_domains: &'a [[i64; 2]],
    /// Ordered original source versions, including repeated declarations.
    pub source_versions: &'a [u64],
    /// Exact checked pi certificate for the timing inventory.
    pub pi: PiBoundCertificate,
    /// Query time relative to the retained epoch. A future-ray owner separately
    /// requires this to follow every observation.
    pub reference: Rational,
    /// Only complete whole-family quantification is admitted.
    pub complete: bool,
    /// Only deterministic support is admitted.
    pub deterministic: bool,
}

/// Refusal at the physical or graph boundary.
#[derive(Debug, thiserror::Error)]
pub enum LcJointOriginalError {
    /// The original does not have the plain supported timing inventory.
    #[error("unsupported original timing source")]
    Unsupported,
    /// A complete source identity or request field differs.
    #[error("original timing correspondence mismatch")]
    Mismatch,
    /// A checked CAS or exact-arithmetic operation refused.
    #[error("joint original graph: {0}")]
    Graph(#[from] nrz_cas::Fault),
    /// The original timing inventory refused.
    #[error("joint original timing: {0}")]
    Timing(#[from] super::LcRelationError),
}

/// Position of one mathematical coordinate in the generated question.
#[derive(Debug)]
struct OriginalCoordinate {
    /// Ordered supplied source occurrence.
    source: usize,
    /// Ordered independent variable slot. A phase strip is a derived expression,
    /// so it names its observation's timestamp; the strip also uses the rate,
    /// initial-phase and turn coordinates.
    variable: usize,
}

/// Position of one supplied declaration, including repeated constraints.
#[derive(Debug)]
struct OriginalOccurrence {
    /// Ordered supplied source occurrence.
    source: usize,
    /// Ordered lower constraint slot.
    lower: usize,
    /// Ordered upper constraint slot.
    upper: usize,
    /// Opaque version supplied for this exact occurrence.
    version: u64,
}

/// Sealed plain-timing correspondence to one authenticated mathematical question.
/// The timing receipt covers one selected turn branch; the question covers every
/// turn in the supplied finite domains.
#[derive(Debug)]
pub struct LcJointOriginal {
    /// Immutable physical timing source.
    source: LcSampleTimes,
    /// Complete rebuilt physical inventory.
    timing: nrz_cas::enclosure::lc_affine_fibre::TimingRequest,
    /// Independently generated mathematical claim.
    question: UnionQuestion,
    /// Positional source-to-variable map.
    coordinates: Vec<OriginalCoordinate>,
    /// Positional source-to-constraint map.
    occurrences: Vec<OriginalOccurrence>,
    /// Frozen receiving mathematical store.
    cas: Rc<Cas>,
    /// Store-qualified checked claim.
    checked: CheckedJointQuestion,
    /// Checked complete turn-domain authority in the same receiving store.
    timing_receipt: nrz_cas::enclosure::lc_affine_fibre::Receipt,
    /// Exact query time from the retained epoch.
    reference: Rational,
    /// Whole-family request scope.
    complete: bool,
    /// Deterministic support scope.
    deterministic: bool,
}

impl LcJointOriginal {
    /// Elaborate the complete original on the caller's cumulative ledger.
    ///
    /// # Errors
    /// Refuses unsupported source families, incomplete identity or resource exhaustion.
    pub fn new(
        request: LcJointOriginalRequest<'_>,
        budget: &mut Budget,
    ) -> Result<Self, LcJointOriginalError> {
        storage::entry(budget)?;
        if !request.complete || !request.deterministic {
            return Err(LcJointOriginalError::Unsupported);
        }
        let timing = timing::rebuild(&request, budget)?;
        let LcJointOriginalSource::Plain(source) = &request.source else {
            return Err(LcJointOriginalError::Unsupported);
        };
        let retained_bytes = storage::prepare(&timing, &request.reference, budget)?;
        let graph::Elaborated {
            cas,
            question,
            coordinates,
            occurrences,
            timing_receipt,
        } = budget.with_retained_payload(retained_bytes, storage::AT, |budget| {
            graph::elaborate(&timing, &request.reference, budget)
        })?;
        let combined = retained_bytes.saturating_add(timing_receipt.retained_payload_bytes());
        let checked = budget.with_retained_payload(combined, storage::AT, |budget| {
            cas.authenticate_lc_joint_question(&question, budget)
                .map_err(LcJointOriginalError::from)
        })?;
        storage::finish(combined, &cas, budget)?;
        Ok(Self {
            source: (**source).clone(),
            timing,
            question,
            coordinates,
            occurrences,
            cas: Rc::new(cas),
            checked,
            timing_receipt,
            reference: request.reference,
            complete: request.complete,
            deterministic: request.deterministic,
        })
    }

    /// Authenticate this exact expected question in its receiving store.
    ///
    /// # Errors
    /// Refuses a changed or foreign graph and exhausted resources.
    pub fn check_graph(
        &self,
        cas: &Cas,
        expected: &UnionQuestion,
        budget: &mut Budget,
    ) -> Result<(), LcJointOriginalError> {
        self.checked.check_expected(cas, expected, budget)?;
        Ok(())
    }

    /// Rebuild the physical claim and compare every retained request field.
    ///
    /// # Errors
    /// Refuses a different declaration, order, version, epoch or question scope.
    pub fn check_expected(
        &self,
        request: &LcJointOriginalRequest<'_>,
        budget: &mut Budget,
    ) -> Result<(), LcJointOriginalError> {
        storage::entry(budget)?;
        let LcJointOriginalSource::Plain(source) = &request.source else {
            return Err(LcJointOriginalError::Unsupported);
        };
        if !self.source.shares_allocation(source)
            || request.complete != self.complete
            || request.deterministic != self.deterministic
            || request.reference != self.reference
        {
            return Err(LcJointOriginalError::Mismatch);
        }
        let rebuilt = timing::rebuild(request, budget)?;
        storage::prepare(&rebuilt, &request.reference, budget)?;
        if rebuilt != self.timing {
            return Err(LcJointOriginalError::Mismatch);
        }
        if self
            .coordinates
            .iter()
            .enumerate()
            .any(|(source, coordinate)| {
                coordinate.source != source || coordinate.variable >= self.question.variables.len()
            })
            || self
                .occurrences
                .iter()
                .enumerate()
                .any(|(source, occurrence)| {
                    occurrence.source != source
                        || occurrence.lower >= self.question.constraints.len()
                        || occurrence.upper >= self.question.constraints.len()
                        || occurrence.version != rebuilt.source_versions[source]
                })
        {
            return Err(LcJointOriginalError::Mismatch);
        }
        self.checked
            .check_expected(&self.cas, &self.question, budget)?;
        drop(self.timing_receipt.apply(&self.cas, &rebuilt, budget)?);
        Ok(())
    }

    /// The authenticated complete mathematical question, for an independent expected-claim check.
    #[must_use]
    pub const fn question(&self) -> &UnionQuestion {
        &self.question
    }

    /// The frozen receiving store; its graph cannot be mutated through this view.
    #[must_use]
    pub fn store(&self) -> &Cas {
        &self.cas
    }

    /// Number of original supplied occurrences, including repeats.
    #[must_use]
    pub const fn occurrence_count(&self) -> usize {
        self.occurrences.len()
    }

    /// Number of source-to-coordinate positions.
    #[must_use]
    pub const fn coordinate_count(&self) -> usize {
        self.coordinates.len()
    }
}
