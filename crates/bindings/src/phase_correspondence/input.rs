// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional original-coordinate attachment for a guarded phase input pair.
//!
//! This record retains the physical conversion and exact original identities.
//! The numerical owner must separately check live input versions and the two
//! native import discrepancies before it may publish a phase enclosure.

use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::readings::AffineMap;
use nrz_cas::{Cas, Handle, Location, PhaseSource};

use crate::{Conversion, Role, SnapshotId};

use super::{
    CheckedPhaseMeaning, PhaseCorrespondenceError, PhaseCorrespondenceInner, check_argument,
};

/// Resource location for the conditional original-input attachment.
const AT: Location = Location::new("bindings phase original input correspondence");

/// Exact source conversion retained before numerical input construction.
#[derive(Clone, Debug, Eq, PartialEq)]
#[expect(
    clippy::large_enum_variant,
    reason = "both exact source variants stay inline in one prepaid wrapper"
)]
pub enum PhaseOriginalMap {
    /// Two checked physical Real differences and their declaration revisions.
    RealPair {
        /// Physical-to-coherent conversion for each original coordinate.
        conversions: [Conversion; 2],
        /// Complete immutable physical declaration revisions.
        snapshots: [SnapshotId; 2],
    },
    /// One defined Complex target and its exact Real/Imaginary reading map.
    ComplexReading {
        /// Original Complex definition, not an equal-valued replacement.
        target: Handle,
        /// Selected original source of that definition.
        selected: Handle,
        /// Exact selected-source-to-target conversion.
        map: AffineMap,
    },
}

/// Checked original phase and conversion, conditional on live numerical inputs.
#[derive(Clone, Debug)]
pub struct CheckedPhaseInputCorrespondence {
    /// Original principal statement and physical consumer relation.
    meaning: CheckedPhaseMeaning,
    /// Exact conversion chain of the retained source variant.
    original_map: PhaseOriginalMap,
}

impl CheckedPhaseInputCorrespondence {
    /// Retain the checked Real pair or defined Complex target and its conversion.
    ///
    /// This does not certify a supplied native number or its import error. The
    /// numerical owner checks those against live versioned source evidence.
    /// # Errors
    /// Refuses a stale physical source, altered conversion, foreign theorem or Work.
    pub fn new(
        cas: &Cas,
        meaning: &CheckedPhaseMeaning,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(1, AT)?;
        let original_map = match &meaning.correspondence().0 {
            PhaseCorrespondenceInner::RealPair {
                owner,
                a,
                b,
                source,
            } => {
                meaning
                    .correspondence()
                    .check_expected_real(owner, a, b, budget)?;
                source.check_expected(cas, source.source(), budget)?;
                let conversion = |value: &crate::CheckedExpression| {
                    value.nodes().last().map(|node| node.conversion.clone())
                };
                let a_conversion = conversion(a).ok_or(PhaseCorrespondenceError::Source)?;
                let b_conversion = conversion(b).ok_or(PhaseCorrespondenceError::Source)?;
                let values = [(a.as_ref(), &a_conversion), (b.as_ref(), &b_conversion)];
                for (value, conversion) in values {
                    budget.work(1, AT)?;
                    if value.descriptor().role() != Role::Difference
                        || conversion.scale != *value.descriptor().measure().scale()
                        || !conversion.shift.is_zero()
                    {
                        return Err(PhaseCorrespondenceError::Source);
                    }
                }
                PhaseOriginalMap::RealPair {
                    conversions: [a_conversion, b_conversion],
                    snapshots: [a.snapshot_id().clone(), b.snapshot_id().clone()],
                }
            }
            PhaseCorrespondenceInner::ComplexReading { reading, source } => {
                meaning
                    .correspondence()
                    .check_expected_complex(cas, reading, budget)?;
                let PhaseSource::ComplexTarget { target, .. } = source.source() else {
                    return Err(PhaseCorrespondenceError::Source);
                };
                PhaseOriginalMap::ComplexReading {
                    target: target.clone(),
                    selected: reading.selected().clone(),
                    map: reading.map().clone(),
                }
            }
        };
        check_argument(
            cas,
            meaning.correspondence(),
            meaning.argument(),
            meaning.angle(),
            budget,
        )?;
        let bytes = u64::try_from(size_of::<Self>()).unwrap_or(u64::MAX);
        budget.work(bytes.saturating_add(2), AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            meaning: meaning.clone(),
            original_map,
        })
    }

    /// The original theorem and physical consumer, never inferred from native values.
    #[must_use]
    pub const fn meaning(&self) -> &CheckedPhaseMeaning {
        &self.meaning
    }

    /// Exact retained original conversion and declaration identities.
    #[must_use]
    pub const fn original_map(&self) -> &PhaseOriginalMap {
        &self.original_map
    }
}
