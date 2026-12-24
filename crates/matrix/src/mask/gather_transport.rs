// SPDX-License-Identifier: AGPL-3.0-only
//! Native gather transport joins checked original cell identities, never buffer positions.

use super::{
    CellAxis, CellGather, CellLayoutVersion, MaskError, MaskVersion, charge, memory,
    storage::MaskRecord, word_count,
};
use crate::Heap;
use nrz_bindings::Budget;

impl Heap {
    /// Transport native coverage through retained original-index maps of compacted layouts.
    ///
    /// Dense layouts use their own ordered axis; compacted layouts use their retained
    /// original axis and injective original-index map. Missing source associations stay
    /// clear, as does unused target capacity. This moves no numerical values and grants
    /// no numerical lifetime or companion authority.
    /// # Errors
    /// Refuses unrelated original axes, stale occupations and exhausted resources.
    pub fn transport_gather_mask(
        &mut self,
        source: MaskVersion,
        target: CellLayoutVersion,
        budget: &mut Budget,
    ) -> Result<MaskVersion, MaskError> {
        budget.with_work_phase(super::FAMILY, "mask gather transport", |budget| {
            charge(budget, 2)?;
            let input = self.mask(source, source.layout())?;
            let destination = self.masks.layout(self.scope, target)?;
            if original_axis(input.axis(), input.gather())
                != original_axis(destination.axis, destination.gather.as_ref())
            {
                return Err(MaskError::LayoutMismatch);
            }
            let capacity = destination.axis.capacity();
            let associated = destination
                .gather
                .as_ref()
                .map_or(capacity, |map| map.indices.len());
            let source_associated = input.gather().map_or(0, |map| map.indices.len());
            let remainder = super::count(associated)?
                .checked_add(super::count(source_associated)?)
                .ok_or(MaskError::CountOverflow)?;
            budget.work(remainder, super::AT)?;
            let reservation = memory::Reservation::new(
                self,
                None,
                Some(word_count(capacity)),
                0,
                [&[], &[]],
                budget,
            )?;
            reservation.run(budget, |budget| {
                let mut words = memory::zeroed(word_count(capacity), budget)?;
                let input = self.mask(source, source.layout())?;
                let destination = self.masks.layout(self.scope, target)?;
                let mut comparisons = 0_usize;
                for cell in 0..associated {
                    let original = match &destination.gather {
                        Some(map) => *map.indices.get(cell).ok_or(MaskError::UnmappedCell)?,
                        None => cell,
                    };
                    let (source_cell, compared) = source_cell(original, input.gather())?;
                    comparisons = comparisons.saturating_add(compared);
                    if let Some(source_cell) = source_cell
                        && input.contains(source_cell)?
                    {
                        let word = words.get_mut(cell / 64).ok_or(MaskError::CellOutOfBounds)?;
                        *word |= 1_u64 << (cell % 64);
                    }
                }
                tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                    family = super::FAMILY, operation = "mask gather transport",
                    tariff_revision = 1_u64, phase = "lookup", action = "identity-comparison",
                    count = comparisons, unit = "comparisons", visits = associated,
                    outcome = "completed", complete = true, loss = false);
                self.masks.publish_mask(
                    self.scope,
                    MaskRecord {
                        layout: target,
                        words,
                    },
                    self.limits.descriptors,
                    budget,
                )
            })
        })
    }
}

/// A compacted layout retains its root association independently of its numerical parents.
const fn original_axis(axis: CellAxis, gather: Option<&CellGather>) -> CellAxis {
    match gather {
        Some(map) => map.axis,
        None => axis,
    }
}

/// Search an ordered injective map after the caller prepays its request tariff.
fn source_cell(
    original: usize,
    gather: Option<&CellGather>,
) -> Result<(Option<usize>, usize), MaskError> {
    let Some(map) = gather else {
        return Ok((Some(original), 0));
    };
    let mut low = 0;
    let mut high = map.indices.len();
    let mut compared = 0;
    while low < high {
        compared += 1;
        let middle = low + (high - low) / 2;
        let value = *map.indices.get(middle).ok_or(MaskError::UnmappedCell)?;
        match value.cmp(&original) {
            std::cmp::Ordering::Less => low = middle + 1,
            std::cmp::Ordering::Greater => high = middle,
            std::cmp::Ordering::Equal => return Ok((Some(middle), compared)),
        }
    }
    Ok((None, compared))
}
