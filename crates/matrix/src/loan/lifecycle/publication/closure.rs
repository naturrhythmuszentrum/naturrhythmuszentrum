// SPDX-License-Identifier: AGPL-3.0-only
//! General coverage uses the same descending-set handback rule as the fixed subset.

use crate::loan::registry::{GeneralExternalUse, GeneralTargetChannel};
use crate::loan::{LoanError, vector};
use nrz_bindings::readings::algebra::{
    Location,
    limits::{Budget, BudgetKind},
};
use nrz_bindings::{ManagedInventory, ManagedRole, ManagedSymbol, ManagedTarget};

/// Fixed caller-ledger location for the forward-incidence walk.
const AT: Location = Location::new("general loan filled closure");

/// One local requirement or an ordinal into the caller's checked external coverage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum Requirement {
    /// Bundle-local channel-cell ordinal.
    Local(usize),
    /// External target selection whose pin is authenticated by native admission.
    External(usize),
}

/// Position of one original external target inside the retained semantic inventory.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ExternalSource {
    /// Bundle-local channel whose entry declares the target.
    pub(crate) channel: usize,
    /// Original column-ordered entry of that channel.
    pub(crate) entry: usize,
    /// Ordered target position within that entry.
    pub(crate) target: usize,
}
/// One external occurrence selects a retained use and its qualified channel.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExternalPinSelection {
    /// Ordered position in the caller's retained published-use array.
    pub(in crate::loan) use_ordinal: usize,
    /// Exact fixed or general channel whose original symbol the incidence targets.
    pub(in crate::loan) channel: GeneralTargetChannel,
}
impl ExternalPinSelection {
    /// Name one supplied published use and its exact original channel kind.
    #[must_use]
    pub const fn new(use_ordinal: usize, channel: GeneralTargetChannel) -> Self {
        Self {
            use_ordinal,
            channel,
        }
    }

    /// Ordered published use retained in the same request as this selection.
    pub(crate) const fn use_ordinal(self) -> usize {
        self.use_ordinal
    }

    /// Exact fixed or general channel kind selected by the incidence.
    pub(crate) const fn channel(self) -> GeneralTargetChannel {
        self.channel
    }
}

/// Fill one exact-length private coverage slice from authenticated published uses.
/// The metadata visit already paid each occurrence before this bounded traversal.
pub(in crate::loan) fn authenticated_external_coverage<U: QualifiedExternalUse>(
    inventory: &ManagedInventory,
    sources: &[ExternalSource],
    uses: &[U],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
) -> Result<(), LoanError> {
    external_coverage_with_observation(inventory, sources, uses, selections, coverage, false)
}

/// Mirror the executed native external-occurrence prefix, including refusal.
pub(in crate::loan) fn authenticated_external_coverage_native<U: QualifiedExternalUse>(
    inventory: &ManagedInventory,
    sources: &[ExternalSource],
    uses: &[U],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
) -> Result<(), LoanError> {
    external_coverage_with_observation(inventory, sources, uses, selections, coverage, true)
}

/// Preserve the ordinary shared entry while the native owner observes its prepaid leaf.
fn external_coverage_with_observation<U: QualifiedExternalUse>(
    inventory: &ManagedInventory,
    sources: &[ExternalSource],
    uses: &[U],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
    native_owned: bool,
) -> Result<(), LoanError> {
    let mut inspected = 0_usize;
    let result = (|| {
        if sources.len() != selections.len() || sources.len() != coverage.len() {
            return Err(LoanError::LayoutMismatch);
        }
        for (index, (source, selection)) in sources.iter().zip(selections).enumerate() {
            inspected += 1;
            let target = inventory
                .channels()
                .get(source.channel)
                .and_then(|channel| channel.targets().get(source.entry))
                .and_then(|targets| targets.get(source.target))
                .ok_or(LoanError::TargetMismatch)?;
            let ManagedTarget::External { symbol, entry } = target else {
                return Err(LoanError::TargetMismatch);
            };
            let pin = uses
                .get(selection.use_ordinal)
                .ok_or(LoanError::TargetMismatch)?;
            coverage[index] = pin.qualified_external(selection.channel, symbol, *entry)?;
        }
        Ok(())
    })();
    if native_owned {
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
            phase = "external coverage", action = "external-match", count = inspected,
            unit = "occurrences", outcome = if result.is_ok() { "completed" } else { "refused" },
            complete = true, loss = false);
    }
    result
}

/// A retained or still request-owned use supplies the same qualified coverage check.
pub(in crate::loan) trait QualifiedExternalUse {
    /// Authenticate one original published target and its filled mask.
    fn qualified_external(
        &self,
        channel: GeneralTargetChannel,
        symbol: &ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError>;
}
impl QualifiedExternalUse for GeneralExternalUse {
    fn qualified_external(
        &self,
        channel: GeneralTargetChannel,
        symbol: &ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        self.qualified_external(channel, symbol, entry)
    }
}
impl QualifiedExternalUse for crate::loan::GeneralInputUse {
    fn qualified_external(
        &self,
        channel: GeneralTargetChannel,
        symbol: &ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        self.qualified_external(channel, symbol, entry)
    }
}

/// Contiguous rows and their exact original external target coordinates.
type ExpandedRows = (
    Vec<usize>,
    Vec<usize>,
    Vec<Requirement>,
    Vec<ExternalSource>,
);

/// Sealed contiguous forward rows; no reverse index or strong local edge exists.
#[derive(Debug)]
pub(in crate::loan) struct ForwardIncidence {
    /// Ordered channel-cell prefixes retained for native root and qualified reads.
    channels: Vec<usize>,
    /// Prefix offset for each admitted channel cell plus the terminal offset.
    offsets: Vec<usize>,
    /// Ordered requirements; a repeated target keeps its own occurrence.
    edges: Vec<Requirement>,
    /// Number of authenticated external target selections referenced by rows.
    external_count: usize,
    /// Reserved initialized candidate membership, reset on each handback attempt.
    active: Vec<bool>,
    /// Reserved visited bitmap for the final rooted reachability walk.
    visited: Vec<u64>,
    /// Reserved bounded stack; each vertex is marked before its only push.
    stack: Vec<usize>,
}

#[cfg_attr(
    not(test),
    expect(
        dead_code,
        reason = "general native handback consumes this checked inventory"
    )
)]
impl ForwardIncidence {
    /// Expand every checked original entry target into contiguous channel-cell rows.
    /// External positions are retained as semantic coordinates for later pin authentication.
    ///
    /// # Errors
    /// Refuses count or byte overflow, malformed local entries, allocation or exhausted Work.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "general native admission expands these rows")
    )]
    pub(in crate::loan) fn from_inventory(
        inventory: &ManagedInventory,
        budget: &mut Budget,
    ) -> Result<(Self, Vec<ExternalSource>), LoanError> {
        budget.work(1, AT)?;
        let channels = inventory.channels();
        let counts = inventory_counts(inventory)?;
        let [vertices, entries, incidences, external_count] = counts;
        let visits = channels
            .len()
            .checked_add(entries)
            .and_then(|total| total.checked_add(vertices))
            .and_then(|total| total.checked_add(incidences))
            .and_then(|total| total.checked_add(external_count))
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        Self::from_inventory_prepaid(inventory, counts, budget)
    }

    /// Admission has already paid the entry and H+M+V+E+P visits before membership checks.
    pub(in crate::loan) fn from_inventory_prepaid(
        inventory: &ManagedInventory,
        counts: [usize; 4],
        budget: &mut Budget,
    ) -> Result<(Self, Vec<ExternalSource>), LoanError> {
        Self::from_inventory_with_ownership(inventory, counts, budget, false)
    }

    /// Native admission already owns the row arrays and scratch lifecycle.
    pub(in crate::loan) fn from_inventory_native_prepaid(
        inventory: &ManagedInventory,
        counts: [usize; 4],
        budget: &mut Budget,
    ) -> Result<(Self, Vec<ExternalSource>), LoanError> {
        Self::from_inventory_with_ownership(inventory, counts, budget, true)
    }

    /// Expand original incidence and charge temporary arrays only for ordinary callers.
    fn from_inventory_with_ownership(
        inventory: &ManagedInventory,
        [vertices, _entries, incidences, external_count]: [usize; 4],
        budget: &mut Budget,
        native_owned: bool,
    ) -> Result<(Self, Vec<ExternalSource>), LoanError> {
        let result = (|| {
            let channels = inventory.channels();
            let base_len = channels
                .len()
                .checked_add(1)
                .ok_or(LoanError::CountOverflow)?;
            let offset_len = vertices.checked_add(1).ok_or(LoanError::CountOverflow)?;
            let staged = size_of::<Self>()
                .checked_add(
                    base_len
                        .checked_mul(size_of::<usize>())
                        .ok_or(LoanError::ByteOverflow)?,
                )
                .and_then(|bytes| bytes.checked_add(offset_len.checked_mul(size_of::<usize>())?))
                .and_then(|bytes| {
                    bytes.checked_add(incidences.checked_mul(size_of::<Requirement>())?)
                })
                .and_then(|bytes| {
                    bytes.checked_add(external_count.checked_mul(size_of::<ExternalSource>())?)
                })
                .and_then(|bytes| {
                    bytes
                        .checked_add(scratch_bytes(vertices, vertices.div_ceil(64), vertices).ok()?)
                })
                .ok_or(LoanError::ByteOverflow)?;
            budget.check(
                BudgetKind::StagedPayloadBytes,
                u64::try_from(staged).map_err(|_| LoanError::ByteOverflow)?,
                AT,
            )?;
            // Four temporary array acquisitions and their cleanup are funded before allocation.
            if !native_owned {
                budget.work(8, AT)?;
            }
            let (bases, offsets, edges, external) =
                expand_rows(inventory, base_len, offset_len, incidences, external_count)?;
            Ok((
                Self::new_with_ownership(
                    bases,
                    offsets,
                    edges,
                    external_count,
                    budget,
                    native_owned,
                )?,
                external,
            ))
        })();
        if native_owned {
            tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "rows", action = "incidence-expand",
                count = result.as_ref().map_or(0, |(forward, _)| forward.edges.len()),
                unit = "incidences", outcome = if result.is_ok() { "completed" } else { "refused" },
                complete = result.is_ok(), loss = result.is_err());
            tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "row lifecycle", action = "acquired",
                count = result.as_ref().map_or(0, |(forward, external)| {
                    [forward.channels.capacity(), forward.offsets.capacity(),
                     forward.edges.capacity(), external.capacity()]
                        .into_iter().filter(|capacity| *capacity != 0).count()
                }), unit = "objects",
                outcome = if result.is_ok() { "completed" } else { "refused" },
                complete = result.is_ok(), loss = result.is_err());
            tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "scratch lifecycle", action = "acquired",
                count = result.as_ref().map_or(0, |(forward, _)| {
                    [forward.active.capacity(), forward.visited.capacity(), forward.stack.capacity()]
                        .into_iter().filter(|capacity| *capacity != 0).count()
                }), unit = "objects",
                outcome = if result.is_ok() { "completed" } else { "refused" },
                complete = result.is_ok(), loss = result.is_err());
        }
        result
    }

    /// Validate and retain request-sized rows before native ownership escapes.
    ///
    /// # Errors
    /// Refuses malformed offsets or local targets, count overflow or exhausted Work.
    pub(super) fn new(
        channels: Vec<usize>,
        offsets: Vec<usize>,
        edges: Vec<Requirement>,
        external_count: usize,
        budget: &mut Budget,
    ) -> Result<Self, LoanError> {
        budget.work(1, AT)?;
        let vertices = offsets
            .len()
            .checked_sub(1)
            .ok_or(LoanError::LayoutMismatch)?;
        let visits = vertices
            .checked_add(edges.len())
            .and_then(|total| total.checked_add(channels.len().saturating_sub(1)))
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        Self::new_prepaid(channels, offsets, edges, external_count, budget)
    }

    /// Validate already prepaid metadata and reserve reusable closure scratch.
    fn new_prepaid(
        channels: Vec<usize>,
        offsets: Vec<usize>,
        edges: Vec<Requirement>,
        external_count: usize,
        budget: &mut Budget,
    ) -> Result<Self, LoanError> {
        Self::new_with_ownership(channels, offsets, edges, external_count, budget, false)
    }

    /// Reserve closure scratch under the same row lifecycle ownership.
    fn new_with_ownership(
        channels: Vec<usize>,
        offsets: Vec<usize>,
        edges: Vec<Requirement>,
        external_count: usize,
        budget: &mut Budget,
        native_owned: bool,
    ) -> Result<Self, LoanError> {
        let vertices = offsets
            .len()
            .checked_sub(1)
            .ok_or(LoanError::LayoutMismatch)?;
        if channels.first() != Some(&0)
            || channels.last() != Some(&vertices)
            || !channels.windows(2).all(|pair| pair[0] <= pair[1])
        {
            return Err(LoanError::LayoutMismatch);
        }
        if offsets[0] != 0 || offsets[vertices] != edges.len() {
            return Err(LoanError::LayoutMismatch);
        }
        for pair in offsets.windows(2) {
            if pair[0] > pair[1] || pair[1] > edges.len() {
                return Err(LoanError::LayoutMismatch);
            }
        }
        for edge in &edges {
            if matches!(edge, Requirement::Local(target) if *target >= vertices) {
                return Err(LoanError::TargetMismatch);
            }
            if matches!(edge, Requirement::External(target) if *target >= external_count) {
                return Err(LoanError::TargetMismatch);
            }
        }
        let visited_words = vertices.div_ceil(64);
        let scratch_bytes = scratch_bytes(vertices, visited_words, vertices)?;
        let retained_bytes = size_of::<Self>()
            .checked_add(
                channels
                    .capacity()
                    .checked_mul(size_of::<usize>())
                    .ok_or(LoanError::ByteOverflow)?,
            )
            .and_then(|bytes| {
                bytes.checked_add(offsets.capacity().checked_mul(size_of::<usize>())?)
            })
            .and_then(|bytes| {
                bytes.checked_add(edges.capacity().checked_mul(size_of::<Requirement>())?)
            })
            .and_then(|bytes| bytes.checked_add(scratch_bytes))
            .ok_or(LoanError::ByteOverflow)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(retained_bytes).map_err(|_| LoanError::ByteOverflow)?,
            AT,
        )?;
        // Three possible scratch acquisitions and their terminal cleanup are prepaid.
        if !native_owned {
            budget.work(6, AT)?;
        }
        let mut active = vector::<bool>(vertices)?;
        active.resize(vertices, false);
        let mut visited = vector::<u64>(visited_words)?;
        visited.resize(visited_words, 0);
        let stack = vector::<usize>(vertices)?;
        Ok(Self {
            channels,
            offsets,
            edges,
            external_count,
            active,
            visited,
            stack,
        })
    }

    /// Resolve one native channel cell into the checked contiguous closure row.
    pub(in crate::loan) fn vertex(&self, channel: usize, cell: usize) -> Result<usize, LoanError> {
        let start = *self
            .channels
            .get(channel)
            .ok_or(LoanError::TargetMismatch)?;
        let next = channel.checked_add(1).ok_or(LoanError::CountOverflow)?;
        let end = *self.channels.get(next).ok_or(LoanError::TargetMismatch)?;
        if cell >= end - start {
            return Err(LoanError::TargetMismatch);
        }
        start.checked_add(cell).ok_or(LoanError::CountOverflow)
    }

    /// Greatest closed subset, restricted to cells reachable from declared outputs.
    /// Native admission supplies immutable coverage derived from authenticated target pins.
    ///
    /// # Errors
    /// Refuses mismatched bitmaps, scratch ceiling, allocation or exhausted Work.
    pub(in crate::loan) fn closed(
        &mut self,
        complete: &[bool],
        roots: &[bool],
        external: &[bool],
        budget: &mut Budget,
    ) -> Result<&[bool], LoanError> {
        let before = budget.usage().work;
        let span = tracing::span!(target: "nrz::work", tracing::Level::TRACE, "general filled closure",
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            interval_start = before, interval_end = tracing::field::Empty);
        let _entered = span.enter();
        let result = self.closed_inner(complete, roots, external, budget);
        let after = budget.usage().work;
        span.record("interval_end", after);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "closure", action = "selection", count = result.as_ref().map_or(0, |selected| selected.iter().filter(|cell| **cell).count()),
            unit = "cells", interval_start = before, interval_end = after,
            outcome = if result.is_ok() { "completed" } else { "refused" }, complete = true, loss = false);
        result
    }

    /// Execute the prepaid private bitmap walk and keep all scratch mutation local.
    #[expect(
        clippy::too_many_lines,
        reason = "the closure walk keeps its deletion and reachability order visible"
    )]
    fn closed_inner(
        &mut self,
        complete: &[bool],
        roots: &[bool],
        external: &[bool],
        budget: &mut Budget,
    ) -> Result<&[bool], LoanError> {
        budget.work(1, AT)?;
        let vertices = self.offsets.len() - 1;
        if complete.len() != vertices
            || roots.len() != vertices
            || external.len() != self.external_count
        {
            return Err(LoanError::LayoutMismatch);
        }
        let remainder = vertices
            .checked_add(self.edges.len())
            .and_then(|total| total.checked_add(self.external_count))
            .and_then(|total| total.checked_add(roots.len()))
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(remainder).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        self.active.copy_from_slice(complete);
        self.visited.fill(0);
        self.stack.clear();
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "reset", action = "initialize", count = vertices, unit = "cells",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        tracing::event!(name: "nrz.mask", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "reset", action = "initialize", count = self.visited.len(), unit = "words",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        let mut visited_vertices = 0_usize;
        let mut visited_incidences = 0_usize;
        let mut passes = 0_usize;
        loop {
            passes += 1;
            let mut changed = false;
            for vertex in 0..vertices {
                visited_vertices += 1;
                if !self.active[vertex] {
                    continue;
                }
                for edge in &self.edges[self.offsets[vertex]..self.offsets[vertex + 1]] {
                    visited_incidences += 1;
                    let satisfied = match edge {
                        Requirement::Local(target) => self.active[*target],
                        Requirement::External(target) => external[*target],
                    };
                    if !satisfied {
                        self.active[vertex] = false;
                        changed = true;
                        break;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "deletion", action = "visit", count = visited_vertices, unit = "cells",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "deletion", action = "pass", count = passes, unit = "passes",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "deletion", action = "visit", count = visited_incidences, unit = "incidences",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        for (vertex, &root) in roots.iter().enumerate() {
            if root && self.active[vertex] {
                mark(&mut self.visited, vertex);
                self.stack.push(vertex);
            }
        }
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "root scan", action = "visit", count = roots.len(), unit = "cells",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        let mut reached_vertices = 0_usize;
        let mut reached_incidences = 0_usize;
        while let Some(vertex) = self.stack.pop() {
            reached_vertices += 1;
            for edge in &self.edges[self.offsets[vertex]..self.offsets[vertex + 1]] {
                reached_incidences += 1;
                if let Requirement::Local(target) = edge
                    && !marked(&self.visited, *target)
                {
                    mark(&mut self.visited, *target);
                    self.stack.push(*target);
                }
            }
        }
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "reachability", action = "visit", count = reached_vertices, unit = "cells",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general filled closure", tariff_revision = 1_u64,
            phase = "reachability", action = "visit", count = reached_incidences, unit = "incidences",
            interval_start = budget.usage().work, interval_end = budget.usage().work,
            outcome = "completed", complete = true, loss = false);
        for (vertex, selected) in self.active.iter_mut().enumerate() {
            *selected &= marked(&self.visited, vertex);
        }
        Ok(&self.active)
    }

    /// Full owned header and vector backing capacity, excluding external pins.
    pub(in crate::loan) fn retained_bytes(&self) -> Result<usize, LoanError> {
        size_of::<Self>()
            .checked_add(
                self.channels
                    .capacity()
                    .checked_mul(size_of::<usize>())
                    .ok_or(LoanError::ByteOverflow)?,
            )
            .and_then(|bytes| {
                bytes.checked_add(self.offsets.capacity().checked_mul(size_of::<usize>())?)
            })
            .and_then(|bytes| {
                bytes.checked_add(
                    self.edges
                        .capacity()
                        .checked_mul(size_of::<Requirement>())?,
                )
            })
            .and_then(|bytes| {
                bytes.checked_add(
                    scratch_bytes(
                        self.active.capacity(),
                        self.visited.capacity(),
                        self.stack.capacity(),
                    )
                    .ok()?,
                )
            })
            .ok_or(LoanError::ByteOverflow)
    }
}

/// Count original entries and target occurrences before any native array allocation.
pub(in crate::loan) fn inventory_counts(
    inventory: &ManagedInventory,
) -> Result<[usize; 4], LoanError> {
    let mut vertices = 0_usize;
    let mut entries = 0_usize;
    let mut incidences = 0_usize;
    let mut external_count = 0_usize;
    for channel in inventory.channels() {
        let [rows, columns] = channel.symbol().shape();
        let rows = usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?;
        let columns = usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?;
        vertices = vertices.checked_add(rows).ok_or(LoanError::CountOverflow)?;
        entries = entries
            .checked_add(rows.checked_mul(columns).ok_or(LoanError::CountOverflow)?)
            .ok_or(LoanError::CountOverflow)?;
        for targets in channel.targets() {
            incidences = incidences
                .checked_add(targets.len())
                .ok_or(LoanError::CountOverflow)?;
            if required_companion_target(channel.role()).is_some() {
                incidences = incidences
                    .checked_add(
                        targets
                            .iter()
                            .filter(|target| matches!(target, ManagedTarget::Local { .. }))
                            .count(),
                    )
                    .ok_or(LoanError::CountOverflow)?;
            }
            external_count = external_count
                .checked_add(
                    targets
                        .iter()
                        .filter(|target| matches!(target, ManagedTarget::External { .. }))
                        .count(),
                )
                .ok_or(LoanError::CountOverflow)?;
        }
    }
    Ok([vertices, entries, incidences, external_count])
}

/// Preserve original target order and add each local companion's reverse requirement.
#[expect(
    clippy::too_many_lines,
    reason = "the bounded count and fill passes share one request-sized incidence inventory"
)]
fn expand_rows(
    inventory: &ManagedInventory,
    base_len: usize,
    offset_len: usize,
    incidences: usize,
    external_count: usize,
) -> Result<ExpandedRows, LoanError> {
    let channels = inventory.channels();
    let mut bases = vector::<usize>(base_len)?;
    bases.push(0);
    for channel in channels {
        let rows =
            usize::try_from(channel.symbol().shape()[0]).map_err(|_| LoanError::CountOverflow)?;
        bases.push(
            bases
                .last()
                .copied()
                .unwrap_or(0)
                .checked_add(rows)
                .ok_or(LoanError::CountOverflow)?,
        );
    }
    let mut offsets = vector::<usize>(offset_len)?;
    offsets.resize(offset_len, 0);
    for (channel_index, channel) in channels.iter().enumerate() {
        let [rows, columns] = channel.symbol().shape();
        let rows = usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?;
        let columns = usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?;
        for cell in 0..rows {
            let source = bases[channel_index]
                .checked_add(cell)
                .ok_or(LoanError::CountOverflow)?;
            for component in 0..columns {
                let entry = cell
                    .checked_add(
                        rows.checked_mul(component)
                            .ok_or(LoanError::CountOverflow)?,
                    )
                    .ok_or(LoanError::CountOverflow)?;
                let targets = channel
                    .targets()
                    .get(entry)
                    .ok_or(LoanError::LayoutMismatch)?;
                add_row_count(&mut offsets, source, targets.len())?;
                if required_companion_target(channel.role()).is_some() {
                    for target in targets {
                        if let ManagedTarget::Local { channel, entry } = target {
                            channel_is_companion_target(channels, channel_index, *channel)?;
                            let target_vertex = local_vertex(&bases, *channel, *entry)?;
                            add_row_count(&mut offsets, target_vertex, 1)?;
                        }
                    }
                }
            }
        }
    }
    let mut total = 0_usize;
    for count in &mut offsets[1..] {
        total = total.checked_add(*count).ok_or(LoanError::CountOverflow)?;
        *count = total;
    }
    if total != incidences {
        return Err(LoanError::LayoutMismatch);
    }
    let mut edges = vector::<Requirement>(incidences)?;
    edges.resize(incidences, Requirement::Local(0));
    let mut external = vector::<ExternalSource>(external_count)?;
    for (channel_index, channel) in channels.iter().enumerate() {
        let [rows, columns] = channel.symbol().shape();
        let rows = usize::try_from(rows).map_err(|_| LoanError::CountOverflow)?;
        let columns = usize::try_from(columns).map_err(|_| LoanError::CountOverflow)?;
        for cell in 0..rows {
            let source = bases[channel_index]
                .checked_add(cell)
                .ok_or(LoanError::CountOverflow)?;
            for component in 0..columns {
                let entry = cell
                    .checked_add(
                        rows.checked_mul(component)
                            .ok_or(LoanError::CountOverflow)?,
                    )
                    .ok_or(LoanError::CountOverflow)?;
                let targets = channel
                    .targets()
                    .get(entry)
                    .ok_or(LoanError::LayoutMismatch)?;
                for (target_index, target) in targets.iter().enumerate() {
                    let requirement = match target {
                        ManagedTarget::Local { channel, entry } => {
                            let target_vertex = local_vertex(&bases, *channel, *entry)?;
                            if channel_is_companion_target(channels, channel_index, *channel)? {
                                place_edge(
                                    &mut offsets,
                                    &mut edges,
                                    target_vertex,
                                    Requirement::Local(source),
                                )?;
                            }
                            Requirement::Local(target_vertex)
                        }
                        ManagedTarget::External { .. } => {
                            let ordinal = external.len();
                            external.push(ExternalSource {
                                channel: channel_index,
                                entry,
                                target: target_index,
                            });
                            Requirement::External(ordinal)
                        }
                    };
                    place_edge(&mut offsets, &mut edges, source, requirement)?;
                }
            }
        }
    }
    offsets.rotate_right(1);
    offsets[0] = 0;
    if external.len() != external_count {
        return Err(LoanError::LayoutMismatch);
    }
    Ok((bases, offsets, edges, external))
}

/// Resolve an original column-ordered entry to its target channel cell.
fn local_vertex(bases: &[usize], channel: usize, entry: usize) -> Result<usize, LoanError> {
    let start = *bases.get(channel).ok_or(LoanError::TargetMismatch)?;
    let end = *bases
        .get(channel.checked_add(1).ok_or(LoanError::CountOverflow)?)
        .ok_or(LoanError::TargetMismatch)?;
    let rows = end - start;
    if rows == 0 {
        return Err(LoanError::TargetMismatch);
    }
    start
        .checked_add(entry % rows)
        .ok_or(LoanError::CountOverflow)
}

/// Count a fixed-width requirement before filling the one reserved edge array.
fn add_row_count(offsets: &mut [usize], vertex: usize, count: usize) -> Result<(), LoanError> {
    let slot = offsets
        .get_mut(vertex.checked_add(1).ok_or(LoanError::CountOverflow)?)
        .ok_or(LoanError::TargetMismatch)?;
    *slot = slot.checked_add(count).ok_or(LoanError::CountOverflow)?;
    Ok(())
}

/// Use row starts as write cursors; rotate them back to starts after the fill.
fn place_edge(
    offsets: &mut [usize],
    edges: &mut [Requirement],
    vertex: usize,
    edge: Requirement,
) -> Result<(), LoanError> {
    let cursor = offsets.get_mut(vertex).ok_or(LoanError::TargetMismatch)?;
    let slot = edges.get_mut(*cursor).ok_or(LoanError::LayoutMismatch)?;
    *slot = edge;
    *cursor = cursor.checked_add(1).ok_or(LoanError::CountOverflow)?;
    Ok(())
}

/// The role pair states which local target requires this companion cell.
const fn required_companion_target(role: ManagedRole) -> Option<ManagedRole> {
    match role {
        ManagedRole::NumericalError | ManagedRole::DeterministicBound => Some(ManagedRole::Value),
        ManagedRole::ParameterBound | ManagedRole::ParameterError => Some(ManagedRole::Parameter),
        ManagedRole::Value | ManagedRole::Parameter => None,
    }
}

/// Authenticate the checked local role pair before deriving its reverse edge.
fn channel_is_companion_target(
    channels: &[nrz_bindings::ManagedChannel],
    source: usize,
    target: usize,
) -> Result<bool, LoanError> {
    let Some(required_role) = required_companion_target(channels[source].role()) else {
        return Ok(false);
    };
    if channels
        .get(target)
        .is_none_or(|channel| channel.role() != required_role)
    {
        return Err(LoanError::TargetMismatch);
    }
    Ok(true)
}

/// Complete reserved candidate, bitmap and stack backing at their simultaneous peak.
const fn scratch_bytes(
    active_cells: usize,
    visited_words: usize,
    stack_cells: usize,
) -> Result<usize, LoanError> {
    let Some(active) = active_cells.checked_mul(size_of::<bool>()) else {
        return Err(LoanError::ByteOverflow);
    };
    let Some(stack) = stack_cells.checked_mul(size_of::<usize>()) else {
        return Err(LoanError::ByteOverflow);
    };
    let Some(words) = visited_words.checked_mul(size_of::<u64>()) else {
        return Err(LoanError::ByteOverflow);
    };
    let Some(active_and_words) = active.checked_add(words) else {
        return Err(LoanError::ByteOverflow);
    };
    match active_and_words.checked_add(stack) {
        Some(bytes) => Ok(bytes),
        None => Err(LoanError::ByteOverflow),
    }
}

/// Mark one accepted vertex before pushing it, keeping the stack within V entries.
const fn mark(words: &mut [u64], vertex: usize) {
    words[vertex / 64] |= 1_u64 << (vertex % 64);
}

/// Read only the reserved visited bitmap, never a numerical payload.
const fn marked(words: &[u64], vertex: usize) -> bool {
    words[vertex / 64] & (1_u64 << (vertex % 64)) != 0
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use nrz_bindings::{
        BindingSymbols, Descriptor, Limits, ManagedChannel, ManagedRole, ManagedSymbol,
        ParameterEntry, ParameterSymbol, ParameterTarget,
    };

    /// Keep expectation and refusal controls on the caller's original budget.
    type TestResult = Result<(), Box<dyn std::error::Error>>;

    /// Original roles include unequal rectangles and a parameter-targeted error.
    fn managed_inventory() -> Result<ManagedInventory, Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits::default())?;
        let source =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 2], [false, false], &mut budget)?;
        let local =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 2], [false, false], &mut budget)?;
        let extra =
            BindingSymbols::declare(&Descriptor::ratio(), [3, 1], [false, false], &mut budget)?;
        let target = ParameterTarget::new(source.value().clone(), 0)?;
        let parameter =
            ParameterSymbol::declare([1, 1], vec![ParameterEntry::value(target)], &mut budget)?;
        let error = ParameterSymbol::declare(
            [1, 1],
            vec![ParameterEntry::evaluation(parameter.clone(), 0)?],
            &mut budget,
        )?;
        let channels = vec![
            ManagedChannel::new(
                ManagedSymbol::Quantity(local.value().clone()),
                ManagedRole::Value,
                vec![vec![]; 4],
            ),
            ManagedChannel::new(
                ManagedSymbol::Parameter(parameter),
                ManagedRole::Parameter,
                vec![vec![ManagedTarget::External {
                    symbol: ManagedSymbol::Quantity(source.value().clone()),
                    entry: 0,
                }]],
            ),
            ManagedChannel::new(
                ManagedSymbol::Parameter(error),
                ManagedRole::ParameterError,
                vec![vec![ManagedTarget::Local {
                    channel: 1,
                    entry: 0,
                }]],
            ),
            ManagedChannel::new(
                ManagedSymbol::Quantity(extra.value().clone()),
                ManagedRole::Value,
                vec![vec![]; 3],
            ),
        ];
        Ok(ManagedInventory::check(channels, &mut budget)?)
    }

    /// Original entry order becomes channel-cell rows without collapsing external positions.
    pub(crate) fn managed_expansion() -> TestResult {
        let inventory = managed_inventory()?;
        assert_eq!(size_of::<ExternalSource>(), 24);
        let limits = Limits {
            work: 39,
            staged_payload_bytes: 399,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits.clone())?;
        let (mut rows, external) = ForwardIncidence::from_inventory(&inventory, &mut budget)?;
        assert_eq!(budget.usage().work, 39);
        assert_eq!(
            external,
            [ExternalSource {
                channel: 1,
                entry: 0,
                target: 0
            }]
        );
        assert_eq!(rows.retained_bytes()?, 375);
        assert_eq!(rows.vertex(1, 0)?, 2);
        assert_eq!(rows.vertex(3, 2)?, 6);
        assert!(matches!(rows.vertex(1, 1), Err(LoanError::TargetMismatch)));
        assert_eq!(
            rows.closed(
                &[true; 7],
                &[false, false, false, true, false, false, false],
                &[true],
                &mut Budget::new(Limits::default())?
            )?,
            [false, false, true, true, false, false, false]
        );
        assert!(
            rows.closed(
                &[true; 7],
                &[false, false, false, true, false, false, false],
                &[false],
                &mut Budget::new(Limits::default())?
            )?
            .iter()
            .all(|selected| !selected)
        );
        let mut short_work = Budget::new(Limits { work: 38, ..limits })?;
        assert!(matches!(
            ForwardIncidence::from_inventory(&inventory, &mut short_work),
            Err(LoanError::Budget(_))
        ));
        let mut short_bytes = Budget::new(Limits {
            staged_payload_bytes: 398,
            ..limits
        })?;
        assert!(matches!(
            ForwardIncidence::from_inventory(&inventory, &mut short_bytes),
            Err(LoanError::Budget(_))
        ));
        Ok(())
    }

    /// Value, bound and error rows carry both derived reverse requirements.
    #[expect(
        clippy::assert_is_empty,
        reason = "the evidence uses the direct empty check"
    )]
    pub(crate) fn value_companion_expansion() -> TestResult {
        let mut semantic_budget = Budget::new(Limits::default())?;
        let symbols = BindingSymbols::declare(
            &Descriptor::ratio(),
            [1, 1],
            [true, true],
            &mut semantic_budget,
        )?;
        let inventory = ManagedInventory::check(
            vec![
                ManagedChannel::new(
                    ManagedSymbol::Quantity(symbols.value().clone()),
                    ManagedRole::Value,
                    vec![vec![]],
                ),
                ManagedChannel::new(
                    ManagedSymbol::Quantity(symbols.bound().ok_or("missing bound")?.clone()),
                    ManagedRole::DeterministicBound,
                    vec![vec![ManagedTarget::Local {
                        channel: 0,
                        entry: 0,
                    }]],
                ),
                ManagedChannel::new(
                    ManagedSymbol::Quantity(symbols.error().ok_or("missing error")?.clone()),
                    ManagedRole::NumericalError,
                    vec![vec![ManagedTarget::Local {
                        channel: 0,
                        entry: 0,
                    }]],
                ),
            ],
            &mut semantic_budget,
        )?;
        let limits = Limits {
            work: 28,
            staged_payload_bytes: 315,
            ..Limits::default()
        };
        let mut budget = Budget::new(limits.clone())?;
        let (mut rows, external) = ForwardIncidence::from_inventory(&inventory, &mut budget)?;
        assert!(external.is_empty());
        assert_eq!(budget.usage().work, 28);
        assert_eq!(rows.retained_bytes()?, 315);
        assert_eq!(
            rows.closed(
                &[true, true, false],
                &[true, false, false],
                &[],
                &mut Budget::new(Limits::default())?,
            )?,
            [false, false, false]
        );
        assert_eq!(
            rows.closed(
                &[true; 3],
                &[true, false, false],
                &[],
                &mut Budget::new(Limits::default())?,
            )?,
            [true; 3]
        );
        let mut short_work = Budget::new(Limits { work: 27, ..limits })?;
        assert!(matches!(
            ForwardIncidence::from_inventory(&inventory, &mut short_work),
            Err(LoanError::Budget(_))
        ));
        let mut short_bytes = Budget::new(Limits {
            staged_payload_bytes: 314,
            ..limits
        })?;
        assert!(matches!(
            ForwardIncidence::from_inventory(&inventory, &mut short_bytes),
            Err(LoanError::Budget(_))
        ));
        Ok(())
    }

    /// Enumerate every closed subset, then reach its union from declared roots.
    fn oracle(
        complete: &[bool],
        roots: &[bool],
        offsets: &[usize],
        edges: &[Requirement],
        external: &[bool],
    ) -> Vec<bool> {
        let vertices = complete.len();
        let mut greatest = vec![false; vertices];
        for mask in 0..(1_usize << vertices) {
            let closed = offsets.windows(2).enumerate().all(|(vertex, row)| {
                if mask & (1 << vertex) == 0 {
                    return true;
                }
                complete[vertex]
                    && edges[row[0]..row[1]].iter().all(|edge| match edge {
                        Requirement::Local(target) => mask & (1 << *target) != 0,
                        Requirement::External(target) => external[*target],
                    })
            });
            if closed {
                for (vertex, selected) in greatest.iter_mut().enumerate() {
                    *selected |= mask & (1 << vertex) != 0;
                }
            }
        }
        let mut reached = roots
            .iter()
            .zip(&greatest)
            .map(|(&root, &alive)| root && alive)
            .collect::<Vec<_>>();
        for _ in 0..vertices {
            for (vertex, row) in offsets.windows(2).enumerate() {
                if reached[vertex] {
                    for edge in &edges[row[0]..row[1]] {
                        if let Requirement::Local(target) = edge {
                            reached[*target] = true;
                        }
                    }
                }
            }
        }
        reached
            .iter_mut()
            .zip(greatest)
            .for_each(|(reached, alive)| *reached &= alive);
        reached
    }

    /// A complete local cycle survives; an external hole removes its dependents.
    /// ´test:unit:loan-general-filled-closure-cycles-and-holes´
    #[test]
    fn cycles_and_holes() -> TestResult {
        let mut budget = Budget::new(Limits::default())?;
        let mut cycle = ForwardIncidence::new(
            vec![0, 4],
            vec![0, 1, 2, 3, 4],
            vec![
                Requirement::Local(1),
                Requirement::Local(0),
                Requirement::Local(3),
                Requirement::Local(2),
            ],
            0,
            &mut budget,
        )?;
        assert_eq!(cycle.retained_bytes()?, 152 + 2 * 8 + 5 * 8 + 4 * 16 + 44);
        assert_eq!(
            cycle.closed(&[true; 4], &[true, false, false, false], &[], &mut budget)?,
            [true, true, false, false]
        );

        let mut chain = ForwardIncidence::new(
            vec![0, 4],
            vec![0, 1, 2, 3, 4],
            vec![
                Requirement::Local(1),
                Requirement::Local(2),
                Requirement::Local(3),
                Requirement::External(0),
            ],
            1,
            &mut budget,
        )?;
        assert!(
            chain
                .closed(
                    &[true; 4],
                    &[true, false, false, false],
                    &[false],
                    &mut budget
                )?
                .iter()
                .all(|selected| !selected)
        );
        assert!(matches!(
            chain.closed(&[true; 4], &[true, false, false, false], &[], &mut budget),
            Err(LoanError::LayoutMismatch)
        ));
        assert!(matches!(
            ForwardIncidence::new(
                vec![0, 1],
                vec![0, 1],
                vec![Requirement::External(1)],
                1,
                &mut budget
            ),
            Err(LoanError::TargetMismatch)
        ));
        Ok(())
    }

    /// Two pinned targets keep their original incidence even when coverage is permuted.
    /// ´test:unit:loan-general-filled-closure-external-ordinals´
    #[test]
    fn external_ordinals() -> TestResult {
        let mut budget = Budget::new(Limits::default())?;
        let mut rows = ForwardIncidence::new(
            vec![0, 2],
            vec![0, 1, 2],
            vec![Requirement::External(0), Requirement::External(1)],
            2,
            &mut budget,
        )?;
        assert_eq!(
            rows.closed(&[true; 2], &[true; 2], &[true, false], &mut budget)?,
            [true, false]
        );
        assert_eq!(
            rows.closed(&[true; 2], &[true; 2], &[false, true], &mut budget)?,
            [false, true]
        );
        Ok(())
    }

    /// Independent subset enumeration covers sparse, complete and rootless schedules.
    /// ´test:unit:loan-general-filled-closure-subset-oracle´
    #[test]
    fn subset_oracle() -> TestResult {
        let graphs = [
            (
                vec![0, 1, 2, 3, 4],
                vec![
                    Requirement::Local(2),
                    Requirement::Local(0),
                    Requirement::Local(1),
                    Requirement::External(0),
                ],
            ),
            (
                vec![0, 2, 3, 4, 5],
                vec![
                    Requirement::Local(1),
                    Requirement::Local(2),
                    Requirement::Local(3),
                    Requirement::Local(1),
                    Requirement::External(0),
                ],
            ),
        ];
        let mut budget = Budget::new(Limits::default())?;
        for (offsets, edges) in graphs {
            let mut rows =
                ForwardIncidence::new(vec![0, 4], offsets.clone(), edges.clone(), 1, &mut budget)?;
            for complete_mask in 0..16 {
                let complete: [bool; 4] =
                    std::array::from_fn(|vertex| complete_mask & (1 << vertex) != 0);
                for root_mask in 0..16 {
                    let roots: [bool; 4] =
                        std::array::from_fn(|vertex| root_mask & (1 << vertex) != 0);
                    assert_eq!(
                        rows.closed(&complete, &roots, &[true], &mut budget)?,
                        oracle(&complete, &roots, &offsets, &edges, &[true]),
                        "complete={complete_mask:b} roots={root_mask:b}"
                    );
                }
            }
        }
        Ok(())
    }

    /// Exact Work and scratch bytes keep adjacent one-below refusals.
    /// ´test:unit:loan-general-filled-closure-work-and-bytes´
    #[test]
    fn work_and_bytes() -> TestResult {
        assert_eq!(size_of::<Requirement>(), 16);
        assert_eq!(size_of::<ForwardIncidence>(), 152);
        let mut exact = Budget::new(Limits {
            work: 19,
            staged_payload_bytes: 250,
            ..Limits::default()
        })?;
        let mut cycle = ForwardIncidence::new(
            vec![0, 2],
            vec![0, 1, 2],
            vec![Requirement::Local(1), Requirement::Local(0)],
            0,
            &mut exact,
        )?;
        assert_eq!(
            cycle.closed(&[true; 2], &[true, false], &[], &mut exact)?,
            [true; 2]
        );
        assert_eq!(exact.usage().work, 19);
        assert_eq!(cycle.retained_bytes()?, 250);
        let mut short = Budget::new(Limits {
            work: 18,
            staged_payload_bytes: 250,
            ..Limits::default()
        })?;
        let mut cycle = ForwardIncidence::new(
            vec![0, 2],
            vec![0, 1, 2],
            vec![Requirement::Local(1), Requirement::Local(0)],
            0,
            &mut short,
        )?;
        assert!(matches!(
            cycle.closed(&[true; 2], &[true, false], &[], &mut short),
            Err(LoanError::Budget(_))
        ));
        assert_eq!(short.usage().work, 13);
        let mut no_entry = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(matches!(
            cycle.closed(&[true; 2], &[true, false], &[], &mut no_entry),
            Err(LoanError::Budget(_))
        ));
        assert_eq!(no_entry.usage().work, 0);
        let mut prior = Budget::new(Limits {
            work: 12,
            ..Limits::default()
        })?;
        prior.work(5, AT)?;
        assert_eq!(
            cycle.closed(&[true; 2], &[true, false], &[], &mut prior)?,
            [true; 2]
        );
        assert_eq!(prior.usage().work, 12);
        let mut prior_short = Budget::new(Limits {
            work: 11,
            ..Limits::default()
        })?;
        prior_short.work(5, AT)?;
        assert!(matches!(
            cycle.closed(&[true; 2], &[true, false], &[], &mut prior_short),
            Err(LoanError::Budget(_))
        ));
        assert_eq!(prior_short.usage().work, 6);
        let mut short_bytes = Budget::new(Limits {
            staged_payload_bytes: 249,
            ..Limits::default()
        })?;
        assert!(matches!(
            ForwardIncidence::new(
                vec![0, 2],
                vec![0, 1, 2],
                vec![Requirement::Local(1), Requirement::Local(0)],
                0,
                &mut short_bytes,
            ),
            Err(LoanError::Budget(_))
        ));
        Ok(())
    }

    /// External predicate slots and empty roots are priced from admitted headers.
    /// ´test:unit:loan-general-filled-closure-empty-measures´
    #[test]
    fn empty_measures() -> TestResult {
        let mut construction = Budget::new(Limits::default())?;
        let mut empty =
            ForwardIncidence::new(vec![0, 0], vec![0], Vec::new(), 2, &mut construction)?;
        let mut exact = Budget::new(Limits {
            work: 3,
            ..Limits::default()
        })?;
        assert_eq!(empty.closed(&[], &[], &[false, true], &mut exact)?.len(), 0);
        assert_eq!(exact.usage().work, 3);
        let mut malformed = Budget::new(Limits::default())?;
        assert!(matches!(
            empty.closed(&[], &[], &[false], &mut malformed),
            Err(LoanError::LayoutMismatch)
        ));
        assert_eq!(malformed.usage().work, 1);
        let mut short = Budget::new(Limits {
            work: 2,
            ..Limits::default()
        })?;
        assert!(matches!(
            empty.closed(&[], &[], &[false, true], &mut short),
            Err(LoanError::Budget(_))
        ));
        assert_eq!(short.usage().work, 1);
        Ok(())
    }
}
