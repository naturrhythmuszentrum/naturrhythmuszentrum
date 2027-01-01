// SPDX-License-Identifier: AGPL-3.0-only
//! Flat, admitted native records for one masked sine/cosine result.

use super::{
    PreparedSincosOperation, RetainedSincos, SincosEndpointPair,
    stages::{EntryRowStage, EntryTileStagePlan, StagePlan},
};
use crate::{
    PreparedPublishedEntryRow,
    loan::{LoanError, preparation::Preparation},
    storage::Format,
};
use nrz_bindings::{
    Budget, CheckedNumericalInputEntries, CheckedSincosNamedPointEntries, ManagedInventory,
    ManagedRole, ManagedSymbol, NamedPointRole,
};
use nrz_scalar::{Enclosure, Scalar, SincosAlternative, SincosCriticalStatus, SincosFailure};
use std::rc::Rc;

/// Preserve exact budget refusals while reducing a foreign row to mismatch.
fn entry_certification_error(error: super::RetainedSincosError) -> LoanError {
    match error {
        super::RetainedSincosError::Exact(fault)
        | super::RetainedSincosError::Prepared(crate::PreparedTrigFailure::Exact(fault)) => {
            LoanError::Budget(fault)
        }
        super::RetainedSincosError::Ownership(error) => error,
        _ => LoanError::TargetMismatch,
    }
}

/// One checked published value/error dependency of the named point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SincosPublishedDependency {
    /// External use and channel for the witness leaf's value.
    pub(crate) value: crate::loan::ExternalPinSelection,
    /// External use and channel for the witness leaf's numerical error.
    pub(crate) error: crate::loan::ExternalPinSelection,
}

/// One logical cell/component row and its next dependency offset.
#[allow(dead_code, reason = "only a tile request constructs these rows")]
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct EntryRowRecord {
    /// First value/error pair in the flat dependency table.
    pub(in crate::loan) dependency_offset: usize,
    /// Funded component law named by this row.
    pub(in crate::loan) law_ordinal: usize,
    /// Exact imported bounds for a conditional interval row.
    pub(in crate::loan) endpoints: Option<SincosEndpointPair>,
}

/// Original tile selections move into flat retained records without another copy.
#[allow(dead_code, reason = "only a tile request constructs these records")]
#[derive(Debug)]
pub(in crate::loan) struct EntryTileRecords {
    /// Shared sealed table for all logical rows and output roles.
    pub(in crate::loan) entries: Rc<CheckedNumericalInputEntries>,
    /// Logical rows plus the final dependency-offset sentinel.
    pub(in crate::loan) rows: Vec<EntryRowRecord>,
    /// Ordered value/error pairs for every logical row, including inactive cells.
    pub(in crate::loan) dependencies: Vec<SincosPublishedDependency>,
    /// Three roles per logical entry; moved into the native point records.
    pub(in crate::loan) points: Vec<PointRecord>,
}

/// Distinct frozen rows share one scalar representation across the tile.
#[allow(
    dead_code,
    reason = "the tile admission borrows these rows before moving them"
)]
#[derive(Debug)]
pub(in crate::loan) enum EntryPreparedRows {
    /// Binary32 source schedules.
    Binary32(Vec<PreparedPublishedEntryRow<f32>>),
    /// Binary64 source schedules.
    Binary64(Vec<PreparedPublishedEntryRow<f64>>),
}

/// Admission-owned tile authority before the fallible common reservation.
#[allow(
    dead_code,
    reason = "the tile admission moves this authority into its records"
)]
#[derive(Debug)]
pub(in crate::loan) struct EntryTileRequest {
    /// Shared checked output declaration and role symbols.
    pub(in crate::loan) point: Rc<CheckedSincosNamedPointEntries>,
    /// Flat logical rows, dependencies and moved point selections.
    pub(in crate::loan) records: EntryTileRecords,
    /// Distinct source schedules, indexed by checked row ordinal.
    pub(in crate::loan) prepared: EntryPreparedRows,
    /// Extra funded laws after the first law in the common member field.
    pub(in crate::loan) laws: Vec<RetainedSincos>,
    /// Checked original pair for each extra funded law.
    pub(in crate::loan) operations: Vec<PreparedSincosOperation>,
    /// Exact tile capacities and separate map prepayment.
    pub(in crate::loan) plan: EntryTileStagePlan,
}

impl EntryTileRequest {
    /// Direct retained tile bytes beyond the common singleton shell and sidecars.
    fn retained_bytes(&self) -> Result<usize, LoanError> {
        fn typed<P: Scalar + 'static>(
            tile: &EntryTileRequest,
            rows: &[PreparedPublishedEntryRow<P>],
            row_capacity: usize,
        ) -> Result<usize, LoanError> {
            let backing = rows.iter().try_fold(0_usize, |sum, row| {
                let direct =
                    usize::try_from(row.direct_bytes()).map_err(|_| LoanError::ByteOverflow)?;
                sum.checked_add(
                    direct
                        .checked_sub(size_of::<PreparedPublishedEntryRow<P>>())
                        .ok_or(LoanError::ByteOverflow)?,
                )
                .ok_or(LoanError::ByteOverflow)
            })?;
            size_of::<EntryTileRetained<P>>()
                .checked_add(
                    row_capacity
                        .checked_mul(size_of::<PreparedPublishedEntryRow<P>>())
                        .ok_or(LoanError::ByteOverflow)?,
                )
                .and_then(|n| n.checked_add(backing))
                .and_then(|n| {
                    n.checked_add(
                        tile.records
                            .rows
                            .capacity()
                            .checked_mul(size_of::<EntryRowRecord>())?,
                    )
                })
                .and_then(|n| {
                    n.checked_add(
                        tile.records
                            .dependencies
                            .capacity()
                            .checked_mul(size_of::<SincosPublishedDependency>())?,
                    )
                })
                .and_then(|n| {
                    n.checked_add(
                        tile.records
                            .points
                            .capacity()
                            .checked_sub(tile.plan.native.points)?
                            .checked_mul(size_of::<PointRecord>())?,
                    )
                })
                .and_then(|n| {
                    n.checked_add(
                        tile.laws
                            .capacity()
                            .checked_add(1)?
                            .checked_mul(size_of::<
                                crate::loan::retained_law::RetainedLawAttachment,
                            >())?,
                    )
                })
                .and_then(|n| {
                    n.checked_add(
                        tile.operations
                            .capacity()
                            .checked_add(1)?
                            .checked_mul(size_of::<PreparedSincosOperation>())?,
                    )
                })
                .ok_or(LoanError::ByteOverflow)
        }
        match &self.prepared {
            EntryPreparedRows::Binary32(rows) => typed(self, rows, rows.capacity()),
            EntryPreparedRows::Binary64(rows) => typed(self, rows, rows.capacity()),
        }
    }

    /// Cleanup entitlements for allocations moved into the tile variant.
    fn allocations(&self) -> usize {
        // The tile box and the law and operation vectors always exist.
        3 + usize::from(self.records.rows.capacity() != 0)
            + usize::from(self.records.dependencies.capacity() != 0)
            + usize::from(self.prepared.capacity() != 0)
    }
}

impl EntryPreparedRows {
    /// Allocated distinct-row slots retained by this format.
    pub(in crate::loan) const fn capacity(&self) -> usize {
        match self {
            Self::Binary32(rows) => rows.capacity(),
            Self::Binary64(rows) => rows.capacity(),
        }
    }
}

#[allow(
    dead_code,
    reason = "the tile admission calls this after its preflight"
)]
impl EntryTileRecords {
    /// Check the complete table layout before the native resource reservation.
    /// # Errors
    /// Refuses a foreign row count, dependency offset, role or law ordinal.
    pub(in crate::loan) fn new(
        entries: Rc<CheckedNumericalInputEntries>,
        law_ordinals: &[usize],
        endpoints: &[Option<SincosEndpointPair>],
        dependencies: Vec<SincosPublishedDependency>,
        points: Vec<PointRecord>,
        laws: usize,
    ) -> Result<Self, LoanError> {
        let [cells, components] = entries.shape();
        let cells = usize::try_from(cells).map_err(|_| LoanError::CountOverflow)?;
        let components = usize::try_from(components).map_err(|_| LoanError::CountOverflow)?;
        let logical = cells
            .checked_mul(components)
            .ok_or(LoanError::CountOverflow)?;
        if components == 0
            || law_ordinals.len() != logical
            || endpoints.len() != logical
            || points.len() != logical.checked_mul(3).ok_or(LoanError::CountOverflow)?
        {
            return Err(LoanError::LayoutMismatch);
        }
        let mut rows =
            crate::loan::vector(logical.checked_add(1).ok_or(LoanError::CountOverflow)?)?;
        let mut offset = 0_usize;
        for component in 0..components {
            for cell in 0..cells {
                let index = component * cells + cell;
                let ordinal = entries
                    .row_ordinal(cell, component)
                    .ok_or(LoanError::TargetMismatch)?;
                let source = entries
                    .distinct_row(ordinal)
                    .ok_or(LoanError::TargetMismatch)?;
                let count = source.source_count();
                let law_ordinal = law_ordinals[index];
                if law_ordinal >= laws || law_ordinal != law_ordinals[component * cells] {
                    return Err(LoanError::TargetMismatch);
                }
                let expected = if endpoints[index].is_some() {
                    PointRecord::interval(count)
                } else {
                    PointRecord::named(count)
                };
                for (actual, mut role) in points[index * 3..][..3].iter().zip(expected) {
                    role.dependency_start = offset;
                    role.stratum = points[index * 3].stratum;
                    if !actual.matches_selection(&role) || actual.active != 0 {
                        return Err(LoanError::TargetMismatch);
                    }
                }
                rows.push(EntryRowRecord {
                    dependency_offset: offset,
                    law_ordinal,
                    endpoints: endpoints[index],
                });
                offset = offset.checked_add(count).ok_or(LoanError::CountOverflow)?;
            }
        }
        if offset != dependencies.len() {
            return Err(LoanError::LayoutMismatch);
        }
        rows.push(EntryRowRecord {
            dependency_offset: offset,
            law_ordinal: 0,
            endpoints: None,
        });
        Ok(Self {
            entries,
            rows,
            dependencies,
            points,
        })
    }
}

/// Stage at which a selected cell first refused numerical evaluation.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum RefusalStage {
    /// An endpoint or nominal point could not be evaluated.
    Point,
    /// A frozen critical guard could not classify its support interval.
    Critical,
    /// A finite image or nominal reading could not be constructed.
    Reading,
}

/// One lossless cell outcome; every member channel shares its completion state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum CellOutcome {
    /// The original demand excludes this cell.
    NotRequested,
    /// At least one required published input is unavailable.
    MissingInput,
    /// Ready for the bounded native traversal.
    Pending,
    /// All selected components and readings were written.
    Completed,
    /// The first refused component and its native cause remain inspectable.
    Refused {
        /// Original component ordinal.
        component: usize,
        /// First failed stage in the component.
        stage: RefusalStage,
        /// Exact native refusal, when the stage invoked the point schedule.
        cause: Option<SincosFailure>,
        /// Checked critical-row ordinal for unresolved membership.
        critical_row: Option<usize>,
    },
}

/// A point's checked role in the singleton named support declaration.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) enum PointRole {
    /// An unused reserved point slot.
    Inactive,
    /// Closed lower support face.
    Lower,
    /// Preparation-imported exact lower endpoint, with no external incidence.
    LiteralLower,
    /// Closed upper support face.
    Upper,
    /// Preparation-imported exact upper endpoint, with no external incidence.
    LiteralUpper,
    /// Nominal reading of the same original.
    Nominal,
}

/// One application-owned point selection and its initialized alternative count.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct PointRecord {
    /// First member dependency in the checked source map.
    pub(in crate::loan) dependency_start: usize,
    /// Number of ordered value/error pairs from that same map.
    pub(in crate::loan) dependency_count: usize,
    /// Original prepared stratum; inert until a point is evaluated.
    pub(in crate::loan) stratum: usize,
    /// Closed point role, including an explicit inactive state.
    pub(in crate::loan) role: PointRole,
    /// Original map marks this point active in its support slot.
    pub(in crate::loan) selected: bool,
    /// Number of initialized alternatives at this point, at most two.
    pub(in crate::loan) active: u8,
}

impl PointRecord {
    /// Two literal endpoints and one published nominal point.
    pub(in crate::loan) const fn interval(dependencies: usize) -> [Self; 3] {
        [
            Self {
                role: PointRole::LiteralLower,
                ..Self::selected(0)
            },
            Self {
                role: PointRole::LiteralUpper,
                ..Self::selected(0)
            },
            Self {
                role: PointRole::Nominal,
                ..Self::selected(dependencies)
            },
        ]
    }
    /// Three roles cite one source map and one indexed prepared stratum.
    pub(in crate::loan) const fn named(dependencies: usize) -> [Self; 3] {
        [
            Self {
                role: PointRole::Lower,
                ..Self::selected(dependencies)
            },
            Self {
                role: PointRole::Upper,
                ..Self::selected(dependencies)
            },
            Self {
                role: PointRole::Nominal,
                ..Self::selected(dependencies)
            },
        ]
    }

    /// One frozen point selection spanning the ordered source dependencies.
    const fn selected(dependencies: usize) -> Self {
        Self {
            dependency_start: 0,
            dependency_count: dependencies,
            stratum: 0,
            role: PointRole::Inactive,
            selected: true,
            active: 0,
        }
    }

    /// The retained record may change only its alternative count during traversal.
    pub(in crate::loan) fn matches_selection(&self, expected: &Self) -> bool {
        self.dependency_start == expected.dependency_start
            && self.dependency_count == expected.dependency_count
            && self.stratum == expected.stratum
            && self.role == expected.role
            && self.selected == expected.selected
            && self.active <= 2
    }
}

/// One frozen row's classification, with an explicit inert state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct CriticalRecord {
    /// Checked row ordinal; inert until its support slot is active.
    pub(in crate::loan) row: usize,
    /// Whether this record was actually classified.
    pub(in crate::loan) active: bool,
    /// Native result; ignored while inactive.
    pub(in crate::loan) status: SincosCriticalStatus,
}

/// Retained native sidecars and outcomes for one scalar format.
#[derive(Debug)]
pub(in crate::loan) struct Retained<P: Scalar> {
    /// One outcome per tile cell.
    pub(in crate::loan) outcomes: Vec<CellOutcome>,
    /// One point identity per reserved endpoint or nominal call.
    pub(in crate::loan) points: Vec<PointRecord>,
    /// Exactly two alternative positions per point, including inert positions.
    pub(in crate::loan) alternatives: Vec<Option<SincosAlternative<P>>>,
    /// One row position per component, support slot and checked critical row.
    pub(in crate::loan) critical: Vec<CriticalRecord>,
}

/// The format is sealed beside the retained native record array.
#[derive(Debug)]
pub(in crate::loan) enum NativeRecords {
    /// Frozen binary32 cover.
    Isolation32(Box<crate::loan::sinusoid_isolation::IsolationRetained<f32>>),
    /// Frozen binary64 cover.
    Isolation64(Box<crate::loan::sinusoid_isolation::IsolationRetained<f64>>),
    /// Binary32 sidecars.
    Binary32(Retained<f32>),
    /// Binary64 sidecars.
    Binary64(Retained<f64>),
    /// Boxed binary32 tile tables and sidecars.
    Entry32(Box<EntryTileRetained<f32>>),
    /// Boxed binary64 tile tables and sidecars.
    Entry64(Box<EntryTileRetained<f64>>),
    /// Boxed binary32 phase rows preserve the native-record shell width.
    Phase32(Box<crate::loan::retained_phase::payload::PhaseRetained<f32>>),
    /// Boxed binary64 phase rows preserve the native-record shell width.
    Phase64(Box<crate::loan::retained_phase::payload::PhaseRetained<f64>>),
}

/// Boxed tile metadata keeps the singleton native-record shell size stable.
#[derive(Debug)]
pub(in crate::loan) struct EntryTileRetained<P: Scalar> {
    /// Native sidecars with the moved request point vector.
    pub(in crate::loan) native: Retained<P>,
    /// Shared checked output declaration.
    pub(in crate::loan) point: Rc<CheckedSincosNamedPointEntries>,
    /// Flat logical rows and dependency records.
    pub(in crate::loan) records: EntryTileRecords,
    /// Distinct source schedules.
    pub(in crate::loan) prepared: Vec<PreparedPublishedEntryRow<P>>,
    /// Ordered funded law-use attachments.
    pub(in crate::loan) laws: Vec<crate::loan::retained_law::RetainedLawAttachment>,
    /// Sealed original and binding pair per law.
    pub(in crate::loan) operations: Vec<PreparedSincosOperation>,
}

/// A checked use and all native result records travel in the same Bundle debit.
#[derive(Debug)]
pub(in crate::loan) struct RetainedPayload {
    /// Frozen finite traversal tariff and installed sidecar capacities.
    pub(in crate::loan) plan: StagePlan,
    /// Original checked operation remains beside the funded law use.
    pub(in crate::loan) operation: Option<PreparedSincosOperation>,
    /// Original funded law use, filled only after the refusal boundary closes.
    pub(in crate::loan) law: Box<crate::loan::retained_law::RetainedLawAttachment>,
    /// Typed point, alternative, critical and outcome sidecars.
    pub(in crate::loan) records: std::cell::RefCell<NativeRecords>,
    /// Application-owned external incidence ordinals retained beside their pins.
    pub(in crate::loan) mapped: Vec<crate::PublishedNumericalLeaf>,
    /// Application-owned direct value/error dependencies of a named point.
    pub(in crate::loan) dependencies: Vec<SincosPublishedDependency>,
}

/// Original member request retained intact on any failed general admission.
#[derive(Debug)]
pub(in crate::loan) struct MemberRequest {
    /// Application-owned endpoint and nominal records, sealed before reservation.
    pub(in crate::loan) point_selections: [PointRecord; 3],
    /// Simultaneous leaf and node scratch of an attached named point.
    pub(in crate::loan) scratch_slots: usize,
    /// Checked original operation and exact use pairing.
    pub(in crate::loan) operation: PreparedSincosOperation,
    /// Separately funded use of the immutable producing graph.
    pub(in crate::loan) law: RetainedSincos,
    /// Exact format of the member's scalar alternative elements.
    pub(in crate::loan) format: Format,
    /// Checked request-derived stage and capacity tariff.
    pub(in crate::loan) plan: StagePlan,
    /// Original tile-cell capacity.
    pub(in crate::loan) capacity: usize,
    /// Number of result components in each admitted channel.
    pub(in crate::loan) components: usize,
    /// Ordered published incidences owned with this application's pins.
    pub(in crate::loan) mapped: Vec<crate::PublishedNumericalLeaf>,
    /// Exclusive direct member dependencies for the named point.
    pub(in crate::loan) dependencies: Vec<SincosPublishedDependency>,
    /// Entry-tile mode; absent on every existing singleton route.
    pub(in crate::loan) tile: Option<Box<EntryTileRequest>>,
}

/// Disjoint addition to the general owner's one common resource permit.
#[derive(Clone, Copy, Debug)]
pub(in crate::loan) struct MemberInventory {
    /// Two detached mask-word backings, covered by Core.
    pub(in crate::loan) core_bytes: usize,
    /// Member shell, law shell and all retained native records, covered by Bundle.
    pub(in crate::loan) bundle_bytes: usize,
    /// Six scalar endpoints per reserved alternative.
    pub(in crate::loan) elements: usize,
    /// Every possible actual allocation has one prepaid cleanup entitlement.
    pub(in crate::loan) allocations: usize,
    /// Member-owned record and mask initialization outside the general native tariff.
    pub(in crate::loan) initialization: usize,
    /// The one additional retained law-use edge; the original Rc moves in.
    pub(in crate::loan) edges: usize,
}

impl MemberRequest {
    /// Charge and authenticate every declared tile row before resource planning.
    /// # Errors
    /// Refuses a foreign role, source, account or dependency with spent Work.
    pub(in crate::loan) fn preflight_entries(
        &self,
        inventory: &ManagedInventory,
        selected: &[ManagedSymbol],
        uses: &[crate::loan::GeneralInputUse],
        account: u64,
        budget: &mut Budget,
    ) -> Result<Vec<bool>, LoanError> {
        let tile = self.tile.as_ref().ok_or(LoanError::UnsupportedContract)?;
        let logical = tile
            .records
            .rows
            .len()
            .checked_sub(1)
            .ok_or(LoanError::LayoutMismatch)?;
        let visits = uses
            .len()
            .checked_add(
                tile.records
                    .dependencies
                    .len()
                    .checked_mul(2)
                    .ok_or(LoanError::CountOverflow)?,
            )
            .and_then(|n| n.checked_add(tile.records.points.len()))
            .and_then(|n| n.checked_add(logical))
            .and_then(|n| n.checked_add(selected.len()))
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
            nrz_bindings::readings::algebra::Location::new("sincos entry tile preflight"),
        )?;
        let shape = tile.records.entries.shape();
        if !Rc::ptr_eq(tile.point.input(), &tile.records.entries)
            || usize::try_from(shape[0]).map_err(|_| LoanError::CountOverflow)? != self.capacity
            || usize::try_from(shape[1]).map_err(|_| LoanError::CountOverflow)? != self.components
        {
            return Err(LoanError::LayoutMismatch);
        }
        if tile.point.outputs().len() != selected.len()
            || inventory.channels().len() != selected.len()
        {
            return Err(LoanError::LayoutMismatch);
        }
        for (index, ((expected, actual), channel)) in tile
            .point
            .outputs()
            .iter()
            .zip(selected)
            .zip(inventory.channels())
            .enumerate()
        {
            let ManagedSymbol::Quantity(actual) = actual else {
                return Err(LoanError::TargetMismatch);
            };
            let target = actual
                .named_point_target()
                .ok_or(LoanError::TargetMismatch)?;
            let role = match index % 5 {
                0 => (NamedPointRole::Center, ManagedRole::Value),
                1 => (NamedPointRole::Total, ManagedRole::DeterministicBound),
                2 => (NamedPointRole::Error, ManagedRole::NumericalError),
                3 => (NamedPointRole::Lower, ManagedRole::Value),
                _ => (NamedPointRole::Upper, ManagedRole::Value),
            };
            if expected.node() != actual.node()
                || !expected.shares_graph(actual)
                || target.role() != role.0
                || target.function() != index / 5
                || channel.role() != role.1
            {
                return Err(LoanError::TargetMismatch);
            }
        }
        let entries = &tile.records.entries;
        let dependencies = &tile.records.dependencies;
        let offsets = &tile.records.rows;
        let dependency_at = |index: usize| {
            let start = offsets.get(index)?.dependency_offset;
            let end = offsets.get(index + 1)?.dependency_offset;
            dependencies.get(start..end)
        };
        match &tile.prepared {
            EntryPreparedRows::Binary32(rows) => {
                crate::prepared_numerical_input::preflight_entry_dependencies_indexed(
                    entries,
                    rows,
                    logical,
                    dependency_at,
                    uses,
                    account,
                )
            }
            EntryPreparedRows::Binary64(rows) => {
                crate::prepared_numerical_input::preflight_entry_dependencies_indexed(
                    entries,
                    rows,
                    logical,
                    dependency_at,
                    uses,
                    account,
                )
            }
        }
    }
    /// Seal member counts to the retained law and its native scalar partition.
    /// # Errors
    /// Refuses a foreign law format or any count outside the finite stage schedule.
    #[expect(
        clippy::too_many_arguments,
        reason = "the admitted payload carries every independently funded request field"
    )]
    pub(in crate::loan) fn new(
        law: RetainedSincos,
        operation: PreparedSincosOperation,
        capacity: usize,
        components: usize,
        support_slots: usize,
        ready: usize,
        source_loads: usize,
        mapped: Vec<crate::PublishedNumericalLeaf>,
    ) -> Result<Self, LoanError> {
        let format = match law.format()? {
            32 => Format::Binary32,
            64 => Format::Binary64,
            _ => return Err(LoanError::UnsupportedContract),
        };
        let (degree, functions, critical_rows) = law.stage_shape()?;
        let plan = super::stages::plan(
            capacity,
            components,
            support_slots,
            functions,
            degree,
            critical_rows,
            ready,
            source_loads,
            mapped.len().max(1),
            match format {
                Format::Binary32 => 4,
                Format::Binary64 => 8,
            },
        )?;
        Ok(Self {
            point_selections: [PointRecord {
                dependency_start: 0,
                dependency_count: 0,
                stratum: 0,
                role: PointRole::Inactive,
                selected: false,
                active: 0,
            }; 3],
            operation,
            law,
            format,
            plan,
            capacity,
            components,
            mapped,
            dependencies: Vec::new(),
            scratch_slots: 0,
            tile: None,
        })
    }

    /// Select direct published dependencies for the one-point member route.
    /// # Errors
    /// Refuses mixed source forms, another tile shape or unrepresentable counts.
    pub(in crate::loan) fn with_dependencies(
        mut self,
        dependencies: Vec<SincosPublishedDependency>,
    ) -> Result<Self, LoanError> {
        if self.capacity != 1
            || self.components != 1
            || !self.mapped.is_empty()
            || dependencies.is_empty()
            || self.plan.points != 3
        {
            return Err(LoanError::UnsupportedContract);
        }
        let loads = dependencies
            .len()
            .checked_mul(if self.operation.interval().is_some() {
                2
            } else {
                6
            })
            .ok_or(LoanError::CountOverflow)?;
        let (degree, functions, critical_rows) = self.law.stage_shape()?;
        self.plan = super::stages::plan(
            1,
            1,
            1,
            functions,
            degree,
            critical_rows,
            1,
            loads,
            dependencies.len(),
            match self.format {
                Format::Binary32 => 4,
                Format::Binary64 => 8,
            },
        )?;
        self.dependencies = dependencies;
        self.point_selections = if self.operation.interval().is_some() {
            PointRecord::interval(self.dependencies.len())
        } else {
            PointRecord::named(self.dependencies.len())
        };
        if self.operation.named_point().is_some() || self.operation.interval().is_some() {
            self.scratch_slots = self.law.published_point_scratch_slots()?;
        }
        Ok(self)
    }

    /// Attach all logical entry rows and distinct additional funded laws.
    /// # Errors
    /// Refuses a foreign table, format, law revision, row order or capacity.
    #[expect(clippy::too_many_arguments, reason = "the checked owners are separate")]
    #[expect(clippy::too_many_lines, reason = "all tile counts precede admission")]
    #[allow(
        dead_code,
        reason = "the checked tile request is constructed by its application caller"
    )]
    pub(in crate::loan) fn with_entries(
        mut self,
        point: Rc<CheckedSincosNamedPointEntries>,
        records: EntryTileRecords,
        prepared: EntryPreparedRows,
        laws: Vec<RetainedSincos>,
        operations: Vec<PreparedSincosOperation>,
        ready: usize,
        context: &nrz_scalar::ArithmeticContext,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<Self, LoanError> {
        let entries = &records.entries;
        let shape = entries.shape();
        let cells = usize::try_from(shape[0]).map_err(|_| LoanError::CountOverflow)?;
        let components = usize::try_from(shape[1]).map_err(|_| LoanError::CountOverflow)?;
        if self.tile.is_some()
            || !self.dependencies.is_empty()
            || !self.mapped.is_empty()
            || !Rc::ptr_eq(point.input(), entries)
            || cells != self.capacity
            || components != self.components
            || operations.len() != laws.len()
            || records.rows.len()
                != cells
                    .checked_mul(components)
                    .and_then(|n| n.checked_add(1))
                    .ok_or(LoanError::CountOverflow)?
        {
            return Err(LoanError::LayoutMismatch);
        }
        budget.work(
            1,
            nrz_bindings::readings::algebra::Location::new("sincos entry tile request"),
        )?;
        let (_, functions, _) = self.law.stage_shape()?;
        let revisions = self.law.stage_revisions()?;
        let mut degree = 0_usize;
        let mut critical_rows = 0_usize;
        for law in std::iter::once(&self.law).chain(&laws) {
            let (law_degree, law_functions, law_critical) = law.stage_shape()?;
            if law.format()? != self.law.format()?
                || law.stage_revisions()? != revisions
                || law_functions != functions
            {
                return Err(LoanError::TargetMismatch);
            }
            degree = degree.max(law_degree);
            critical_rows = critical_rows.max(law_critical);
        }
        let row_count = entries.row_count();
        let prepared_count = match &prepared {
            EntryPreparedRows::Binary32(rows) if self.format == Format::Binary32 => rows.len(),
            EntryPreparedRows::Binary64(rows) if self.format == Format::Binary64 => rows.len(),
            _ => return Err(LoanError::LayoutMismatch),
        };
        if prepared_count != row_count {
            return Err(LoanError::LayoutMismatch);
        }
        let logical = cells
            .checked_mul(components)
            .ok_or(LoanError::CountOverflow)?;
        let target = point
            .outputs()
            .first()
            .and_then(|symbol| symbol.named_point_target())
            .ok_or(LoanError::TargetMismatch)?;
        let mut stages = crate::loan::vector(logical)?;
        let mut scratch_slots = 0_usize;
        for component in 0..components {
            for cell in 0..cells {
                let index = component * cells + cell;
                let ordinal = entries
                    .row_ordinal(cell, component)
                    .ok_or(LoanError::TargetMismatch)?;
                let law_ordinal = records.rows[index].law_ordinal;
                let law = if law_ordinal == 0 {
                    &self.law
                } else {
                    laws.get(law_ordinal - 1).ok_or(LoanError::TargetMismatch)?
                };
                let stratum = records.points[index * 3].stratum;
                let support = target
                    .support_at(
                        u32::try_from(cell).map_err(|_| LoanError::CountOverflow)?,
                        u32::try_from(component).map_err(|_| LoanError::CountOverflow)?,
                    )
                    .ok_or(LoanError::TargetMismatch)?;
                let interval = match support {
                    nrz_bindings::NamedPointSupport::Singleton
                        if records.rows[index].endpoints.is_none() =>
                    {
                        None
                    }
                    nrz_bindings::NamedPointSupport::DeclaredInterval {
                        lower,
                        upper,
                        lower_closed: true,
                        upper_closed: true,
                    } => Some((lower, upper)),
                    _ => return Err(LoanError::TargetMismatch),
                };
                let (leaves, point_work, row_scratch) = match &prepared {
                    EntryPreparedRows::Binary32(rows) => {
                        let row = rows.get(ordinal).ok_or(LoanError::TargetMismatch)?;
                        if !Rc::ptr_eq(row.entries(), entries) || row.row_ordinal() != ordinal {
                            return Err(LoanError::TargetMismatch);
                        }
                        if !law.admits_entry_row_f32(row, stratum, context)? {
                            return Err(LoanError::TargetMismatch);
                        }
                        if let Some((lower, upper)) = interval {
                            let Some(SincosEndpointPair::Binary32(endpoints)) =
                                records.rows[index].endpoints
                            else {
                                return Err(LoanError::TargetMismatch);
                            };
                            law.certify_entry_interval_f32(
                                row, stratum, lower, upper, endpoints, context, budget,
                            )
                            .map_err(entry_certification_error)?;
                        }
                        (
                            row.leaves().len(),
                            row.point_work()
                                .map_err(|_| LoanError::UnsupportedContract)?,
                            row.point_scratch_slots()
                                .map_err(|_| LoanError::UnsupportedContract)?,
                        )
                    }
                    EntryPreparedRows::Binary64(rows) => {
                        let row = rows.get(ordinal).ok_or(LoanError::TargetMismatch)?;
                        if !Rc::ptr_eq(row.entries(), entries) || row.row_ordinal() != ordinal {
                            return Err(LoanError::TargetMismatch);
                        }
                        if !law.admits_entry_row_f64(row, stratum, context)? {
                            return Err(LoanError::TargetMismatch);
                        }
                        if let Some((lower, upper)) = interval {
                            let Some(SincosEndpointPair::Binary64(endpoints)) =
                                records.rows[index].endpoints
                            else {
                                return Err(LoanError::TargetMismatch);
                            };
                            law.certify_entry_interval_f64(
                                row, stratum, lower, upper, endpoints, context, budget,
                            )
                            .map_err(entry_certification_error)?;
                        }
                        (
                            row.leaves().len(),
                            row.point_work()
                                .map_err(|_| LoanError::UnsupportedContract)?,
                            row.point_scratch_slots()
                                .map_err(|_| LoanError::UnsupportedContract)?,
                        )
                    }
                };
                scratch_slots = scratch_slots.max(row_scratch);
                stages.push(EntryRowStage {
                    leaves,
                    map_calls: if records.rows[index].endpoints.is_some() {
                        1
                    } else {
                        3
                    },
                    point_work,
                });
            }
        }
        let tile_plan = super::stages::plan_entries(
            cells,
            components,
            functions,
            degree,
            critical_rows,
            ready,
            &stages,
            match self.format {
                Format::Binary32 => 4,
                Format::Binary64 => 8,
            },
        )?;
        self.plan = tile_plan.native;
        self.scratch_slots = scratch_slots;
        self.tile = Some(Box::new(EntryTileRequest {
            point,
            records,
            prepared,
            laws,
            operations,
            plan: tile_plan,
        }));
        Ok(self)
    }

    /// Authenticate all point roles and dependency indices before resource planning.
    /// # Errors
    /// Refuses a substituted role, inactive slot, source map or indexed stratum.
    pub(in crate::loan) fn authenticate_point_selections(&self) -> Result<(), LoanError> {
        let expected = if self.operation.interval().is_some() {
            PointRecord::interval(self.dependencies.len())
        } else {
            PointRecord::named(self.dependencies.len())
        };
        if (self.operation.named_point().is_some() || self.operation.interval().is_some())
            && !self
                .point_selections
                .iter()
                .zip(expected)
                .all(|(actual, expected)| actual.matches_selection(&expected) && actual.active == 0)
        {
            return Err(LoanError::TargetMismatch);
        }
        Ok(())
    }

    /// Derive the entire addition from the original fixed capacities.
    /// # Errors
    /// Refuses unrepresentable bytes, elements or allocation counts.
    pub(in crate::loan) fn inventory(&self) -> Result<MemberInventory, LoanError> {
        let core_bytes = Detached::bytes(self.capacity, self.scratch_slots, self.format)?;
        let (elements, records) = NativeRecords::inventory(self.format, self.plan, self.capacity)?;
        let tile_bytes = self
            .tile
            .as_ref()
            .map_or(Ok(0), |tile| tile.retained_bytes())?;
        let bundle_bytes = size_of::<RetainedPayload>()
            .checked_add(size_of::<crate::loan::retained_law::RetainedLawAttachment>())
            .and_then(|n| n.checked_add(records))
            .and_then(|n| {
                n.checked_add(
                    self.mapped
                        .capacity()
                        .checked_mul(size_of::<crate::PublishedNumericalLeaf>())?,
                )
            })
            .and_then(|n| {
                n.checked_add(
                    self.dependencies
                        .capacity()
                        .checked_mul(size_of::<SincosPublishedDependency>())?,
                )
            })
            .and_then(|n| n.checked_add(tile_bytes))
            .ok_or(LoanError::ByteOverflow)?;
        let words = self.capacity.div_ceil(64);
        let allocations = 2
            + 2 * usize::from(words != 0)
            + usize::from(self.capacity != 0)
            + usize::from(self.plan.points != 0)
            + usize::from(self.plan.alternatives != 0)
            + usize::from(self.plan.critical != 0);
        let allocations = allocations
            .checked_add(usize::from(self.mapped.capacity() != 0))
            .and_then(|n| n.checked_add(usize::from(self.dependencies.capacity() != 0)))
            .and_then(|n| n.checked_add(usize::from(self.scratch_slots != 0)))
            .and_then(|n| n.checked_add(self.tile.as_ref().map_or(0, |tile| tile.allocations())))
            .ok_or(LoanError::CountOverflow)?;
        let singleton_initialization = words
            .checked_mul(2)
            .and_then(|n| n.checked_add(self.capacity))
            .and_then(|n| n.checked_add(self.plan.points))
            .and_then(|n| n.checked_add(self.plan.alternatives))
            .and_then(|n| n.checked_add(self.plan.critical))
            .ok_or(LoanError::CountOverflow)?;
        let initialization = self
            .tile
            .as_ref()
            .map_or(singleton_initialization, |tile| tile.plan.initialization);
        Ok(MemberInventory {
            core_bytes,
            bundle_bytes,
            elements,
            allocations,
            initialization,
            edges: 1 + self.tile.as_ref().map_or(0, |tile| tile.laws.len()),
        })
    }
}

/// Detached-only demand and ready words, covered by the Core debit.
#[derive(Debug)]
pub(in crate::loan) struct Detached {
    /// Original selected demand, one bit per tile cell.
    pub(in crate::loan) demand: Vec<u64>,
    /// Authenticated input readiness, one bit per tile cell.
    pub(in crate::loan) ready: Vec<u64>,
    /// Reused native point scratch, never allocated during traversal.
    pub(in crate::loan) scratch: NativeScratch,
}

/// One typed Core-grouped point scratch allocation.
#[derive(Debug)]
pub(in crate::loan) enum NativeScratch {
    /// No checked named point is attached.
    None,
    /// Binary32 leaf and node slots.
    Binary32(Vec<Enclosure<f32>>),
    /// Binary64 leaf and node slots.
    Binary64(Vec<Enclosure<f64>>),
    /// Boxed binary32 phase scratch shares the existing detached shell.
    Phase32(Box<crate::loan::retained_phase::payload::PhaseScratch<f32>>),
    /// Boxed binary64 phase scratch shares the existing detached shell.
    Phase64(Box<crate::loan::retained_phase::payload::PhaseScratch<f64>>),
}

impl<P: Scalar> Retained<P> {
    /// Count all retained sidecar bytes at the exact planned capacities.
    pub(in crate::loan) fn bytes(plan: StagePlan, capacity: usize) -> Result<usize, LoanError> {
        capacity
            .checked_mul(size_of::<CellOutcome>())
            .and_then(|n| n.checked_add(plan.points.checked_mul(size_of::<PointRecord>())?))
            .and_then(|n| {
                n.checked_add(
                    plan.alternatives
                        .checked_mul(size_of::<Option<SincosAlternative<P>>>())?,
                )
            })
            .and_then(|n| n.checked_add(plan.critical.checked_mul(size_of::<CriticalRecord>())?))
            .ok_or(LoanError::ByteOverflow)
    }

    /// Allocate and initialize every reserved record before the general owner is installed.
    /// # Errors
    /// Refuses a failed fixed-capacity allocation.
    pub(in crate::loan) fn new(
        plan: StagePlan,
        capacity: usize,
        guard: &mut Preparation,
        imported_points: Option<Vec<PointRecord>>,
    ) -> Result<Self, LoanError> {
        let mut outcomes = crate::loan::vector(capacity)?;
        if capacity != 0 {
            guard.acquired(false)?;
        }
        outcomes.resize(capacity, CellOutcome::NotRequested);
        let points = if let Some(points) = imported_points {
            if !points.is_empty() && points.len() != plan.points {
                return Err(LoanError::LayoutMismatch);
            }
            points
        } else {
            let mut points = crate::loan::vector(plan.points)?;
            if plan.points != 0 {
                guard.acquired(false)?;
            }
            points.resize(
                plan.points,
                PointRecord {
                    dependency_start: 0,
                    dependency_count: 0,
                    stratum: 0,
                    role: PointRole::Inactive,
                    selected: false,
                    active: 0,
                },
            );
            points
        };
        let mut alternatives = crate::loan::vector(plan.alternatives)?;
        if plan.alternatives != 0 {
            guard.acquired(false)?;
        }
        alternatives.resize(plan.alternatives, None);
        let mut critical = crate::loan::vector(plan.critical)?;
        if plan.critical != 0 {
            guard.acquired(false)?;
        }
        critical.resize(
            plan.critical,
            CriticalRecord {
                row: 0,
                active: false,
                status: SincosCriticalStatus::Excluded,
            },
        );
        Ok(Self {
            outcomes,
            points,
            alternatives,
            critical,
        })
    }
}

impl NativeRecords {
    /// Reserve tile sidecars while leaving request-owned rows and points intact
    /// until all fallible admission preparation has completed.
    /// # Errors
    /// Refuses a failed tile shell or law-vector reservation.
    pub(in crate::loan) fn new_entries(
        tile: &EntryTileRequest,
        plan: StagePlan,
        capacity: usize,
        guard: &mut Preparation,
    ) -> Result<Self, LoanError> {
        let count = tile
            .laws
            .len()
            .checked_add(1)
            .ok_or(LoanError::CountOverflow)?;
        let laws = crate::loan::vector(count)?;
        guard.acquired(false)?;
        let operations = crate::loan::vector(count)?;
        guard.acquired(false)?;
        let records = EntryTileRecords {
            entries: Rc::clone(&tile.records.entries),
            rows: Vec::new(),
            dependencies: Vec::new(),
            points: Vec::new(),
        };
        match &tile.prepared {
            EntryPreparedRows::Binary32(_) => {
                let native = Retained::<f32>::new(plan, capacity, guard, Some(Vec::new()))?;
                let record = Box::new(EntryTileRetained {
                    native,
                    point: Rc::clone(&tile.point),
                    records,
                    prepared: Vec::new(),
                    laws,
                    operations,
                });
                guard.acquired(false)?;
                Ok(Self::Entry32(record))
            }
            EntryPreparedRows::Binary64(_) => {
                let native = Retained::<f64>::new(plan, capacity, guard, Some(Vec::new()))?;
                let record = Box::new(EntryTileRetained {
                    native,
                    point: Rc::clone(&tile.point),
                    records,
                    prepared: Vec::new(),
                    laws,
                    operations,
                });
                guard.acquired(false)?;
                Ok(Self::Entry64(record))
            }
        }
    }
    /// Count the alternative scalar elements and complete retained record storage.
    pub(in crate::loan) fn inventory(
        format: Format,
        plan: StagePlan,
        capacity: usize,
    ) -> Result<(usize, usize), LoanError> {
        let elements = plan
            .alternatives
            .checked_mul(6)
            .ok_or(LoanError::CountOverflow)?;
        let bytes = match format {
            Format::Binary32 => Retained::<f32>::bytes(plan, capacity)?,
            Format::Binary64 => Retained::<f64>::bytes(plan, capacity)?,
        };
        Ok((elements, bytes))
    }

    /// Allocate the selected scalar partition without a dynamic alternative list.
    /// # Errors
    /// Refuses a failed fixed-capacity allocation.
    pub(in crate::loan) fn new(
        format: Format,
        plan: StagePlan,
        capacity: usize,
        guard: &mut Preparation,
    ) -> Result<Self, LoanError> {
        match format {
            Format::Binary32 => Ok(Self::Binary32(Retained::new(plan, capacity, guard, None)?)),
            Format::Binary64 => Ok(Self::Binary64(Retained::new(plan, capacity, guard, None)?)),
        }
    }
}

impl Detached {
    /// Two independent complete mask-word backings.
    pub(in crate::loan) fn bytes(
        capacity: usize,
        scratch: usize,
        format: Format,
    ) -> Result<usize, LoanError> {
        let scalar = match format {
            Format::Binary32 => size_of::<Enclosure<f32>>(),
            Format::Binary64 => size_of::<Enclosure<f64>>(),
        };
        capacity
            .div_ceil(64)
            .checked_mul(16)
            .and_then(|n| n.checked_add(scratch.checked_mul(scalar)?))
            .ok_or(LoanError::ByteOverflow)
    }

    /// Initialize both member words without another demand traversal.
    /// # Errors
    /// Refuses a failed fixed-capacity allocation.
    pub(in crate::loan) fn new(
        capacity: usize,
        scratch_slots: usize,
        format: Format,
        guard: &mut Preparation,
    ) -> Result<Self, LoanError> {
        let words = capacity.div_ceil(64);
        let mut demand = crate::loan::vector(words)?;
        if words != 0 {
            guard.acquired(false)?;
        }
        demand.resize(words, 0);
        let mut ready = crate::loan::vector(words)?;
        if words != 0 {
            guard.acquired(false)?;
        }
        ready.resize(words, 0);
        let scratch = match (format, scratch_slots) {
            (_, 0) => NativeScratch::None,
            (Format::Binary32, _) => NativeScratch::Binary32(point_scratch(scratch_slots, guard)?),
            (Format::Binary64, _) => NativeScratch::Binary64(point_scratch(scratch_slots, guard)?),
        };
        Ok(Self {
            demand,
            ready,
            scratch,
        })
    }
}

/// Reserve and initialize a reusable native enclosure span once at admission.
fn point_scratch<P: Scalar>(
    slots: usize,
    guard: &mut Preparation,
) -> Result<Vec<Enclosure<P>>, LoanError> {
    let scratch = crate::loan::vector(slots)?;
    if slots != 0 {
        guard.acquired(false)?;
    }
    Ok(scratch)
}
