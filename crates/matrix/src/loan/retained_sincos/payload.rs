// SPDX-License-Identifier: AGPL-3.0-only
//! Flat, admitted native records for one masked sine/cosine result.

use super::{PreparedSincosOperation, RetainedSincos, stages::StagePlan};
use crate::{
    loan::{LoanError, preparation::Preparation},
    storage::Format,
};
use nrz_scalar::{Enclosure, Scalar, SincosAlternative, SincosCriticalStatus, SincosFailure};

/// One checked published value/error dependency of the named point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SincosPublishedDependency {
    /// External use and channel for the witness leaf's value.
    pub(crate) value: crate::loan::ExternalPinSelection,
    /// External use and channel for the witness leaf's numerical error.
    pub(crate) error: crate::loan::ExternalPinSelection,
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
    /// Binary32 sidecars.
    Binary32(Retained<f32>),
    /// Binary64 sidecars.
    Binary64(Retained<f64>),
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
    /// The one additional retained law-use edge; the original Rc moves in.
    pub(in crate::loan) edges: usize,
    /// Fixed initialization visits not already charged by general channel construction.
    pub(in crate::loan) initialization: usize,
}

impl MemberRequest {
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
            .ok_or(LoanError::CountOverflow)?;
        let initialization = words
            .checked_mul(2)
            .and_then(|n| n.checked_add(self.capacity))
            .and_then(|n| n.checked_add(self.plan.points))
            .and_then(|n| n.checked_add(self.plan.alternatives))
            .and_then(|n| n.checked_add(self.plan.critical))
            .ok_or(LoanError::CountOverflow)?;
        Ok(MemberInventory {
            core_bytes,
            bundle_bytes,
            elements,
            allocations,
            edges: 1,
            initialization,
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
    ) -> Result<Self, LoanError> {
        let mut outcomes = crate::loan::vector(capacity)?;
        if capacity != 0 {
            guard.acquired(false)?;
        }
        outcomes.resize(capacity, CellOutcome::NotRequested);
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
            Format::Binary32 => Ok(Self::Binary32(Retained::new(plan, capacity, guard)?)),
            Format::Binary64 => Ok(Self::Binary64(Retained::new(plan, capacity, guard)?)),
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
