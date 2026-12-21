// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded later strata consume original fixed impedance evidence and preserve every point.

mod access;
mod admission;
mod execution;
mod failure;
mod statistics;
pub use statistics::{
    LcDrivenStatistics, LcDrivenStatisticsAbsence, LcDrivenStatisticsDeclaration,
};

use super::LcSpectralBatch;
use crate::{
    AxisPhasePlan, AxisPhaseValueDeclaration, LcImpedancePublication, PhasorSolvePublication,
    PhasorSolvePublicationDeclaration, PublishedAxisPhase, PublishedAxisPhaseValue,
    PublishedLcImpedance, PublishedPhasorSolve,
};
pub use failure::LcDrivenError;
use nrz_bindings::{AxisPhaseImpedance, AxisPhaseOutcome, readings::algebra::limits::BudgetUsage};
use nrz_scalar::Scalar;

/// One complete original fixed-impedance row, declared before any numerical stratum.
#[derive(Debug)]
pub struct LcDrivenPoint<P: Scalar> {
    /// Stable caller identity, matched in order to the autonomous point table.
    point: u64,
    /// Complete original current value and companion slots, including unavailable rows.
    current: Option<CurrentRoute<P>>,
    /// Both exact phase alternatives share the original certified pi region.
    phase: Option<AxisPhasePlan<P>>,
    /// One selected value and companion group shared by the two exact branches.
    phase_value: Option<AxisPhaseValueDeclaration<P>>,
    /// Original question is authenticated against the actual current equation's impedance.
    impedance: Option<AxisPhaseImpedance>,
    /// One declared attempt; no implicit refinement or replacement certificate is permitted.
    enclosure: Option<nrz_bindings::readings::algebra::decision::RationalEnclosure>,
}

/// A checked producer edge is attached only after its original impedance publishes.
#[derive(Debug)]
enum CurrentRoute<P: Scalar> {
    /// Fixed source already has a live complete publication declaration.
    Attached(PhasorSolvePublication<P>),
    /// Original-expression impedance and current are attached in later strata.
    Declared {
        /// Checked original producer with the explicit L/C point.
        impedance: LcImpedancePublication<P>,
        /// Complete future current equation and output inventory.
        current: PhasorSolvePublicationDeclaration<P>,
    },
}

/// Historical node state; reading a successful value still revalidates its complete closure.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcDrivenStatus {
    /// The declared stratum has not run.
    Pending,
    /// This point declares no output in the selected driven stratum.
    NotRequested,
    /// The node completed; this is not a current-version lease.
    Successful,
    /// Proved zero impedance makes current unavailable, never zero.
    DomainUnavailable,
    /// Phase is undefined at proved zero.
    Undefined,
    /// The original enclosure crosses zero; no branch was chosen.
    Undecided,
    /// Original source, symbol or companion authentication refused.
    BindingRefused,
    /// Numerical separation, arithmetic or solve verification refused.
    NumericallyFailed,
    /// The common caller allowance or an applicable child capacity refused.
    ResourceRefused,
    /// A required decision or earlier common resource refusal prevented execution.
    Blocked,
}

/// The finite declared order; current and phase never execute within decision selection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcDrivenStratum {
    /// Existing source-free coefficients and shared autonomous roots.
    Invariant,
    /// Original written impedance, produced once from the retained root.
    Impedance,
    /// Original fixed-impedance sign questions, one attempt per point.
    Decision,
    /// Selected original physical current publications.
    Current,
    /// Selected phase enclosures, still external live attachments.
    Phase,
}

impl LcDrivenStratum {
    /// Stable declared order, independent of the number or outcome of point rows.
    const fn index(self) -> usize {
        match self {
            Self::Invariant => 0,
            Self::Impedance => 1,
            Self::Decision => 2,
            Self::Current => 3,
            Self::Phase => 4,
        }
    }
}

/// Explicit ceilings for the new continuation table, excluding shared child owners.
#[derive(Clone, Copy, Debug)]
pub struct LcDrivenLimits {
    /// Maximum stable point count, including all unavailable rows.
    pub points: usize,
    /// Maximum fixed owner and actual row-vector capacity in bytes.
    pub table_bytes: u64,
}

/// New table storage only; shared exact declarations and child allocations are excluded.
#[derive(Clone, Copy, Debug)]
pub struct LcDrivenInventory {
    /// Fixed owner plus admitted point, status and result slots.
    pub logical_payload_bytes: u64,
    /// Fixed owner plus actual vector capacity, excluding allocator overhead.
    pub observed_capacity_bytes: u64,
    /// Complete predeclared point count, including unavailable outputs.
    pub points: usize,
}

/// A finite continuation schedule attached to one original autonomous scheduler.
///
/// This increment consumes already admitted fixed impedance blocks. It does not compute
/// them from L/C, compose shared-voltage covariance, or publish phase values by symbol.
/// Those boundaries are independent of the explicit zero and undecided continuations.
#[derive(Debug)]
pub struct LcDrivenContinuations<P: Scalar> {
    /// Existing autonomous owner is retained once, without copied evaluations.
    invariants: LcSpectralBatch<P>,
    /// Stable slots include every declared outcome and complete current publication.
    rows: Vec<Row<P>>,
    /// Next declared stratum; five means the one finite attempt is complete.
    next: usize,
    /// A resource refusal blocks the remaining attempt without refreshing any ledger.
    stopped: bool,
    /// Historical complete caller receipts, including attempted failures.
    usage: [Option<[BudgetUsage; 2]>; 5],
    /// Only this new fixed owner and row allocation; not a whole-attempt memory claim.
    inventory: LcDrivenInventory,
}

/// Complete fixed outcome slots for one original declared point.
#[derive(Debug)]
struct Row<P: Scalar> {
    /// All inputs, alternatives and output slots were declared before execution.
    plan: LcDrivenPoint<P>,
    /// Impedance, decision, current and phase status, respectively.
    status: [LcDrivenStatus; 4],
    /// Original impedance group, when this row declared its producer.
    impedance: Option<PublishedLcImpedance<P>>,
    /// Complete live current declaration attached after the impedance stratum.
    attached_current: Option<PhasorSolvePublication<P>>,
    /// Archived exact outcome; no numerical authority follows from inspecting it.
    verdict: Option<AxisPhaseOutcome>,
    /// Original live attachment is revalidated before each later continuation.
    selection: Option<PublishedAxisPhase<P>>,
    /// Atomically imported selected phase value, absent for undefined or undecided outcomes.
    phase_value: Option<PublishedAxisPhaseValue<P>>,
    /// Complete current group exists only after successful atomic publication.
    current: Option<PublishedPhasorSolve<P>>,
    /// Original typed failures, never numerical placeholders.
    failure: [Option<LcDrivenError>; 4],
}

/// New scheduler work has one caller location and never creates a child ledger.
const AT: nrz_bindings::readings::algebra::Location =
    nrz_bindings::readings::algebra::Location::new("LC driven continuations");
