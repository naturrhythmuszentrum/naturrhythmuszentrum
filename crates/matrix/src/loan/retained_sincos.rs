// SPDX-License-Identifier: AGPL-3.0-only
//! One immutable checked sine/cosine graph is held by separately funded uses.

mod admission;
mod operation;
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "masked execution reads the admitted records")
)]
pub(in crate::loan) mod payload;
mod retention;
mod stages;
#[cfg(test)]
mod tests;

use super::{
    LoanError,
    registry::{CleanupReceipt, Token},
};
use crate::{
    NumericalInputEnvelope, PreparedTrigAllocation, PreparedTrigFailure, PublishedNumericalLeaf,
    TrigSourceRow, ValueBinding,
};
use nrz_bindings::readings::algebra::{CriticalRows, WaveformSupport};
use nrz_bindings::{CheckedDeclarations, CheckedNumericalInputSources, LcWaveformBinding};
use nrz_scalar::{
    ArithmeticContext, Scalar, SincosCriticalGuard, SincosFailure, SincosInputStratum, SincosOutput,
};
use std::rc::Rc;

pub use operation::PreparedSincosOperation;

/// The first allocated schedule covers 2*12+1 quarter-turn quadrants.
const CRITICAL_ROWS: usize = 25;

/// A finite caller request selects one binary format without supplying a program or proof.
#[derive(Debug)]
pub enum SincosPreparationSpec<'a> {
    /// Binary32 source rows and independently requested component widths.
    Binary32 {
        /// Ordered goals for the finite Pi search.
        pi_goals: &'a [f32],
        /// Source rows in their original order.
        domains: &'a [TrigSourceRow<f32>],
        /// Caller degree ceiling, at most twelve.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f32>,
        /// Optional cosine width target.
        cosine_target: Option<f32>,
    },
    /// Binary64 source rows and independently requested component widths.
    Binary64 {
        /// Ordered goals for the finite Pi search.
        pi_goals: &'a [f64],
        /// Source rows in their original order.
        domains: &'a [TrigSourceRow<f64>],
        /// Caller degree ceiling, at most twelve.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f64>,
        /// Optional cosine width target.
        cosine_target: Option<f64>,
    },
    /// One checked live composite point in binary32.
    Composite32 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f32],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Selected live leaves in the same order.
        selections: &'a [ValueBinding<f32>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f32>,
        /// Optional cosine width target.
        cosine_target: Option<f32>,
    },
    /// One checked live composite point in binary64.
    Composite64 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f64],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Selected live leaves in the same order.
        selections: &'a [ValueBinding<f64>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f64>,
        /// Optional cosine width target.
        cosine_target: Option<f64>,
    },
    /// One checked published-source tile envelope in binary32.
    Published32 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f32],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Uniform physical and pointwise leaf envelopes supplied by the request.
        envelopes: &'a [NumericalInputEnvelope<f32>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f32>,
        /// Optional cosine width target.
        cosine_target: Option<f32>,
    },
    /// One checked published-source tile envelope in binary64.
    Published64 {
        /// Ordered goals for finite Pi selection.
        pi_goals: &'a [f64],
        /// Checked original map definition and source correspondence.
        semantic: Rc<CheckedNumericalInputSources>,
        /// Ordered original leaf bindings.
        bindings: &'a [LcWaveformBinding],
        /// Uniform physical and pointwise leaf envelopes supplied by the request.
        envelopes: &'a [NumericalInputEnvelope<f64>],
        /// Caller degree ceiling.
        max_degree: usize,
        /// Optional sine width target.
        sine_target: Option<f64>,
        /// Optional cosine width target.
        cosine_target: Option<f64>,
    },
}

/// Preparation and managed ownership refusals retain their typed causes.
#[derive(Debug, thiserror::Error)]
pub enum RetainedSincosError {
    /// Original or kind correspondence refused.
    #[error(transparent)]
    Lowering(#[from] nrz_bindings::TrigLoweringError),
    /// Native selection or its finite Pi ledger refused.
    #[error(transparent)]
    Native(#[from] SincosFailure),
    /// Checked original, support or exact width replay refused.
    #[error(transparent)]
    Prepared(#[from] PreparedTrigFailure),
    /// Managed owner or funded-use admission refused.
    #[error(transparent)]
    Ownership(#[from] LoanError),
    /// Exact guard import or its caller ledger refused.
    #[error("retained sine and cosine exact resources: {0}")]
    Exact(#[from] nrz_bindings::readings::algebra::Fault),
    /// The shared native input importer refused a critical bound.
    #[error(transparent)]
    Input(#[from] crate::NumericalInputFailure),
}

/// One fixed-format native program with its original and exact width evidence.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "both fixed native records are similarly sized; boxing would allocate before managed preflight"
)]
enum NativeLaw {
    /// Binary32 selected native schedule.
    Binary32(PreparedTrigAllocation<f32>),
    /// Binary64 selected native schedule.
    Binary64(PreparedTrigAllocation<f64>),
}

impl NativeLaw {
    /// The exact graph held by both original lowerings.
    const fn graph(&self) -> &Rc<CheckedDeclarations> {
        match self {
            Self::Binary32(law) => law.retained_graph(),
            Self::Binary64(law) => law.retained_graph(),
        }
    }

    /// Direct checked-width heap allowance, without inline headers.
    fn evidence_bytes(&self) -> u64 {
        match self {
            Self::Binary32(law) => law
                .retained_evidence_bytes()
                .saturating_add(law.retained_map_backing_bytes()),
            Self::Binary64(law) => law
                .retained_evidence_bytes()
                .saturating_add(law.retained_map_backing_bytes()),
        }
    }

    /// Original argument, schedule and requested component bits remain immutable.
    const fn seal(&self) -> Seal {
        match self {
            Self::Binary32(law) => Seal::of(law, 32),
            Self::Binary64(law) => Seal::of(law, 64),
        }
    }

    /// Authenticate this member's closed published-source form before reservation.
    #[expect(
        clippy::too_many_arguments,
        reason = "the preflight borrows the common admission inventory and its owned selections"
    )]
    fn preflight_published(
        &self,
        inventory: &nrz_bindings::ManagedInventory,
        sources: &[super::lifecycle::publication::closure::ExternalSource],
        uses: &[super::GeneralInputUse],
        selections: &[super::lifecycle::publication::closure::ExternalPinSelection],
        mapped: &[PublishedNumericalLeaf],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        match self {
            Self::Binary32(law) => law.preflight_published(
                inventory, sources, uses, selections, mapped, account, budget,
            ),
            Self::Binary64(law) => law.preflight_published(
                inventory, sources, uses, selections, mapped, account, budget,
            ),
        }
    }

    /// Only a published map needs its incidence inventory before the native plan.
    const fn has_published_map(&self) -> bool {
        match self {
            Self::Binary32(law) => law.has_published_map(),
            Self::Binary64(law) => law.has_published_map(),
        }
    }
}

/// Fixed native guard capacity paired with the checked critical-row order.
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "the bounded inline arrays share one owner preflight without another allocation"
)]
enum NativeGuards {
    /// Binary32 outward imports.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "masked traversal follows this owner slice")
    )]
    Binary32([Option<SincosCriticalGuard<f32>>; CRITICAL_ROWS]),
    /// Binary64 outward imports.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "masked traversal follows this owner slice")
    )]
    Binary64([Option<SincosCriticalGuard<f64>>; CRITICAL_ROWS]),
}

/// The checked graph and conditional rows have the same lifetime as the native program.
#[derive(Debug)]
struct FrozenLaw {
    /// Original correspondence and the identical native candidate.
    native: NativeLaw,
    /// Exact conditional support checked against the original graph.
    support: WaveformSupport,
    /// Complete bounded critical-row inventory for that support.
    critical: CriticalRows,
    /// Guard bounds imported outward through the shared native input importer.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "masked traversal follows this owner slice")
    )]
    guards: NativeGuards,
    /// Immutable original and program metadata compared at each use.
    seal: Seal,
}

/// One shared owner header; a use never gains mutable access to the graph.
#[derive(Debug)]
pub(in crate::loan) struct PreparedSincosOwner {
    /// Filled only after complete managed admission.
    payload: Option<FrozenLaw>,
    /// Original heap, account and nonwrapping owner identity.
    identity: super::retained_expm1::LawIdentity,
    /// Direct retained support and checker heap allowance.
    evidence: usize,
    /// Unique owner debit and expiration identity.
    token: Token,
    /// Prepaid destruction entitlement.
    cleanup: CleanupReceipt,
}

/// Each use has one separately charged header and one strong owner edge.
#[derive(Debug)]
pub(in crate::loan) struct PreparedSincosUseRecord {
    /// Filled after both headers are allocated.
    owner: Option<Rc<PreparedSincosOwner>>,
    /// Exact owner, use and numerical seal.
    binding: Binding,
    /// Unique use debit and expiration identity.
    token: Token,
    /// Prepaid header and edge release entitlement.
    cleanup: CleanupReceipt,
}

/// Noncloneable funded use of one frozen original sine/cosine program.
#[derive(Debug)]
pub struct RetainedSincos {
    /// No owner pointer or weak upgrade escapes this module.
    record: Rc<PreparedSincosUseRecord>,
}

impl RetainedSincos {
    /// Authenticate the funded use against the admitting account.
    /// # Errors
    /// Refuses a stale use or a foreign account.
    pub(in crate::loan) fn authenticate_account(
        &self,
        account: &crate::ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.authenticate(self.owner()?.identity.account)
    }

    /// Degree, selected function count and complete checked critical-row count.
    pub(in crate::loan) fn stage_shape(&self) -> Result<(usize, usize, usize), LoanError> {
        let frozen = self.frozen()?;
        let (degree, functions) = match &frozen.native {
            NativeLaw::Binary32(law) => {
                let (sine, cosine) = law
                    .program()
                    .component_targets()
                    .ok_or(LoanError::WrongLoan)?;
                (
                    law.program().degree(),
                    usize::from(sine.is_some()) + usize::from(cosine.is_some()),
                )
            }
            NativeLaw::Binary64(law) => {
                let (sine, cosine) = law
                    .program()
                    .component_targets()
                    .ok_or(LoanError::WrongLoan)?;
                (
                    law.program().degree(),
                    usize::from(sine.is_some()) + usize::from(cosine.is_some()),
                )
            }
        };
        Ok((degree, functions, frozen.critical.rows().len()))
    }

    /// Authenticate the exact published numerical input bound to this funded law use.
    /// # Errors
    /// Refuses a live or absent map, changed source, companion or account.
    #[expect(
        clippy::too_many_arguments,
        reason = "the preflight borrows the common admission inventory and its owned selections"
    )]
    pub(in crate::loan) fn preflight_published(
        &self,
        inventory: &nrz_bindings::ManagedInventory,
        sources: &[super::lifecycle::publication::closure::ExternalSource],
        uses: &[super::GeneralInputUse],
        selections: &[super::lifecycle::publication::closure::ExternalPinSelection],
        mapped: &[PublishedNumericalLeaf],
        account: u64,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        self.frozen()?.native.preflight_published(
            inventory, sources, uses, selections, mapped, account, budget,
        )
    }

    /// Whether this funded law seals a published source map.
    pub(in crate::loan) fn has_published_map(&self) -> Result<bool, LoanError> {
        Ok(self.frozen()?.native.has_published_map())
    }

    /// The exact owner associated with this funded use.
    fn owner(&self) -> Result<&PreparedSincosOwner, LoanError> {
        self.record.owner.as_deref().ok_or(LoanError::WrongLoan)
    }

    /// The fully paired immutable checked evidence.
    fn frozen(&self) -> Result<&FrozenLaw, LoanError> {
        self.owner()?.payload.as_ref().ok_or(LoanError::WrongLoan)
    }

    /// Evaluate one retained binary32 source row through this funded use.
    /// # Errors
    /// Refuses a foreign format, row, source value or native environment.
    pub fn evaluate_f32(
        &self,
        row: usize,
        value: f32,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f32>, PreparedTrigFailure> {
        let frozen = self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?;
        let NativeLaw::Binary32(law) = &frozen.native else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply(
            law.retained_graph(),
            law.original_argument(),
            row,
            value,
            context,
        )
    }

    /// Evaluate one retained binary64 source row through this funded use.
    /// # Errors
    /// Refuses a foreign format, row, source value or native environment.
    pub fn evaluate_f64(
        &self,
        row: usize,
        value: f64,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<f64>, PreparedTrigFailure> {
        let frozen = self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?;
        let NativeLaw::Binary64(law) = &frozen.native else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply(
            law.retained_graph(),
            law.original_argument(),
            row,
            value,
            context,
        )
    }

    /// Evaluate the retained binary32 composite after checking every live source.
    /// # Errors
    /// Refuses a foreign format, changed reading, failed guard or exhausted caller ledger.
    pub fn evaluate_composite_f32(
        &self,
        heap: &crate::Heap,
        context: &ArithmeticContext,
        account: &mut super::ExecutionAccount,
    ) -> Result<SincosOutput<f32>, PreparedTrigFailure> {
        account.authenticate(self.owner()?.identity.account)?;
        Attachment::prepare_validation(self, Binding::of(self)?, heap, &mut account.ledger)?;
        let NativeLaw::Binary32(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_mapped(heap, context, &mut account.ledger)
    }

    /// Evaluate the retained binary64 composite after checking every live source.
    /// # Errors
    /// Refuses a foreign format, changed reading, failed guard or exhausted caller ledger.
    pub fn evaluate_composite_f64(
        &self,
        heap: &crate::Heap,
        context: &ArithmeticContext,
        account: &mut super::ExecutionAccount,
    ) -> Result<SincosOutput<f64>, PreparedTrigFailure> {
        account.authenticate(self.owner()?.identity.account)?;
        Attachment::prepare_validation(self, Binding::of(self)?, heap, &mut account.ledger)?;
        let NativeLaw::Binary64(law) = &self
            .frozen()
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?
            .native
        else {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        };
        law.apply_mapped(heap, context, &mut account.ledger)
    }

    /// The original format without graph or program access.
    /// # Errors
    /// Refuses an incomplete private shell.
    pub fn format(&self) -> Result<u8, LoanError> {
        Ok(self.frozen()?.seal.format)
    }
}

/// Private numerical and original specialization bound to an exact funded use.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Seal {
    /// First schedule's format identity.
    format: u8,
    /// Frozen degree.
    degree: usize,
    /// Scalar schedule and arithmetic revisions.
    revisions: [u32; 2],
    /// Number of original source rows.
    rows: usize,
}

impl Seal {
    /// Capture only immutable metadata from the actual checked candidate.
    const fn of<P: Scalar + 'static>(law: &PreparedTrigAllocation<P>, format: u8) -> Self {
        Self {
            format,
            degree: law.program().degree(),
            revisions: [
                law.program().schedule_revision(),
                law.program().arithmetic_revision(),
            ],
            rows: law.program().stratum_count(),
        }
    }
}

/// Original owner and unique use identity, never inferred from equal values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(in crate::loan) struct Binding {
    /// Heap/account/owner identity.
    identity: super::retained_expm1::LawIdentity,
    /// Unique funded use identity.
    use_identity: u64,
    /// Frozen numerical specialization.
    seal: Seal,
}

impl Binding {
    /// Authenticate one use's current private pairing.
    pub(in crate::loan) fn of(law: &RetainedSincos) -> Result<Self, LoanError> {
        Ok(Self {
            identity: law.owner()?.identity,
            use_identity: law.record.token.key,
            seal: law.frozen()?.seal,
        })
    }
}

/// Private application attachment owns exactly one already funded use.
#[derive(Debug)]
pub(in crate::loan) struct Attachment {
    /// The original use and its owner edge survive a later application.
    law: RetainedSincos,
}

impl Attachment {
    /// Prepay and authenticate the use before any application allocation.
    pub(in crate::loan) fn prepare_validation(
        law: &RetainedSincos,
        binding: Binding,
        heap: &crate::Heap,
        budget: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        super::charge(budget, 2 * Self::WORK)?;
        if Binding::of(law)? != binding {
            return Err(LoanError::WrongLoan);
        }
        retention::authenticate(heap, law)
    }

    /// Transfer the separately funded use without adding another owner edge.
    pub(in crate::loan) const fn prepared(law: RetainedSincos) -> Self {
        Self { law }
    }

    /// Match the exact original owner and use seal.
    pub(in crate::loan) fn validate_binding(&self, binding: Binding) -> Result<(), LoanError> {
        if Binding::of(&self.law)? != binding {
            return Err(LoanError::WrongLoan);
        }
        Ok(())
    }

    /// Validate the immutable use without a new funded edge.
    pub(in crate::loan) fn validate(&self) -> Result<(), LoanError> {
        self.validate_binding(self.law.record.binding)
    }

    /// Check both current debit witnesses.
    pub(in crate::loan) fn validate_current(&self, heap: &crate::Heap) -> Result<(), LoanError> {
        retention::authenticate(heap, &self.law)
    }

    /// Diagnostic owner identity without a mutable owner or graph accessor.
    pub(in crate::loan) fn owner_identity(&self) -> u64 {
        self.law.record.binding.identity.owner
    }

    /// One owner validation and two debit/index inspections.
    pub(in crate::loan) const WORK: usize = 3;
}

/// Derive the admitted scalar search strata from checked source rows, never a caller program.
fn strata<P: Scalar>(
    domains: &[TrigSourceRow<P>],
) -> Result<([SincosInputStratum<P>; 16], usize), SincosFailure> {
    if domains.is_empty() || domains.len() > 16 {
        return Err(SincosFailure::ScheduleLimit);
    }
    let mut result = [SincosInputStratum {
        magnitude: P::ZERO,
        diameter: P::ZERO,
    }; 16];
    for (index, domain) in domains.iter().enumerate() {
        let stratum = match domain {
            TrigSourceRow::Represented(interval) => {
                let lower = interval.lower.abs();
                let upper = interval.upper.abs();
                SincosInputStratum {
                    magnitude: if lower > upper { lower } else { upper },
                    diameter: P::ZERO,
                }
            }
            TrigSourceRow::ImportedPoint { enclosure, .. } => SincosInputStratum {
                magnitude: enclosure.abs().upper().get(),
                diameter: (enclosure.upper().get() - enclosure.lower().get()).next_up(),
            },
        };
        result[index] = stratum;
    }
    Ok((result, domains.len()))
}

/// Reuse the heap's nonwrapping identity allocator.
fn identity() -> Result<u64, LoanError> {
    Ok(crate::heap::identity::identity()?)
}
