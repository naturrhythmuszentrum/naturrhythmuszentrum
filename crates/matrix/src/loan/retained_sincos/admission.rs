// SPDX-License-Identifier: AGPL-3.0-only
//! Complete owner/use preflight precedes any managed sine/cosine installation.

use super::{
    FrozenLaw, NativeGuards, NativeLaw, PreparedSincosOwner, PreparedSincosUseRecord,
    RetainedSincos, RetainedSincosError, Seal, SincosPreparationSpec, strata,
};
use crate::{
    Heap, PreparedNumericalInput, PreparedTrigAllocation,
    heap::resources::{ResourcePermit, ResourcePlan, ResourcePolicy, add},
    loan::{
        ExecutionAccount, LoanError, charge,
        preparation::Preparation,
        rc_bytes,
        registry::{AllocationKind, CleanupReceipt, Debit, DebitOwner, Token},
    },
};
use nrz_bindings::readings::algebra::{
    CriticalRows, Location, WaveformSupport, limits::BudgetKind,
};
use nrz_bindings::{
    Budget, CheckedDeclarations, CheckedExpression, CheckedTrigLowering, TrigApplication,
    TrigBuiltin,
};
use nrz_scalar::{
    ArithmeticContext, PiBudget, Scalar, SincosCriticalGuard, SincosFailure, SincosInputStratum,
    SincosProgram,
};
use std::{mem::size_of, rc::Rc};

/// Resource location for the private retained owner.
const AT: Location = Location::new("retained sine cosine owner admission");

/// One or two vacant slots and a complete common resource permit.
pub(super) struct Plan {
    /// Exact preselected debit destinations.
    slots: [usize; 2],
    /// Required debit backing capacity.
    capacity: usize,
    /// Prechecked mutation successor.
    revision: u64,
    /// Scope/account/epoch resource permit.
    permit: ResourcePermit,
    /// Prepaid acquired-prefix cleanup entitlement.
    cleanup: CleanupReceipt,
}

impl Plan {
    /// Admit the owner plus first use or one further use without an occupancy Work tariff.
    pub(super) fn new(
        heap: &Heap,
        account: u64,
        evidence: Option<usize>,
        receipt: u64,
        budget: &mut Budget,
    ) -> Result<Self, LoanError> {
        let count = 1 + usize::from(evidence.is_some());
        // D=count, A=count+one possible table replacement, F=one owner edge.
        let allocation_bound = count + 1;
        let edge_bound = 1;
        charge(budget, 1 + count + allocation_bound + edge_bound)?;
        let slots = heap.loans.vacant_inventory::<2>(count)?;
        let capacity = add(slots[count - 1], 1)?.max(heap.loans.debits.capacity());
        heap.limits.check_inventory_records(capacity)?;
        let (growth, old) =
            crate::loan::lifecycle::admission::growth(&heap.loans.debits, capacity)?;
        let owner =
            evidence.map_or(Ok(0), |bytes| add(rc_bytes::<PreparedSincosOwner>(), bytes))?;
        let retained = add(add(owner, rc_bytes::<PreparedSincosUseRecord>())?, growth)?;
        let scratch = old.checked_mul(2).ok_or(LoanError::ByteOverflow)?;
        let staged = add(retained, scratch)?;
        let revision = heap.loans.next_revision()?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(staged).map_err(|_| LoanError::ByteOverflow)?,
            AT,
        )?;
        let mut permit = heap.preflight_resources(
            ResourcePlan {
                retained,
                scratch,
                ..ResourcePlan::default()
            },
            ResourcePolicy::from_budget(budget),
        )?;
        permit.account = Some(account);
        let cleanup = CleanupReceipt {
            identity: receipt,
            allocations: count + usize::from(growth != 0),
            records: count,
            edges: 1,
        };
        charge(budget, count + allocation_bound + edge_bound)?;
        Ok(Self {
            slots,
            capacity,
            revision,
            permit,
            cleanup,
        })
    }

    /// Validate one permit before table growth or shell allocation.
    pub(super) fn allocate(
        self,
        heap: &mut Heap,
        account: u64,
    ) -> Result<(Preparation, [usize; 2], u64), LoanError> {
        self.permit.storage(heap.storage.epoch())?;
        if self.permit.scope != heap.scope || self.permit.account != Some(account) {
            return Err(LoanError::ForeignOwner);
        }
        let mut guard = Preparation::new(self.cleanup);
        crate::loan::lifecycle::admission::grow_tracked(
            &mut heap.loans.debits,
            self.capacity,
            &mut guard,
        )?;
        Ok((guard, self.slots, self.revision))
    }
}

/// Empty shells remain private until their graph, evidence and edge are paired.
struct Shells {
    /// Shared owner shell.
    owner: Rc<PreparedSincosOwner>,
    /// First separately funded use shell.
    use_record: Rc<PreparedSincosUseRecord>,
    /// Checked installation revision.
    revision: u64,
}

/// Conservative direct rational allowance used by the CAS trigonometric checkers.
fn rational_bytes(value: &nrz_bindings::Rational) -> u64 {
    let (n, d) = value.component_bits();
    n.div_ceil(8)
        .saturating_add(d.div_ceil(8))
        .saturating_mul(4)
        .saturating_add(128)
}

/// Account for only the moved support's direct vector and rational storage.
fn support_heap_bytes(support: &WaveformSupport) -> u64 {
    let backing = u64::try_from(support.intervals.capacity())
        .unwrap_or(u64::MAX)
        .saturating_mul(size_of::<nrz_bindings::readings::algebra::SupportInterval>() as u64)
        .saturating_add(
            u64::try_from(support.sine.capacity())
                .unwrap_or(u64::MAX)
                .saturating_mul(
                    size_of::<nrz_bindings::readings::algebra::CriticalIndexRange>() as u64,
                ),
        )
        .saturating_add(
            u64::try_from(support.cosine.capacity())
                .unwrap_or(u64::MAX)
                .saturating_mul(
                    size_of::<nrz_bindings::readings::algebra::CriticalIndexRange>() as u64,
                ),
        );
    let intervals = support.intervals.iter().fold(backing, |sum, interval| {
        sum.saturating_add(rational_bytes(&interval.lower))
            .saturating_add(rational_bytes(&interval.upper))
    });
    let covers = support
        .sine
        .iter()
        .chain(&support.cosine)
        .fold(intervals, |sum, cover| {
            sum.saturating_add(rational_bytes(&cover.first))
                .saturating_add(rational_bytes(&cover.last))
        });
    [
        &support.pi.sums[0],
        &support.pi.sums[1],
        &support.pi.lower,
        &support.pi.upper,
    ]
    .into_iter()
    .fold(covers, |sum, value| {
        sum.saturating_add(rational_bytes(value))
    })
}

/// Construct the native schedule from checked original input rows in one format.
#[expect(
    clippy::too_many_arguments,
    reason = "the original owner and separate ledgers remain explicit"
)]
fn native<P: Scalar + 'static>(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    sine: &Rc<CheckedTrigLowering>,
    cosine: &Rc<CheckedTrigLowering>,
    goals: &[P],
    domains: &[crate::TrigSourceRow<P>],
    max_degree: usize,
    sine_target: Option<P>,
    cosine_target: Option<P>,
    pi_budget: &mut PiBudget,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<PreparedTrigAllocation<P>, RetainedSincosError> {
    let (input, count) = strata(domains)?;
    let program = SincosProgram::prepare_allocated_strata(
        goals,
        max_degree,
        &input[..count],
        sine_target,
        cosine_target,
        pi_budget,
        context,
    )?;
    Ok(PreparedTrigAllocation::new(
        Rc::clone(sine),
        Rc::clone(cosine),
        owner,
        original,
        program,
        domains,
        budget,
    )?)
}

/// Select one native stratum from the checked map's frozen coherent root.
#[expect(
    clippy::too_many_arguments,
    reason = "the original, map and separate ledgers stay explicit"
)]
fn mapped_native<P: Scalar + 'static>(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    sine: &Rc<CheckedTrigLowering>,
    cosine: &Rc<CheckedTrigLowering>,
    goals: &[P],
    map: PreparedNumericalInput<P>,
    max_degree: usize,
    sine_target: Option<P>,
    cosine_target: Option<P>,
    pi_budget: &mut PiBudget,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<PreparedTrigAllocation<P>, RetainedSincosError> {
    let root = map.coherent_root();
    let lower = root.lower().get();
    let upper = root.upper().get();
    let diameter = if lower == upper {
        P::ZERO
    } else {
        (upper - lower).next_up()
    };
    let input = [SincosInputStratum {
        magnitude: root.abs().upper().get(),
        diameter,
    }];
    let program = SincosProgram::prepare_allocated_strata(
        goals,
        max_degree,
        &input,
        sine_target,
        cosine_target,
        pi_budget,
        context,
    )?;
    Ok(PreparedTrigAllocation::new_mapped(
        Rc::clone(sine),
        Rc::clone(cosine),
        owner,
        original,
        program,
        map,
        budget,
    )?)
}

/// Select the scalar law from a published tile's uniform pointwise discrepancy.
#[expect(
    clippy::too_many_arguments,
    reason = "the original, map and separate ledgers stay explicit"
)]
fn published_native<P: Scalar + 'static>(
    owner: &Rc<CheckedDeclarations>,
    original: &Rc<CheckedExpression>,
    sine: &Rc<CheckedTrigLowering>,
    cosine: &Rc<CheckedTrigLowering>,
    goals: &[P],
    map: crate::PreparedPublishedNumericalInput<P>,
    max_degree: usize,
    sine_target: Option<P>,
    cosine_target: Option<P>,
    pi_budget: &mut PiBudget,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<PreparedTrigAllocation<P>, RetainedSincosError> {
    let root = map.coherent_envelope();
    let input = [SincosInputStratum {
        magnitude: root.domain.abs().upper().get(),
        diameter: root.diameter,
    }];
    let program = SincosProgram::prepare_allocated_strata(
        goals,
        max_degree,
        &input,
        sine_target,
        cosine_target,
        pi_budget,
        context,
    )?;
    Ok(PreparedTrigAllocation::new_published(
        Rc::clone(sine),
        Rc::clone(cosine),
        owner,
        original,
        program,
        map,
        budget,
    )?)
}

/// Import every checked rational critical bound outward once in the admitted format.
fn guards<P: Scalar>(
    rows: &CriticalRows,
    context: &ArithmeticContext,
    budget: &mut Budget,
) -> Result<[Option<SincosCriticalGuard<P>>; super::CRITICAL_ROWS], RetainedSincosError> {
    budget.work(1 + u64::try_from(rows.rows().len()).unwrap_or(u64::MAX), AT)?;
    if rows.rows().len() > super::CRITICAL_ROWS {
        return Err(SincosFailure::ScheduleLimit.into());
    }
    let mut result = [None; super::CRITICAL_ROWS];
    for (index, row) in rows.rows().iter().enumerate() {
        let lower =
            crate::prepared_numerical_input::import_rational(row.lower(), context, 0, budget)?
                .lower()
                .get();
        let upper =
            crate::prepared_numerical_input::import_rational(row.upper(), context, 0, budget)?
                .upper()
                .get();
        let argument = nrz_scalar::Enclosure::new(lower, upper).map_err(SincosFailure::from)?;
        result[index] = Some(SincosCriticalGuard::new(row.quadrant(), argument)?);
    }
    Ok(result)
}

impl Heap {
    /// Prepare one original graph, complete conditional critical inventory and frozen program.
    ///
    /// The producing graph is the immutable declarations owner already held by both
    /// lowerings; no second CAS or caller program enters this route.
    /// # Errors
    /// Refuses original, support, native search or complete managed resource admission.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "both ledgers and the original source stay explicit through one owner admission"
    )]
    pub fn prepare_retained_sincos(
        &mut self,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        support: WaveformSupport,
        spec: SincosPreparationSpec<'_>,
        pi_budget: &mut PiBudget,
        context: &ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<RetainedSincos, RetainedSincosError> {
        let sine = Rc::new(CheckedTrigLowering::new(
            owner,
            TrigApplication::builtin(TrigBuiltin::Sine, original),
            &mut account.ledger,
        )?);
        let cosine = Rc::new(CheckedTrigLowering::new(
            owner,
            TrigApplication::builtin(TrigBuiltin::Cosine, original),
            &mut account.ledger,
        )?);
        let native = match spec {
            SincosPreparationSpec::Binary32 {
                pi_goals,
                domains,
                max_degree,
                sine_target,
                cosine_target,
            } => NativeLaw::Binary32(native(
                owner,
                original,
                &sine,
                &cosine,
                pi_goals,
                domains,
                max_degree,
                sine_target,
                cosine_target,
                pi_budget,
                context,
                &mut account.ledger,
            )?),
            SincosPreparationSpec::Binary64 {
                pi_goals,
                domains,
                max_degree,
                sine_target,
                cosine_target,
            } => NativeLaw::Binary64(native(
                owner,
                original,
                &sine,
                &cosine,
                pi_goals,
                domains,
                max_degree,
                sine_target,
                cosine_target,
                pi_budget,
                context,
                &mut account.ledger,
            )?),
            SincosPreparationSpec::Composite32 {
                pi_goals,
                semantic,
                bindings,
                selections,
                max_degree,
                sine_target,
                cosine_target,
            } => {
                let map = PreparedNumericalInput::new(
                    self,
                    semantic,
                    Rc::clone(original),
                    bindings,
                    selections,
                    context,
                    &mut account.ledger,
                )?;
                NativeLaw::Binary32(mapped_native(
                    owner,
                    original,
                    &sine,
                    &cosine,
                    pi_goals,
                    map,
                    max_degree,
                    sine_target,
                    cosine_target,
                    pi_budget,
                    context,
                    &mut account.ledger,
                )?)
            }
            SincosPreparationSpec::Composite64 {
                pi_goals,
                semantic,
                bindings,
                selections,
                max_degree,
                sine_target,
                cosine_target,
            } => {
                let map = PreparedNumericalInput::new(
                    self,
                    semantic,
                    Rc::clone(original),
                    bindings,
                    selections,
                    context,
                    &mut account.ledger,
                )?;
                NativeLaw::Binary64(mapped_native(
                    owner,
                    original,
                    &sine,
                    &cosine,
                    pi_goals,
                    map,
                    max_degree,
                    sine_target,
                    cosine_target,
                    pi_budget,
                    context,
                    &mut account.ledger,
                )?)
            }
            SincosPreparationSpec::Published32 {
                pi_goals,
                semantic,
                bindings,
                envelopes,
                max_degree,
                sine_target,
                cosine_target,
            } => {
                let map = crate::PreparedPublishedNumericalInput::new(
                    semantic,
                    Rc::clone(original),
                    bindings,
                    envelopes,
                    context,
                    &mut account.ledger,
                )?;
                NativeLaw::Binary32(published_native(
                    owner,
                    original,
                    &sine,
                    &cosine,
                    pi_goals,
                    map,
                    max_degree,
                    sine_target,
                    cosine_target,
                    pi_budget,
                    context,
                    &mut account.ledger,
                )?)
            }
            SincosPreparationSpec::Published64 {
                pi_goals,
                semantic,
                bindings,
                envelopes,
                max_degree,
                sine_target,
                cosine_target,
            } => {
                let map = crate::PreparedPublishedNumericalInput::new(
                    semantic,
                    Rc::clone(original),
                    bindings,
                    envelopes,
                    context,
                    &mut account.ledger,
                )?;
                NativeLaw::Binary64(published_native(
                    owner,
                    original,
                    &sine,
                    &cosine,
                    pi_goals,
                    map,
                    max_degree,
                    sine_target,
                    cosine_target,
                    pi_budget,
                    context,
                    &mut account.ledger,
                )?)
            }
        };
        let critical = match &native {
            NativeLaw::Binary32(law) => {
                law.certify_support(&support, super::CRITICAL_ROWS, &mut account.ledger)?
            }
            NativeLaw::Binary64(law) => {
                law.certify_support(&support, super::CRITICAL_ROWS, &mut account.ledger)?
            }
        };
        let guards = match &native {
            NativeLaw::Binary32(_) => {
                NativeGuards::Binary32(guards::<f32>(&critical, context, &mut account.ledger)?)
            }
            NativeLaw::Binary64(_) => {
                NativeGuards::Binary64(guards::<f64>(&critical, context, &mut account.ledger)?)
            }
        };
        let seal = native.seal();
        let evidence = support_heap_bytes(&support)
            .saturating_add(critical.retained_heap_bytes())
            .saturating_add(native.evidence_bytes())
            .saturating_add(
                u64::try_from(2 * rc_bytes::<CheckedTrigLowering>()).unwrap_or(u64::MAX),
            );
        let evidence = usize::try_from(evidence).map_err(|_| LoanError::ByteOverflow)?;
        let shells = {
            let cas = native
                .graph()
                .cas()
                .map_err(nrz_bindings::TrigLoweringError::from)?;
            cas.with_retained_graph(&mut account.ledger, |budget| {
                budget.with_work_phase(crate::loan::FAMILY, "sine cosine law admission", |budget| {
                    shells(self, account.identity, evidence, budget, seal)
                })
            })?
        };
        let mut shells = shells;
        let owner_shell = Rc::get_mut(&mut shells.owner).ok_or(LoanError::WrongLoan)?;
        let use_shell = Rc::get_mut(&mut shells.use_record).ok_or(LoanError::WrongLoan)?;
        owner_shell.payload = Some(FrozenLaw {
            native,
            support,
            critical,
            guards,
            seal,
        });
        use_shell.owner = Some(Rc::clone(&shells.owner));
        install_owner(self, &shells.owner);
        super::retention::install_use(self, &shells.use_record, shells.owner.identity);
        self.loans.revision = shells.revision;
        Ok(RetainedSincos {
            record: shells.use_record,
        })
    }
}

/// Allocate both shells under one permit before moving the checked graph data.
fn shells(
    heap: &mut Heap,
    account: u64,
    evidence: usize,
    budget: &mut Budget,
    seal: Seal,
) -> Result<Shells, LoanError> {
    charge(budget, 1)?;
    let identity = super::super::retained_expm1::LawIdentity {
        scope: heap.scope,
        account,
        owner: super::identity()?,
    };
    let use_identity = super::identity()?;
    let receipt = super::identity()?;
    let plan = Plan::new(heap, account, Some(evidence), receipt, budget)?;
    let (mut guard, slots, revision) = plan.allocate(heap, account)?;
    #[cfg(test)]
    crate::loan::fault::before()?;
    let mut owner = Rc::new(PreparedSincosOwner {
        payload: None,
        identity,
        evidence,
        token: Token {
            slot: slots[0],
            key: identity.owner,
            receipt,
        },
        cleanup: CleanupReceipt::empty(receipt),
    });
    guard.acquired(false)?;
    #[cfg(test)]
    crate::loan::fault::before()?;
    let mut use_record = Rc::new(PreparedSincosUseRecord {
        owner: None,
        binding: super::Binding {
            identity,
            use_identity,
            seal,
        },
        token: Token {
            slot: slots[1],
            key: use_identity,
            receipt,
        },
        cleanup: CleanupReceipt::empty(receipt),
    });
    guard.acquired(false)?;
    let mut cleanup = guard.finish()?;
    Rc::get_mut(&mut owner).ok_or(LoanError::WrongLoan)?.cleanup = CleanupReceipt {
        identity: receipt,
        allocations: 1,
        records: 1,
        edges: 0,
    };
    cleanup.allocations -= 1;
    cleanup.records -= 1;
    Rc::get_mut(&mut use_record)
        .ok_or(LoanError::WrongLoan)?
        .cleanup = cleanup;
    Ok(Shells {
        owner,
        use_record,
        revision,
    })
}

/// Install only a fully populated immutable owner debit.
fn install_owner(heap: &mut Heap, owner: &Rc<PreparedSincosOwner>) {
    if owner.payload.is_some() {
        heap.loans.install(
            owner.token.slot,
            Debit {
                kind: AllocationKind::SincosOwner {
                    witness: Rc::downgrade(owner),
                    allowance: owner.evidence,
                },
                owner: DebitOwner::Sincos(owner.identity),
                key: owner.token.key,
                elements: 0,
                bytes: rc_bytes::<PreparedSincosOwner>() + owner.evidence,
            },
        );
    }
}
