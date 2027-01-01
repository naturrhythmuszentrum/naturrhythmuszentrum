// SPDX-License-Identifier: AGPL-3.0-only
//! General admission authenticates original membership and external coverage before reservation.

use super::super::publication::closure::{
    ExternalPinSelection, ExternalSource, ForwardIncidence, authenticated_external_coverage_native,
    inventory_counts,
};
use crate::{
    Heap,
    heap::{
        descriptors::DescriptorRecord,
        resources::{ResourcePlan, ResourcePolicy, add, slab_bytes},
    },
    loan::{
        ExecutionAccount, GeneralNativeRequest, GeneralTileDeclaration, LoanError,
        declaration::GeneralChannelGeometry,
        lifecycle::general::{GeneralCore, GeneralLoanChannel, OwnedGeneralLoan},
        rc_bytes,
        registry::{
            AllocationKind, CleanupReceipt, Debit, DebitOwner, GeneralBundleOwner,
            GeneralChannelDescriptor, GeneralChannelIdentity, GeneralChannelOccupation,
            GeneralExternalUse, GeneralGroup, GeneralHeaderDebit, GeneralIdentity, GeneralLiveness,
            GeneralQualifiedMaskVersion, GeneralRootDescriptor, GeneralState, GeneralTerminal,
            GeneralUseRecord, GroupEntry, Token,
        },
        retained_sincos::payload::{Detached, MemberInventory, NativeRecords, RetainedPayload},
        vector, words,
    },
    mask::storage::{LayoutRecord, MaskRecord, Native},
    storage::Format,
};
use nrz_bindings::{ManagedSymbol, readings::algebra::Location};
use std::rc::Rc;

/// Native admission charges the original account before any reservation.
const AT: Location = Location::new("general loan native preflight");

/// Private owners become visible only after all fallible construction has ended.
struct Prepared {
    /// Sole detached owner with its original receipt.
    core: Box<GeneralCore>,
    /// Detached-only member words covered by Core until terminal destruction.
    sincos: Option<Detached>,
    /// Root and channel records prepared for one installation.
    group: Box<GeneralGroup>,
    /// Exact descriptor occupations.
    descriptors: crate::heap::slots::PreparedSlots<DescriptorRecord>,
    /// Exact layout occupations.
    layouts: crate::heap::slots::PreparedSlots<Native<LayoutRecord>>,
    /// Exact mask occupations.
    masks: crate::heap::slots::PreparedSlots<Native<MaskRecord>>,
    /// Nonowning byte and element records.
    debits: Vec<Debit>,
    /// Vacant or appended debit destinations in key order.
    debit_slots: Vec<usize>,
    /// Checked next mutation revision.
    revision: u64,
}

/// Member arrays allocated before the noncloneable law is moved from the request.
enum PhasePrepared {
    /// Binary32 status and detached scratch.
    Binary32(
        Detached,
        Vec<crate::loan::retained_phase::payload::PhaseCellOutcome>,
        Vec<crate::loan::retained_phase::payload::PhaseRowStatus>,
    ),
    /// Binary64 status and detached scratch.
    Binary64(
        Detached,
        Vec<crate::loan::retained_phase::payload::PhaseCellOutcome>,
        Vec<crate::loan::retained_phase::payload::PhaseRowStatus>,
    ),
}

/// Reserve the phase member's fixed six-enclosure Core scratch.
fn phase_detached32(
    capacity: usize,
    guard: &mut crate::loan::preparation::Preparation,
) -> Result<Detached, LoanError> {
    use crate::loan::retained_sincos::payload::NativeScratch;
    let mut detached = Detached::new(capacity, 0, Format::Binary32, guard)?;
    let values = vector::<nrz_scalar::Enclosure<f32>>(6)?;
    guard.acquired(false)?;
    detached.scratch = NativeScratch::Phase32(Box::new(
        crate::loan::retained_phase::payload::PhaseScratch { values },
    ));
    guard.acquired(false)?;
    Ok(detached)
}

/// Reserve the binary64 phase scratch with the same fixed logical capacity.
fn phase_detached64(
    capacity: usize,
    guard: &mut crate::loan::preparation::Preparation,
) -> Result<Detached, LoanError> {
    use crate::loan::retained_sincos::payload::NativeScratch;
    let mut detached = Detached::new(capacity, 0, Format::Binary64, guard)?;
    let values = vector::<nrz_scalar::Enclosure<f64>>(6)?;
    guard.acquired(false)?;
    detached.scratch = NativeScratch::Phase64(Box::new(
        crate::loan::retained_phase::payload::PhaseScratch { values },
    ));
    guard.acquired(false)?;
    Ok(detached)
}

/// Initialize parent outcomes inside the common prepaid owner scope.
fn phase_outcomes(
    capacity: usize,
    guard: &mut crate::loan::preparation::Preparation,
) -> Result<Vec<crate::loan::retained_phase::payload::PhaseCellOutcome>, LoanError> {
    use crate::loan::retained_phase::payload::PhaseCellOutcome;
    let mut outcomes = vector(capacity)?;
    if capacity != 0 {
        guard.acquired(false)?;
    }
    outcomes.resize(capacity, PhaseCellOutcome::NotRequested);
    Ok(outcomes)
}

/// Initialize one status for each alternative, including inactive holes.
fn phase_status(
    alternatives: usize,
    guard: &mut crate::loan::preparation::Preparation,
) -> Result<Vec<crate::loan::retained_phase::payload::PhaseRowStatus>, LoanError> {
    use crate::loan::retained_phase::payload::PhaseRowStatus;
    let mut status = vector(alternatives)?;
    if alternatives != 0 {
        guard.acquired(false)?;
    }
    status.resize(alternatives, PhaseRowStatus::Inactive);
    Ok(status)
}

/// Capture demand and qualified source readiness in parent-cell order.
fn phase_initialize(
    prepared: &mut PhasePrepared,
    member: &crate::loan::retained_phase::PhaseApplicationRequest,
    roots: &[bool],
    sources_ready: &[bool],
) -> Result<(), LoanError> {
    use crate::loan::retained_phase::payload::{PhaseCellOutcome, PhaseRowStatus};
    let plan = member.plan()?;
    let (detached, outcomes, status) = match prepared {
        PhasePrepared::Binary32(detached, outcomes, status)
        | PhasePrepared::Binary64(detached, outcomes, status) => (detached, outcomes, status),
    };
    if sources_ready.len() != plan.capacity {
        return Err(LoanError::LayoutMismatch);
    }
    let per_parent = plan
        .alternatives
        .checked_div(plan.capacity.max(1))
        .ok_or(LoanError::CountOverflow)?;
    for (index, row_status) in status.iter_mut().enumerate() {
        let active = member.active_at(index);
        let selected = roots.get(index).copied().ok_or(LoanError::LayoutMismatch)?;
        if (1..4).any(|channel| roots.get(channel * plan.alternatives + index) != Some(&selected))
            || (!active && selected)
        {
            return Err(LoanError::LayoutMismatch);
        }
        *row_status = if active && selected {
            PhaseRowStatus::Pending
        } else {
            PhaseRowStatus::Inactive
        };
    }
    let mut actual_ready = 0_usize;
    for (cell, outcome) in outcomes.iter_mut().enumerate() {
        let span = &status[cell * per_parent..][..per_parent];
        let demanded = span.contains(&PhaseRowStatus::Pending);
        if demanded {
            detached.demand[cell / 64] |= 1_u64 << (cell % 64);
            if sources_ready[cell] {
                actual_ready = actual_ready
                    .checked_add(1)
                    .ok_or(LoanError::CountOverflow)?;
                detached.ready[cell / 64] |= 1_u64 << (cell % 64);
            }
        }
        *outcome = if !demanded {
            PhaseCellOutcome::NotRequested
        } else if sources_ready[cell] {
            PhaseCellOutcome::Pending
        } else {
            PhaseCellOutcome::MissingInput
        };
    }
    if actual_ready > plan.declared_ready {
        return Err(LoanError::LayoutMismatch);
    }
    Ok(())
}

/// Reserve one non-owning debit for an allocation already included in the resource plan.
fn debit(
    identity: GeneralIdentity,
    kind: AllocationKind,
    format: Option<Format>,
    elements: usize,
    bytes: usize,
    records: &mut Vec<Debit>,
    slots: &[usize],
) -> Result<Token, LoanError> {
    let key = crate::heap::identity::identity()?;
    let slot = *slots.get(records.len()).ok_or(LoanError::CountOverflow)?;
    records.push(Debit {
        kind,
        owner: DebitOwner::General { identity, format },
        key,
        elements,
        bytes,
    });
    Ok(Token {
        slot,
        key,
        receipt: identity.receipt,
    })
}

/// Authenticated incidence has no native occupation and can be discarded on refusal.
#[derive(Debug)]
pub(in crate::loan) struct Checked {
    /// Contiguous channel-cell rows and reserved closure scratch.
    pub(in crate::loan) rows: ForwardIncidence,
    /// Ordered coordinates used to derive pinned coverage exactly once.
    pub(in crate::loan) sources: Vec<ExternalSource>,
    /// Covered named-point dependency conjunction, absent on target-derived routes.
    pub(in crate::loan) named_ready: Option<NamedReady>,
    /// Direct phase coordinate coverage outside destination channels.
    pub(in crate::loan) phase_ready: Option<Vec<bool>>,
}

/// Authenticated named-point coverage before mask initialization.
#[derive(Debug)]
pub(in crate::loan) enum NamedReady {
    /// Original singleton conjunction.
    Singleton(bool),
    /// One conjunction for each logical tile cell.
    Entries(Vec<bool>),
}

/// Pay request-sized metadata before comparing membership, then authenticate pinned targets.
/// The supplied private coverage slice must have one position per external occurrence.
/// # Errors
/// Refuses foreign or changed membership, geometry, target, Work or staged bytes before slots.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "native general admission calls this preflight")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "the native request keeps symbols, geometry and pinned coverage distinct"
)]
pub(in crate::loan) fn check(
    heap: &Heap,
    declaration: &GeneralTileDeclaration,
    selected: &[ManagedSymbol],
    geometry: &[GeneralChannelGeometry],
    uses: &[GeneralExternalUse],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
    account: &mut ExecutionAccount,
) -> Result<Checked, LoanError> {
    let counts = metadata(declaration, account)?;
    declaration.authenticate_geometry(heap, account, selected, geometry)?;
    rows_and_external(declaration, counts, uses, selections, coverage, account)
}

/// Pay exactly one entry and the request's declared H+M+V+E+P positional visits.
fn metadata(
    declaration: &GeneralTileDeclaration,
    account: &mut ExecutionAccount,
) -> Result<[usize; 4], LoanError> {
    account
        .ledger
        .with_work_phase(crate::loan::FAMILY, "general native metadata", |budget| {
            budget.work(1, AT)?;
            let counts = inventory_counts(declaration.inventory())?;
            let [vertices, entries, incidences, external] = counts;
            let visits = declaration
                .inventory()
                .channels()
                .len()
                .checked_add(entries)
                .and_then(|total| total.checked_add(vertices))
                .and_then(|total| total.checked_add(incidences))
                .and_then(|total| total.checked_add(external))
                .ok_or(LoanError::CountOverflow)?;
            budget.work(
                u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
                AT,
            )?;
            Ok::<[usize; 4], LoanError>(counts)
        })
}

/// Sum every semantic extent with the same checked arithmetic as the caller ledger.
fn native_remainder(extents: [usize; 7]) -> Result<u64, LoanError> {
    let total = extents.into_iter().try_fold(0_usize, |sum, extent| {
        sum.checked_add(extent).ok_or(LoanError::CountOverflow)
    })?;
    u64::try_from(total).map_err(|_| LoanError::CountOverflow)
}

/// Checked addition refuses a semantic extent that cannot be represented in Work.
/// ´test:unit:loan-general-native-semantic-overflow´
#[test]
fn loan_general_native_semantic_overflow() {
    // A valid request cannot carry enough allocated channel geometry to reach this
    // arithmetic overflow through public admission; exercise the checked sum directly.
    assert!(matches!(
        native_remainder([usize::MAX, 1, 0, 0, 0, 0, 0]),
        Err(LoanError::CountOverflow)
    ));
    assert_eq!(native_remainder([3, 6, 6, 3, 0, 6, 0]).ok(), Some(24));
}

/// Pay the native revision-1 semantic tariff before authentication or preparation.
fn native_metadata(
    request: &GeneralNativeRequest,
    account: &mut ExecutionAccount,
) -> Result<[usize; 4], LoanError> {
    account.ledger.with_work_phase(
        crate::loan::FAMILY,
        "general native tariff revision 1",
        |budget| {
            budget.work(1, AT)?;
            let mut inspected = 0_usize;
            let result = (|| {
                let inventory = request.declaration.inventory();
                let counts = inventory_counts(inventory)?;
                let [vertices, entries, incidences, external] = counts;
                if request.geometry.len() != inventory.channels().len()
                    || request.selections.len() != external
                {
                    return Err(LoanError::LayoutMismatch);
                }
                let mut components = 0_usize;
                for geometry in &request.geometry {
                    inspected = inspected.saturating_add(1);
                    let channel_components = geometry
                        .axis
                        .capacity()
                        .checked_mul(geometry.layout.extent().columns())
                        .ok_or(LoanError::CountOverflow)?;
                    components = components
                        .checked_add(channel_components)
                        .ok_or(LoanError::CountOverflow)?;
                }
                budget.work(
                    native_remainder([
                        inventory.channels().len(),
                        entries,
                        vertices,
                        incidences,
                        external,
                        components,
                        request.external.len(),
                    ])?,
                    AT,
                )?;
                Ok::<[usize; 4], LoanError>(counts)
            })();
            tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "metadata", action = "metadata-visit", count = inspected,
                unit = "records", outcome = if result.is_ok() { "completed" } else { "refused" },
                complete = true, loss = false);
            result
        },
    )
}

/// Construct rows and derive immutable external predicates after admission has paid metadata.
fn rows_and_external(
    declaration: &GeneralTileDeclaration,
    counts: [usize; 4],
    uses: &[GeneralExternalUse],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
    account: &mut ExecutionAccount,
) -> Result<Checked, LoanError> {
    account
        .ledger
        .with_work_phase(crate::loan::FAMILY, "general native rows", |budget| {
            rows_and_external_on_budget(
                declaration,
                counts,
                uses,
                selections,
                coverage,
                budget,
                false,
            )
        })
}

/// Expand the already funded semantic rows and authenticate every pinned target.
fn rows_and_external_on_budget<U: super::super::publication::closure::QualifiedExternalUse>(
    declaration: &GeneralTileDeclaration,
    counts: [usize; 4],
    uses: &[U],
    selections: &[ExternalPinSelection],
    coverage: &mut [bool],
    budget: &mut nrz_bindings::Budget,
    native_owned: bool,
) -> Result<Checked, LoanError> {
    let (rows, sources) = if native_owned {
        ForwardIncidence::from_inventory_native_prepaid(declaration.inventory(), counts, budget)?
    } else {
        ForwardIncidence::from_inventory_prepaid(declaration.inventory(), counts, budget)?
    };
    if native_owned {
        authenticated_external_coverage_native(
            declaration.inventory(),
            &sources,
            uses,
            selections,
            coverage,
        )?;
    } else {
        super::super::publication::closure::authenticated_external_coverage(
            declaration.inventory(),
            &sources,
            uses,
            selections,
            coverage,
        )?;
    }
    Ok(Checked {
        rows,
        sources,
        named_ready: None,
        phase_ready: None,
    })
}

/// Fixed request counts and conservative simultaneous byte plan before native reservation.
struct Plan {
    /// Exact dynamic allocation debit count, including zero-byte entries.
    debit_count: usize,
    /// Planned group backing capacity.
    group_capacity: usize,
    /// Planned debit backing capacity.
    debit_capacity: usize,
    /// Binding cover occupation after the separate root descriptor is skipped.
    cover_end: usize,
    /// Vacant or appended debit destinations in ascending order.
    debit_slots: Vec<usize>,
    /// Nonwrapping publication/terminal headroom.
    revision: u64,
    /// Sole original cleanup identity and entitlements.
    cleanup: CleanupReceipt,
    /// Additional member occupation in the same permit and Core/Bundle debits.
    member: Option<MemberInventory>,
}
impl Plan {
    /// Check the prepaid request envelope and native inventory limits before allocation.
    fn new(
        heap: &Heap,
        request: &GeneralNativeRequest,
        [vertices, entries, incidences, external_count]: [usize; 4],
        budget: &nrz_bindings::Budget,
    ) -> Result<Self, LoanError> {
        let channels = request.geometry.len();
        let reservations = channels
            .checked_mul(3)
            .and_then(|total| total.checked_add(1))
            .ok_or(LoanError::CountOverflow)?;
        let debit_count = GeneralHeaderDebit::total(channels)?;
        let member = if let Some(cover) = request.isolation.first() {
            Some(cover.inventory()?)
        } else if let Some(sincos) = request.sincos.as_ref() {
            Some(sincos.inventory()?)
        } else {
            request
                .phase
                .first()
                .map(crate::loan::retained_phase::PhaseApplicationRequest::inventory)
                .transpose()?
        };
        let general_allocations = channels
            .checked_mul(7)
            .and_then(|total| total.checked_add(23))
            .and_then(|total| total.checked_add(usize::from(channels != 0)))
            .and_then(|total| total.checked_add(usize::from(!request.external.is_empty())))
            .ok_or(LoanError::CountOverflow)?;
        let allocations = general_allocations
            .checked_add(member.map_or(0, |item| item.allocations))
            .ok_or(LoanError::CountOverflow)?;
        let general_edges = channels
            .checked_mul(3)
            .and_then(|total| total.checked_add(request.external.len()))
            .and_then(|total| total.checked_add(2))
            .ok_or(LoanError::CountOverflow)?;
        let edges = general_edges
            .checked_add(member.map_or(0, |item| item.edges))
            .ok_or(LoanError::CountOverflow)?;
        // The native tariff prepays construction and acquired-prefix disposal.
        let mut debit_slots = vector(debit_count)?;
        debit_slots.resize(debit_count, 0);
        let (visited, vacant) = heap.loans.vacant_inventory_into(&mut debit_slots)?;
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
            phase = "plan", action = "table-scan", qualification = "vacant",
            count = vacant, unit = "slots", outcome = "completed", complete = true, loss = false);
        tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
            phase = "plan", action = "table-scan", qualification = "occupied",
            count = visited - vacant, unit = "slots", outcome = "completed", complete = true, loss = false);
        let group_capacity = heap
            .descriptors
            .slots
            .planned_len(channels.checked_add(1).ok_or(LoanError::CountOverflow)?)?
            .max(heap.loans.groups.capacity());
        let cover_end = heap
            .descriptors
            .slots
            .planned_cover_end_after(channels.checked_add(1).ok_or(LoanError::CountOverflow)?, 1)?
            .max(heap.symbols.cover_capacity());
        let debit_capacity = add(*debit_slots.last().ok_or(LoanError::CountOverflow)?, 1)?
            .max(heap.loans.debits.capacity());
        heap.limits.check_inventory_records(debit_capacity)?;
        let plan = Self {
            debit_count,
            group_capacity,
            debit_capacity,
            cover_end,
            debit_slots,
            revision: heap.loans.admission_revision()?,
            cleanup: CleanupReceipt {
                identity: crate::heap::identity::identity()?,
                allocations,
                records: add(reservations, debit_count)?,
                edges,
            },
            member,
        };
        plan.preflight(
            heap,
            request,
            [vertices, entries, incidences, external_count],
            budget,
        )?;
        Ok(plan)
    }

    /// Check the simultaneous peak, including private arrays and replaced table backing.
    #[expect(
        clippy::too_many_lines,
        reason = "the byte ledger lists every native owner explicitly"
    )]
    fn preflight(
        &self,
        heap: &Heap,
        request: &GeneralNativeRequest,
        [vertices, entries, incidences, external_count]: [usize; 4],
        budget: &nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        let channels = request.geometry.len();
        let mut retained = 0_usize;
        let mut elements = [0_usize; 2];
        for geometry in &request.geometry {
            let extent = geometry.layout.extent();
            let length = geometry.layout.region_entries();
            elements[geometry.format.index()] = add(elements[geometry.format.index()], length)?;
            let slab = match geometry.format {
                Format::Binary32 => slab_bytes::<f32>(length)?,
                Format::Binary64 => slab_bytes::<f64>(length)?,
            };
            retained = add(retained, slab)?;
            retained = add(
                retained,
                words(extent.entries())
                    .checked_mul(8)
                    .ok_or(LoanError::ByteOverflow)?,
            )?;
            retained = add(
                retained,
                words(extent.rows())
                    .checked_mul(8)
                    .ok_or(LoanError::ByteOverflow)?,
            )?;
            retained = add(retained, rc_bytes::<LayoutRecord>())?;
            retained = add(retained, rc_bytes::<MaskRecord>())?;
            retained = add(
                retained,
                words(extent.rows())
                    .checked_mul(8)
                    .ok_or(LoanError::ByteOverflow)?,
            )?;
        }
        if let Some(member) = self.member {
            retained = add(retained, member.core_bytes)?;
            retained = add(retained, member.bundle_bytes)?;
            let index = request.sincos.as_ref().map_or_else(
                || request.geometry[0].format.index(),
                |requested| requested.format.index(),
            );
            elements[index] = add(elements[index], member.elements)?;
        }
        let headers = [
            size_of::<GeneralCore>(),
            rc_bytes::<GeneralBundleOwner>(),
            rc_bytes::<GeneralUseRecord>(),
            rc_bytes::<GeneralLiveness>(),
            size_of::<GeneralGroup>(),
        ];
        for bytes in headers {
            retained = add(retained, bytes)?;
        }
        for bytes in [
            channels.checked_mul(size_of::<GeneralLoanChannel>()),
            channels.checked_mul(size_of::<GeneralChannelOccupation>()),
            channels.checked_mul(size_of::<crate::binding::symbols::RegionCover>()),
            entries.checked_mul(size_of::<std::cell::Cell<u64>>()),
            self.debit_count.checked_mul(size_of::<(usize, u64)>()),
            channels.checked_mul(size_of::<crate::loan::registry::GeneralPublishedChannel>()),
            channels.checked_mul(size_of::<Option<GeneralQualifiedMaskVersion>>()),
            Some(request.roots.capacity()),
            Some(external_count),
            request
                .external
                .capacity()
                .checked_mul(size_of::<GeneralExternalUse>()),
            request
                .selections
                .capacity()
                .checked_mul(size_of::<ExternalPinSelection>()),
            Some(request.declaration.retained_bytes()),
        ] {
            retained = add(retained, bytes.ok_or(LoanError::ByteOverflow)?)?;
        }
        let incidence = (channels + 1)
            .checked_mul(size_of::<usize>())
            .and_then(|bytes| bytes.checked_add((vertices + 1).checked_mul(size_of::<usize>())?))
            .and_then(|bytes| {
                bytes.checked_add(
                    incidences
                        .checked_mul(size_of::<super::super::publication::closure::Requirement>())?,
                )
            })
            .and_then(|bytes| bytes.checked_add(vertices))
            .and_then(|bytes| bytes.checked_add(words(vertices).checked_mul(8)?))
            .and_then(|bytes| bytes.checked_add(vertices.checked_mul(size_of::<usize>())?))
            .ok_or(LoanError::ByteOverflow)?;
        retained = add(retained, incidence)?;
        let mut scratch = self
            .debit_count
            .checked_mul(size_of::<Debit>())
            .ok_or(LoanError::ByteOverflow)?;
        scratch = add(
            scratch,
            self.debit_count
                .checked_mul(size_of::<usize>())
                .ok_or(LoanError::ByteOverflow)?,
        )?;
        for bytes in [
            channels
                .checked_add(1)
                .and_then(|count| count.checked_mul(size_of::<DescriptorRecord>())),
            channels.checked_mul(size_of::<GeneralChannelOccupation>()),
            channels.checked_mul(size_of::<Native<LayoutRecord>>()),
            channels.checked_mul(size_of::<Native<MaskRecord>>()),
            channels
                .checked_mul(3)
                .and_then(|count| count.checked_add(1))
                .and_then(|count| count.checked_mul(size_of::<crate::heap::identity::Key>())),
            Some(incidence),
        ] {
            scratch = add(scratch, bytes.ok_or(LoanError::ByteOverflow)?)?;
        }
        scratch = add(
            scratch,
            external_count
                .checked_mul(size_of::<ExternalSource>())
                .ok_or(LoanError::ByteOverflow)?,
        )?;
        let mut overlap = 0;
        for (growth, old) in [
            heap.descriptors.slots.growth_bytes_reserved(channels + 1)?,
            heap.masks.layouts.growth_bytes_reserved(channels)?,
            heap.masks.masks.growth_bytes_reserved(channels)?,
            super::growth(&heap.loans.groups, self.group_capacity)?,
            super::growth(&heap.loans.debits, self.debit_capacity)?,
            heap.symbols
                .cover_table_growth(self.cover_end, heap.limits.descriptors)?,
        ] {
            retained = add(retained, growth)?;
            overlap = add(overlap, old)?;
            scratch = add(scratch, old.checked_mul(2).ok_or(LoanError::ByteOverflow)?)?;
        }
        let resources = ResourcePlan {
            elements,
            retained,
            scratch,
            ..ResourcePlan::default()
        };
        heap.preflight_resources_scoped(
            resources,
            ResourcePolicy::from_budget(budget),
            Some(overlap),
        )?;
        Ok(())
    }
}

/// Prepare the complete general owner on the original account before installing any slot.
/// # Panics
/// Panics only if a successful preparation lost its original request, which the private
/// no-fail ownership move cannot arrange.
#[expect(
    clippy::result_large_err,
    reason = "the original request returns on refusal without a new allocation or debit"
)]
pub(in crate::loan) fn request(
    heap: &mut Heap,
    request: GeneralNativeRequest,
    account: &mut ExecutionAccount,
) -> Result<OwnedGeneralLoan, (LoanError, GeneralNativeRequest)> {
    let span = tracing::span!(target: "nrz::work", tracing::Level::TRACE, "general native admission",
        family = "matrix.loan", tariff_revision = 1_u64, realization_revision = 1_u64,
        ledger_identity = account.identity);
    let _entered = span.enter();
    let mut request = Some(request);
    let prepared = try_request(heap, &mut request, account);
    match prepared {
        Ok(prepared) => {
            let loan = install(heap, prepared);
            tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "installation", kind = "loan", action = "installed", count = 1_u64,
                unit = "objects", outcome = "completed", complete = true, loss = false);
            Ok(loan)
        }
        Err(error) => {
            tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "installation", kind = "loan", action = "installed", count = 0_u64,
                unit = "objects", outcome = "refused", complete = true, loss = false);
            Err((
                error,
                request.expect("refusal retains the original request"),
            ))
        }
    }
}

/// Keep the request available to the refusal branch until preparation succeeds.
#[expect(
    clippy::too_many_lines,
    reason = "one admission preflight retains the request and its resource plan together"
)]
fn try_request(
    heap: &mut Heap,
    request: &mut Option<GeneralNativeRequest>,
    account: &mut ExecutionAccount,
) -> Result<Prepared, LoanError> {
    let borrowed = request.as_ref().ok_or(LoanError::WrongLoan)?;
    let counts = native_metadata(borrowed, account)?;
    if let Some(cover) = borrowed.isolation.first() {
        if borrowed.isolation.len() != 1 || borrowed.sincos.is_some() || !borrowed.phase.is_empty()
        {
            return Err(LoanError::WrongLoan);
        }
        cover.validate(borrowed, heap, account)?;
    }
    if borrowed.phase.len() > 1 || (borrowed.sincos.is_some() && !borrowed.phase.is_empty()) {
        return Err(LoanError::WrongLoan);
    }
    let phase_plan = if let Some(member) = borrowed.phase.first() {
        Some(account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "general phase law authentication",
            |budget| member.authenticate_ownership(heap, account.identity, budget),
        )?)
    } else {
        None
    };
    let geometry_result = borrowed.declaration.authenticate_geometry(
        heap,
        account,
        &borrowed.selected,
        &borrowed.geometry,
    );
    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
        phase = "authentication", action = "geometry-check",
        count = if geometry_result.is_ok() { borrowed.geometry.len() } else { 0 },
        unit = "records", outcome = if geometry_result.is_ok() { "completed" } else { "refused" },
        complete = geometry_result.is_ok(), loss = geometry_result.is_err());
    geometry_result?;
    if borrowed.roots.len() != counts[0] || borrowed.selections.len() != counts[3] {
        return Err(LoanError::LayoutMismatch);
    }
    if let Some(phase) = phase_plan {
        borrowed.phase[0].check_fresh(&borrowed.selected, borrowed.declaration.inventory())?;
        let expected = borrowed.geometry.len() == 4
            && borrowed.geometry.iter().all(|geometry| {
                geometry.format == borrowed.phase[0].format()
                    && geometry.layout.extent().rows() == phase.alternatives
                    && geometry.layout.extent().columns() == 1
                    && geometry.layout.region_entries() == phase.alternatives
            });
        if !expected
            || borrowed.roots.len()
                != phase
                    .alternatives
                    .checked_mul(4)
                    .ok_or(LoanError::CountOverflow)?
        {
            return Err(LoanError::LayoutMismatch);
        }
    }
    if let Some(member) = &borrowed.sincos {
        member.law.authenticate_account(account)?;
        if let Some(tile) = &member.tile {
            for law in &tile.laws {
                law.authenticate_account(account)?;
            }
        }
        let (_, functions, _) = member.law.stage_shape()?;
        let channels = functions.checked_mul(5).ok_or(LoanError::CountOverflow)?;
        let expected = borrowed.geometry.len() == channels
            && borrowed.geometry.iter().all(|geometry| {
                geometry.format == member.format
                    && geometry.layout.extent().rows() == member.capacity
                    && geometry.layout.extent().columns() == member.components
            });
        if !expected {
            return Err(LoanError::LayoutMismatch);
        }
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "general sine cosine law authentication",
            |budget| {
                member.operation.authenticate(&member.law, budget)?;
                let binding = crate::loan::retained_sincos::Binding::of(&member.law)?;
                crate::loan::retained_sincos::Attachment::prepare_validation(
                    &member.law,
                    binding,
                    heap,
                    budget,
                )?;
                if let Some(tile) = &member.tile {
                    for (law, operation) in tile.laws.iter().zip(&tile.operations) {
                        operation.authenticate(law, budget)?;
                        let binding = crate::loan::retained_sincos::Binding::of(law)?;
                        crate::loan::retained_sincos::Attachment::prepare_validation(
                            law, binding, heap, budget,
                        )?;
                    }
                }
                Ok::<(), LoanError>(())
            },
        )?;
    }
    let requires_published = !borrowed.phase.is_empty()
        || borrowed
            .sincos
            .as_ref()
            .map(|member| {
                member.law.has_published_map().map(|published| {
                    published || !member.dependencies.is_empty() || member.tile.is_some()
                })
            })
            .transpose()?
            .unwrap_or(false);
    let checked = if requires_published {
        Some(account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "general published source preflight",
            |budget| {
                let (rows, sources) = ForwardIncidence::from_inventory_native_prepaid(
                    borrowed.declaration.inventory(),
                    counts,
                    budget,
                )?;
                let phase_ready = if let Some(member) = borrowed.phase.first() {
                    if !borrowed.selections.is_empty() || counts[3] != 0 {
                        return Err(LoanError::LayoutMismatch);
                    }
                    let mut inspected = 0_u64;
                    let result = member.authenticate_sources(
                        &borrowed.external,
                        account.identity,
                        budget,
                        &mut inspected,
                    );
                    tracing::event!(name: "nrz.layout", target: "nrz::work", tracing::Level::TRACE,
                        family = "matrix.loan", operation = "general phase source preflight",
                        tariff_revision = 1_u64, phase = "admission", action = "identity-comparison",
                        count = inspected, unit = "records",
                        outcome = if result.is_ok() { "completed" } else { "refused" },
                        complete = true, loss = false);
                    Some(result?)
                } else {
                    None
                };
                let named_ready = if let Some(member) = &borrowed.sincos {
                    if member.tile.is_some() {
                        if !member.mapped.is_empty()
                            || !member.dependencies.is_empty()
                            || !borrowed.selections.is_empty()
                        {
                            return Err(LoanError::LayoutMismatch);
                        }
                        if borrowed.roots.len()
                            != member
                                .capacity
                                .checked_mul(borrowed.geometry.len())
                                .ok_or(LoanError::CountOverflow)?
                        {
                            return Err(LoanError::LayoutMismatch);
                        }
                        for cell in 0..member.capacity {
                            let root = borrowed.roots[cell];
                            if (1..borrowed.geometry.len()).any(|channel| {
                                borrowed.roots[channel * member.capacity + cell] != root
                            }) {
                                return Err(LoanError::LayoutMismatch);
                            }
                        }
                        let covered = member.preflight_entries(
                            borrowed.declaration.inventory(),
                            &borrowed.selected,
                            &borrowed.external,
                            account.identity,
                            budget,
                        )?;
                        let ready = covered
                            .iter()
                            .zip(&borrowed.roots)
                            .filter(|(covered, root)| **covered && **root)
                            .count();
                        let declared = member.tile.as_ref().map_or(0, |tile| tile.plan.ready);
                        if ready > declared {
                            return Err(LoanError::LayoutMismatch);
                        }
                        Some(NamedReady::Entries(covered))
                    } else {
                        if (member.operation.named_point().is_some()
                            || member.operation.interval().is_some())
                            && member.dependencies.is_empty()
                        {
                            return Err(LoanError::UnsupportedContract);
                        }
                        if member.dependencies.is_empty() {
                            member.law.preflight_published(
                                borrowed.declaration.inventory(),
                                &sources,
                                &borrowed.external,
                                &borrowed.selections,
                                &member.mapped,
                                account.identity,
                                budget,
                            )?;
                            None
                        } else {
                            let first_root = borrowed
                                .roots
                                .first()
                                .copied()
                                .ok_or(LoanError::LayoutMismatch)?;
                            if !member.mapped.is_empty()
                                || !borrowed.selections.is_empty()
                                || borrowed.roots.iter().any(|root| *root != first_root)
                            {
                                return Err(LoanError::LayoutMismatch);
                            }
                            Some(NamedReady::Singleton(member.law.preflight_dependencies(
                                member.capacity,
                                member.components,
                                &member.dependencies,
                                &borrowed.external,
                                account.identity,
                                budget,
                            )?))
                        }
                    }
                } else {
                    None
                };
                if let Some(member) = &borrowed.sincos
                    && member.tile.is_none()
                {
                    member.operation.authenticate_named_point(
                        borrowed.declaration.inventory(),
                        &borrowed.selected,
                        budget,
                    )?;
                    member.authenticate_point_selections()?;
                }
                Ok::<Checked, LoanError>(Checked {
                    rows,
                    sources,
                    named_ready,
                    phase_ready,
                })
            },
        )?)
    } else {
        if let Some(member) = &borrowed.sincos {
            account.ledger.with_work_phase(
                crate::loan::FAMILY,
                "general source form authentication",
                |budget| {
                    member.law.preflight_published(
                        borrowed.declaration.inventory(),
                        &[],
                        &borrowed.external,
                        &borrowed.selections,
                        &member.mapped,
                        account.identity,
                        budget,
                    )
                },
            )?;
        }
        None
    };
    if let (Some(member), Some(checked)) = (borrowed.phase.first(), checked.as_ref()) {
        member.validate_roots(
            &borrowed.roots,
            checked.phase_ready.as_deref().unwrap_or(&[]),
        )?;
    }
    let plan =
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "general native plan", |budget| {
                Plan::new(heap, borrowed, counts, budget)
            })?;
    let account_id = account.identity;
    account.ledger.with_work_phase(
        crate::loan::FAMILY,
        "general native preparation",
        |budget| prepare(heap, request, account_id, counts, checked, plan, budget),
    )
}

/// Fallible allocation and authentication finish before the no-fail installation move.
/// # Panics
/// Panics only if checked preparation lost the original request, which its exclusive
/// request slot cannot arrange.
#[expect(
    clippy::too_many_lines,
    reason = "one native admission owns the complete allocation prefix"
)]
fn prepare(
    heap: &mut Heap,
    original_request: &mut Option<GeneralNativeRequest>,
    account_id: u64,
    counts: [usize; 4],
    checked: Option<Checked>,
    mut plan: Plan,
    budget: &mut nrz_bindings::Budget,
) -> Result<Prepared, LoanError> {
    let request = original_request.as_mut().ok_or(LoanError::WrongLoan)?;
    let receipt_id = plan.cleanup.identity;
    let cleanup = std::mem::replace(&mut plan.cleanup, CleanupReceipt::empty(receipt_id));
    let mut guard = crate::loan::preparation::Preparation::new(cleanup).native();
    super::grow_tracked(&mut heap.loans.groups, plan.group_capacity, &mut guard)?;
    super::grow_tracked(&mut heap.loans.debits, plan.debit_capacity, &mut guard)?;
    let descriptor_plan = heap.descriptors.slots.change_tracked(
        request.geometry.len() + 1,
        heap.limits.descriptors,
        &mut guard,
        heap.graph_gate.as_deref(),
    )?;
    let layout_plan = heap.masks.layouts.change_tracked(
        request.geometry.len(),
        heap.limits.descriptors,
        &mut guard,
        heap.graph_gate.as_deref(),
    )?;
    let mask_plan = heap.masks.masks.change_tracked(
        request.geometry.len(),
        heap.limits.descriptors,
        &mut guard,
        heap.graph_gate.as_deref(),
    )?;
    let identity = GeneralIdentity {
        scope: heap.scope,
        account: account_id,
        root: *descriptor_plan
            .keys()
            .first()
            .ok_or(LoanError::CountOverflow)?,
        request: crate::heap::identity::identity()?,
        nonce: crate::heap::identity::identity()?,
        declaration: request.declaration.identity(),
        receipt: receipt_id,
    };
    let covers = heap.symbols.prepare_general_covers_native_prepaid(
        identity.declaration,
        &request.selected,
        &descriptor_plan.keys()[1..],
        plan.cover_end,
        heap.limits.descriptors,
        budget,
    )?;
    if !covers.is_empty() {
        guard.acquired(false)?;
    }
    for cover in &covers {
        if !cover.versions.is_empty() {
            guard.acquired(false)?;
        }
    }
    let mut coverage = vector(counts[3])?;
    if counts[3] != 0 {
        guard.acquired(false)?;
    }
    coverage.resize(counts[3], false);
    let mut external = vector(request.external.len())?;
    if !request.external.is_empty() {
        guard.acquired(false)?;
    }
    let checked = match checked {
        Some(checked) => {
            authenticated_external_coverage_native(
                request.declaration.inventory(),
                &checked.sources,
                &request.external,
                &request.selections,
                &mut coverage,
            )?;
            checked
        }
        None => rows_and_external_on_budget(
            &request.declaration,
            counts,
            &request.external,
            &request.selections,
            &mut coverage,
            budget,
            true,
        )?,
    };
    let mut debit_records = vector(plan.debit_count)?;
    guard.acquired(true)?;
    let mut channels = vector(request.geometry.len())?;
    if !request.geometry.is_empty() {
        guard.acquired(false)?;
    }
    let mut occupations = vector(request.geometry.len())?;
    if !request.geometry.is_empty() {
        guard.acquired(false)?;
    }
    let mut descriptor_records = vector(request.geometry.len() + 1)?;
    guard.acquired(true)?;
    descriptor_records.push(DescriptorRecord::GeneralRoot(GeneralRootDescriptor {
        identity,
    }));
    let mut layout_records = vector(request.geometry.len())?;
    if !request.geometry.is_empty() {
        guard.acquired(true)?;
    }
    let mut mask_records = vector(request.geometry.len())?;
    if !request.geometry.is_empty() {
        guard.acquired(true)?;
    }
    let mut initialized_payload_bytes = 0_usize;
    let mut initialized_tracking_bytes = 0_usize;
    let mut initialized_mask_words = 0_usize;
    let initialization = (|| {
        for (ordinal, geometry) in request.geometry.iter().enumerate() {
            let channel_key = *descriptor_plan
                .keys()
                .get(ordinal + 1)
                .ok_or(LoanError::CountOverflow)?;
            let layout_key = *layout_plan
                .keys()
                .get(ordinal)
                .ok_or(LoanError::CountOverflow)?;
            let mask_key = *mask_plan
                .keys()
                .get(ordinal)
                .ok_or(LoanError::CountOverflow)?;
            let layout_version = crate::CellLayoutVersion {
                scope: heap.scope,
                key: layout_key,
            };
            let mask_version = crate::MaskVersion {
                scope: heap.scope,
                key: mask_key,
                layout: layout_version,
            };
            let occupation = GeneralChannelOccupation {
                channel: channel_key,
                layout: layout_version,
                mask: mask_version,
            };
            let extent = geometry.layout.extent();
            let length = geometry.layout.region_entries();
            let component_words = words(extent.entries());
            let cell_words = words(extent.rows());
            let matrix = match geometry.format {
                Format::Binary32 => crate::loan::payload::Numerical::zeroed::<f32>(length)?,
                Format::Binary64 => crate::loan::payload::Numerical::zeroed::<f64>(length)?,
            };
            if length != 0 {
                guard.acquired(false)?;
            }
            let mut components = vector(component_words)?;
            if component_words != 0 {
                guard.acquired(false)?;
            }
            components.resize(component_words, 0);
            let mut complete = vector(cell_words)?;
            if cell_words != 0 {
                guard.acquired(false)?;
            }
            complete.resize(cell_words, 0);
            let mut mask_words = vector(cell_words)?;
            if cell_words != 0 {
                guard.acquired(false)?;
            }
            mask_words.resize(cell_words, 0);
            let layout = Rc::new(LayoutRecord {
                axis: geometry.axis,
                components: geometry.layout.clone(),
                gather: None,
            });
            guard.acquired(false)?;
            let mask = Rc::new(MaskRecord {
                layout: layout_version,
                words: mask_words,
            });
            guard.acquired(false)?;
            let rounded = match geometry.format {
                Format::Binary32 => slab_bytes::<f32>(length)?,
                Format::Binary64 => slab_bytes::<f64>(length)?,
            };
            let payload = debit(
                identity,
                AllocationKind::Numerical,
                Some(geometry.format),
                length,
                rounded,
                &mut debit_records,
                &plan.debit_slots,
            )?;
            let components_token = debit(
                identity,
                AllocationKind::Tracking,
                None,
                0,
                component_words * 8,
                &mut debit_records,
                &plan.debit_slots,
            )?;
            let complete_token = debit(
                identity,
                AllocationKind::Tracking,
                None,
                0,
                cell_words * 8,
                &mut debit_records,
                &plan.debit_slots,
            )?;
            let _layout_token = debit(
                identity,
                AllocationKind::Owner,
                None,
                0,
                rc_bytes::<LayoutRecord>(),
                &mut debit_records,
                &plan.debit_slots,
            )?;
            let _mask_token = debit(
                identity,
                AllocationKind::Filled,
                None,
                0,
                rc_bytes::<MaskRecord>() + cell_words * 8,
                &mut debit_records,
                &plan.debit_slots,
            )?;
            channels.push(GeneralLoanChannel {
                occupation,
                axis: geometry.axis,
                extent,
                format: geometry.format,
                layout,
                mask,
                payload: crate::loan::payload::LoanChannel {
                    matrix,
                    components,
                    complete,
                    tokens: [payload, components_token, complete_token],
                },
            });
            occupations.push(occupation);
            descriptor_records.push(DescriptorRecord::GeneralChannel(GeneralChannelDescriptor {
                identity: GeneralChannelIdentity {
                    group: identity,
                    ordinal,
                    channel: channel_key,
                },
                filled: false,
            }));
            layout_records.push(Native::Reserved(identity.root));
            mask_records.push(Native::Reserved(identity.root));
            let scalar_bytes = match geometry.format {
                Format::Binary32 => size_of::<f32>(),
                Format::Binary64 => size_of::<f64>(),
            };
            initialized_payload_bytes =
                initialized_payload_bytes.saturating_add(length.saturating_mul(scalar_bytes));
            initialized_tracking_bytes = initialized_tracking_bytes
                .saturating_add(component_words.saturating_add(cell_words).saturating_mul(8));
            initialized_mask_words = initialized_mask_words.saturating_add(cell_words);
        }
        Ok::<(), LoanError>(())
    })();
    tracing::event!(name: "nrz.memory", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
        phase = "channel initialization", action = "initialize", kind = "scalar payload",
        count = initialized_payload_bytes, unit = "bytes",
        outcome = if initialization.is_ok() { "completed" } else { "refused" },
        complete = initialization.is_ok(), loss = initialization.is_err());
    tracing::event!(name: "nrz.memory", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
        phase = "channel initialization", action = "initialize", kind = "tracking",
        count = initialized_tracking_bytes, unit = "bytes",
        outcome = if initialization.is_ok() { "completed" } else { "refused" },
        complete = initialization.is_ok(), loss = initialization.is_err());
    tracing::event!(name: "nrz.mask", target: "nrz::work", tracing::Level::TRACE,
        family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
        phase = "channel initialization", action = "initialize", kind = "filled mask",
        count = initialized_mask_words, unit = "words",
        outcome = if initialization.is_ok() { "completed" } else { "refused" },
        complete = initialization.is_ok(), loss = initialization.is_err());
    initialization?;
    let published = vector(request.geometry.len())?;
    if !request.geometry.is_empty() {
        guard.acquired(false)?;
    }
    let mut qualified = vector(request.geometry.len())?;
    if !request.geometry.is_empty() {
        guard.acquired(false)?;
    }
    qualified.resize(request.geometry.len(), None);
    let mut sincos = if let (Some(member), Some(inventory)) = (request.sincos.as_ref(), plan.member)
    {
        crate::loan::charge(budget, inventory.initialization)?;
        let member_initialization = (|| {
            let mut detached = Detached::new(
                member.capacity,
                member.scratch_slots,
                member.format,
                &mut guard,
            )?;
            if let Some(readiness) = &checked.named_ready {
                match readiness {
                    NamedReady::Singleton(covered) => {
                        let demanded = request.roots.iter().all(|root| *root);
                        detached.demand[0] = u64::from(demanded);
                        detached.ready[0] = u64::from(demanded && *covered);
                    }
                    NamedReady::Entries(covered) => {
                        if covered.len() != member.capacity {
                            return Err(LoanError::LayoutMismatch);
                        }
                        for (cell, row_covered) in covered.iter().copied().enumerate() {
                            let mask = 1_u64 << (cell % 64);
                            if request.roots[cell] {
                                detached.demand[cell / 64] |= mask;
                                if row_covered {
                                    detached.ready[cell / 64] |= mask;
                                }
                            }
                        }
                    }
                }
            }
            let mut records = if let Some(tile) = &member.tile {
                NativeRecords::new_entries(tile, member.plan, member.capacity, &mut guard)?
            } else {
                NativeRecords::new(member.format, member.plan, member.capacity, &mut guard)?
            };
            if member.tile.is_none()
                && (member.operation.named_point().is_some()
                    || member.operation.interval().is_some())
            {
                let points = match &mut records {
                    NativeRecords::Binary32(records) => &mut records.points,
                    NativeRecords::Binary64(records) => &mut records.points,
                    NativeRecords::Entry32(_) | NativeRecords::Entry64(_) => {
                        return Err(LoanError::UnsupportedContract);
                    }
                    NativeRecords::Isolation32(_)
                    | NativeRecords::Isolation64(_)
                    | NativeRecords::Phase32(_)
                    | NativeRecords::Phase64(_) => {
                        return Err(LoanError::WrongLoan);
                    }
                };
                points.copy_from_slice(&member.point_selections);
            }
            Ok::<_, LoanError>((detached, records))
        })();
        let initialized_bytes = member_initialization.as_ref().map_or(0, |(detached, _)| {
            let words = detached.demand.len().saturating_add(detached.ready.len());
            NativeRecords::inventory(member.format, member.plan, member.capacity)
                .map_or(0, |(_, bytes)| bytes)
                .saturating_add(words.saturating_mul(8))
        });
        tracing::event!(name: "nrz.memory", target: "nrz::work", tracing::Level::TRACE,
            family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
            phase = "member initialization", action = "initialize", kind = "member records",
            count = initialized_bytes, unit = "bytes",
            outcome = if member_initialization.is_ok() { "completed" } else { "refused" },
            complete = member_initialization.is_ok(), loss = member_initialization.is_err());
        let (detached, records) = member_initialization?;
        let law = Box::new(crate::loan::retained_law::RetainedLawAttachment::empty());
        guard.acquired(false)?;
        let retained = Box::new(RetainedPayload {
            plan: member.plan,
            operation: None,
            law,
            records: std::cell::RefCell::new(records),
            mapped: Vec::new(),
            dependencies: Vec::new(),
        });
        guard.acquired(false)?;
        if member.mapped.capacity() != 0 {
            // The request already owns this backing; successful admission moves it
            // into the retained payload without allocating a second copy.
            guard.acquired(false)?;
        }
        if member.dependencies.capacity() != 0 {
            guard.acquired(false)?;
        }
        if let Some(tile) = &member.tile {
            // Successful admission moves these request-owned backings into the tile.
            for present in [
                tile.records.rows.capacity() != 0,
                tile.records.dependencies.capacity() != 0,
                tile.prepared.capacity() != 0,
                member.plan.points != 0,
            ] {
                if present {
                    guard.acquired(false)?;
                }
            }
        }
        Some((detached, retained))
    } else {
        None
    };
    let isolation =
        if let (Some(member), Some(inventory)) = (request.isolation.first(), plan.member) {
            crate::loan::charge(budget, inventory.initialization)?;
            let mut detached = Detached::new(member.queries.len(), 0, member.format, &mut guard)?;
            for index in 0..member.queries.len() {
                detached.demand[index / 64] |= 1_u64 << (index % 64);
            }
            let outcomes = vector(member.queries.len())?;
            guard.acquired(false)?;
            let status = vector(member.capacity)?;
            guard.acquired(false)?;
            guard.acquired(false)?;
            guard.acquired(false)?;
            guard.acquired(false)?;
            guard.acquired(false)?;
            Some((detached, outcomes, status))
        } else {
            None
        };
    let mut phase = if let (Some(member), Some(inventory)) = (request.phase.first(), plan.member) {
        crate::loan::charge(budget, inventory.initialization)?;
        let phase_plan = member.plan()?;
        let prepared = match member.format() {
            Format::Binary32 => PhasePrepared::Binary32(
                phase_detached32(phase_plan.capacity, &mut guard)?,
                phase_outcomes(phase_plan.capacity, &mut guard)?,
                phase_status(phase_plan.alternatives, &mut guard)?,
            ),
            Format::Binary64 => PhasePrepared::Binary64(
                phase_detached64(phase_plan.capacity, &mut guard)?,
                phase_outcomes(phase_plan.capacity, &mut guard)?,
                phase_status(phase_plan.alternatives, &mut guard)?,
            ),
        };
        let mut prepared = prepared;
        phase_initialize(
            &mut prepared,
            member,
            &request.roots,
            checked.phase_ready.as_deref().unwrap_or(&[]),
        )?;
        guard.acquired(false)?;
        guard.acquired(false)?;
        guard.acquired(false)?;
        if let Some(member) = request.phase.first() {
            if member.row_capacity() != 0 {
                guard.acquired(false)?;
            }
            if member.dependency_capacity() != 0 {
                guard.acquired(false)?;
            }
        }
        Some(prepared)
    } else {
        None
    };
    let bundle = Rc::new(GeneralBundleOwner {
        payload: std::cell::OnceCell::new(),
        sincos: std::cell::OnceCell::new(),
    });
    guard.acquired(false)?;
    let witness = Rc::new(GeneralLiveness {
        identity,
        receipt: receipt_id,
    });
    guard.acquired(false)?;
    let core_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        add(
            size_of::<GeneralCore>(),
            plan.member.map_or(0, |item| item.core_bytes),
        )?,
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _bundle_token = debit(
        identity,
        AllocationKind::Owner,
        request.sincos.as_ref().map_or_else(
            || {
                request
                    .phase
                    .first()
                    .map(crate::loan::retained_phase::PhaseApplicationRequest::format)
                    .or_else(|| request.isolation.first().map(|member| member.format))
            },
            |member| Some(member.format),
        ),
        plan.member.map_or(0, |item| item.elements),
        add(
            rc_bytes::<GeneralBundleOwner>(),
            plan.member.map_or(0, |item| item.bundle_bytes),
        )?,
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let use_record_index = GeneralHeaderDebit::Use.index(request.geometry.len())?;
    if debit_records.len() != use_record_index {
        return Err(LoanError::WrongLoan);
    }
    let use_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        rc_bytes::<GeneralUseRecord>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let witness_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        rc_bytes::<GeneralLiveness>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let group_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        size_of::<GeneralGroup>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _group_channels_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        occupations.capacity() * size_of::<GeneralChannelOccupation>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let locator_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        plan.debit_count * size_of::<(usize, u64)>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let core_channels_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        channels.capacity() * size_of::<GeneralLoanChannel>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _published_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        published.capacity() * size_of::<crate::loan::registry::GeneralPublishedChannel>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _qualified_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        qualified.capacity() * size_of::<Option<GeneralQualifiedMaskVersion>>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let roots_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        request.roots.capacity(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let coverage_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        coverage.capacity(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _external_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        external.capacity() * size_of::<GeneralExternalUse>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _selections_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        request.selections.capacity() * size_of::<ExternalPinSelection>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _incidence_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        checked.rows.retained_bytes()? - size_of::<ForwardIncidence>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let _membership_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        request.declaration.retained_bytes(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    let covers_token = debit(
        identity,
        AllocationKind::Owner,
        None,
        0,
        covers.capacity() * size_of::<crate::binding::symbols::RegionCover>(),
        &mut debit_records,
        &plan.debit_slots,
    )?;
    for cover in &covers {
        let _ = debit(
            identity,
            AllocationKind::Owner,
            None,
            0,
            cover.versions.capacity() * size_of::<std::cell::Cell<u64>>(),
            &mut debit_records,
            &plan.debit_slots,
        )?;
    }
    if debit_records.len() != plan.debit_count {
        return Err(LoanError::WrongLoan);
    }
    let initial = Rc::new(GeneralUseRecord {
        identity: use_token.key,
        account: identity.account,
        group: identity,
        bundle: Rc::clone(&bundle),
        token: use_token,
    });
    guard.acquired(false)?;
    debit_records[use_record_index].kind = AllocationKind::GeneralUse(Rc::downgrade(&initial));
    let mut locators = vector(plan.debit_count)?;
    guard.acquired(false)?;
    locators.extend(
        debit_records
            .iter()
            .enumerate()
            .map(|(index, record)| (plan.debit_slots[index], record.key)),
    );
    let group = Box::new(GeneralGroup {
        identity,
        channels: occupations.into_boxed_slice(),
        debits: locators.into_boxed_slice(),
        group_debit: (group_token.slot, group_token.key),
        locator_debit: (locator_token.slot, locator_token.key),
        state: GeneralState::Reserved,
        outcome: GeneralTerminal::Pending,
        delivered: false,
    });
    guard.acquired(false)?;
    let descriptors = descriptor_plan.bind(descriptor_records)?;
    let layouts = layout_plan.bind(layout_records)?;
    let masks = mask_plan.bind(mask_records)?;
    let shell = Box::<GeneralCore>::new_uninit();
    guard.acquired(false)?;
    let cleanup = guard.finish()?;
    let request = original_request
        .take()
        .expect("checked preparation owns the request");
    let sincos = if let Some(member) = request.sincos {
        let (detached, mut retained) = sincos.take().expect("checked member preflight");
        if let Some(tile) = member.tile {
            let crate::loan::retained_sincos::payload::EntryTileRequest {
                records,
                prepared,
                laws,
                operations,
                ..
            } = *tile;
            match (retained.records.get_mut(), prepared) {
                (
                    NativeRecords::Entry32(entry),
                    crate::loan::retained_sincos::payload::EntryPreparedRows::Binary32(rows),
                ) => {
                    entry.records = records;
                    entry.native.points = std::mem::take(&mut entry.records.points);
                    entry.prepared = rows;
                    let mut first = crate::loan::retained_law::RetainedLawAttachment::empty();
                    first.install_sincos(member.law);
                    entry.laws.push(first);
                    for law in laws {
                        let mut attachment =
                            crate::loan::retained_law::RetainedLawAttachment::empty();
                        attachment.install_sincos(law);
                        entry.laws.push(attachment);
                    }
                    entry.operations.push(member.operation);
                    entry.operations.extend(operations);
                }
                (
                    NativeRecords::Entry64(entry),
                    crate::loan::retained_sincos::payload::EntryPreparedRows::Binary64(rows),
                ) => {
                    entry.records = records;
                    entry.native.points = std::mem::take(&mut entry.records.points);
                    entry.prepared = rows;
                    let mut first = crate::loan::retained_law::RetainedLawAttachment::empty();
                    first.install_sincos(member.law);
                    entry.laws.push(first);
                    for law in laws {
                        let mut attachment =
                            crate::loan::retained_law::RetainedLawAttachment::empty();
                        attachment.install_sincos(law);
                        entry.laws.push(attachment);
                    }
                    entry.operations.push(member.operation);
                    entry.operations.extend(operations);
                }
                _ => unreachable!("checked tile format agrees with its native shell"),
            }
        } else {
            retained.operation = Some(member.operation);
            retained.law.install_sincos(member.law);
            retained.mapped = member.mapped;
            retained.dependencies = member.dependencies;
        }
        bundle
            .sincos
            .set(retained)
            .expect("private member destination is empty");
        Some(detached)
    } else {
        None
    };
    let sincos = if let Some(member) = request.phase.into_iter().next() {
        use crate::loan::retained_phase::{
            application::{Application, MemberRequest},
            payload::PhaseRetained,
        };
        let prepared = phase.take().expect("checked phase member preflight");
        let (detached, records, law) = match (member.inner, prepared) {
            (
                Application::Binary32(member),
                PhasePrepared::Binary32(detached, outcomes, status),
            ) => {
                let MemberRequest {
                    operation,
                    law,
                    rows,
                    dependencies,
                    epsilon,
                    components,
                    max_rows,
                    ..
                } = *member;
                let records = NativeRecords::Phase32(Box::new(PhaseRetained {
                    operation,
                    rows,
                    outcomes,
                    status,
                    dependencies,
                    components,
                    max_rows,
                    epsilon,
                }));
                (detached, records, law)
            }
            (
                Application::Binary64(member),
                PhasePrepared::Binary64(detached, outcomes, status),
            ) => {
                let MemberRequest {
                    operation,
                    law,
                    rows,
                    dependencies,
                    epsilon,
                    components,
                    max_rows,
                    ..
                } = *member;
                let records = NativeRecords::Phase64(Box::new(PhaseRetained {
                    operation,
                    rows,
                    outcomes,
                    status,
                    dependencies,
                    components,
                    max_rows,
                    epsilon,
                }));
                (detached, records, law)
            }
            _ => unreachable!("checked phase format agrees with its native shell"),
        };
        let mut attachment = crate::loan::retained_law::RetainedLawAttachment::empty();
        attachment.install_phase(law);
        let retained = Box::new(RetainedPayload {
            plan: crate::loan::retained_sincos::stages::StagePlan::phase_shell(),
            operation: None,
            law: Box::new(attachment),
            records: std::cell::RefCell::new(records),
            mapped: Vec::new(),
            dependencies: Vec::new(),
        });
        bundle
            .sincos
            .set(retained)
            .expect("private member destination is empty");
        Some(detached)
    } else {
        sincos
    };
    let sincos = request
        .isolation
        .into_iter()
        .next()
        .map_or(sincos, |member| {
            let (detached, outcomes, status) = isolation.expect("checked cover preflight");
            let records = member.install(outcomes, status);
            let retained = Box::new(RetainedPayload {
                plan: crate::loan::retained_sincos::stages::StagePlan::phase_shell(),
                operation: None,
                law: Box::new(crate::loan::retained_law::RetainedLawAttachment::empty()),
                records: std::cell::RefCell::new(records),
                mapped: Vec::new(),
                dependencies: Vec::new(),
            });
            bundle
                .sincos
                .set(retained)
                .expect("private member destination is empty");
            Some(detached)
        });
    external.extend(
        request
            .external
            .into_iter()
            .map(crate::loan::GeneralInputUse::into_record),
    );
    let core = Box::write(
        shell,
        GeneralCore {
            identity,
            declaration: request.declaration,
            covers,
            channels: channels.into_boxed_slice(),
            incidence: checked.rows,
            roots: request.roots,
            external_coverage: coverage,
            external,
            selections: request.selections,
            published,
            qualified,
            bundle,
            initial,
            cleanup,
            headers: [core_token, witness_token],
            discarded: [
                core_channels_token,
                roots_token,
                coverage_token,
                covers_token,
            ],
            witness,
        },
    );
    Ok(Prepared {
        core,
        sincos,
        group,
        descriptors,
        layouts,
        masks,
        debits: debit_records,
        debit_slots: plan.debit_slots,
        revision: plan.revision,
    })
}

/// The no-fail phase installs one root, its channels and all prepaid debits atomically.
fn install(heap: &mut Heap, mut prepared: Prepared) -> OwnedGeneralLoan {
    let identity = prepared.core.identity;
    heap.descriptors.slots.publish(prepared.descriptors);
    heap.masks.layouts.publish(prepared.layouts);
    heap.masks.masks.publish(prepared.masks);
    while heap.loans.groups.len() < heap.descriptors.slots.scan_work() {
        heap.loans.groups.push(None);
    }
    prepared.group.state = GeneralState::Out(Rc::downgrade(&prepared.core.witness));
    heap.loans.groups[identity.root.slot] = Some(GroupEntry::General(prepared.group));
    for (index, debit) in prepared.debits.into_iter().enumerate() {
        heap.loans.install(prepared.debit_slots[index], debit);
    }
    heap.loans.pending += 1;
    heap.loans.revision = prepared.revision;
    OwnedGeneralLoan {
        core: prepared.core,
        sincos: prepared.sincos,
    }
}
