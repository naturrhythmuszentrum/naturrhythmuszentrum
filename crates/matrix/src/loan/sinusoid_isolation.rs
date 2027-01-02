// SPDX-License-Identifier: AGPL-3.0-only
//! Native covering snapshots retain a single immutable physical forest per question.
use super::{
    ExecutionAccount, GeneralBundlePin, GeneralInputUse, GeneralLoanTicket, GeneralNativeRequest,
    LoanError, charge,
    registry::GeneralUseRecord,
    retained_sincos::payload::{MemberInventory, NativeRecords, RetainedPayload},
};
use crate::{Heap, storage::Format};
use nrz_bindings::{
    IsolationDisposition as Disposition, IsolationLeaf as Leaf, IsolationNodeStatus as Status,
    ManagedRole, ManagedSymbol, ManagedTarget, OwnedSinusoidIsolation,
};
use std::marker::PhantomData;

mod batch;
pub(super) mod export;
#[cfg(test)]
mod tests;

/// Limits on the live source ancestry traversed at each authentication.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct IsolationAncestryAllowance {
    /// Distinct publications including all direct parents.
    pub nodes: usize,
    /// Maximum ancestor edges inspected.
    pub edges: usize,
}

/// One ordered collection of authenticated forests with a shared output axis.
#[derive(Debug)]
pub struct SinusoidIsolationApplicationRequest {
    /// Moved exact authorities.
    pub(super) queries: Vec<OwnedSinusoidIsolation>,
    /// Reserved extent including inactive suffix.
    pub(super) capacity: usize,
    /// Selected scalar partition.
    pub(super) format: Format,
    /// Predeclared graph traversal bounds.
    allowance: IsolationAncestryAllowance,
}

/// A split and a spare position both have inactive native coverage.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IsolationKind {
    /// Internal or spare position.
    Inactive,
    /// Checked separation.
    RootFree,
    /// Unique event with original request match.
    Isolated(Disposition),
    /// Checked anchor with its upper selector, ownership and emission.
    Endpoint(bool, bool, Disposition),
    /// Explicit remaining obligation.
    Unresolved,
}

/// Original association and independent numerical availability.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub struct IsolationStatus {
    /// Original query.
    pub query: usize,
    /// Original root within that query.
    pub parameter: usize,
    /// Local certificate ordinal.
    pub node: usize,
    /// Checked event class.
    pub kind: IsolationKind,
    /// Joint filled export.
    pub numerical: bool,
}

impl IsolationStatus {
    /// Only owned requested events with joint coverage can expose a bracket.
    const fn emits(self) -> bool {
        self.numerical
            && matches!(
                self.kind,
                IsolationKind::Isolated(Disposition::Emit)
                    | IsolationKind::Endpoint(_, true, Disposition::Emit)
            )
    }
}

/// Independent exact conclusion for one original query.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(C)]
pub struct IsolationOutcome {
    /// Start of its native node range.
    pub start: usize,
    /// Number of original certificate nodes.
    pub count: usize,
    /// All original obligations settled.
    pub complete: bool,
}

/// Immutable records and format marker share one boxed shell.
#[derive(Debug)]
pub(super) struct IsolationRetained<P> {
    /// Original authority.
    pub(super) request: SinusoidIsolationApplicationRequest,
    /// One outcome per question.
    pub(super) outcomes: Vec<IsolationOutcome>,
    /// One status per slot.
    pub(super) rows: Vec<IsolationStatus>,
    /// Format sealed by admission.
    scalar: PhantomData<P>,
}

/// Private inactive sentinel.
const EMPTY: IsolationStatus = IsolationStatus {
    query: usize::MAX,
    parameter: usize::MAX,
    node: usize::MAX,
    kind: IsolationKind::Inactive,
    numerical: false,
};

/// Classify one authenticated terminal.
pub(super) fn classify(node: &nrz_bindings::IsolationNode) -> IsolationKind {
    let Status::Terminal(leaf) = &node.status else {
        return IsolationKind::Inactive;
    };
    match leaf.as_ref() {
        Leaf::RootFree(_) => IsolationKind::RootFree,
        Leaf::Isolated(_, d) => IsolationKind::Isolated(*d),
        Leaf::Endpoint(upper, _, _, _, d) => {
            IsolationKind::Endpoint(*upper, node.window.owned[usize::from(*upper)], *d)
        }
        Leaf::Unresolved(..) => IsolationKind::Unresolved,
    }
}

/// Even two untouched mask slots have different publication or channel identities.
fn matches_source(
    ordinal: usize,
    actual: [u64; 5],
    use_ordinal: usize,
    publication: [u64; 5],
) -> bool {
    ordinal == use_ordinal && actual == publication
}

impl SinusoidIsolationApplicationRequest {
    /// Move ordered questions and their finite ancestry traversal limits.
    #[must_use]
    pub const fn new(
        queries: Vec<OwnedSinusoidIsolation>,
        capacity: usize,
        format: super::GeneralScalarFormat,
        allowance: IsolationAncestryAllowance,
    ) -> Self {
        Self {
            queries,
            capacity,
            format: format.native(),
            allowance,
        }
    }

    /// Check the full declaration and every live original selection before reservation.
    pub(super) fn validate(
        &self,
        native: &GeneralNativeRequest,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "cover admission validation",
            |ledger| {
                charge(ledger, 1)?;
                self.validate_layout(native, ledger)
            },
        )?;
        self.authenticate(
            heap,
            native.external.iter().map(|source| match source {
                GeneralInputUse::General(pin) => Ok(pin.record.as_ref()),
                _ => Err(LoanError::UnsupportedContract),
            }),
            account,
        )
    }

    /// Price the complete retained forest before reserving native rows.
    fn validate_evidence(&self, ledger: &nrz_bindings::Budget) -> Result<(), LoanError> {
        let n = self.capacity;
        let mut count = 0;
        let mut evidence_bytes = 0_u64;
        for q in &self.queries {
            evidence_bytes = evidence_bytes
                .checked_add(q.retained_payload_bytes())
                .ok_or(LoanError::ByteOverflow)?;
            count = usize::checked_add(count, q.certificate().nodes.len())
                .ok_or(LoanError::CountOverflow)?;
            if count > n {
                return Err(LoanError::LayoutMismatch);
            }
        }
        let location = nrz_bindings::readings::algebra::Location::new("cover retained payload");
        ledger.check(
            nrz_bindings::readings::algebra::limits::BudgetKind::OutputBytes,
            evidence_bytes,
            location,
        )?;
        ledger.check(
            nrz_bindings::readings::algebra::limits::BudgetKind::StagedPayloadBytes,
            evidence_bytes,
            location,
        )?;
        Ok(())
    }

    /// Check only geometry, bindings and evidence storage before ancestry.
    fn validate_layout(
        &self,
        native: &GeneralNativeRequest,
        ledger: &mut nrz_bindings::Budget,
    ) -> Result<(), LoanError> {
        let n = self.capacity;
        let channels = native.declaration.inventory().channels();
        let size = n.checked_mul(4).ok_or(LoanError::CountOverflow)?;

        if self.queries.is_empty()
            || n == 0
            || native.geometry.len() != 4
            || channels.len() != 4
            || native.roots.len() != size
            || !native.selections.is_empty()
        {
            return Err(LoanError::LayoutMismatch);
        }
        charge(
            ledger,
            size.checked_add(self.queries.len())
                .ok_or(LoanError::CountOverflow)?,
        )?;
        self.validate_evidence(ledger)?;
        let time = nrz_bindings::LcQuantity::NaturalTime
            .descriptor()
            .map_err(|_| LoanError::TargetMismatch)?;
        for (i, g) in native.geometry.iter().enumerate() {
            let role = if i < 2 {
                ManagedRole::Value
            } else {
                ManagedRole::NumericalError
            };
            if g.axis != native.geometry[0].axis
                || g.axis.capacity() != n
                || g.format != self.format
                || g.layout.extent().columns() != 1
                || g.layout.extent().rows() != n
                || channels[i].role() != role
                || !native.roots[i * n..(i + 1) * n].iter().all(|v| *v)
            {
                return Err(LoanError::LayoutMismatch);
            }
            let ManagedSymbol::Quantity(symbol) = channels[i].symbol() else {
                return Err(LoanError::TargetMismatch);
            };
            for prior in &channels[..i] {
                let ManagedSymbol::Quantity(other) = prior.symbol() else {
                    return Err(LoanError::TargetMismatch);
                };
                if symbol.shares_graph(other) && symbol.node() == other.node() {
                    return Err(LoanError::TargetMismatch);
                }
            }
            if i < 2 {
                symbol
                    .check_descriptor(&time)
                    .map_err(|_| LoanError::TargetMismatch)?;
            } else {
                let ManagedSymbol::Quantity(value) = channels[i - 2].symbol() else {
                    return Err(LoanError::TargetMismatch);
                };
                if !value.shares_graph(symbol) || symbol.target() != Some(value.node()) {
                    return Err(LoanError::TargetMismatch);
                }
            }
            if symbol.shape() != [u32::try_from(n).map_err(|_| LoanError::CountOverflow)?, 1]
                || channels[i].targets().len() != n
            {
                return Err(LoanError::LayoutMismatch);
            }
            if i < 2
                && channels[i]
                    .targets()
                    .iter()
                    .any(|targets| !targets.is_empty())
            {
                return Err(LoanError::TargetMismatch);
            }
            if i >= 2 {
                for (row, targets) in channels[i].targets().iter().enumerate() {
                    if !matches!(targets.as_slice(),[ManagedTarget::Local{channel,entry}] if *channel==i-2 && *entry==row)
                    {
                        return Err(LoanError::TargetMismatch);
                    }
                }
            }
        }
        Ok(())
    }

    /// Recheck live occupations before ownership transfer at both boundaries.
    pub(super) fn authenticate<'a>(
        &self,
        heap: &Heap,
        parents: impl ExactSizeIterator<Item = Result<&'a GeneralUseRecord, LoanError>> + Clone,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        charge(&mut account.ledger, self.queries.len())?;
        let mut sources = self
            .queries
            .iter()
            .flat_map(OwnedSinusoidIsolation::sources);
        for (ordinal, parent) in parents.clone().enumerate() {
            charge(&mut account.ledger, 2)?;
            let source = sources.next().ok_or(LoanError::TargetMismatch)?;
            let record = parent?;
            if !matches_source(
                ordinal,
                record.channel_identity(source.channel)?,
                source.use_ordinal,
                source.publication,
            ) || !record.qualified_external(source.channel, &source.symbol, source.entry)?
            {
                return Err(LoanError::TargetMismatch);
            }
        }
        if sources.next().is_some() {
            return Err(LoanError::TargetMismatch);
        }
        let IsolationAncestryAllowance { nodes, edges } = self.allowance;
        charge(&mut account.ledger, nodes)?;
        let scratch_bytes = nodes
            .checked_mul(size_of::<Option<GeneralLoanTicket>>())
            .ok_or(LoanError::ByteOverflow)?;
        account.ledger.check(
            nrz_bindings::readings::algebra::limits::BudgetKind::StagedPayloadBytes,
            scratch_bytes as u64,
            nrz_bindings::readings::algebra::Location::new("cover ancestor scratch"),
        )?;
        let mut scratch = super::vector(nodes)?;
        scratch.resize(nodes, None::<GeneralLoanTicket>);
        GeneralBundlePin::walk_contraction_ancestry(
            heap,
            parents.enumerate().map(|(i, r)| {
                Ok((
                    r?,
                    if i == 0 { nodes } else { 0 },
                    if i == 0 { edges } else { 0 },
                ))
            }),
            &mut scratch,
            account,
        )?;
        Ok(())
    }

    /// Count only new owner allocations. The original graph is moved once.
    pub(super) fn inventory(&self) -> Result<MemberInventory, LoanError> {
        let mut inventory =
            Self::snapshot_inventory(self.queries.len(), self.capacity, self.queries.capacity())?;
        for question in &self.queries {
            let bytes = usize::try_from(question.retained_payload_bytes())
                .map_err(|_| LoanError::ByteOverflow)?;
            let backing = bytes
                .checked_sub(size_of::<OwnedSinusoidIsolation>())
                .ok_or(LoanError::ByteOverflow)?;
            inventory.bundle_bytes = inventory
                .bundle_bytes
                .checked_add(backing)
                .ok_or(LoanError::ByteOverflow)?;
            inventory.edges = inventory
                .edges
                .checked_add(6)
                .and_then(|n| n.checked_add(question.sources().len()))
                .ok_or(LoanError::CountOverflow)?;
        }
        Ok(inventory)
    }

    /// The common plan prices reserved inactive slots as well as checked terminals.
    fn snapshot_inventory(c: usize, n: usize, owners: usize) -> Result<MemberInventory, LoanError> {
        let q = c.div_ceil(64);
        let retained = size_of::<RetainedPayload>()
            + size_of::<super::retained_law::RetainedLawAttachment>()
            + size_of::<IsolationRetained<f64>>();
        let bundle_bytes = owners
            .checked_mul(size_of::<OwnedSinusoidIsolation>())
            .and_then(|v| v.checked_add(retained))
            .and_then(|v| v.checked_add(c.checked_mul(size_of::<IsolationOutcome>())?))
            .and_then(|v| v.checked_add(n.checked_mul(size_of::<IsolationStatus>())?))
            .ok_or(LoanError::ByteOverflow)?;
        Ok(MemberInventory {
            core_bytes: 16 * q,
            bundle_bytes,
            elements: 0,
            allocations: 7 + usize::from(owners != 0),
            initialization: (2 * q)
                .checked_add(c)
                .and_then(|v| v.checked_add(n))
                .ok_or(LoanError::CountOverflow)?,
            edges: 0,
        })
    }

    /// Move the forest only after all fallible reservations have passed.
    pub(super) fn install(
        self,
        mut outcomes: Vec<IsolationOutcome>,
        mut rows: Vec<IsolationStatus>,
    ) -> NativeRecords {
        rows.resize(self.capacity, EMPTY);
        let mut start = 0_usize;
        for (query, item) in self.queries.iter().enumerate() {
            let forest = item.certificate();
            outcomes.push(IsolationOutcome {
                start,
                count: forest.nodes.len(),
                complete: forest.complete,
            });
            for (node, original) in forest.nodes.iter().enumerate() {
                let parameter = original.parent.map_or(node, |p| rows[start + p].parameter);
                rows[start + node] = IsolationStatus {
                    query,
                    parameter,
                    node,
                    kind: classify(original),
                    numerical: false,
                };
            }
            start += forest.nodes.len();
        }
        match self.format {
            Format::Binary32 => NativeRecords::Isolation32(Box::new(IsolationRetained {
                request: self,
                outcomes,
                rows,
                scalar: PhantomData,
            })),
            Format::Binary64 => NativeRecords::Isolation64(Box::new(IsolationRetained {
                request: self,
                outcomes,
                rows,
                scalar: PhantomData,
            })),
        }
    }
}

/// Immutable borrow tied to a current or historical qualified reader.
#[derive(Debug)]
pub struct IsolationReader<'a> {
    /// Sealed frozen sidecars.
    records: std::cell::Ref<'a, NativeRecords>,
    /// Original numerical owner.
    bundle: &'a super::registry::GeneralBundle,
    /// Funded execution identity.
    account: u64,
}

impl<'a> IsolationReader<'a> {
    /// Borrow the exact authority while the pin keeps its ancestors alive.
    pub(super) fn new(
        owner: &'a super::registry::GeneralBundleOwner,
        account: u64,
    ) -> Result<Self, LoanError> {
        let records = owner
            .sincos
            .get()
            .ok_or(LoanError::WrongLoan)?
            .records
            .try_borrow()
            .map_err(|_| LoanError::WrongLoan)?;
        if !matches!(
            &*records,
            NativeRecords::Isolation32(_) | NativeRecords::Isolation64(_)
        ) {
            return Err(LoanError::WrongLoan);
        }
        Ok(Self {
            records,
            bundle: owner.payload.get().ok_or(LoanError::WrongLoan)?,
            account,
        })
    }

    /// Checked question with independent exact completeness.
    #[must_use]
    pub fn outcome(&self, index: usize) -> Option<(&OwnedSinusoidIsolation, IsolationOutcome)> {
        match &*self.records {
            NativeRecords::Isolation32(r) => {
                Some((r.request.queries.get(index)?, *r.outcomes.get(index)?))
            }
            NativeRecords::Isolation64(r) => {
                Some((r.request.queries.get(index)?, *r.outcomes.get(index)?))
            }
            _ => None,
        }
    }

    /// Read the original partition association even when export failed.
    #[must_use]
    pub fn status(&self, index: usize) -> Option<IsolationStatus> {
        match &*self.records {
            NativeRecords::Isolation32(r) => r.rows.get(index).copied(),
            NativeRecords::Isolation64(r) => r.rows.get(index).copied(),
            _ => None,
        }
    }

    /// Return the four directed channels only for an emitting event.
    /// # Errors
    /// Refuses a foreign account, precision mismatch, missing channel or exhausted ledger.
    pub fn event<P: nrz_scalar::Scalar + 'static>(
        &self,
        index: usize,
        account: &mut ExecutionAccount,
    ) -> Result<Option<[P; 4]>, LoanError> {
        account.authenticate(self.account)?;
        charge(&mut account.ledger, 1)?;
        if self
            .bundle
            .channels
            .first()
            .is_none_or(|channel| channel.format != Format::of::<P>())
        {
            return Err(LoanError::LayoutMismatch);
        }
        let row = self.status(index).ok_or(LoanError::TargetMismatch)?;
        if !row.emits() {
            return Ok(None);
        }
        charge(&mut account.ledger, 4)?;
        let read = |channel| self.bundle.read_component::<P>(channel, index, 0);
        Ok(Some([read(0)?, read(1)?, read(2)?, read(3)?]))
    }
}

/// One checked replacement owns the unpublished destination and borrows the
/// current pin exclusively until publication or cancellation.
#[derive(Debug)]
pub struct IsolationReplacement<'a> {
    /// Previously published immutable owner.
    current: &'a mut GeneralBundlePin,
    /// Funded destination with its own proof and sources.
    loan: super::OwnedGeneralLoan,
}

impl<'a> IsolationReplacement<'a> {
    /// Match the incumbent's original sources before acquiring a new destination.
    /// General admission checks all new channel declarations and live occupations.
    ///
    /// # Errors
    /// Returns the original request on a changed question or refusal.
    #[expect(
        clippy::result_large_err,
        reason = "refusal returns the funded request intact"
    )]
    pub fn begin(
        current: &'a mut GeneralBundlePin,
        request: GeneralNativeRequest,
        heap: &mut Heap,
        account: &mut ExecutionAccount,
    ) -> Result<Self, (LoanError, GeneralNativeRequest)> {
        if let Err(error) = Self::corresponds(current, &request, account) {
            return Err((error, request));
        }
        match heap.request_general_loan(request, account) {
            super::GeneralLoanRequest::Granted(loan) => Ok(Self { current, loan }),
            super::GeneralLoanRequest::Refused(error, request) => Err((error, request)),
        }
    }

    /// The historical attachment identifies the obligation. Only admission can
    /// authenticate its current occupations.
    fn corresponds(
        current: &GeneralBundlePin,
        request: &GeneralNativeRequest,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        let view = current.historical_reader(account)?;
        let reader = view.isolation()?;
        account
            .ledger
            .with_work_phase(crate::loan::FAMILY, "isolation replacement", |ledger| {
                charge(ledger, 2)?;
                let [cover] = request.isolation.as_slice() else {
                    return Err(LoanError::LayoutMismatch);
                };
                for (index, next) in cover.queries.iter().enumerate() {
                    charge(ledger, 2)?;
                    let (old, _) = reader.outcome(index).ok_or(LoanError::LayoutMismatch)?;
                    for version in next.versions() {
                        charge(ledger, std::mem::size_of_val(version))?;
                    }
                    charge(ledger, 3)?;
                    old.check_same_waveform(next, ledger)
                        .map_err(|error| match error {
                            nrz_bindings::AdmissionError::Algebra(fault) => {
                                LoanError::Budget(fault)
                            }
                            _ => LoanError::LayoutMismatch,
                        })?;
                    if old.handles()[..3] != next.handles()[..3]
                        || old.versions() != next.versions()
                        || old.selection() != next.selection()
                        || old.window() != next.window()
                        || old.limits() != next.limits()
                        || old.cells().len() != next.cells().len()
                        || old.sources().len() != next.sources().len()
                        || (old.certificate().complete && !next.certificate().complete)
                    {
                        return Err(LoanError::LayoutMismatch);
                    }
                    for (before, after) in old.cells().iter().zip(next.cells()) {
                        charge(ledger, 2)?;
                        for _ in &after.bounds {
                            charge(ledger, 4)?;
                        }
                        if before.bounds != after.bounds || before.point != after.point {
                            return Err(LoanError::LayoutMismatch);
                        }
                    }
                    for (a, b) in old.sources().iter().zip(next.sources()) {
                        charge(ledger, 2 + std::mem::size_of_val(&a.publication))?;
                        if a.publication != b.publication
                            || a.channel != b.channel
                            || a.entry != b.entry
                            || a.use_ordinal != b.use_ordinal
                        {
                            return Err(LoanError::LayoutMismatch);
                        }
                    }
                }
                if reader.outcome(cover.queries.len()).is_some() {
                    return Err(LoanError::LayoutMismatch);
                }
                Ok(())
            })
    }

    /// Retry the directed export in the same detached destination.
    ///
    /// # Errors
    /// Leaves the owner available for repair or cancellation on refusal.
    pub fn export(
        &mut self,
        context: &nrz_scalar::ArithmeticContext,
        account: &mut ExecutionAccount,
    ) -> Result<(), LoanError> {
        self.loan.export_isolation(context, account)
    }

    /// Exchange pins only after the general publication commits.
    ///
    /// # Errors
    /// Returns the same unpublished destination for repair on late refusal.
    #[expect(
        clippy::result_large_err,
        reason = "repair keeps the original writable owner"
    )]
    pub fn publish(
        self,
        heap: &mut Heap,
        account: &mut ExecutionAccount,
    ) -> Result<GeneralBundlePin, (LoanError, Self)> {
        let Self { current, loan } = self;
        match heap.handback_general_loan(loan, account) {
            super::GeneralHandbackOutcome::Published(tile) => {
                Ok(std::mem::replace(current, tile.into_pin()))
            }
            super::GeneralHandbackOutcome::Repair(error, loan) => {
                Err((error, Self { current, loan }))
            }
        }
    }

    /// Return the prepaid owner to the ordinary cancellation route.
    #[must_use]
    pub fn into_loan(self) -> super::OwnedGeneralLoan {
        self.loan
    }
}
