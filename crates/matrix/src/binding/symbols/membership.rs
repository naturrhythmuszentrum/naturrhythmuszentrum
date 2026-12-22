// SPDX-License-Identifier: AGPL-3.0-only
//! Request-owned original symbol membership before native loan reservation.

use crate::heap::identity::Key;
use crate::{
    Heap,
    loan::{ExecutionAccount, LoanError},
};
use nrz_bindings::readings::algebra::{
    Location,
    limits::{Budget, BudgetKind, Limits},
};
use nrz_bindings::{
    ManagedInventory, ManagedSymbol, ManagedTarget, ParameterSymbol, QuantitySymbol,
};

/// Stable caller-ledger location for the preparation boundary.
const AT: Location = Location::new("managed symbol membership");
/// The existing binding cover owner charges its general-channel preparation separately.
const COVER_AT: Location = Location::new("managed general symbol covers");

impl Heap {
    /// Ask this heap's binding inventory to seal fresh channel membership.
    pub fn prepare_managed_membership(
        &self,
        request: ManagedMembershipRequest,
        account: &mut ExecutionAccount,
    ) -> ManagedMembershipOutcome {
        self.symbols
            .prepare_membership(self.scope, request, account)
    }
}

impl super::Inventory {
    /// The admitting binding store alone constructs a heap-scoped witness.
    #[expect(
        clippy::unused_self,
        reason = "the admitting store owns preparation without a population scan"
    )]
    fn prepare_membership(
        &self,
        scope: u64,
        request: ManagedMembershipRequest,
        account: &mut ExecutionAccount,
    ) -> ManagedMembershipOutcome {
        request.prepare(scope, account)
    }

    /// Prepare one ordered cover per planned native channel occupation before lending.
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "standalone cover preparation retains its charged entry"
        )
    )]
    pub(crate) fn prepare_general_covers(
        &mut self,
        declaration: u64,
        symbols: &[ManagedSymbol],
        keys: &[Key],
        cover_end: usize,
        limit: usize,
        budget: &mut Budget,
    ) -> Result<Vec<super::RegionCover>, LoanError> {
        self.prepare_general_covers_with_ownership(
            declaration,
            symbols,
            keys,
            cover_end,
            limit,
            budget,
            false,
        )
    }

    /// Native admission owns this cover construction within its checked tariff.
    pub(crate) fn prepare_general_covers_native_prepaid(
        &mut self,
        declaration: u64,
        symbols: &[ManagedSymbol],
        keys: &[Key],
        cover_end: usize,
        limit: usize,
        budget: &mut Budget,
    ) -> Result<Vec<super::RegionCover>, LoanError> {
        self.prepare_general_covers_with_ownership(
            declaration,
            symbols,
            keys,
            cover_end,
            limit,
            budget,
            true,
        )
    }

    /// Prepare one cover leaf with the caller's explicit tariff ownership.
    #[expect(
        clippy::too_many_arguments,
        reason = "cover ownership is an explicit phase boundary"
    )]
    fn prepare_general_covers_with_ownership(
        &mut self,
        declaration: u64,
        symbols: &[ManagedSymbol],
        keys: &[Key],
        cover_end: usize,
        limit: usize,
        budget: &mut Budget,
        native_owned: bool,
    ) -> Result<Vec<super::RegionCover>, LoanError> {
        if !native_owned {
            budget.work(1, COVER_AT)?;
        }
        if symbols.len() != keys.len() {
            return Err(LoanError::LayoutMismatch);
        }
        let channels = symbols.len();
        let mut entries = 0_usize;
        for symbol in symbols {
            let [rows, columns] = symbol.shape();
            let count = usize::try_from(u64::from(rows) * u64::from(columns))
                .map_err(|_| LoanError::CountOverflow)?;
            entries = entries.checked_add(count).ok_or(LoanError::CountOverflow)?;
        }
        // H positional visits, V initialized versions, and acquisition plus cleanup
        // for the cover array, possible table replacement, H version arrays and H edges.
        let visits = channels
            .checked_mul(5)
            .and_then(|total| total.checked_add(entries))
            .and_then(|total| total.checked_add(4))
            .ok_or(LoanError::CountOverflow)?;
        if !native_owned {
            budget.work(
                u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
                COVER_AT,
            )?;
        }
        let row = size_of::<Option<super::RegionCover>>();
        let max_slot = keys.iter().map(|key| key.slot).max().unwrap_or(0);
        let projected = if keys.is_empty() {
            self.entries.capacity()
        } else {
            self.entries
                .capacity()
                .max(max_slot.checked_add(1).ok_or(LoanError::CountOverflow)?)
        };
        if projected > cover_end {
            return Err(LoanError::ByteOverflow);
        }
        let staged = channels
            .checked_mul(size_of::<super::RegionCover>())
            .and_then(|bytes| {
                bytes.checked_add(entries.checked_mul(size_of::<std::cell::Cell<u64>>())?)
            })
            .and_then(|bytes| bytes.checked_add(cover_end.checked_mul(row)?))
            .and_then(|bytes| bytes.checked_add(self.entries.capacity().checked_mul(row)?))
            .ok_or(LoanError::ByteOverflow)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(staged).map_err(|_| LoanError::ByteOverflow)?,
            COVER_AT,
        )?;
        self.reserve_cover_table(cover_end, limit)?;
        #[cfg(test)]
        crate::loan::fault::before()?;
        let mut covers = super::super::buffer(channels)?;
        for (ordinal, (symbol, key)) in symbols.iter().zip(keys).enumerate() {
            let [rows, columns] = symbol.shape();
            let count = usize::try_from(u64::from(rows) * u64::from(columns))
                .map_err(|_| LoanError::CountOverflow)?;
            let stamp = crate::ValueStamp {
                id: crate::ValueId(crate::heap::identity::identity()?),
                version: crate::ValueVersion(1),
            };
            let cover = self.reserve_cover(
                *key,
                stamp,
                super::Sponsor::General {
                    symbol: symbol.clone(),
                    declaration,
                    ordinal,
                },
                count,
                limit,
            );
            let cover = match cover {
                Ok(cover) => cover,
                Err(error) => {
                    if native_owned {
                        tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
                            family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                            phase = "cover preparation", kind = "cover", action = "acquired",
                            count = covers.len(), unit = "records", outcome = "refused",
                            complete = true, loss = false);
                    }
                    return Err(error.into());
                }
            };
            covers.push(cover);
        }
        if native_owned {
            tracing::event!(name: "nrz.construct", target: "nrz::work", tracing::Level::TRACE,
                family = "matrix.loan", operation = "general native admission", tariff_revision = 1_u64,
                phase = "cover preparation", kind = "cover", action = "acquired",
                count = covers.len(), unit = "records", outcome = "completed",
                complete = true, loss = false);
        }
        Ok(covers)
    }

    /// Authenticate one installed cover before any native reclaim mutation.
    pub(crate) fn authenticate_general_cover(
        &self,
        declaration: u64,
        ordinal: usize,
        symbol: &ManagedSymbol,
        key: Key,
    ) -> Result<(), LoanError> {
        let cover = self.cover(key)?;
        let super::Sponsor::General {
            symbol: covered,
            declaration: actual,
            ordinal: position,
        } = &cover.sponsor
        else {
            return Err(LoanError::WrongLoan);
        };
        if *actual != declaration || *position != ordinal || covered.node() != symbol.node() {
            return Err(LoanError::WrongLoan);
        }
        Ok(())
    }

    /// Remove one authenticated general cover after the last published use retires.
    pub(crate) fn release_general_cover(&mut self, key: Key) {
        if let Some(slot) = self.entries.get_mut(key.slot) {
            debug_assert!(slot.as_ref().is_none_or(|cover| cover.readers.is_empty()));
            *slot = None;
        }
    }
}

/// Distinct descriptor slots with equal generations receive different cover identities.
/// ´test:unit:general-symbol-cover-stamps-distinct´
#[cfg(test)]
#[test]
fn general_symbol_cover_stamps_distinct() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{BindingSymbols, Descriptor};

    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut budget)?;
    let symbol = ManagedSymbol::Quantity(symbols.value().clone());
    let mut inventory = super::Inventory::default();
    let covers = inventory.prepare_general_covers(
        7,
        &[symbol.clone(), symbol],
        &[
            Key {
                slot: 0,
                generation: 1,
            },
            Key {
                slot: 1,
                generation: 1,
            },
        ],
        2,
        2,
        &mut budget,
    )?;
    assert_ne!(covers[0].stamp.id, covers[1].stamp.id);
    Ok(())
}

/// A root between selected cover slots cannot hide a cover beyond the admitted table end.
/// ´test:unit:general-symbol-cover-admitted-end´
#[cfg(test)]
#[test]
fn general_symbol_cover_admitted_end() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{BindingSymbols, Descriptor};

    let mut budget = Budget::new(Limits::default())?;
    let symbols =
        BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut budget)?;
    let selected = [
        ManagedSymbol::Quantity(symbols.value().clone()),
        ManagedSymbol::Quantity(symbols.value().clone()),
    ];
    // The non-cover root occupies slot 1; the selected channels occupy slots 0 and 2.
    let keys = [
        Key {
            slot: 0,
            generation: 1,
        },
        Key {
            slot: 2,
            generation: 1,
        },
    ];
    let mut inventory = super::Inventory::default();
    assert!(matches!(
        inventory.prepare_general_covers(7, &selected, &keys, 2, 3, &mut budget),
        Err(LoanError::ByteOverflow)
    ));
    assert!(inventory.entries.is_empty());
    let covers = inventory.prepare_general_covers(7, &selected, &keys, 3, 3, &mut budget)?;
    assert_eq!(covers.len(), 2);
    Ok(())
}

/// A checked semantic inventory with the original requested channel order.
#[derive(Debug)]
pub struct ManagedMembershipRequest {
    /// Original declarations in their native requested order.
    declared: Vec<ManagedSymbol>,
    /// Independently checked semantic roles and targets.
    inventory: ManagedInventory,
}

impl ManagedMembershipRequest {
    /// Keep the independently checked inventory and named channel declarations together.
    #[must_use]
    pub const fn new(declared: Vec<ManagedSymbol>, inventory: ManagedInventory) -> Self {
        Self {
            declared,
            inventory,
        }
    }

    /// Return the unchanged checked parts after preparation refuses.
    #[must_use]
    pub(crate) fn into_parts(self) -> (Vec<ManagedSymbol>, ManagedInventory) {
        (self.declared, self.inventory)
    }

    /// Seal original symbols after the binding inventory chooses the heap scope.
    fn prepare(self, scope: u64, account: &mut ExecutionAccount) -> ManagedMembershipOutcome {
        let account_identity = account.identity;
        let checked = account.ledger.with_work_phase(
            crate::loan::FAMILY,
            "managed membership preparation",
            |budget| self.check(budget),
        );
        let (identity, disposal_envelope, retained_bytes) = match checked {
            Ok(checked) => checked,
            Err(error) => return ManagedMembershipOutcome::Refused(error, self),
        };
        #[cfg(test)]
        if let Err(error) = crate::loan::fault::before() {
            return ManagedMembershipOutcome::Refused(error, self);
        }
        ManagedMembershipOutcome::Prepared(Box::new(ManagedMembership {
            heap_scope: scope,
            account: account_identity,
            identity,
            original: self.declared,
            inventory: self.inventory,
            disposal_envelope,
            retained_bytes,
        }))
    }

    /// Bound positional, nested owner and backing work before a witness is acquired.
    fn check(&self, budget: &mut Budget) -> Result<(u64, u64, usize), LoanError> {
        budget.work(1, AT)?;
        let channels = self.inventory.channels();
        let count = u64::try_from(self.declared.len()).map_err(|_| LoanError::CountOverflow)?;
        // A=1 is the boxed witness; F=0 because both graph-backed inputs move.
        // The last unit prepays destruction of that acquired owner.
        budget.work(count.checked_add(2).ok_or(LoanError::CountOverflow)?, AT)?;
        if channels.len() != self.declared.len() {
            return Err(LoanError::TargetMismatch);
        }
        let mut disposal_envelope = 0_u64;
        for (actual, declared) in channels.iter().zip(&self.declared) {
            if !same_original(actual.symbol(), declared) {
                return Err(LoanError::TargetMismatch);
            }
            disposal_envelope = disposal_envelope
                .checked_add(symbol_disposal_bound(declared, budget)?)
                .ok_or(LoanError::CountOverflow)?;
            for entry in actual.targets() {
                budget.work(1, AT)?;
                for target in entry {
                    budget.work(1, AT)?;
                    if let ManagedTarget::External { symbol, .. } = target {
                        disposal_envelope = disposal_envelope
                            .checked_add(symbol_disposal_bound(symbol, budget)?)
                            .ok_or(LoanError::CountOverflow)?;
                    }
                }
            }
        }
        let declared_bytes = self
            .declared
            .capacity()
            .checked_mul(size_of::<ManagedSymbol>())
            .ok_or(LoanError::ByteOverflow)?;
        let retained_bytes = size_of::<ManagedMembership>()
            .checked_add(declared_bytes)
            .and_then(|bytes| bytes.checked_add(self.inventory.backing_bytes()))
            .ok_or(LoanError::ByteOverflow)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(retained_bytes).map_err(|_| LoanError::ByteOverflow)?,
            AT,
        )?;
        let identity = crate::heap::identity::identity()?;
        Ok((identity, disposal_envelope, retained_bytes))
    }
}

/// Prepared membership keeps its graph owners without a heap-wide registration table.
#[derive(Debug)]
pub struct ManagedMembership {
    /// Nonreused numerical heap scope sealed during preparation.
    heap_scope: u64,
    /// Caller account identity sealed during preparation.
    account: u64,
    /// One fresh identity adopted by the native declaration.
    identity: u64,
    /// Exact graph-backed symbols retained in declaration order.
    original: Vec<ManagedSymbol>,
    /// Checked semantic inventory retained by move.
    inventory: ManagedInventory,
    /// Finite upper bound for final retained graph-owner release.
    disposal_envelope: u64,
    /// Box payload and all owned vector backings, without graph owners.
    retained_bytes: usize,
}

impl ManagedMembership {
    /// Return the original checked parts if later numerical admission refuses.
    #[must_use]
    pub(crate) fn into_parts(self) -> (Vec<ManagedSymbol>, ManagedInventory) {
        let Self {
            original,
            inventory,
            ..
        } = self;
        (original, inventory)
    }

    /// Fresh declaration identity adopted by the native general declaration.
    #[must_use]
    pub const fn identity(&self) -> u64 {
        self.identity
    }

    /// Complete retained semantic backing including the boxed witness header.
    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }

    /// Finite bound for disposing the retained graph owners after later graph growth.
    #[must_use]
    pub const fn disposal_envelope(&self) -> u64 {
        self.disposal_envelope
    }

    /// Ordered original symbols retained by this exact preparation.
    #[must_use]
    pub fn original(&self) -> &[ManagedSymbol] {
        &self.original
    }

    /// Authenticate this exact preparation and ordered native channel selection.
    ///
    /// The caller prepays the native channel visits before calling this comparison.
    /// # Errors
    /// Refuses a foreign heap, account, declaration or changed channel order.
    pub(crate) fn authenticate(
        &self,
        heap: &Heap,
        account: &ExecutionAccount,
        declaration: u64,
        selected: &[ManagedSymbol],
    ) -> Result<(), LoanError> {
        if self.heap_scope != heap.scope {
            return Err(LoanError::ForeignOwner);
        }
        if self.account != account.identity {
            return Err(LoanError::ForeignAccount);
        }
        if self.identity != declaration {
            return Err(LoanError::WrongLoan);
        }
        if selected.len() != self.original.len()
            || selected
                .iter()
                .zip(&self.original)
                .any(|(actual, original)| !same_original(actual, original))
        {
            return Err(LoanError::TargetMismatch);
        }
        Ok(())
    }

    /// Exact graph-backed inventory transferred to the native declaration.
    #[must_use]
    pub const fn inventory(&self) -> &ManagedInventory {
        &self.inventory
    }
}

/// Preparation owns either the complete witness or the unchanged request.
#[derive(Debug)]
pub enum ManagedMembershipOutcome {
    /// The existing binding owner sealed one request-specific membership.
    Prepared(Box<ManagedMembership>),
    /// No numerical reservation was attempted; the request may be inspected or retried.
    Refused(LoanError, ManagedMembershipRequest),
}

/// Compare variant and original CAS node identity without printable-name equivalence.
fn same_original(actual: &ManagedSymbol, expected: &ManagedSymbol) -> bool {
    matches!(
        (actual, expected),
        (ManagedSymbol::Quantity(_), ManagedSymbol::Quantity(_))
            | (ManagedSymbol::Parameter(_), ManagedSymbol::Parameter(_))
    ) && actual.node() == expected.node()
}

/// Cover a retained graph's possible later growth using its installed finite ceilings.
fn graph_bound(limits: &Limits) -> Result<u64, LoanError> {
    [
        1,
        limits.vertices,
        limits.edges,
        limits.source_bytes,
        limits.payload_bytes,
        limits.staged_vertices,
        limits.staged_edges,
        limits.staged_payload_bytes,
    ]
    .into_iter()
    .try_fold(0_u64, |sum, term| {
        sum.checked_add(term).ok_or(LoanError::CountOverflow)
    })
}

/// Bound immutable reading owners kept outside a mutable CAS graph payload.
fn reading_disposal_bound(
    reading: &nrz_bindings::readings::PhysicalReading,
    budget: &mut Budget,
) -> Result<u64, LoanError> {
    let mut bound = 1_u64;
    let entries = reading
        .entries()
        .iter()
        .chain(reading.family().entries())
        .chain(reading.family().original_entries());
    for entry in entries {
        budget.work(1, AT)?;
        bound = bound
            .checked_add(entry.logical_extent().ok_or(LoanError::CountOverflow)?)
            .ok_or(LoanError::CountOverflow)?;
    }
    for value in reading
        .map()
        .coefficients()
        .iter()
        .chain(reading.map().offsets())
    {
        budget.work(1, AT)?;
        let (numerator, denominator) = value.component_bits();
        bound = bound
            .checked_add(numerator.div_ceil(8))
            .and_then(|total| total.checked_add(denominator.div_ceil(8)))
            .ok_or(LoanError::CountOverflow)?;
    }
    budget.work(
        u64::try_from(reading.selection().indices().len()).map_err(|_| LoanError::CountOverflow)?,
        AT,
    )?;
    bound
        .checked_add(
            u64::try_from(reading.selection().indices().len())
                .map_err(|_| LoanError::CountOverflow)?,
        )
        .ok_or(LoanError::CountOverflow)
}

/// Include every retained source in an immutable declaration lineage.
fn quantity_disposal_bound(symbol: &QuantitySymbol, budget: &mut Budget) -> Result<u64, LoanError> {
    let mut bound = 0_u64;
    let mut current = Some(symbol);
    while let Some(source) = current {
        budget.work(1, AT)?;
        bound = bound
            .checked_add(graph_bound(
                source
                    .cas()
                    .map_err(|_| LoanError::UnsupportedContract)?
                    .limits(),
            )?)
            .ok_or(LoanError::CountOverflow)?;
        if let Some(reading) = source.reading() {
            bound = bound
                .checked_add(reading_disposal_bound(reading, budget)?)
                .ok_or(LoanError::CountOverflow)?;
        }
        current = source.source();
    }
    Ok(bound)
}

/// Reserve a bounded stack position before retaining another nested owner reference.
fn push_parameter<'a>(
    stack: &mut Vec<&'a ParameterSymbol>,
    parameter: &'a ParameterSymbol,
    budget: &mut Budget,
) -> Result<(), LoanError> {
    if stack.len() == stack.capacity() {
        // The acquired temporary backing and its cleanup share this request's ledger.
        budget.work(2, AT)?;
        let next = stack.len().checked_add(1).ok_or(LoanError::CountOverflow)?;
        let bytes = next
            .checked_mul(size_of::<&ParameterSymbol>())
            .ok_or(LoanError::ByteOverflow)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(bytes).map_err(|_| LoanError::ByteOverflow)?,
            AT,
        )?;
        stack
            .try_reserve(1)
            .map_err(|_| LoanError::AllocationRefused)?;
        let actual = stack
            .capacity()
            .checked_mul(size_of::<&ParameterSymbol>())
            .ok_or(LoanError::ByteOverflow)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            u64::try_from(actual).map_err(|_| LoanError::ByteOverflow)?,
            AT,
        )?;
    }
    stack.push(parameter);
    Ok(())
}

/// Walk every nested evaluation owner without recursive release estimates.
fn parameter_disposal_bound(root: &ParameterSymbol, budget: &mut Budget) -> Result<u64, LoanError> {
    let mut stack = Vec::new();
    push_parameter(&mut stack, root, budget)?;
    let mut bound = 0_u64;
    while let Some(parameter) = stack.pop() {
        budget.work(1, AT)?;
        bound = bound
            .checked_add(graph_bound(parameter.cas().limits())?)
            .and_then(|value| value.checked_add(u64::try_from(parameter.entries().len()).ok()?))
            .ok_or(LoanError::CountOverflow)?;
        for entry in parameter.entries() {
            budget.work(1, AT)?;
            if let Some(pairing) = entry.pairing() {
                bound = bound
                    .checked_add(pairing.logical_extent().ok_or(LoanError::CountOverflow)?)
                    .ok_or(LoanError::CountOverflow)?;
            }
            if let Some((first, other)) = entry.targets() {
                for target in [Some(first), other].into_iter().flatten() {
                    budget.work(1, AT)?;
                    bound = bound
                        .checked_add(quantity_disposal_bound(target.symbol(), budget)?)
                        .ok_or(LoanError::CountOverflow)?;
                }
            }
            if let Some((nested, _)) = entry.evaluation_target() {
                budget.work(1, AT)?;
                push_parameter(&mut stack, nested, budget)?;
            }
        }
    }
    Ok(bound)
}

/// Inspect each nested symbol owner before adding its bounded release effort.
fn symbol_disposal_bound(symbol: &ManagedSymbol, budget: &mut Budget) -> Result<u64, LoanError> {
    budget.work(1, AT)?;
    match symbol {
        ManagedSymbol::Quantity(symbol) => quantity_disposal_bound(symbol, budget),
        ManagedSymbol::Parameter(symbol) => parameter_disposal_bound(symbol, budget),
    }
}

/// Local refusal controls for sealed membership before numerical reservation.
#[cfg(test)]
mod tests {
    use super::*;
    use crate::HeapLimits;
    use nrz_bindings::{
        BindingSymbols, Budget, Descriptor, Limits, ManagedChannel, ManagedRole, ParameterEntry,
        ParameterSymbol, ParameterTarget,
    };

    /// Keep fixture failures typed without hiding the native refusal.
    type TestResult = Result<(), Box<dyn std::error::Error>>;

    /// Build a checked role inventory independently from the membership owner.
    fn request(
        symbols: &[ManagedSymbol],
    ) -> Result<ManagedMembershipRequest, Box<dyn std::error::Error>> {
        let channels = symbols
            .iter()
            .cloned()
            .map(|symbol| {
                let [rows, columns] = symbol.shape();
                let entries = usize::try_from(u64::from(rows) * u64::from(columns))?;
                Ok(ManagedChannel::new(
                    symbol,
                    ManagedRole::Value,
                    vec![Vec::new(); entries],
                ))
            })
            .collect::<Result<Vec<_>, std::num::TryFromIntError>>()?;
        let mut budget = Budget::new(Limits::default())?;
        let inventory = ManagedInventory::check(channels, &mut budget)?;
        Ok(ManagedMembershipRequest::new(symbols.to_vec(), inventory))
    }

    /// Declare a fresh graph-backed quantity with one logical entry.
    fn value() -> Result<ManagedSymbol, Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits::default())?;
        let declared =
            BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [false, false], &mut budget)?;
        Ok(ManagedSymbol::Quantity(declared.value().clone()))
    }

    /// Unwrap only successful owned preparation in positive controls.
    fn prepared(
        request: ManagedMembershipRequest,
        heap: &Heap,
        account: &mut ExecutionAccount,
    ) -> Result<Box<ManagedMembership>, Box<dyn std::error::Error>> {
        match heap.prepare_managed_membership(request, account) {
            ManagedMembershipOutcome::Prepared(membership) => Ok(membership),
            ManagedMembershipOutcome::Refused(error, _) => Err(error.into()),
        }
    }

    /// ´test:unit:loan-general-declaration-adopts-prepared-membership´
    #[test]
    fn general_declaration_adopts_prepared_membership() -> TestResult {
        let first = value()?;
        let second = value()?;
        let selected = vec![first, second];
        let heap = Heap::new(HeapLimits::default())?;
        let foreign = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let witness = prepared(request(&selected)?, &heap, &mut account)?;
        let identity = witness.identity();
        let declaration = crate::loan::GeneralTileDeclaration::from_membership(witness);
        assert_eq!(declaration.identity(), identity);
        assert_eq!(declaration.inventory().channels().len(), 2);
        declaration.authenticate(&heap, &account, &selected)?;
        assert!(matches!(
            declaration.authenticate(&foreign, &account, &selected),
            Err(LoanError::ForeignOwner)
        ));
        assert!(matches!(
            declaration.authenticate(&heap, &account, &[selected[1].clone(), selected[0].clone()]),
            Err(LoanError::TargetMismatch)
        ));
        Ok(())
    }

    /// ´test:unit:loan-managed-membership-identity-and-order´
    #[test]
    fn identity_and_order() -> TestResult {
        let first = value()?;
        let second = value()?;
        let selected = vec![first, second];
        let heap_a = Heap::new(HeapLimits::default())?;
        let heap_b = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let membership = prepared(request(&selected)?, &heap_a, &mut account)?;
        membership.authenticate(&heap_a, &account, membership.identity(), &selected)?;
        assert!(matches!(
            membership.authenticate(&heap_a, &account, membership.identity(), &selected[..1]),
            Err(LoanError::TargetMismatch)
        ));
        assert!(matches!(
            membership.authenticate(&heap_b, &account, membership.identity(), &selected),
            Err(LoanError::ForeignOwner)
        ));
        let other_heap = prepared(request(&selected)?, &heap_b, &mut account)?;
        other_heap.authenticate(&heap_b, &account, other_heap.identity(), &selected)?;
        assert_ne!(membership.identity(), other_heap.identity());
        let other = prepared(request(&selected)?, &heap_a, &mut account)?;
        assert_ne!(membership.identity(), other.identity());
        assert!(matches!(
            membership.authenticate(&heap_a, &account, other.identity(), &selected),
            Err(LoanError::WrongLoan)
        ));
        assert!(matches!(
            membership.authenticate(
                &heap_a,
                &account,
                membership.identity(),
                &[selected[1].clone(), selected[0].clone()]
            ),
            Err(LoanError::TargetMismatch)
        ));
        let substitute = value()?;
        assert!(matches!(
            membership.authenticate(
                &heap_a,
                &account,
                membership.identity(),
                &[selected[0].clone(), substitute]
            ),
            Err(LoanError::TargetMismatch)
        ));
        let unchecked = request(&selected)?;
        let reordered_declaration = ManagedMembershipRequest::new(
            vec![selected[1].clone(), selected[0].clone()],
            unchecked.inventory,
        );
        assert!(matches!(
            heap_a.prepare_managed_membership(reordered_declaration, &mut account),
            ManagedMembershipOutcome::Refused(LoanError::TargetMismatch, _)
        ));
        assert!(matches!(
            heap_a.prepare_managed_membership(
                ManagedMembershipRequest::new(Vec::new(), request(&selected)?.inventory),
                &mut account
            ),
            ManagedMembershipOutcome::Refused(LoanError::TargetMismatch, _)
        ));
        let foreign = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        assert!(matches!(
            membership.authenticate(&heap_a, &foreign, membership.identity(), &selected),
            Err(LoanError::ForeignAccount)
        ));
        Ok(())
    }

    /// Parameter-targeted numerical error remains tied to its exact parameter node.
    /// ´test:unit:loan-managed-membership-parameter-error´
    #[test]
    fn parameter_error() -> TestResult {
        let ManagedSymbol::Quantity(quantity) = value()? else {
            return Err("quantity fixture".into());
        };
        let mut budget = Budget::new(Limits::default())?;
        let target = ParameterTarget::new(quantity.clone(), 0)?;
        let parameter =
            ParameterSymbol::declare([1, 1], vec![ParameterEntry::value(target)], &mut budget)?;
        let error = ParameterSymbol::declare(
            [1, 1],
            vec![ParameterEntry::evaluation(parameter.clone(), 0)?],
            &mut budget,
        )?;
        let selected = vec![
            ManagedSymbol::Parameter(parameter),
            ManagedSymbol::Parameter(error),
        ];
        let channels = vec![
            ManagedChannel::new(
                selected[0].clone(),
                ManagedRole::Parameter,
                vec![vec![ManagedTarget::External {
                    symbol: ManagedSymbol::Quantity(quantity),
                    entry: 0,
                }]],
            ),
            ManagedChannel::new(
                selected[1].clone(),
                ManagedRole::ParameterError,
                vec![vec![ManagedTarget::Local {
                    channel: 0,
                    entry: 0,
                }]],
            ),
        ];
        let inventory = ManagedInventory::check(channels, &mut budget)?;
        let heap = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let membership = prepared(
            ManagedMembershipRequest::new(selected.clone(), inventory),
            &heap,
            &mut account,
        )?;
        membership.authenticate(&heap, &account, membership.identity(), &selected)?;
        assert!(membership.disposal_envelope() > 0);
        assert!(membership.retained_bytes() > size_of::<ManagedMembership>());
        Ok(())
    }

    /// Two nested evaluation owners each contribute their retained graph and quantity target.
    /// ´test:unit:loan-managed-membership-nested-evaluation-envelope´
    #[test]
    fn nested_evaluation_envelope() -> TestResult {
        let ManagedSymbol::Quantity(quantity) = value()? else {
            return Err("quantity fixture".into());
        };
        let mut budget = Budget::new(Limits::default())?;
        let physical = ParameterTarget::new(quantity.clone(), 0)?;
        let inner = ParameterSymbol::declare(
            [1, 1],
            vec![ParameterEntry::value(physical.clone())],
            &mut budget,
        )?;
        let middle = ParameterSymbol::declare(
            [1, 2],
            vec![
                ParameterEntry::value(physical),
                ParameterEntry::evaluation(inner.clone(), 0)?,
            ],
            &mut budget,
        )?;
        let outer = ParameterSymbol::declare(
            [1, 1],
            vec![ParameterEntry::evaluation(middle.clone(), 0)?],
            &mut budget,
        )?;
        let expected = graph_bound(outer.cas().limits())?
            + graph_bound(middle.cas().limits())?
            + graph_bound(inner.cas().limits())?
            + quantity_disposal_bound(&quantity, &mut budget)?;
        let actual = symbol_disposal_bound(&ManagedSymbol::Parameter(outer), &mut budget)?;
        assert!(
            actual >= expected,
            "missing nested owner: {actual} < {expected}"
        );
        Ok(())
    }

    /// A refused boxed acquisition returns the original request after prepaid cleanup.
    /// ´test:unit:loan-managed-membership-acquisition-prefix´
    #[test]
    fn acquisition_prefix() -> TestResult {
        let heap = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(Budget::new(Limits::default())?)?;
        let injection = crate::loan::fault::Injection::after(0);
        let request = match heap.prepare_managed_membership(request(&[])?, &mut account) {
            ManagedMembershipOutcome::Refused(LoanError::AllocationRefused, request) => request,
            other => return Err(format!("unexpected preparation: {other:?}").into()),
        };
        assert_eq!(crate::loan::fault::Injection::attempts(), 1);
        assert_eq!(account.usage().work, 3);
        drop(injection);
        let membership = prepared(request, &heap, &mut account)?;
        membership.authenticate(&heap, &account, membership.identity(), &[])?;
        assert_eq!(account.usage().work, 6);
        Ok(())
    }

    /// ´test:unit:loan-managed-membership-empty-and-work´
    #[test]
    fn empty_and_work() -> TestResult {
        assert_eq!(size_of::<ManagedMembershipRequest>(), 56);
        assert_eq!(size_of::<ManagedMembership>(), 96);
        assert_eq!(size_of::<ManagedSymbol>(), 16);
        let heap = Heap::new(HeapLimits::default())?;
        let limits = Limits {
            work: 3,
            ..Limits::default()
        };
        let mut account = ExecutionAccount::new(Budget::new(limits.clone())?)?;
        let empty = prepared(request(&[])?, &heap, &mut account)?;
        empty.authenticate(&heap, &account, empty.identity(), &[])?;
        assert_eq!(account.usage().work, 3);
        assert_eq!(empty.retained_bytes(), size_of::<ManagedMembership>());
        let mut short = ExecutionAccount::new(Budget::new(Limits { work: 2, ..limits })?)?;
        assert!(matches!(
            heap.prepare_managed_membership(request(&[])?, &mut short),
            ManagedMembershipOutcome::Refused(LoanError::Budget(_), _)
        ));
        assert_eq!(short.usage().work, 1);
        let bytes = Limits {
            staged_payload_bytes: 96,
            ..Limits::default()
        };
        let mut exact_bytes = ExecutionAccount::new(Budget::new(bytes.clone())?)?;
        prepared(request(&[])?, &heap, &mut exact_bytes)?;
        let mut below_bytes = ExecutionAccount::new(Budget::new(Limits {
            staged_payload_bytes: 95,
            ..bytes
        })?)?;
        assert!(matches!(
            heap.prepare_managed_membership(request(&[])?, &mut below_bytes),
            ManagedMembershipOutcome::Refused(LoanError::Budget(_), _)
        ));
        assert_eq!(below_bytes.usage().work, 3);
        let symbol = value()?;
        let selected = vec![symbol];
        let exact = Limits {
            work: 7,
            ..Limits::default()
        };
        let mut complete = ExecutionAccount::new(Budget::new(exact.clone())?)?;
        prepared(request(&selected)?, &heap, &mut complete)?;
        assert_eq!(complete.usage().work, 7);
        let mut one_below = ExecutionAccount::new(Budget::new(Limits { work: 6, ..exact })?)?;
        assert!(matches!(
            heap.prepare_managed_membership(request(&selected)?, &mut one_below),
            ManagedMembershipOutcome::Refused(LoanError::Budget(_), _)
        ));
        assert_eq!(one_below.usage().work, 6);
        Ok(())
    }
}
