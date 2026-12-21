// SPDX-License-Identifier: AGPL-3.0-only
//! A published numerical source is selected by its existing external incidence.

use std::{mem::size_of, rc::Rc};

use nrz_bindings::readings::algebra::{Location, limits::BudgetKind};
use nrz_bindings::{
    Budget, CheckedExpression, CheckedNumericalInputSources, LcWaveformBinding, ManagedInventory,
    ManagedSymbol, ManagedTarget, NumericalInputNode,
};
use nrz_scalar::{ArithmeticContext, Enclosure, Scalar};

use crate::{
    LoanError,
    loan::{
        ExternalPinSelection, ExternalSource, GeneralExternalUse, GeneralInputUse,
        GeneralTargetChannel, SincosPublishedDependency,
    },
    storage::Format,
};

use super::{
    FrozenInputEnvelope, NativeConversion, NumericalInputEnvelope, NumericalInputFailure,
    import_conversion,
};

/// Caller-ledger location of published source preparation and authentication.
const AT: Location = Location::new("matrix published numerical input");

/// The request and retained result expose the same qualified published-use checks.
#[expect(
    clippy::redundant_pub_crate,
    reason = "crate-visible preflight methods expose this trait bound"
)]
pub(crate) trait SourceUse: Sized {
    /// Account that owns the retained publication.
    fn original_account(&self) -> Result<u64, LoanError>;
    /// Scalar format of the selected channel.
    fn selected_format(&self, channel: GeneralTargetChannel) -> Result<Format, LoanError>;
    /// Whether the selected channel supplies this original target and entry.
    fn qualified_external(
        &self,
        channel: GeneralTargetChannel,
        symbol: &ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError>;
    /// Whether two uses retain the same immutable published bundle.
    fn same_publication(&self, other: &Self) -> bool;
}

impl SourceUse for GeneralInputUse {
    fn original_account(&self) -> Result<u64, LoanError> {
        Self::original_account(self)
    }
    fn selected_format(&self, channel: GeneralTargetChannel) -> Result<Format, LoanError> {
        Self::selected_format(self, channel)
    }
    fn qualified_external(
        &self,
        channel: GeneralTargetChannel,
        symbol: &ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        Self::qualified_external(self, channel, symbol, entry)
    }
    fn same_publication(&self, other: &Self) -> bool {
        Self::same_publication(self, other)
    }
}

impl SourceUse for GeneralExternalUse {
    fn original_account(&self) -> Result<u64, LoanError> {
        Self::original_account(self)
    }
    fn selected_format(&self, channel: GeneralTargetChannel) -> Result<Format, LoanError> {
        Self::selected_format(self, channel)
    }
    fn qualified_external(
        &self,
        channel: GeneralTargetChannel,
        symbol: &ManagedSymbol,
        entry: usize,
    ) -> Result<bool, LoanError> {
        Self::qualified_external(self, channel, symbol, entry)
    }
    fn same_publication(&self, other: &Self) -> bool {
        Self::same_publication(self, other)
    }
}

/// A shifted leaf cannot pass through a product in the first native schedule.
fn check_shifted_products<P: Scalar>(
    nodes: &[NumericalInputNode],
    conversions: &[Option<NativeConversion<P>>],
) -> Result<(), NumericalInputFailure> {
    let mut shifted = Vec::new();
    shifted
        .try_reserve_exact(nodes.len())
        .map_err(|_| nrz_bindings::readings::algebra::Fault::allocation(AT))?;
    for node in nodes {
        let flagged = match node {
            NumericalInputNode::Leaf(index) => conversions
                .get(*index)
                .ok_or(NumericalInputFailure::Original)?
                .is_some_and(|item| item.shift.is_some()),
            NumericalInputNode::Rational(_) => false,
            NumericalInputNode::Neg(child) => {
                *shifted.get(*child).ok_or(NumericalInputFailure::Original)?
            }
            NumericalInputNode::Add(left, right) => {
                *shifted.get(*left).ok_or(NumericalInputFailure::Original)?
                    || *shifted.get(*right).ok_or(NumericalInputFailure::Original)?
            }
            NumericalInputNode::Mul(left, right) => {
                if *shifted.get(*left).ok_or(NumericalInputFailure::Original)?
                    || *shifted.get(*right).ok_or(NumericalInputFailure::Original)?
                {
                    return Err(NumericalInputFailure::Original);
                }
                false
            }
        };
        shifted.push(flagged);
    }
    Ok(())
}

/// Application-owned value and numerical-error incidences for one checked original leaf.
///
/// Both positions index the general request's existing external incidence array.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PublishedNumericalLeaf {
    /// External incidence of the named value reading.
    pub value_incidence: usize,
    /// External incidence of its independently named numerical error.
    pub error_incidence: usize,
}

/// Immutable numerical schedule and declared tile bounds, without a captured live version.
#[derive(Debug)]
pub struct PreparedPublishedNumericalInput<P: Scalar> {
    /// Checked schedule and source correspondence.
    semantic: Rc<CheckedNumericalInputSources>,
    /// Original expression that the schedule supplies.
    original: Rc<CheckedExpression>,
    /// Ordered checked leaf bindings.
    leaves: Vec<LcWaveformBinding>,
    /// Physical leaf envelopes retained for per-point source guards.
    leaf_envelopes: Vec<NumericalInputEnvelope<P>>,
    /// Imported leaf conversions applied once by native evaluation.
    conversions: Vec<Option<NativeConversion<P>>>,
    /// Uniform bounds for every native intermediate.
    frozen: FrozenInputEnvelope<P>,
    /// Arithmetic revision paired with the frozen native program.
    arithmetic_revision: u32,
    /// Direct retained storage, excluding referenced owners.
    retained_bytes: u64,
}

impl<P: Scalar + 'static> PreparedPublishedNumericalInput<P> {
    /// Simultaneous leaf and checked-node scratch required by one native point.
    pub(crate) fn point_scratch_slots(&self) -> Result<usize, NumericalInputFailure> {
        self.leaves
            .len()
            .checked_add(self.semantic.input().nodes().len())
            .ok_or(NumericalInputFailure::Original)
    }

    /// One published map pass, excluding separately prepaid scalar loads.
    pub(crate) fn point_work(&self) -> Result<u64, NumericalInputFailure> {
        let nodes = self.semantic.input().nodes();
        let edges = nodes
            .iter()
            .try_fold(0_u64, |sum, node| sum.checked_add(super::edges(node)))
            .ok_or(NumericalInputFailure::Original)?;
        u64::try_from(self.leaves.len())
            .ok()
            .and_then(|leaves| leaves.checked_add(u64::try_from(nodes.len()).ok()?))
            .and_then(|total| total.checked_add(edges))
            .and_then(|total| total.checked_add(1))
            .ok_or(NumericalInputFailure::Original)
    }

    /// The exact source witness sealed at preparation.
    pub(crate) const fn source(&self) -> &Rc<CheckedNumericalInputSources> {
        &self.semantic
    }

    /// Evaluate one authenticated published point without allocating per point.
    ///
    /// The caller prepays the map pass and selected scalar loads before invoking
    /// this method. The borrowed scratch has one slot per leaf and node.
    /// # Errors
    /// Refuses a changed arithmetic revision, malformed scratch or any frozen
    /// physical, intermediate or root envelope guard.
    pub(crate) fn evaluate_point<F>(
        &self,
        context: &ArithmeticContext,
        scratch: &mut Vec<Enclosure<P>>,
        mut load: F,
    ) -> Result<Enclosure<P>, NumericalInputFailure>
    where
        F: FnMut(usize, usize) -> Result<(P, P), NumericalInputFailure>,
    {
        if context.revision() != self.arithmetic_revision {
            return Err(NumericalInputFailure::Original);
        }
        let nodes = self.semantic.input().nodes();
        if scratch.capacity() < self.point_scratch_slots()? {
            return Err(NumericalInputFailure::Original);
        }
        scratch.clear();
        for (index, (bound, conversion)) in self
            .leaf_envelopes
            .iter()
            .zip(&self.conversions)
            .enumerate()
        {
            let (center, error) = load(index, self.leaves[index].selection)?;
            let physical = super::point(center, error, context)?;
            FrozenInputEnvelope::admits(physical, *bound)?;
            let coherent = match conversion {
                Some(conversion) => conversion.apply(physical, context)?,
                None => physical,
            };
            scratch.push(coherent);
        }
        let offset = self.leaves.len();
        for (index, node) in nodes.iter().enumerate() {
            let prior = |at: usize| {
                scratch
                    .get(offset + at)
                    .copied()
                    .ok_or(NumericalInputFailure::Original)
            };
            let value = match node {
                NumericalInputNode::Leaf(source) => *scratch
                    .get(*source)
                    .ok_or(NumericalInputFailure::Original)?,
                NumericalInputNode::Rational(_) => self.frozen.constant(index)?,
                NumericalInputNode::Neg(child) => prior(*child)?.negated(),
                NumericalInputNode::Add(left, right) => {
                    prior(*left)?.add(prior(*right)?, context)?
                }
                NumericalInputNode::Mul(left, right) => {
                    prior(*left)?.mul(prior(*right)?, context)?
                }
            };
            self.frozen.admits_node(index, value)?;
            scratch.push(value);
        }
        let root = *scratch
            .get(
                offset
                    + nodes
                        .len()
                        .checked_sub(1)
                        .ok_or(NumericalInputFailure::Original)?,
            )
            .ok_or(NumericalInputFailure::Original)?;
        self.frozen.finish_point(root, context)
    }

    /// Seal original, leaf roles, declared envelopes and one native schedule.
    ///
    /// A published pin is supplied only by the later application request. Each
    /// declared leaf envelope describes exact physical points plus pointwise error
    /// before the checked leaf conversion; no sampled point is retained here.
    /// # Errors
    /// Refuses a foreign original, missing error authority, unsupported conversion,
    /// nonfinite envelope or exhausted request resources.
    #[expect(
        clippy::too_many_lines,
        reason = "source correspondence and native bounds seal together before publication"
    )]
    pub fn new(
        semantic: Rc<CheckedNumericalInputSources>,
        original: Rc<CheckedExpression>,
        bindings: &[LcWaveformBinding],
        envelopes: &[NumericalInputEnvelope<P>],
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Self, NumericalInputFailure> {
        budget.work(1, AT)?;
        let count = bindings.len();
        let nodes = semantic.input().nodes();
        if count == 0
            || count != semantic.source_count()
            || count != envelopes.len()
            || !semantic.input().has_original(&original)
        {
            return Err(NumericalInputFailure::Original);
        }
        let n = u64::try_from(nodes.len()).map_err(|_| NumericalInputFailure::Original)?;
        let l = u64::try_from(count).map_err(|_| NumericalInputFailure::Original)?;
        let e = nodes
            .iter()
            .try_fold(0_u64, |sum, node| sum.checked_add(super::edges(node)))
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(BudgetKind::MatrixEntries, n, AT)?;
        budget.check(BudgetKind::MatrixEntries, l, AT)?;
        let copied = count
            .checked_mul(size_of::<LcWaveformBinding>())
            .ok_or(NumericalInputFailure::Original)?;
        let key_bytes = bindings
            .iter()
            .try_fold(0_usize, |sum, binding| {
                sum.checked_add(binding.original_key.as_ref().map_or(0, String::capacity))
            })
            .ok_or(NumericalInputFailure::Original)?;
        let copied = u64::try_from(
            copied
                .checked_add(key_bytes)
                .ok_or(NumericalInputFailure::Original)?,
        )
        .map_err(|_| NumericalInputFailure::Original)?;
        let constants = u64::try_from(
            nodes
                .iter()
                .filter(|node| matches!(node, nrz_bindings::NumericalInputNode::Rational(_)))
                .count(),
        )
        .map_err(|_| NumericalInputFailure::Original)?;
        // N+E+L+K+S+V+F+J+2H+2T: S=1, V=L, F=0, H=2,
        // and T=5 for leaves, conversions, coherent, shifted and prepared.
        let wrapper = n
            .checked_add(e)
            .and_then(|v| v.checked_add(l.checked_mul(2)?))
            .and_then(|v| v.checked_add(constants))
            .and_then(|v| v.checked_add(copied))
            .and_then(|v| v.checked_add(15))
            .ok_or(NumericalInputFailure::Original)?;
        budget.work(wrapper, AT)?;
        let retained = size_of::<Self>()
            .checked_add(
                count
                    .checked_mul(size_of::<LcWaveformBinding>())
                    .ok_or(NumericalInputFailure::Original)?,
            )
            .and_then(|v| v.checked_add(key_bytes))
            .and_then(|v| {
                v.checked_add(count.checked_mul(size_of::<Option<NativeConversion<P>>>())?)
            })
            .and_then(|v| v.checked_add(count.checked_mul(size_of::<NumericalInputEnvelope<P>>())?))
            .and_then(|v| {
                v.checked_add(
                    nodes
                        .len()
                        .checked_mul(size_of::<super::envelope::NodeEnvelope<P>>())?,
                )
            })
            .ok_or(NumericalInputFailure::Original)?;
        let preparation_peak = retained
            .checked_add(nodes.len())
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(preparation_peak).map_err(|_| NumericalInputFailure::Original)?,
            AT,
        )?;
        let mut leaves = Vec::new();
        let mut conversions = Vec::new();
        let mut coherent = Vec::new();
        leaves
            .try_reserve_exact(count)
            .map_err(|_| nrz_bindings::readings::algebra::Fault::allocation(AT))?;
        conversions
            .try_reserve_exact(count)
            .map_err(|_| nrz_bindings::readings::algebra::Fault::allocation(AT))?;
        coherent
            .try_reserve_exact(count)
            .map_err(|_| nrz_bindings::readings::algebra::Fault::allocation(AT))?;
        for (index, (binding, envelope)) in bindings.iter().zip(envelopes).enumerate() {
            semantic
                .input()
                .check_leaf(index, binding, budget)
                .map_err(|_| NumericalInputFailure::Original)?;
            if binding.symbols.error().is_none() {
                return Err(NumericalInputFailure::Original);
            }
            let conversion = import_conversion(
                &binding.conversion,
                context,
                preparation_peak as u64,
                budget,
            )?;
            coherent.push(FrozenInputEnvelope::convert_leaf(
                *envelope, conversion, context,
            )?);
            leaves.push(binding.clone());
            conversions.push(conversion);
        }
        let root_conversion = original
            .descriptor()
            .coherent()
            .conversion_to(original.descriptor())
            .map_err(|_| NumericalInputFailure::Original)?;
        check_shifted_products(nodes, &conversions)?;
        let frozen = FrozenInputEnvelope::prepare(
            nodes,
            &coherent,
            &root_conversion,
            context,
            preparation_peak as u64,
            budget,
        )?;
        coherent.clear();
        coherent.extend_from_slice(envelopes);
        let actual = size_of::<Self>()
            .checked_add(
                leaves
                    .capacity()
                    .checked_mul(size_of::<LcWaveformBinding>())
                    .ok_or(NumericalInputFailure::Original)?,
            )
            .and_then(|v| {
                v.checked_add(leaves.iter().try_fold(0_usize, |sum, binding| {
                    sum.checked_add(binding.original_key.as_ref().map_or(0, String::capacity))
                })?)
            })
            .and_then(|v| {
                v.checked_add(
                    conversions
                        .capacity()
                        .checked_mul(size_of::<Option<NativeConversion<P>>>())?,
                )
            })
            .and_then(|v| {
                v.checked_add(
                    coherent
                        .capacity()
                        .checked_mul(size_of::<NumericalInputEnvelope<P>>())?,
                )
            })
            .and_then(|v| v.checked_add(usize::try_from(frozen.backing_bytes().ok()?).ok()?))
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(actual).map_err(|_| NumericalInputFailure::Original)?,
            AT,
        )?;
        Ok(Self {
            semantic,
            original,
            leaves,
            leaf_envelopes: coherent,
            conversions,
            frozen,
            arithmetic_revision: context.revision(),
            retained_bytes: actual as u64,
        })
    }

    /// The uniform coherent input stratum used by the consuming numerical law.
    #[must_use]
    pub const fn coherent_envelope(&self) -> NumericalInputEnvelope<P> {
        self.frozen.coherent()
    }

    /// Original syntax retained beside every published-source selection.
    #[must_use]
    pub fn original(&self) -> &CheckedExpression {
        &self.original
    }

    /// Direct shell and backing bytes; referenced graphs and pins have other owners.
    #[must_use]
    pub const fn direct_bytes(&self) -> u64 {
        self.retained_bytes
    }

    /// Authenticate all ordered selected values and companions before native reservation.
    ///
    /// The caller already paid the general metadata visit. This phase prepays U+X
    /// for all supplied uses and ordered mapped selections, including inactive uses.
    /// # Errors
    /// Refuses a changed original, role, association, format or account.
    #[expect(
        clippy::too_many_arguments,
        reason = "authentication needs the common inventory and application-owned pin selection"
    )]
    pub(crate) fn preflight(
        &self,
        inventory: &ManagedInventory,
        sources: &[ExternalSource],
        uses: &[GeneralInputUse],
        selections: &[ExternalPinSelection],
        mapped: &[PublishedNumericalLeaf],
        admitting_account: u64,
        budget: &mut Budget,
    ) -> Result<(), LoanError> {
        Self::authenticate_selections(
            &self.leaves,
            mapped,
            inventory,
            sources,
            uses,
            selections,
            admitting_account,
            budget,
        )
    }

    /// Authenticate direct member dependencies without output-channel target edges.
    /// # Errors
    /// Refuses a foreign account, format, symbol, entry, channel or dependency length.
    pub(crate) fn preflight_dependencies<U: SourceUse>(
        &self,
        capacity: usize,
        components: usize,
        dependencies: &[SincosPublishedDependency],
        uses: &[U],
        admitting_account: u64,
        budget: &mut Budget,
    ) -> Result<bool, LoanError> {
        if capacity != 1 || components != 1 {
            return Err(LoanError::UnsupportedContract);
        }
        if dependencies.len() != self.leaves.len() {
            return Err(LoanError::LayoutMismatch);
        }
        let work = uses
            .len()
            .checked_add(
                dependencies
                    .len()
                    .checked_mul(2)
                    .ok_or(LoanError::CountOverflow)?,
            )
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(work).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        for use_record in uses {
            if use_record.original_account()? != admitting_account {
                return Err(LoanError::ForeignAccount);
            }
        }
        let format = Format::of::<P>();
        let mut covered = true;
        for (index, (binding, dependency)) in self.leaves.iter().zip(dependencies).enumerate() {
            let error = binding.symbols.error().ok_or(LoanError::TargetMismatch)?;
            let value_use = uses
                .get(dependency.value.use_ordinal())
                .ok_or(LoanError::TargetMismatch)?;
            let error_use = uses
                .get(dependency.error.use_ordinal())
                .ok_or(LoanError::TargetMismatch)?;
            if value_use.selected_format(dependency.value.channel())? != format
                || error_use.selected_format(dependency.error.channel())? != format
            {
                return Err(LoanError::LayoutMismatch);
            }
            if !value_use.same_publication(error_use) {
                return Err(LoanError::TargetMismatch);
            }
            for (prior, earlier) in self.leaves[..index].iter().enumerate() {
                let same_source = binding.symbols.value().node() == earlier.symbols.value().node()
                    && binding
                        .symbols
                        .value()
                        .shares_graph(earlier.symbols.value());
                if same_source {
                    let prior_use = uses
                        .get(dependencies[prior].value.use_ordinal())
                        .ok_or(LoanError::TargetMismatch)?;
                    if !value_use.same_publication(prior_use) {
                        return Err(LoanError::TargetMismatch);
                    }
                }
            }
            for (selection, symbol) in [
                (dependency.value, binding.symbols.value()),
                (dependency.error, error),
            ] {
                let pin = uses
                    .get(selection.use_ordinal())
                    .ok_or(LoanError::TargetMismatch)?;
                if pin.selected_format(selection.channel())? != format {
                    return Err(LoanError::LayoutMismatch);
                }
                let target = ManagedSymbol::Quantity(symbol.clone());
                covered &=
                    pin.qualified_external(selection.channel(), &target, binding.selection)?;
            }
        }
        Ok(covered)
    }

    /// Authenticate one request-owned incidence inventory without another pin acquisition.
    /// # Errors
    /// Refuses source substitution, wrong order, account or format. Coverage is retained
    /// separately for each cell's readiness decision.
    #[expect(
        clippy::too_many_arguments,
        reason = "the request owns source rows and pins separately"
    )]
    pub(crate) fn authenticate_selections(
        leaves: &[LcWaveformBinding],
        mapped: &[PublishedNumericalLeaf],
        inventory: &ManagedInventory,
        sources: &[ExternalSource],
        uses: &[GeneralInputUse],
        selections: &[ExternalPinSelection],
        admitting_account: u64,
        budget: &mut Budget,
    ) -> Result<(), LoanError> {
        if leaves.len() != mapped.len() {
            return Err(LoanError::LayoutMismatch);
        }
        let x = mapped
            .len()
            .checked_mul(2)
            .ok_or(LoanError::CountOverflow)?;
        let work = uses.len().checked_add(x).ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(work).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        for use_record in uses {
            if use_record.original_account()? != admitting_account {
                return Err(LoanError::ForeignAccount);
            }
        }
        let expected = Format::of::<P>();
        for (index, (binding, selected)) in leaves.iter().zip(mapped).enumerate() {
            let (value, value_use) = Self::check_incidence(
                inventory,
                sources,
                uses,
                selections,
                selected.value_incidence,
                binding.symbols.value(),
                expected,
            )?;
            let error = binding.symbols.error().ok_or(LoanError::TargetMismatch)?;
            let (companion, companion_use) = Self::check_incidence(
                inventory,
                sources,
                uses,
                selections,
                selected.error_incidence,
                error,
                expected,
            )?;
            if value != companion
                || value != binding.selection
                || !uses[value_use].same_publication(&uses[companion_use])
            {
                return Err(LoanError::TargetMismatch);
            }
            for (prior, earlier) in leaves[..index].iter().enumerate() {
                let same_source = binding.symbols.value().node() == earlier.symbols.value().node()
                    && binding
                        .symbols
                        .value()
                        .shares_graph(earlier.symbols.value());
                if same_source {
                    let earlier_use = selections[mapped[prior].value_incidence].use_ordinal();
                    if !uses[value_use].same_publication(&uses[earlier_use]) {
                        return Err(LoanError::TargetMismatch);
                    }
                }
            }
        }
        Ok(())
    }

    /// Check the exact source, selected channel and format of one incidence.
    /// # Errors
    /// Refuses a substituted published reading; a missing cell remains unfilled.
    fn check_incidence(
        inventory: &ManagedInventory,
        sources: &[ExternalSource],
        uses: &[GeneralInputUse],
        selections: &[ExternalPinSelection],
        ordinal: usize,
        target: &nrz_bindings::QuantitySymbol,
        format: Format,
    ) -> Result<(usize, usize), LoanError> {
        let source = *sources.get(ordinal).ok_or(LoanError::TargetMismatch)?;
        let channel = inventory
            .channels()
            .get(source.channel)
            .ok_or(LoanError::TargetMismatch)?;
        let target_row = channel
            .targets()
            .get(source.entry)
            .and_then(|targets| targets.get(source.target))
            .ok_or(LoanError::TargetMismatch)?;
        let ManagedTarget::External { symbol, entry } = target_row else {
            return Err(LoanError::TargetMismatch);
        };
        let ManagedSymbol::Quantity(symbol_value) = symbol else {
            return Err(LoanError::TargetMismatch);
        };
        if symbol_value.node() != target.node() {
            return Err(LoanError::TargetMismatch);
        }
        let selection = selections.get(ordinal).ok_or(LoanError::TargetMismatch)?;
        let pin = uses
            .get(selection.use_ordinal())
            .ok_or(LoanError::TargetMismatch)?;
        if pin.selected_format(selection.channel())? != format {
            return Err(LoanError::LayoutMismatch);
        }
        let _covered = pin.qualified_external(selection.channel(), symbol, *entry)?;
        Ok((*entry, selection.use_ordinal()))
    }
}

#[cfg(test)]
mod tests {
    use super::{NativeConversion, NumericalInputNode, check_shifted_products};
    use nrz_scalar::{Enclosure, Finite, Scalar};

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    /// An affine shift cannot be distributed through the product schedule.
    /// ´test:unit:published-numerical-shift-product´
    #[test]
    fn published_numerical_shift_product() -> TestResult {
        check::<f32>()?;
        check::<f64>()
    }

    fn check<P: Scalar>() -> TestResult {
        let one = Enclosure::singleton(Finite::new(P::ONE)?);
        let shifted = [Some(NativeConversion {
            scale: one,
            shift: Some(one),
        })];
        let plain = [Some(NativeConversion {
            scale: one,
            shift: None,
        })];
        let product = [NumericalInputNode::Leaf(0), NumericalInputNode::Mul(0, 0)];
        assert!(check_shifted_products(&product, &shifted).is_err());
        check_shifted_products(&product, &plain)?;
        Ok(())
    }
}
