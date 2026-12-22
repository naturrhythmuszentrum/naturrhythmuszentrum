// SPDX-License-Identifier: AGPL-3.0-only
//! Named singleton declarations with one private receiving symbol store.

use std::{mem::size_of, rc::Rc};

use nrz_cas::{
    Location, Rational,
    limits::{Budget, BudgetKind},
};

use crate::admission::{NamedPointEntryData, NamedPointEntryTable};
use crate::admission::{NamedPointOrigin, NamedPointSupport, declare_named_point_roles};
use crate::{
    AdmissionError, CheckedDeclarations, CheckedExpression, CheckedNumericalInputEntries,
    CheckedNumericalInputSources, Descriptor, LcWaveformBinding, NamedPointTarget, QuantitySymbol,
    SnapshotError, UncertaintyMode, uncertainty,
};

use super::{CheckedTrigLowering, TrigBuiltin, TrigLoweringError};

/// Caller-ledger location of the closed declaration wrapper.
const AT: Location = Location::new("bindings named sine cosine point");

/// A checked named point refused before any role symbol escapes.
#[derive(Debug, thiserror::Error)]
pub enum NamedPointError {
    /// Original, source, function, shape or entry does not match.
    #[error("named trigonometric point correspondence mismatch")]
    Correspondence,
    /// A required checked child has no admitted portable replay.
    #[error("named trigonometric point replay is unavailable")]
    ReplayUnavailable,
    /// A finite count or byte allowance cannot be represented.
    #[error("named trigonometric point resource count overflow")]
    Count,
    /// A checked symbol declaration refused.
    #[error(transparent)]
    Admission(#[from] AdmissionError),
    /// The original does not belong to the producing owner.
    #[error(transparent)]
    Snapshot(#[from] SnapshotError),
    /// A closed function or its physical argument refused.
    #[error(transparent)]
    Lowering(#[from] TrigLoweringError),
    /// The cumulative caller ledger refused.
    #[error(transparent)]
    Algebra(#[from] nrz_cas::Fault),
}

/// Checked declaration that Lower, Upper and nominal refer to the same exact R.
#[derive(Debug)]
pub struct CheckedSincosNamedPoint {
    /// Shared checked origin of every role attachment.
    origin: Rc<NamedPointOrigin>,
    /// Checked source syntax and correspondence.
    source: Rc<CheckedNumericalInputSources>,
    /// Original source positions retained without duplicating the graph.
    sources: Vec<usize>,
    /// Fresh symbols in function and role order.
    outputs: Vec<QuantitySymbol>,
    /// Exact tile entries authorized by the declaration.
    entries: Vec<(u32, u32)>,
    /// Direct shell and vector backing, excluding shared children.
    retained_bytes: u64,
}

/// A checked conditional reading over one declared closed coherent interval.
#[derive(Debug)]
pub struct CheckedSincosInterval {
    /// The sealed receiving store and original correspondence.
    point: CheckedSincosNamedPoint,
}

/// Lowerings and support certified for one distinct numerical-input row.
#[derive(Debug)]
pub struct SincosEntryRow {
    /// Original argument checked by this row's numerical map.
    pub original: Rc<CheckedExpression>,
    /// Named singleton or closed conditional interval.
    pub support: NamedPointSupport,
}

/// One shared receiving declaration for all logical tile entries.
#[derive(Debug)]
pub struct CheckedSincosNamedPointEntries {
    /// Checked input schedule with independently expected entry bindings.
    input: Rc<CheckedNumericalInputEntries>,
    /// Ordered function lowerings retained once for each component.
    component_lowerings: Vec<Rc<[Rc<CheckedTrigLowering>]>>,
    /// Fresh receiving symbols in function and role order.
    outputs: Vec<QuantitySymbol>,
    /// Checked request-derived retained-byte bound.
    retained_bytes: usize,
}

impl CheckedSincosNamedPointEntries {
    /// Seal each distinct row, then declare the five roles once per function.
    /// # Errors
    /// Refuses a foreign row, function, interval shape or exhausted resources.
    /// Matrix checks each interval against its selected law's certified support.
    #[expect(
        clippy::too_many_lines,
        reason = "resource preflight and row authentication precede one atomic role declaration"
    )]
    #[expect(
        clippy::needless_pass_by_value,
        reason = "the owned row inventory carries its retained allocation capacity into byte preflight"
    )]
    pub fn new(
        owner: &Rc<CheckedDeclarations>,
        input: Rc<CheckedNumericalInputEntries>,
        functions: &[TrigBuiltin],
        component_lowerings: Vec<Vec<Rc<CheckedTrigLowering>>>,
        rows: Vec<SincosEntryRow>,
        budget: &mut Budget,
    ) -> Result<Self, NamedPointError> {
        budget.work(1, AT)?;
        if rows.len() != input.row_count()
            || component_lowerings.len()
                != usize::try_from(input.shape()[1]).map_err(|_| NamedPointError::Count)?
            || !matches!(
                functions,
                [TrigBuiltin::Sine | TrigBuiltin::Cosine]
                    | [TrigBuiltin::Sine, TrigBuiltin::Cosine]
            )
        {
            return Err(NamedPointError::Correspondence);
        }
        let shape = input.shape();
        let cells = usize::try_from(shape[0]).map_err(|_| NamedPointError::Count)?;
        let components = usize::try_from(shape[1]).map_err(|_| NamedPointError::Count)?;
        let count = cells
            .checked_mul(components)
            .ok_or(NamedPointError::Count)?;
        let roles = functions
            .len()
            .checked_mul(5)
            .ok_or(NamedPointError::Count)?;
        let visits = rows
            .len()
            .checked_add(count)
            .and_then(|n| n.checked_add(roles))
            .and_then(|n| n.checked_add(components))
            .ok_or(NamedPointError::Count)?;
        budget.work(
            u64::try_from(visits).map_err(|_| NamedPointError::Count)?,
            AT,
        )?;
        let ratio = Descriptor::ratio();
        let radius = uncertainty(UncertaintyMode::Radius, &ratio, None, None)
            .map_err(|_| NamedPointError::Correspondence)?;
        let names = functions
            .len()
            .checked_mul(
                ratio
                    .measure()
                    .name()
                    .len()
                    .checked_mul(3)
                    .and_then(|n| n.checked_add(radius.measure().name().len().checked_mul(2)?))
                    .ok_or(NamedPointError::Count)?,
            )
            .ok_or(NamedPointError::Count)?;
        let endpoint_bytes = (0..components)
            .try_fold(0_usize, |total, component| {
                (0..cells).try_fold(total, |total, cell| {
                    let ordinal = input.row_ordinal(cell, component)?;
                    let row = rows.get(ordinal)?;
                    let NamedPointSupport::DeclaredInterval { lower, upper, .. } = &row.support
                    else {
                        return Some(total);
                    };
                    [lower, upper].into_iter().try_fold(total, |sum, endpoint| {
                        let (numerator, denominator) = endpoint.component_bits();
                        let limbs = numerator
                            .div_ceil(64)
                            .checked_add(denominator.div_ceil(64))?;
                        sum.checked_add(usize::try_from(limbs.checked_mul(8)?).ok()?)
                    })
                })
            })
            .ok_or(NamedPointError::Count)?;
        let row_bytes = rows
            .capacity()
            .checked_mul(size_of::<SincosEntryRow>())
            .ok_or(NamedPointError::Count)?;
        let component_bytes = component_lowerings
            .iter()
            .try_fold(
                component_lowerings
                    .capacity()
                    .checked_mul(size_of::<Vec<Rc<CheckedTrigLowering>>>())
                    .ok_or(NamedPointError::Count)?,
                |sum, lowerings| {
                    sum.checked_add(
                        lowerings
                            .capacity()
                            .checked_mul(size_of::<Rc<CheckedTrigLowering>>())?,
                    )
                },
            )
            .ok_or(NamedPointError::Count)?;
        let bytes = size_of::<Self>()
            .checked_add(
                count
                    .checked_mul(2)
                    .and_then(|n| n.checked_mul(size_of::<NamedPointEntryData>()))
                    .ok_or(NamedPointError::Count)?,
            )
            .and_then(|n| {
                n.checked_add(
                    components
                        .checked_mul(functions.len())?
                        .checked_mul(size_of::<Rc<CheckedTrigLowering>>())?,
                )
            })
            .and_then(|n| {
                n.checked_add(count.checked_mul(2)?.checked_mul(size_of::<(u32, u32)>())?)
            })
            .and_then(|n| n.checked_add(roles.checked_mul(size_of::<QuantitySymbol>())?))
            .and_then(|n| {
                n.checked_add(NamedPointOrigin::planned_backing_bytes(
                    0, roles, count, 0, names,
                )?)
            })
            .and_then(|n| n.checked_add(endpoint_bytes.checked_mul(2)?))
            .and_then(|n| n.checked_add(row_bytes))
            .and_then(|n| n.checked_add(component_bytes))
            .and_then(|n| {
                n.checked_add(components.checked_mul(size_of::<Rc<[Rc<CheckedTrigLowering>]>>())?)
            })
            .and_then(|n| n.checked_add(components.checked_mul(2 * size_of::<usize>())?))
            .and_then(|n| n.checked_add(2 * size_of::<usize>()))
            .ok_or(NamedPointError::Count)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(bytes).map_err(|_| NamedPointError::Count)?,
            AT,
        )?;
        for (component, lowerings) in component_lowerings.iter().enumerate() {
            let original = input
                .component_original(component)
                .ok_or(NamedPointError::Correspondence)?;
            if lowerings.len() != functions.len() {
                return Err(NamedPointError::Correspondence);
            }
            for (lowering, builtin) in lowerings.iter().zip(functions) {
                if !Rc::ptr_eq(lowering.owner(), owner) || !Rc::ptr_eq(lowering.operand(), original)
                {
                    return Err(NamedPointError::Correspondence);
                }
                lowering.check_expected(owner, *builtin, original, &Descriptor::ratio(), budget)?;
            }
        }
        for (index, row) in rows.iter().enumerate() {
            let source = input
                .distinct_row(index)
                .ok_or(NamedPointError::Correspondence)?;
            if !std::ptr::eq(source.input().owner(), owner.as_ref())
                || !source.input().has_original(&row.original)
                || matches!(&row.support, NamedPointSupport::Indexed(_))
            {
                return Err(NamedPointError::Correspondence);
            }
            if let NamedPointSupport::DeclaredInterval {
                lower,
                upper,
                lower_closed,
                upper_closed,
            } = &row.support
                && (!lower_closed
                    || !upper_closed
                    || source.source_count() != 1
                    || !matches!(source.input().nodes(), [crate::NumericalInputNode::Leaf(0)])
                    || lower.compare(upper, budget)?.is_gt())
            {
                return Err(NamedPointError::Correspondence);
            }
        }
        let component_lowerings: Vec<Rc<[Rc<CheckedTrigLowering>]>> =
            component_lowerings.into_iter().map(Rc::from).collect();
        let mut table = Vec::new();
        let mut entries = Vec::new();
        table
            .try_reserve_exact(count)
            .map_err(|_| NamedPointError::Count)?;
        entries
            .try_reserve_exact(count)
            .map_err(|_| NamedPointError::Count)?;
        for (component, lowerings) in component_lowerings.iter().enumerate() {
            for cell in 0..cells {
                let ordinal = input
                    .row_ordinal(cell, component)
                    .ok_or(NamedPointError::Correspondence)?;
                let row = rows.get(ordinal).ok_or(NamedPointError::Correspondence)?;
                let original = input
                    .component_original(component)
                    .ok_or(NamedPointError::Correspondence)?;
                table.push(NamedPointEntryData {
                    original: Rc::clone(original),
                    lowerings: Rc::clone(lowerings),
                    witness_row: ordinal,
                    support: row.support.clone(),
                });
                entries.push((
                    u32::try_from(cell).map_err(|_| NamedPointError::Count)?,
                    u32::try_from(component).map_err(|_| NamedPointError::Count)?,
                ));
            }
        }
        let original = input
            .component_original(0)
            .ok_or(NamedPointError::Correspondence)?;
        let (origin, outputs) = declare_named_point_roles(
            owner,
            original,
            &[],
            functions.len(),
            &entries,
            0,
            shape,
            NamedPointSupport::Indexed(NamedPointEntryTable::new(shape, table.into())),
            budget,
        )?;
        let actual_names = outputs
            .iter()
            .try_fold(0_usize, |sum, symbol| {
                sum.checked_add(symbol.descriptor().measure().name().len())
            })
            .ok_or(NamedPointError::Count)?;
        let actual_backing = NamedPointOrigin::planned_backing_bytes(
            origin.lowerings().len(),
            outputs.len(),
            count,
            0,
            actual_names,
        )
        .ok_or(NamedPointError::Count)?;
        let component_backing = component_lowerings
            .iter()
            .try_fold(
                component_lowerings
                    .capacity()
                    .checked_mul(size_of::<Rc<[Rc<CheckedTrigLowering>]>>())
                    .ok_or(NamedPointError::Count)?,
                |sum, lowerings| {
                    sum.checked_add(
                        lowerings
                            .len()
                            .checked_mul(size_of::<Rc<CheckedTrigLowering>>())?
                            .checked_add(2 * size_of::<usize>())?,
                    )
                },
            )
            .ok_or(NamedPointError::Count)?;
        let actual = size_of::<Self>()
            .checked_add(
                outputs
                    .capacity()
                    .checked_mul(size_of::<QuantitySymbol>())
                    .ok_or(NamedPointError::Count)?,
            )
            .and_then(|n| n.checked_add(actual_backing))
            .and_then(|n| n.checked_add(component_backing))
            .and_then(|n| n.checked_add(count.checked_mul(size_of::<NamedPointEntryData>())?))
            .and_then(|n| n.checked_add(2 * size_of::<usize>()))
            .and_then(|n| n.checked_add(endpoint_bytes))
            .ok_or(NamedPointError::Count)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(actual).map_err(|_| NamedPointError::Count)?,
            AT,
        )?;
        Ok(Self {
            input,
            component_lowerings,
            outputs,
            retained_bytes: actual,
        })
    }

    /// One shared ordered set of role symbols.
    #[must_use]
    pub fn outputs(&self) -> &[QuantitySymbol] {
        &self.outputs
    }

    /// Sealed numerical entry table used by every role.
    #[must_use]
    pub const fn input(&self) -> &Rc<CheckedNumericalInputEntries> {
        &self.input
    }

    /// Checked lowerings retained for one component, even at empty capacity.
    #[must_use]
    pub fn component_lowerings(&self, component: usize) -> Option<&[Rc<CheckedTrigLowering>]> {
        self.component_lowerings.get(component).map(Rc::as_ref)
    }

    /// Direct retained owner, role, component-lowering and shared entry-table bytes.
    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl CheckedSincosInterval {
    /// Declare conditional roles for one direct scalar source and closed interval.
    /// # Errors
    /// Refuses reversed or open bounds, a composite source, foreign identities or resources.
    #[expect(
        clippy::too_many_arguments,
        reason = "the interval and checked predecessors are separate inputs"
    )]
    #[expect(
        clippy::needless_pass_by_value,
        reason = "the endpoint request is consumed and cloned into exact-capacity retained storage"
    )]
    pub fn new(
        owner: &Rc<CheckedDeclarations>,
        source: Rc<CheckedNumericalInputSources>,
        original: &Rc<CheckedExpression>,
        bindings: &[LcWaveformBinding],
        functions: &[Rc<CheckedTrigLowering>],
        shape: [u32; 2],
        entries: &[(u32, u32)],
        lower: Rational,
        upper: Rational,
        lower_closed: bool,
        upper_closed: bool,
        budget: &mut Budget,
    ) -> Result<Self, NamedPointError> {
        budget.work(1, AT)?;
        if !lower_closed
            || !upper_closed
            || bindings.len() != 1
            || !matches!(source.input().nodes(), [crate::NumericalInputNode::Leaf(0)])
            || lower.compare(&upper, budget)?.is_gt()
        {
            return Err(NamedPointError::Correspondence);
        }
        let support = NamedPointSupport::DeclaredInterval {
            lower: lower.clone(),
            upper: upper.clone(),
            lower_closed,
            upper_closed,
        };
        let point = CheckedSincosNamedPoint::new_with_support(
            owner, source, original, bindings, functions, shape, entries, support, budget,
        )?;
        Ok(Self { point })
    }

    /// Borrow the sealed role declaration.
    #[must_use]
    pub const fn point(&self) -> &CheckedSincosNamedPoint {
        &self.point
    }

    /// Exact conditional support carried by every output role.
    #[must_use]
    pub fn support(&self) -> &NamedPointSupport {
        self.point.origin.support()
    }

    /// Reauthenticate the interval declaration without treating it as singleton evidence.
    /// # Errors
    /// Refuses a foreign owner, original, source, function or entry.
    #[expect(
        clippy::too_many_arguments,
        reason = "the expected support and checked predecessors are independent inputs"
    )]
    pub fn check_expected(
        &self,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        source: &Rc<CheckedNumericalInputSources>,
        functions: &[Rc<CheckedTrigLowering>],
        entries: &[(u32, u32)],
        expected: &NamedPointSupport,
        budget: &mut Budget,
    ) -> Result<(), NamedPointError> {
        self.point
            .check_identity(owner, original, source, functions, entries)?;
        let (
            NamedPointSupport::DeclaredInterval {
                lower,
                upper,
                lower_closed,
                upper_closed,
            },
            NamedPointSupport::DeclaredInterval {
                lower: want_lower,
                upper: want_upper,
                lower_closed: want_lower_closed,
                upper_closed: want_upper_closed,
            },
        ) = (self.support(), expected)
        else {
            return Err(NamedPointError::Correspondence);
        };
        if lower_closed != want_lower_closed
            || upper_closed != want_upper_closed
            || lower.compare(want_lower, budget)? != std::cmp::Ordering::Equal
            || upper.compare(want_upper, budget)? != std::cmp::Ordering::Equal
        {
            return Err(NamedPointError::Correspondence);
        }
        Ok(())
    }

    /// Portable replay awaits its checked predecessors.
    /// # Errors
    /// Always refuses after one bounded entry charge.
    pub fn replay(budget: &mut Budget) -> Result<Self, NamedPointError> {
        budget.work(1, AT)?;
        Err(NamedPointError::ReplayUnavailable)
    }
}

impl CheckedSincosNamedPoint {
    /// Refuse portable replay until the checked predecessors expose replay routes.
    /// # Errors
    /// Always returns `ReplayUnavailable` after its bounded entry charge.
    pub fn replay(budget: &mut Budget) -> Result<Self, NamedPointError> {
        budget.work(1, AT)?;
        Err(NamedPointError::ReplayUnavailable)
    }

    /// Declare every role once at the checked tile shape in one receiving store.
    /// # Errors
    /// Refuses a foreign source, wrong function, invalid entry or exhausted resources.
    #[expect(
        clippy::too_many_arguments,
        reason = "the checked owners and tile entries are independent inputs"
    )]
    pub fn new(
        owner: &Rc<CheckedDeclarations>,
        source: Rc<CheckedNumericalInputSources>,
        original: &Rc<CheckedExpression>,
        bindings: &[LcWaveformBinding],
        functions: &[Rc<CheckedTrigLowering>],
        shape: [u32; 2],
        entries: &[(u32, u32)],
        budget: &mut Budget,
    ) -> Result<Self, NamedPointError> {
        Self::new_with_support(
            owner,
            source,
            original,
            bindings,
            functions,
            shape,
            entries,
            NamedPointSupport::Singleton,
            budget,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "the sealed support and checked predecessors are separate inputs"
    )]
    #[expect(
        clippy::too_many_lines,
        reason = "the constructor seals all checked predecessors before role publication"
    )]
    /// Seal the support alternative with the same role and original checks.
    fn new_with_support(
        owner: &Rc<CheckedDeclarations>,
        source: Rc<CheckedNumericalInputSources>,
        original: &Rc<CheckedExpression>,
        bindings: &[LcWaveformBinding],
        functions: &[Rc<CheckedTrigLowering>],
        shape: [u32; 2],
        entries: &[(u32, u32)],
        support: NamedPointSupport,
        budget: &mut Budget,
    ) -> Result<Self, NamedPointError> {
        budget.work(1, AT)?;
        let valid_functions = matches!(functions, [one] if matches!(one.builtin(), TrigBuiltin::Sine | TrigBuiltin::Cosine))
            || matches!(functions, [sine, cosine] if sine.builtin() == TrigBuiltin::Sine && cosine.builtin() == TrigBuiltin::Cosine);
        let valid_entries = shape == [1, 1] && entries == [(0, 0)];
        let sources_match = source.source_count() == bindings.len();
        if !valid_functions
            || !valid_entries
            || !sources_match
            || !source.input().has_original(original)
            || !std::ptr::eq(source.input().owner(), owner.as_ref())
        {
            return Err(NamedPointError::Correspondence);
        }
        let roles = functions
            .len()
            .checked_mul(5)
            .ok_or(NamedPointError::Count)?;
        let interval_backing = match &support {
            NamedPointSupport::Singleton | NamedPointSupport::Indexed(_) => 0,
            NamedPointSupport::DeclaredInterval { lower, upper, .. } => [lower, upper]
                .into_iter()
                .try_fold(0_u64, |sum, endpoint| {
                    let (numerator, denominator) = endpoint.component_bits();
                    let limbs = numerator
                        .div_ceil(64)
                        .checked_add(denominator.div_ceil(64))?;
                    sum.checked_add(8_u64.checked_mul(limbs)?)
                })
                .and_then(|bytes| usize::try_from(bytes).ok())
                .ok_or(NamedPointError::Count)?,
        };
        let copied = entries
            .len()
            .checked_mul(2 * size_of::<(u32, u32)>())
            .and_then(|n| n.checked_add(bindings.len().checked_mul(2 * size_of::<usize>())?))
            .and_then(|n| {
                n.checked_add(
                    functions
                        .len()
                        .checked_mul(size_of::<Rc<CheckedTrigLowering>>())?,
                )
            })
            .and_then(|n| n.checked_add(roles.checked_mul(size_of::<NamedPointTarget>())?))
            .and_then(|n| n.checked_add(interval_backing))
            .ok_or(NamedPointError::Count)?;
        let wrapper = 1_usize
            .checked_add(bindings.len())
            .and_then(|n| n.checked_add(roles.checked_mul(2)?))
            .and_then(|n| n.checked_add(copied))
            .ok_or(NamedPointError::Count)?;
        budget.work(
            u64::try_from(wrapper).map_err(|_| NamedPointError::Count)?,
            AT,
        )?;
        owner.validate_checked(original)?;
        for (index, binding) in bindings.iter().enumerate() {
            source.input().check_leaf(index, binding, budget)?;
        }
        for function in functions {
            if !Rc::ptr_eq(&function.owner, owner) || !Rc::ptr_eq(&function.operand, original) {
                return Err(NamedPointError::Correspondence);
            }
            function.check_expected(
                owner,
                function.builtin(),
                original,
                &Descriptor::ratio(),
                budget,
            )?;
        }
        let ratio = Descriptor::ratio();
        let radius = uncertainty(UncertaintyMode::Radius, &ratio, None, None)
            .map_err(|_| NamedPointError::Correspondence)?;
        let name_bytes = functions
            .len()
            .checked_mul(
                ratio
                    .measure()
                    .name()
                    .len()
                    .checked_mul(3)
                    .and_then(|n| n.checked_add(radius.measure().name().len().checked_mul(2)?))
                    .ok_or(NamedPointError::Count)?,
            )
            .ok_or(NamedPointError::Count)?;
        let backing = NamedPointOrigin::planned_backing_bytes(
            functions.len(),
            roles,
            entries.len(),
            bindings.len(),
            name_bytes,
        )
        .ok_or(NamedPointError::Count)?;
        let bytes = size_of::<Self>()
            .checked_add(
                bindings
                    .len()
                    .checked_mul(size_of::<usize>())
                    .ok_or(NamedPointError::Count)?,
            )
            .and_then(|n| n.checked_add(roles.checked_mul(size_of::<QuantitySymbol>())?))
            .and_then(|n| n.checked_add(entries.len().checked_mul(size_of::<(u32, u32)>())?))
            .and_then(|n| n.checked_add(backing))
            .and_then(|n| n.checked_add(interval_backing))
            .ok_or(NamedPointError::Count)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(bytes).map_err(|_| NamedPointError::Count)?,
            AT,
        )?;
        let mut sources = Vec::new();
        sources
            .try_reserve_exact(bindings.len())
            .map_err(|_| nrz_cas::Fault::allocation(AT))?;
        sources.extend(0..bindings.len());
        let mut owned_entries = Vec::new();
        owned_entries
            .try_reserve_exact(entries.len())
            .map_err(|_| nrz_cas::Fault::allocation(AT))?;
        owned_entries.extend_from_slice(entries);
        let (origin, outputs) = declare_named_point_roles(
            owner,
            original,
            functions,
            functions.len(),
            entries,
            bindings.len(),
            shape,
            support,
            budget,
        )?;
        let actual_names = outputs
            .iter()
            .try_fold(0_usize, |n, symbol| {
                n.checked_add(symbol.descriptor().measure().name().len())
            })
            .ok_or(NamedPointError::Count)?;
        let actual_backing = NamedPointOrigin::planned_backing_bytes(
            origin.lowerings().len(),
            outputs.len(),
            entries.len(),
            bindings.len(),
            actual_names,
        )
        .ok_or(NamedPointError::Count)?;
        let actual = size_of::<Self>()
            .checked_add(
                sources
                    .capacity()
                    .checked_mul(size_of::<usize>())
                    .ok_or(NamedPointError::Count)?,
            )
            .and_then(|n| {
                n.checked_add(
                    outputs
                        .capacity()
                        .checked_mul(size_of::<QuantitySymbol>())?,
                )
            })
            .and_then(|n| {
                n.checked_add(
                    owned_entries
                        .capacity()
                        .checked_mul(size_of::<(u32, u32)>())?,
                )
            })
            .and_then(|n| n.checked_add(actual_backing))
            .and_then(|n| n.checked_add(interval_backing))
            .ok_or(NamedPointError::Count)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(actual).map_err(|_| NamedPointError::Count)?,
            AT,
        )?;
        Ok(Self {
            origin,
            source,
            sources,
            outputs,
            entries: owned_entries,
            retained_bytes: actual as u64,
        })
    }

    /// The exact argument shared by the input map and all lowerings.
    #[must_use]
    pub fn original(&self) -> &Rc<CheckedExpression> {
        self.origin.original()
    }

    /// Frozen producing declarations owner.
    #[must_use]
    pub fn owner(&self) -> &Rc<CheckedDeclarations> {
        self.origin.owner()
    }

    /// Ordered source witness.
    #[must_use]
    pub const fn source(&self) -> &Rc<CheckedNumericalInputSources> {
        &self.source
    }

    /// Exact checked tile entries.
    #[must_use]
    pub fn entries(&self) -> &[(u32, u32)] {
        &self.entries
    }

    /// Ordered role symbols in function order.
    #[must_use]
    pub fn outputs(&self) -> &[QuantitySymbol] {
        &self.outputs
    }

    /// Ordered original closed functions of the named point.
    #[must_use]
    pub fn functions(&self) -> &[Rc<CheckedTrigLowering>] {
        self.origin.lowerings()
    }

    /// Direct declaration and vector backing, excluding shared children.
    #[must_use]
    pub const fn retained_bytes(&self) -> u64 {
        self.retained_bytes
    }

    /// Reauthenticate the retained predecessor identities for in-process use.
    /// # Errors
    /// Refuses changed owners, functions, sources or tile entries.
    pub fn check_expected(
        &self,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        source: &Rc<CheckedNumericalInputSources>,
        functions: &[Rc<CheckedTrigLowering>],
        entries: &[(u32, u32)],
    ) -> Result<(), NamedPointError> {
        if !matches!(self.origin.support(), NamedPointSupport::Singleton) {
            return Err(NamedPointError::Correspondence);
        }
        self.check_identity(owner, original, source, functions, entries)
    }

    /// Compare the sealed receivers and ordered entries without assuming support shape.
    fn check_identity(
        &self,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        source: &Rc<CheckedNumericalInputSources>,
        functions: &[Rc<CheckedTrigLowering>],
        entries: &[(u32, u32)],
    ) -> Result<(), NamedPointError> {
        let identities = Rc::ptr_eq(owner, self.origin.owner())
            && Rc::ptr_eq(original, self.origin.original())
            && Rc::ptr_eq(source, &self.source);
        let functions_match = functions.len() == self.origin.lowerings().len()
            && functions
                .iter()
                .zip(self.origin.lowerings())
                .all(|(left, right)| Rc::ptr_eq(left, right));
        if !identities
            || !functions_match
            || self.entries != entries
            || self.sources.len() != source.source_count()
        {
            return Err(NamedPointError::Correspondence);
        }
        Ok(())
    }

    /// Shared immutable origin used by symbol attachments.
    #[must_use]
    pub(crate) const fn origin(&self) -> &Rc<NamedPointOrigin> {
        &self.origin
    }
}
