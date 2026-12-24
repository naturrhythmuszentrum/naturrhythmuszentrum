// SPDX-License-Identifier: AGPL-3.0-only
//! Live point realization of an original finite input schedule.

use std::{mem::size_of, rc::Rc};

use nrz_bindings::readings::algebra::{Fault, Location, limits::BudgetKind};
use nrz_bindings::{
    Budget, CheckedExpression, CheckedNumericalInputSources, Conversion, ExactConstant,
    LcWaveformBinding, NumericalInputNode, Rational,
};
use nrz_scalar::{
    ArithmeticContext, ArithmeticFailure, Enclosure, Finite, LiteralLimits, NumericLiteral, Scalar,
};

use crate::{
    Heap, ValueBinding,
    binding::{InputSnapshot, OperationError},
};

mod envelope;
mod published;
use envelope::FrozenInputEnvelope;
pub use envelope::NumericalInputEnvelope;
pub use published::{
    PreparedPublishedEntryRow, PreparedPublishedNumericalInput, PublishedNumericalLeaf,
};
#[allow(unused_imports, reason = "some of these names are used only by tests")]
#[allow(clippy::redundant_pub_crate)]
pub(crate) use published::{
    SourceUse, preflight_entry_dependencies, preflight_entry_dependencies_indexed,
};

/// Request-owned metadata and native traversal tariff location.
const AT: Location = Location::new("matrix prepared numerical input");

/// A point map retains the exact original, each current source and its frozen point enclosure.
///
/// It establishes a numerical enclosure for one coherent original expression. The result is
/// not a trigonometric law or phase application; those owners check their domain and target.
#[derive(Debug)]
pub struct PreparedNumericalInput<P: Scalar> {
    /// Checked cross-graph original and ordered source correspondence.
    semantic: Rc<CheckedNumericalInputSources>,
    /// Independently expected receiving original occurrence.
    original: Rc<CheckedExpression>,
    /// Exact declaration-bound source rows in original order.
    leaves: Vec<LcWaveformBinding>,
    /// Complete live selected source closures and versions.
    snapshots: Vec<InputSnapshot<P>>,
    /// Imported leaf conversions at their original coordinate boundaries.
    conversions: Vec<Option<NativeConversion<P>>>,
    /// Imported coherent-to-original consumer conversion, if required.
    root_conversion: Option<NativeConversion<P>>,
    /// Frozen outward point enclosures for every node, including each intermediate.
    prepared: Vec<Enclosure<P>>,
    /// Frozen consumer-coordinate image of the original root.
    converted_root: Enclosure<P>,
    /// Frozen native arithmetic environment revision.
    arithmetic_revision: u32,
    /// Direct retained footprint for simultaneous native scratch admission.
    retained_bytes: u64,
}

/// Typed refusal before a numerical map can be used as an original input.
#[derive(Debug, thiserror::Error)]
pub enum NumericalInputFailure {
    /// Semantic source, conversion or schedule differs from the receiving original.
    #[error("numerical input original or coherent conversion mismatch")]
    Original,
    /// A captured source occupation, version, selection or discrepancy changed.
    #[error(transparent)]
    Live(#[from] OperationError),
    /// Finite outward arithmetic refused.
    #[error(transparent)]
    Arithmetic(#[from] ArithmeticFailure),
    /// Caller exact resources refused.
    #[error("numerical input exact resources: {0}")]
    Exact(#[from] Fault),
}

/// A checked exact affine conversion imported into one finite environment.
#[derive(Clone, Copy, Debug)]
struct NativeConversion<P: Scalar> {
    /// Outward image of the exact source-to-target scale.
    scale: Enclosure<P>,
    /// Outward image of a nonzero exact shift.
    shift: Option<Enclosure<P>>,
}

impl<P: Scalar> NativeConversion<P> {
    /// Apply the imported affine map without another exact import.
    fn apply(
        self,
        value: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<Enclosure<P>, NumericalInputFailure> {
        let scaled = value.mul(self.scale, context)?;
        match self.shift {
            Some(shift) => Ok(scaled.add(shift, context)?),
            None => Ok(scaled),
        }
    }
}

/// Transfer the scalar spelling-import spend to the exact caller ledger, even on refusal.
/// Import an exact rational outward under the existing bounded literal schedule.
#[expect(
    clippy::redundant_pub_crate,
    reason = "the sibling law owner reuses this private input importer"
)]
pub(crate) fn import_rational<P: Scalar>(
    value: &Rational,
    context: &ArithmeticContext,
    preparation_peak: u64,
    budget: &mut Budget,
) -> Result<Enclosure<P>, NumericalInputFailure> {
    let text = value.exact_string(budget)?;
    let staging_peak = preparation_peak
        .checked_add(u64::try_from(text.len()).map_err(|_| NumericalInputFailure::Original)?)
        .ok_or(NumericalInputFailure::Original)?;
    budget.check(BudgetKind::OutputBytes, staging_peak, AT)?;
    let mut used = 0;
    let literal = match NumericLiteral::new_with_work(&text, LiteralLimits::default(), &mut used) {
        Ok(literal) => literal,
        Err(error) => {
            budget.work(used, AT)?;
            return Err(error.into());
        }
    };
    let decoded = literal.decode_with_work(context, &mut used);
    budget.work(used, AT)?;
    Ok(decoded?.enclosure())
}

/// Import only exact rational coefficients; identity has no numerical stage.
fn import_conversion<P: Scalar>(
    conversion: &Conversion,
    context: &ArithmeticContext,
    preparation_peak: u64,
    budget: &mut Budget,
) -> Result<Option<NativeConversion<P>>, NumericalInputFailure> {
    if conversion.scale == ExactConstant::one() && conversion.shift.is_zero() {
        return Ok(None);
    }
    let scale = conversion
        .scale
        .as_rational()
        .ok_or(NumericalInputFailure::Original)?;
    let shift = conversion
        .shift
        .as_rational()
        .ok_or(NumericalInputFailure::Original)?;
    let scale = import_rational(scale, context, preparation_peak, budget)?;
    let shift = if shift.is_zero() {
        None
    } else {
        Some(import_rational(shift, context, preparation_peak, budget)?)
    };
    Ok(Some(NativeConversion { scale, shift }))
}

/// Import one current center and its authenticated numerical-only discrepancy once.
fn point<P: Scalar>(
    center: P,
    error: P,
    context: &ArithmeticContext,
) -> Result<Enclosure<P>, NumericalInputFailure> {
    let represented = Enclosure::singleton(Finite::new(center)?);
    if error == P::ZERO {
        return Ok(represented);
    }
    Ok(represented.add(Enclosure::new(-error, error)?, context)?)
}

/// Number of retained operand edges in one checked native node.
const fn edges(node: &NumericalInputNode) -> u64 {
    match node {
        NumericalInputNode::Leaf(_) | NumericalInputNode::Rational(_) => 0,
        NumericalInputNode::Neg(_) => 1,
        NumericalInputNode::Add(_, _) | NumericalInputNode::Mul(_, _) => 2,
    }
}

/// Evaluate the checked topological order, retaining every intermediate for native guards.
fn evaluate<P: Scalar, F>(
    nodes: &[NumericalInputNode],
    sources: &[Enclosure<P>],
    context: &ArithmeticContext,
    frozen: Option<&[Enclosure<P>]>,
    mut rational: F,
) -> Result<Vec<Enclosure<P>>, NumericalInputFailure>
where
    F: FnMut(usize, &Rational) -> Result<Enclosure<P>, NumericalInputFailure>,
{
    if frozen.is_some_and(|bounds| bounds.len() != nodes.len()) {
        return Err(NumericalInputFailure::Original);
    }
    let mut slots = Vec::new();
    slots
        .try_reserve_exact(nodes.len())
        .map_err(|_| Fault::allocation(AT))?;
    for (index, node) in nodes.iter().enumerate() {
        let prior = |at: &usize| -> Result<Enclosure<P>, NumericalInputFailure> {
            slots
                .get(*at)
                .copied()
                .ok_or(NumericalInputFailure::Original)
        };
        let value = match node {
            NumericalInputNode::Leaf(source) => *sources
                .get(*source)
                .ok_or(NumericalInputFailure::Original)?,
            NumericalInputNode::Neg(child) => prior(child)?.negated(),
            NumericalInputNode::Add(left, right) => prior(left)?.add(prior(right)?, context)?,
            NumericalInputNode::Mul(left, right) => prior(left)?.mul(prior(right)?, context)?,
            NumericalInputNode::Rational(value) => rational(index, value)?,
        };
        if let Some(bounds) = frozen {
            let prepared = bounds[index];
            if value.lower() < prepared.lower() || value.upper() > prepared.upper() {
                return Err(NumericalInputFailure::Original);
            }
        }
        slots.push(value);
    }
    Ok(slots)
}

impl<P: Scalar + 'static> PreparedNumericalInput<P> {
    /// Capture one point map from independently bound selected source handles.
    ///
    /// Each rational leaf conversion is imported once at its leaf, and an original
    /// noncoherent consumer coordinate is imported once at the root. Checked
    /// rational expression constants are imported into their frozen node slots.
    /// # Errors
    /// Refuses source mismatch, stale or absent numerical evidence, unsupported conversion,
    /// nonfinite point imports and exhausted request-derived Work or direct bytes.
    #[expect(
        clippy::too_many_lines,
        reason = "source capture and point preparation are one transaction"
    )]
    pub fn new(
        heap: &Heap,
        semantic: Rc<CheckedNumericalInputSources>,
        original: Rc<CheckedExpression>,
        bindings: &[LcWaveformBinding],
        selections: &[ValueBinding<P>],
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Self, NumericalInputFailure> {
        budget.work(1, AT)?;
        let nodes = semantic.input().nodes();
        let count = bindings.len();
        if count == 0
            || count != selections.len()
            || count != semantic.source_count()
            || !semantic.input().has_original(&original)
        {
            return Err(NumericalInputFailure::Original);
        }
        let n = u64::try_from(nodes.len()).map_err(|_| NumericalInputFailure::Original)?;
        let l = u64::try_from(count).map_err(|_| NumericalInputFailure::Original)?;
        budget.check(BudgetKind::MatrixEntries, n, AT)?;
        budget.check(BudgetKind::MatrixEntries, l, AT)?;
        let e = nodes
            .iter()
            .try_fold(0_u64, |sum, node| sum.checked_add(edges(node)))
            .ok_or(NumericalInputFailure::Original)?;
        let j = l
            .checked_mul(size_of::<LcWaveformBinding>() as u64)
            .ok_or(NumericalInputFailure::Original)?;
        // One point stratum, L captured dependency records, two retaining edges per leaf
        // and four vector/allocation records are prepaid with the finite schedule.
        let work = 10_u64
            .checked_add(n)
            .and_then(|v| v.checked_add(e))
            .and_then(|v| v.checked_add(l.checked_mul(6)?))
            .and_then(|v| v.checked_add(j))
            .ok_or(NumericalInputFailure::Original)?;
        budget.work(work, AT)?;
        let retained_bytes = size_of::<Self>()
            .checked_add(
                count
                    .checked_mul(size_of::<LcWaveformBinding>())
                    .ok_or(NumericalInputFailure::Original)?,
            )
            .and_then(|v| v.checked_add(count.checked_mul(size_of::<InputSnapshot<P>>())?))
            .and_then(|v| v.checked_add(nodes.len().checked_mul(size_of::<Enclosure<P>>())?))
            .and_then(|v| {
                v.checked_add(count.checked_mul(size_of::<Option<NativeConversion<P>>>())?)
            })
            .ok_or(NumericalInputFailure::Original)?;
        let preparation_peak = retained_bytes
            .checked_add(
                count
                    .checked_mul(size_of::<Enclosure<P>>())
                    .ok_or(NumericalInputFailure::Original)?,
            )
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(BudgetKind::OutputBytes, preparation_peak as u64, AT)?;
        let mut leaves = Vec::new();
        let mut snapshots = Vec::new();
        let mut conversions = Vec::new();
        leaves
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        snapshots
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        conversions
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        let mut sources = Vec::new();
        sources
            .try_reserve_exact(count)
            .map_err(|_| Fault::allocation(AT))?;
        for (index, (binding, selection)) in bindings.iter().zip(selections).enumerate() {
            semantic
                .input()
                .check_leaf(index, binding, budget)
                .map_err(|_| NumericalInputFailure::Original)?;
            // Before numerical-point capture, binding construction refused nonidentity sources.
            let conversion = import_conversion(
                &binding.conversion,
                context,
                preparation_peak as u64,
                budget,
            )?;
            let snapshot = InputSnapshot::capture(heap, selection.handle())?;
            let (center, error) =
                snapshot.numerical_point(heap, &binding.symbols, index, budget)?;
            let point = point(center, error, context)?;
            sources.push(match conversion {
                Some(conversion) => conversion.apply(point, context)?,
                None => point,
            });
            snapshots.push(snapshot);
            conversions.push(conversion);
            leaves.push(binding.clone());
        }
        let prepared = evaluate(nodes, &sources, context, None, |_, value| {
            import_rational(value, context, preparation_peak as u64, budget)
        })?;
        let root_conversion = original
            .descriptor()
            .coherent()
            .conversion_to(original.descriptor())
            .map_err(|_| NumericalInputFailure::Original)?;
        let root_conversion =
            import_conversion(&root_conversion, context, preparation_peak as u64, budget)?;
        let root = *prepared.last().ok_or(NumericalInputFailure::Original)?;
        let converted_root =
            root_conversion.map_or(Ok(root), |conversion| conversion.apply(root, context))?;
        let actual_bytes = size_of::<Self>()
            .checked_add(
                leaves
                    .capacity()
                    .checked_mul(size_of::<LcWaveformBinding>())
                    .ok_or(NumericalInputFailure::Original)?,
            )
            .and_then(|v| {
                v.checked_add(
                    snapshots
                        .capacity()
                        .checked_mul(size_of::<InputSnapshot<P>>())?,
                )
            })
            .and_then(|v| {
                v.checked_add(prepared.capacity().checked_mul(size_of::<Enclosure<P>>())?)
            })
            .and_then(|v| {
                v.checked_add(
                    conversions
                        .capacity()
                        .checked_mul(size_of::<Option<NativeConversion<P>>>())?,
                )
            })
            .ok_or(NumericalInputFailure::Original)?;
        let actual_peak = actual_bytes
            .checked_add(
                sources
                    .capacity()
                    .checked_mul(size_of::<Enclosure<P>>())
                    .ok_or(NumericalInputFailure::Original)?,
            )
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(BudgetKind::OutputBytes, actual_peak as u64, AT)?;
        Ok(Self {
            semantic,
            original,
            leaves,
            snapshots,
            conversions,
            root_conversion,
            prepared,
            converted_root,
            arithmetic_revision: context.revision(),
            retained_bytes: actual_bytes as u64,
        })
    }

    /// Revalidate all sources and evaluate the frozen original schedule with outward arithmetic.
    /// # Errors
    /// Refuses new versions, altered numerical error, changed environment, unsupported nodes,
    /// native scratch or Work limits, and nonfinite outward arithmetic.
    pub fn apply(
        &self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Enclosure<P>, NumericalInputFailure> {
        Ok(self.apply_inner(heap, context, budget)?.1)
    }

    /// Revalidate the same map and return its coherent root before consumer conversion.
    /// # Errors
    /// Refuses a stale source, changed environment, failed guard or exhausted resources.
    pub(crate) fn apply_coherent(
        &self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Enclosure<P>, NumericalInputFailure> {
        Ok(self.apply_inner(heap, context, budget)?.0)
    }

    /// Validate the frozen schedule once and return both coherent and consumer roots.
    fn apply_inner(
        &self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(Enclosure<P>, Enclosure<P>), NumericalInputFailure> {
        // Defence in depth for future admitted arithmetic revisions. The current
        // public context constructor only produces revision 1.
        if context.revision() != self.arithmetic_revision {
            return Err(NumericalInputFailure::Original);
        }
        let nodes = self.semantic.input().nodes();
        let n = u64::try_from(nodes.len()).map_err(|_| NumericalInputFailure::Original)?;
        let l = u64::try_from(self.leaves.len()).map_err(|_| NumericalInputFailure::Original)?;
        let e = nodes
            .iter()
            .try_fold(0_u64, |sum, node| sum.checked_add(edges(node)))
            .ok_or(NumericalInputFailure::Original)?;
        let native = 1_u64
            .checked_add(l)
            .and_then(|v| v.checked_add(n))
            .and_then(|v| v.checked_add(e))
            .ok_or(NumericalInputFailure::Original)?;
        budget.work(native, AT)?;
        let scratch_bytes = nodes
            .len()
            .checked_mul(size_of::<Enclosure<P>>())
            .and_then(|v| v.checked_add(self.leaves.len().checked_mul(size_of::<Enclosure<P>>())?))
            .ok_or(NumericalInputFailure::Original)? as u64;
        budget.check(
            BudgetKind::OutputBytes,
            self.retained_bytes
                .checked_add(scratch_bytes)
                .ok_or(NumericalInputFailure::Original)?,
            AT,
        )?;
        let mut sources = Vec::new();
        sources
            .try_reserve_exact(self.leaves.len())
            .map_err(|_| Fault::allocation(AT))?;
        for (index, ((snapshot, binding), conversion)) in self
            .snapshots
            .iter()
            .zip(&self.leaves)
            .zip(&self.conversions)
            .enumerate()
        {
            let (center, error) = snapshot.numerical_point_paid(heap, &binding.symbols, index)?;
            let actual = point(center, error, context)?;
            sources.push(match conversion {
                Some(conversion) => conversion.apply(actual, context)?,
                None => actual,
            });
        }
        let slots = evaluate(
            nodes,
            &sources,
            context,
            Some(&self.prepared),
            |index, _| {
                self.prepared
                    .get(index)
                    .copied()
                    .ok_or(NumericalInputFailure::Original)
            },
        )?;
        let root = slots
            .last()
            .copied()
            .ok_or(NumericalInputFailure::Original)?;
        let converted = self
            .root_conversion
            .map_or(Ok(root), |conversion| conversion.apply(root, context))?;
        if converted.lower() < self.converted_root.lower()
            || converted.upper() > self.converted_root.upper()
        {
            return Err(NumericalInputFailure::Original);
        }
        Ok((root, converted))
    }

    /// Frozen coherent root supplied to a consuming native allocation.
    #[must_use]
    pub(crate) fn coherent_root(&self) -> Enclosure<P> {
        self.prepared[self.prepared.len() - 1]
    }

    /// Exact receiving original retained through the live point construction.
    #[must_use]
    pub fn original(&self) -> &CheckedExpression {
        &self.original
    }

    /// Direct retained bytes reserved for this map, excluding referenced graph owners.
    #[must_use]
    pub const fn direct_bytes(&self) -> u64 {
        self.retained_bytes
    }
}

#[cfg(test)]
mod tests {
    use super::{NumericalInputFailure, evaluate};
    use nrz_bindings::NumericalInputNode;
    use nrz_scalar::{ArithmeticContext, Enclosure, Finite, Scalar};

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    /// Ordered product and negation keep both source contributions and every frozen guard.
    /// ´test:unit:prepared-numerical-input-schedule´
    #[test]
    fn prepared_numerical_input_schedule() -> TestResult {
        schedule::<f32>()?;
        schedule::<f64>()
    }

    fn schedule<P: Scalar>() -> TestResult {
        let context = ArithmeticContext::new()?;
        let sources = [
            Enclosure::new(P::ONE, P::ONE)?,
            Enclosure::new(-P::ONE, -P::ONE)?,
        ];
        let nodes = [
            NumericalInputNode::Leaf(0),
            NumericalInputNode::Leaf(1),
            NumericalInputNode::Mul(0, 1),
            NumericalInputNode::Neg(2),
        ];
        let frozen = evaluate(&nodes, &sources, &context, None, |_, _| {
            Err(NumericalInputFailure::Original)
        })?;
        assert!(frozen[3].contains(Finite::new(P::ONE)?));
        assert!(frozen[3].lower().get() > P::ZERO);
        let mut wrong = frozen.clone();
        wrong[2] = Enclosure::singleton(Finite::ZERO);
        assert!(matches!(
            evaluate(&nodes, &sources, &context, Some(&wrong), |_, _| {
                Err(NumericalInputFailure::Original)
            }),
            Err(NumericalInputFailure::Original)
        ));
        let mut wrong = frozen;
        wrong.pop();
        assert!(matches!(
            evaluate(&nodes, &sources, &context, Some(&wrong), |_, _| {
                Err(NumericalInputFailure::Original)
            }),
            Err(NumericalInputFailure::Original)
        ));
        Ok(())
    }
}
