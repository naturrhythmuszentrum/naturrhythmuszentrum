// SPDX-License-Identifier: AGPL-3.0-only
//! Live point realization of an original finite input schedule.

use std::{mem::size_of, rc::Rc};

use nrz_bindings::readings::algebra::{Fault, Location, limits::BudgetKind};
use nrz_bindings::{
    Budget, CheckedExpression, CheckedNumericalInputSources, ExactConstant, LcWaveformBinding,
    NumericalInputNode,
};
use nrz_scalar::{ArithmeticContext, ArithmeticFailure, Enclosure, Finite, Scalar};

use crate::{
    Heap, ValueBinding,
    binding::{InputSnapshot, OperationError},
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
    /// Frozen outward point enclosures for every node, including each intermediate.
    prepared: Vec<Enclosure<P>>,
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
    #[error(transparent)]
    Exact(#[from] Fault),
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
fn evaluate<P: Scalar>(
    nodes: &[NumericalInputNode],
    sources: &[Enclosure<P>],
    context: &ArithmeticContext,
    frozen: Option<&[Enclosure<P>]>,
) -> Result<Vec<Enclosure<P>>, NumericalInputFailure> {
    if frozen.is_some_and(|bounds| bounds.len() != nodes.len()) {
        return Err(NumericalInputFailure::Original);
    }
    let mut slots = Vec::new();
    slots
        .try_reserve_exact(nodes.len())
        .map_err(|_| NumericalInputFailure::Original)?;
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
            NumericalInputNode::Rational(_) => return Err(NumericalInputFailure::Original),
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
    /// Capture one coherent point map from independently bound selected source handles.
    ///
    /// Rational constants and nonidentity conversions await their separate exact import
    /// allocation. This constructor refuses them, preserving the original map boundary.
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
            || original.descriptor() != &original.descriptor().coherent()
            || nodes
                .iter()
                .any(|node| matches!(node, NumericalInputNode::Rational(_)))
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
        leaves
            .try_reserve_exact(count)
            .map_err(|_| NumericalInputFailure::Original)?;
        snapshots
            .try_reserve_exact(count)
            .map_err(|_| NumericalInputFailure::Original)?;
        let mut sources = Vec::new();
        sources
            .try_reserve_exact(count)
            .map_err(|_| NumericalInputFailure::Original)?;
        for (index, (binding, selection)) in bindings.iter().zip(selections).enumerate() {
            semantic
                .input()
                .check_leaf(index, binding, budget)
                .map_err(|_| NumericalInputFailure::Original)?;
            // Binding construction refuses nonidentity sources until numerical-point capture; this guard is defence in depth.
            if binding.conversion.scale != ExactConstant::one()
                || !binding.conversion.shift.is_zero()
            {
                return Err(NumericalInputFailure::Original);
            }
            let snapshot = InputSnapshot::capture(heap, selection.handle())?;
            let (center, error) =
                snapshot.numerical_point(heap, &binding.symbols, index, budget)?;
            sources.push(point(center, error, context)?);
            snapshots.push(snapshot);
            leaves.push(binding.clone());
        }
        let prepared = evaluate(nodes, &sources, context, None)?;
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
            prepared,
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
            .map_err(|_| NumericalInputFailure::Original)?;
        for (index, (snapshot, binding)) in self.snapshots.iter().zip(&self.leaves).enumerate() {
            let (center, error) = snapshot.numerical_point_paid(heap, &binding.symbols, index)?;
            let actual = point(center, error, context)?;
            sources.push(actual);
        }
        let slots = evaluate(nodes, &sources, context, Some(&self.prepared))?;
        slots.last().copied().ok_or(NumericalInputFailure::Original)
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
        let frozen = evaluate(&nodes, &sources, &context, None)?;
        assert!(frozen[3].contains(Finite::new(P::ONE)?));
        assert!(frozen[3].lower().get() > P::ZERO);
        let mut wrong = frozen.clone();
        wrong[2] = Enclosure::singleton(Finite::ZERO);
        assert!(matches!(
            evaluate(&nodes, &sources, &context, Some(&wrong)),
            Err(NumericalInputFailure::Original)
        ));
        let mut wrong = frozen;
        wrong.pop();
        assert!(matches!(
            evaluate(&nodes, &sources, &context, Some(&wrong)),
            Err(NumericalInputFailure::Original)
        ));
        Ok(())
    }
}
