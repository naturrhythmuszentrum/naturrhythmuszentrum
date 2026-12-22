// SPDX-License-Identifier: AGPL-3.0-only
//! Exact native-operation edges precede their live numerical operands.

use super::{
    Binding, CheckedOperation, ExecutionLimits, InputSnapshot, OperationError, RegionContract,
    ValueBinding,
};
use crate::{
    DeterministicReadingProjection, Heap, Outcome, PublishedBundle, ReadingBinding,
    RestoredSelectionDeclaration,
};
use nrz_bindings::{
    BindingSymbols, Budget,
    readings::algebra::{Fault, FaultKind, Location, limits::BudgetKind},
};
use nrz_scalar::{ArithmeticContext, Scalar};

/// Caller ledger location for native forward declaration and attachment.
const AT: Location = Location::new("native forward chain");

/// A checked restored-state producer shared by the declared native operations.
#[derive(Clone, Debug)]
pub struct ForwardRestore<P: Scalar> {
    /// Ordered projections of one restored state.
    selections: Vec<RestoredSelectionDeclaration<P>>,
}

impl<P: Scalar> ForwardRestore<P> {
    /// Retain the already checked projections of one original state and reference map.
    /// # Errors
    /// Refuses empty, mixed-source or duplicate output declarations on the caller ledger.
    pub fn new(
        selections: Vec<RestoredSelectionDeclaration<P>>,
        budget: &mut Budget,
    ) -> Result<Self, ForwardError> {
        budget.work(1, AT)?;
        let Some(first) = selections.first() else {
            return Err(ForwardError::MissingProducer);
        };
        let bytes = selections
            .len()
            .checked_mul(
                size_of::<RestoredSelectionDeclaration<P>>() + size_of::<Option<ValueBinding<P>>>(),
            )
            .and_then(|value| u64::try_from(value).ok())
            .ok_or(ForwardError::Capacity)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        for (index, selection) in selections.iter().enumerate() {
            budget.work(1, AT)?;
            if !first.same_source(selection) {
                return Err(ForwardError::WrongProducer);
            }
            for earlier in &selections[..index] {
                budget.work(1, AT)?;
                if earlier.symbols().value() == selection.symbols().value() {
                    return Err(ForwardError::DuplicateOutput);
                }
            }
        }
        Ok(Self { selections })
    }

    /// Restore the shared state once and attach each predeclared selection.
    fn attach(
        &self,
        attached: &mut [Option<ValueBinding<P>>],
        restore_status: &mut ForwardStatus,
        selection_statuses: &mut [ForwardStatus],
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), ForwardError>
    where
        P: 'static,
    {
        let first = self
            .selections
            .first()
            .ok_or(ForwardError::MissingProducer)?;
        let normalized = heap
            .normalize_reading(first.source(), first.contract(), context, budget)
            .map_err(|error| {
                let error = ForwardError::from(error);
                mark_refusal(restore_status, ForwardProducer::Restore, &error);
                selection_statuses.fill(ForwardStatus::BlockedBy(ForwardProducer::Restore));
                error
            })?;
        let restored = heap
            .restore_reading(&normalized, context, budget)
            .map_err(|error| {
                let error = ForwardError::from(error);
                mark_refusal(restore_status, ForwardProducer::Restore, &error);
                selection_statuses.fill(ForwardStatus::BlockedBy(ForwardProducer::Restore));
                error
            })?;
        *restore_status = ForwardStatus::Published;
        install_selections(attached, selection_statuses, |index| {
            heap.attach_restored_selection(&self.selections[index], &restored, context, budget)
                .map_err(ForwardError::from)
        })
    }
}

/// Install each complete selection before trying its sibling, keeping the first original refusal.
fn install_selections<T>(
    attached: &mut [Option<T>],
    statuses: &mut [ForwardStatus],
    mut attach: impl FnMut(usize) -> Result<T, ForwardError>,
) -> Result<(), ForwardError> {
    let mut first_refusal = None;
    for (index, slot) in attached.iter_mut().enumerate() {
        match attach(index) {
            Ok(binding) => {
                *slot = Some(binding);
                statuses[index] = ForwardStatus::Published;
            }
            Err(error) => {
                mark_refusal(
                    &mut statuses[index],
                    ForwardProducer::Selection(index),
                    &error,
                );
                if cumulative_exhaustion(&error) {
                    statuses[index + 1..]
                        .fill(ForwardStatus::BlockedBy(ForwardProducer::Selection(index)));
                    return Err(error);
                }
                if first_refusal.is_none() {
                    first_refusal = Some(error);
                }
            }
        }
    }
    first_refusal.map_or(Ok(()), Err)
}

/// The caller's spent cumulative allowance anywhere in a refusal's source chain.
fn exhausted_fault<'a>(error: &'a (dyn std::error::Error + 'static)) -> Option<&'a Fault> {
    // Each error layer owns its cause by value, so this chain is finite and acyclic.
    let mut current = Some(error);
    while let Some(layer) = current {
        if let Some(fault) = layer.downcast_ref::<Fault>()
            && matches!(fault.kind, FaultKind::Exhausted { .. })
        {
            return Some(fault);
        }
        current = layer.source();
    }
    None
}

/// One declared input role; a future role has no fabricated heap handle.
#[derive(Clone, Debug)]
pub enum ForwardInput<P: Scalar> {
    /// An actual original input whose version is captured during declaration.
    Existing(ValueBinding<P>),
    /// An actual selected reading tied to this exact original input declaration.
    ExistingReading {
        /// Exact selected value already published in the heap.
        binding: ValueBinding<P>,
        /// Original reading that must own that selection.
        reading: ReadingBinding<P>,
    },
    /// A named restored-state selection from the chain's checked restore producer.
    Restored(usize),
    /// An original selected value copied to a fresh deterministic result.
    DeterministicReading {
        /// Original homogeneous selected value.
        binding: ValueBinding<P>,
        /// Exact selected original reading.
        reading: ReadingBinding<P>,
    },
    /// One output of a strictly earlier checked native operation.
    Produced {
        /// Strictly earlier declared operation index.
        step: usize,
        /// Output position of that earlier operation.
        output: usize,
    },
}

/// One checked operation and its exact ordered producer edges.
#[derive(Clone, Debug)]
pub struct ForwardOperation<P: Scalar> {
    /// Checked native recipe.
    operation: CheckedOperation,
    /// Ordered exact producer roles.
    inputs: Vec<ForwardInput<P>>,
    /// Caller supplied finite execution limits.
    limits: ExecutionLimits,
}

impl<P: Scalar> ForwardOperation<P> {
    /// Declare the checked recipe, its ordered operands and its original limits.
    #[must_use]
    pub const fn new(
        operation: CheckedOperation,
        inputs: Vec<ForwardInput<P>>,
        limits: ExecutionLimits,
    ) -> Self {
        Self {
            operation,
            inputs,
            limits,
        }
    }
}

/// Refusals from exact declaration, restored attachment and native execution.
#[derive(Clone, Debug, thiserror::Error)]
#[non_exhaustive]
pub enum ForwardError {
    /// A named restored or operation producer is absent or not earlier.
    #[error("native forward declaration lacks a required producer")]
    MissingProducer,
    /// The supplied live source differs from the original declared source.
    #[error("native forward declaration cites a different producer")]
    WrongProducer,
    /// Two declarations attempt to own the same exact output symbol.
    #[error("native forward declaration repeats an output")]
    DuplicateOutput,
    /// The producer output disagrees with the consumer's checked operand contract.
    #[error("native forward declaration has a mismatched operand")]
    WrongOperand,
    /// Cumulative exhaustion blocks the remaining schedule.
    #[error("native forward chain was already attempted or is blocked")]
    Blocked,
    /// The named earlier producer refused, so this dependent step is unavailable.
    #[error("native forward chain depends on refused producer {0}")]
    BlockedBy(usize),
    /// A named deterministic projection refused during the one batch attempt.
    #[error("native forward chain depends on refused projection {0}")]
    BlockedByProjection(usize),
    /// The one declared restored-state producer refused on its only attempt.
    #[error("native forward chain depends on a refused restored-state producer")]
    BlockedByRestore,
    /// One named restored selection refused, so only its consumers are blocked.
    #[error("native forward chain depends on refused restored selection {0}")]
    BlockedBySelection(usize),
    /// Finite retained storage or allocation capacity refused.
    #[error("native forward chain capacity refused")]
    Capacity,
    /// Caller cumulative exact Work or byte allowance refused.
    #[error("native forward exact resources refused: {0:?}")]
    Exact(#[from] Fault),
    /// Original coordinate declaration or restoration refused.
    #[error("native forward coordinate refused: {0:?}")]
    Coordinate(#[from] crate::CoordinateError),
    /// Native binding, evaluation or publication refused.
    #[error("native forward operation refused: {0:?}")]
    Operation(#[from] OperationError),
    /// Heap selection or capacity refused.
    #[error("native forward heap refused: {0:?}")]
    Heap(#[from] crate::HeapError),
}

/// Position of one predeclared materialization producer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwardProducer {
    /// One deterministic source projection.
    Projection(usize),
    /// The shared normalization and restoration producer.
    Restore,
    /// One selected value of the restored state.
    Selection(usize),
    /// One declared native operation.
    Operation(usize),
}

/// Fixed refusal class retained without owning or cloning the original error.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwardRefusalClass {
    /// Caller resource exhaustion.
    Exhausted,
    /// A coordinate, reading, or identity refusal.
    Coordinate,
    /// A heap publication refusal.
    Heap,
    /// A native operation refusal.
    Operation,
    /// Finite private capacity refused.
    Capacity,
    /// Another declaration or authentication refusal.
    Authentication,
}

/// Read-only state of one preallocated producer slot.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ForwardStatus {
    /// This producer has not yet been attempted.
    Pending,
    /// The complete group is retained in its result slot.
    Published,
    /// The original error was returned or consumed by value once.
    Refused {
        /// Producer whose attempt refused.
        producer: ForwardProducer,
        /// Fixed class retained without the error payload.
        class: ForwardRefusalClass,
    },
    /// An earlier producer refused, so this producer will not run.
    BlockedBy(ForwardProducer),
}

/// Classify one original error without cloning it into chain state.
fn refusal_class(error: &ForwardError) -> ForwardRefusalClass {
    if cumulative_exhaustion(error) {
        return ForwardRefusalClass::Exhausted;
    }
    match error {
        ForwardError::Coordinate(_) => ForwardRefusalClass::Coordinate,
        ForwardError::Heap(_) => ForwardRefusalClass::Heap,
        ForwardError::Operation(_) => ForwardRefusalClass::Operation,
        ForwardError::Capacity => ForwardRefusalClass::Capacity,
        _ => ForwardRefusalClass::Authentication,
    }
}

/// Retain the refusal's fixed identity and class while returning its payload by value.
fn mark_refusal(status: &mut ForwardStatus, producer: ForwardProducer, error: &ForwardError) {
    *status = ForwardStatus::Refused {
        producer,
        class: refusal_class(error),
    };
}

/// Retained exact source of one operation operand.
#[derive(Clone, Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "inline snapshots keep each retained input inside the fallibly reserved, byte-checked vector"
)]
enum DeclaredInput<P: Scalar> {
    /// Original heap value authenticated at declaration.
    Existing {
        /// Live binding to revalidate at attachment.
        binding: ValueBinding<P>,
        /// Original shape, precision and provenance snapshot.
        snapshot: InputSnapshot<P>,
    },
    /// Named output of the shared restored-state producer.
    Restored(usize),
    /// Private result of a prevalidated deterministic projection.
    DeterministicReading(usize),
    /// Named output of an earlier operation in this chain.
    Produced {
        /// Earlier operation index.
        step: usize,
        /// Output position of that operation.
        output: usize,
    },
}

/// One operation with its checked edges and exact output symbols.
#[derive(Clone, Debug)]
struct DeclaredOperation<P: Scalar> {
    /// Checked native recipe.
    operation: CheckedOperation,
    /// Exact producer roles.
    inputs: Vec<DeclaredInput<P>>,
    /// Fresh disjoint output symbols.
    outputs: Vec<BindingSymbols>,
    /// Declared payload obligations for later named operands.
    payloads: Vec<Payload>,
    /// Finite operation limits.
    limits: ExecutionLimits,
}

/// One declared value and its complete possible companion payload.
#[derive(Clone, Copy, Debug)]
struct Payload {
    /// Declared logical entries in this value.
    entries: usize,
    /// Whether a bound companion can be present.
    bound: bool,
    /// Whether an error companion can be present.
    error: bool,
    /// Whether source contributions can be present.
    contributions: bool,
}

impl Payload {
    /// Conservative count of value and companion payload entries.
    fn count(self) -> Result<usize, ForwardError> {
        self.entries
            .checked_mul(
                1 + usize::from(self.bound)
                    + usize::from(self.error)
                    + 3 * usize::from(self.contributions),
            )
            .ok_or(ForwardError::Capacity)
    }
}

/// Finite exact native chain with one-attempt attachment of its produced operands.
#[derive(Debug)]
pub struct ForwardChain<P: Scalar> {
    /// Shared restored-state producer.
    restore: ForwardRestore<P>,
    /// Checked deterministic operands, retained through the chain attempt.
    projections: Vec<DeterministicReadingProjection<P>>,
    /// Fresh published operands after their single materialization.
    projected: Vec<Option<ValueBinding<P>>>,
    /// Terminal status of each deterministic projection.
    projection_statuses: Vec<ForwardStatus>,
    /// Whether a failed projection attempt has already spent its opportunity.
    projection_attempted: bool,
    /// Checked native operations in dependency order.
    operations: Vec<DeclaredOperation<P>>,
    /// Attached restored values after the producer's one attempt.
    restored: Vec<Option<ValueBinding<P>>>,
    /// Terminal status of the shared restore producer.
    restore_status: ForwardStatus,
    /// Terminal status of each restored selection.
    selection_statuses: Vec<ForwardStatus>,
    /// Whether restoration has been attempted, including refusal.
    restore_attempted: bool,
    /// Published bindings or refusal per attempted operation.
    results: Vec<Option<Vec<ValueBinding<P>>>>,
    /// Terminal status of each native operation.
    operation_statuses: Vec<ForwardStatus>,
    /// Index of the next operation to attempt.
    next: usize,
    /// Whether cumulative exhaustion blocks further attempts.
    blocked: bool,
}

/// Reserve a fixed status inventory before any heap publication.
fn pending_statuses(count: usize) -> Result<Vec<ForwardStatus>, ForwardError> {
    let mut statuses = Vec::new();
    statuses
        .try_reserve_exact(count)
        .map_err(|_| ForwardError::Capacity)?;
    statuses.resize(count, ForwardStatus::Pending);
    Ok(statuses)
}

impl<P: Scalar + 'static> ForwardChain<P> {
    /// Check all producer edges, live inputs and exact output symbols before restoration.
    ///
    /// No heap descriptor, numerical slab or execution lease is reserved here.
    /// # Errors
    /// Refuses missing/cyclic producer edges, mismatched operand contracts, duplicate
    /// symbols, stale live inputs and caller Work or output-byte exhaustion.
    #[expect(
        clippy::too_many_lines,
        reason = "the ordered declaration barrier validates every producer edge and output symbol"
    )]
    pub fn declare(
        heap: &Heap,
        restore: ForwardRestore<P>,
        operations: Vec<ForwardOperation<P>>,
        budget: &mut Budget,
    ) -> Result<Self, ForwardError> {
        budget.work(1, AT)?;
        let bytes = operations.iter().try_fold(0_usize, |total, operation| {
            let inputs = operation
                .inputs
                .len()
                .checked_mul(size_of::<DeclaredInput<P>>())
                .ok_or(ForwardError::Capacity)?;
            let outputs = operation
                .operation
                .outputs()
                .len()
                .checked_mul(
                    size_of::<BindingSymbols>()
                        + size_of::<ValueBinding<P>>()
                        + size_of::<Payload>(),
                )
                .ok_or(ForwardError::Capacity)?;
            total
                .checked_add(size_of::<DeclaredOperation<P>>())
                .and_then(|value| value.checked_add(inputs))
                .and_then(|value| value.checked_add(outputs))
                .ok_or(ForwardError::Capacity)
        })?;
        let projection_count = operations
            .iter()
            .flat_map(|operation| &operation.inputs)
            .filter(|input| matches!(input, ForwardInput::DeterministicReading { .. }))
            .count();
        let projection_bytes = operations
            .iter()
            .flat_map(|operation| &operation.inputs)
            .try_fold(0_u64, |total, input| {
                let ForwardInput::DeterministicReading { reading, .. } = input else {
                    return Ok(total);
                };
                let source_count = reading
                    .group
                    .antecedents
                    .len()
                    .checked_add(1)
                    .ok_or(ForwardError::Capacity)?;
                let bytes = super::live::coordinates::selection::projection_declaration_bytes::<P>(
                    reading.adapter().entries().len(),
                    source_count,
                )?;
                total.checked_add(bytes).ok_or(ForwardError::Capacity)
            })?;
        let selection_count = restore.selections.len();
        let operation_count = operations.len();
        let slot_count = selection_count
            .checked_add(projection_count)
            .and_then(|count| count.checked_add(operation_count))
            .and_then(|count| count.checked_add(1))
            .ok_or(ForwardError::Capacity)?;
        let slot_bytes = selection_count
            .checked_add(projection_count)
            .and_then(|count| count.checked_mul(size_of::<Option<ValueBinding<P>>>()))
            .and_then(|bytes| {
                operation_count
                    .checked_mul(size_of::<Option<Vec<ValueBinding<P>>>>())
                    .and_then(|operations| bytes.checked_add(operations))
            })
            .and_then(|bytes| {
                slot_count
                    .checked_mul(size_of::<ForwardStatus>())
                    .and_then(|statuses| bytes.checked_add(statuses))
            })
            .ok_or(ForwardError::Capacity)?;
        let bytes = u64::try_from(bytes)
            .map_err(|_| ForwardError::Capacity)?
            .checked_add(projection_bytes)
            .and_then(|bytes| bytes.checked_add(u64::try_from(slot_bytes).ok()?))
            .ok_or(ForwardError::Capacity)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        budget.work(
            u64::try_from(slot_count).map_err(|_| ForwardError::Capacity)?,
            AT,
        )?;
        let mut declared: Vec<DeclaredOperation<P>> = Vec::new();
        let mut projections = Vec::new();
        declared
            .try_reserve_exact(operations.len())
            .map_err(|_| ForwardError::Capacity)?;
        projections
            .try_reserve_exact(projection_count)
            .map_err(|_| ForwardError::Capacity)?;
        for (step, request) in operations.into_iter().enumerate() {
            budget.work(1, AT)?;
            let super::NativeRecipe::Kernel(kernel) = &request.operation.recipe else {
                return Err(ForwardError::WrongOperand);
            };
            let owner = restore
                .selections
                .first()
                .and_then(|selection| selection.region.as_ref())
                .ok_or(ForwardError::MissingProducer)?
                .shape()
                .declarations();
            if request
                .operation
                .inputs()
                .iter()
                .chain(request.operation.outputs())
                .any(|contract| !std::ptr::eq(contract.shape().declarations(), owner))
            {
                return Err(ForwardError::WrongOperand);
            }
            if request.inputs.len() != request.operation.inputs().len() {
                return Err(OperationError::InputCount.into());
            }
            let input_count = request.inputs.len();
            request.limits.check(input_count, kernel.work)?;
            let mut inputs = Vec::new();
            let mut input_payloads = Vec::new();
            inputs
                .try_reserve_exact(input_count)
                .map_err(|_| ForwardError::Capacity)?;
            input_payloads
                .try_reserve_exact(input_count)
                .map_err(|_| ForwardError::Capacity)?;
            for (slot, (role, contract)) in request
                .inputs
                .into_iter()
                .zip(request.operation.inputs())
                .enumerate()
            {
                budget.work(1, AT)?;
                let (declared_input, payload) = match role {
                    ForwardInput::Existing(binding) => {
                        heap.value_by_symbol(binding.symbol(), &binding)?;
                        let snapshot = InputSnapshot::capture(heap, binding.handle())?;
                        snapshot.validate(heap, contract, slot)?;
                        heap.validate_bound_shape(binding.handle(), contract, slot)?;
                        let payload = Payload {
                            entries: contract.shape().extent().entries(),
                            bound: snapshot.carries_bound(),
                            error: snapshot.carries_evaluation(),
                            contributions: snapshot.contributions.is_some(),
                        };
                        (DeclaredInput::Existing { binding, snapshot }, payload)
                    }
                    ForwardInput::ExistingReading { binding, reading } => {
                        heap.value_by_symbol(binding.symbol(), &binding)?;
                        heap.validate_reading(&reading)
                            .map_err(crate::CoordinateError::from)?;
                        let selected = heap
                            .symbols
                            .selection(binding.handle().key)
                            .ok_or(ForwardError::WrongProducer)?;
                        if !std::rc::Rc::ptr_eq(&selected.group, &reading.group)
                            || selected.index != reading.index
                        {
                            return Err(ForwardError::WrongProducer);
                        }
                        let snapshot = InputSnapshot::capture(heap, binding.handle())?;
                        snapshot.validate(heap, contract, slot)?;
                        heap.validate_bound_shape(binding.handle(), contract, slot)?;
                        let payload = Payload {
                            entries: contract.shape().extent().entries(),
                            bound: snapshot.carries_bound(),
                            error: snapshot.carries_evaluation(),
                            contributions: snapshot.contributions.is_some(),
                        };
                        (DeclaredInput::Existing { binding, snapshot }, payload)
                    }
                    ForwardInput::Restored(index) => {
                        let selection = restore
                            .selections
                            .get(index)
                            .ok_or(ForwardError::MissingProducer)?;
                        let region = selection
                            .region
                            .as_ref()
                            .ok_or(ForwardError::WrongOperand)?;
                        if !same_contract(region, contract, budget)? {
                            return Err(ForwardError::WrongOperand);
                        }
                        let symbols = selection.symbols();
                        let payload = Payload {
                            entries: region.shape().extent().entries(),
                            bound: symbols.bound().is_some(),
                            error: symbols.error().is_some(),
                            contributions: false,
                        };
                        (DeclaredInput::Restored(index), payload)
                    }
                    ForwardInput::DeterministicReading { binding, reading } => {
                        let projection = heap
                            .declare_deterministic_reading(&reading, &binding, contract, budget)?;
                        let index = projections.len();
                        let symbols = projection.symbols();
                        let payload = Payload {
                            entries: contract.shape().extent().entries(),
                            bound: symbols.bound().is_some(),
                            error: symbols.error().is_some(),
                            contributions: false,
                        };
                        projections.push(projection);
                        (DeclaredInput::DeterministicReading(index), payload)
                    }
                    ForwardInput::Produced {
                        step: producer,
                        output,
                    } => {
                        let prior = declared
                            .get(producer)
                            .filter(|_| producer < step)
                            .ok_or(ForwardError::MissingProducer)?;
                        let prior_contract = prior
                            .operation
                            .outputs()
                            .get(output)
                            .ok_or(ForwardError::MissingProducer)?;
                        if !same_contract(prior_contract, contract, budget)? {
                            return Err(ForwardError::WrongOperand);
                        }
                        (
                            DeclaredInput::Produced {
                                step: producer,
                                output,
                            },
                            *prior
                                .payloads
                                .get(output)
                                .ok_or(ForwardError::MissingProducer)?,
                        )
                    }
                };
                inputs.push(declared_input);
                input_payloads.push(payload);
            }
            let input_entries = input_payloads.iter().try_fold(0_usize, |total, payload| {
                total
                    .checked_add(payload.count()?)
                    .ok_or(ForwardError::Capacity)
            })?;
            request.limits.check(input_count, input_entries)?;
            let mut outputs = Vec::new();
            let mut payloads = Vec::new();
            outputs
                .try_reserve_exact(request.operation.outputs().len())
                .map_err(|_| ForwardError::Capacity)?;
            payloads
                .try_reserve_exact(request.operation.outputs().len())
                .map_err(|_| ForwardError::Capacity)?;
            for (slot, output) in request.operation.outputs().iter().enumerate() {
                budget.work(1, AT)?;
                let input = input_payloads.get(slot).ok_or(OperationError::InputCount)?;
                let payload = Payload {
                    entries: output.shape().extent().entries(),
                    bound: true,
                    error: true,
                    contributions: kernel.kind() == crate::KernelKind::Product
                        || (kernel.kind() == crate::KernelKind::TransformEntries
                            && input.contributions),
                };
                payloads.push(payload);
                let symbols = super::symbols::declare(
                    output.descriptor(),
                    output.shape().extent(),
                    [true, true],
                    budget,
                )?;
                for existing in declared.iter().flat_map(|operation| &operation.outputs) {
                    budget.work(1, AT)?;
                    if existing.value() == symbols.value() {
                        return Err(ForwardError::DuplicateOutput);
                    }
                }
                outputs.push(symbols);
            }
            let output_entries = payloads.iter().try_fold(0_usize, |total, payload| {
                total
                    .checked_add(payload.count()?)
                    .ok_or(ForwardError::Capacity)
            })?;
            request.limits.check(input_count, output_entries)?;
            declared.push(DeclaredOperation {
                operation: request.operation,
                inputs,
                outputs,
                payloads,
                limits: request.limits,
            });
        }
        let mut projected = Vec::new();
        projected
            .try_reserve_exact(projection_count)
            .map_err(|_| ForwardError::Capacity)?;
        projected.resize_with(projection_count, || None);
        let projection_statuses = pending_statuses(projection_count)?;
        let mut restored = Vec::new();
        restored
            .try_reserve_exact(selection_count)
            .map_err(|_| ForwardError::Capacity)?;
        restored.resize_with(selection_count, || None);
        let selection_statuses = pending_statuses(selection_count)?;
        let mut results = Vec::new();
        results
            .try_reserve_exact(operation_count)
            .map_err(|_| ForwardError::Capacity)?;
        results.resize_with(operation_count, || None);
        let operation_statuses = pending_statuses(operation_count)?;
        Ok(Self {
            restore,
            projections,
            projected,
            projection_statuses,
            projection_attempted: false,
            operations: declared,
            restored,
            restore_status: ForwardStatus::Pending,
            selection_statuses,
            restore_attempted: false,
            results,
            operation_statuses,
            next: 0,
            blocked: false,
        })
    }

    /// Attach and publish the next checked operation once on the same caller ledger.
    ///
    /// A refusal blocks its declared descendants; cumulative exhaustion stops the suffix.
    /// # Errors
    /// Refuses a stale or wrong producer, a current live binding failure or exhausted resources.
    pub fn advance(
        &mut self,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Option<Outcome<Vec<PublishedBundle<P>>>>, ForwardError> {
        if self.blocked {
            if let Some((index, _)) = self
                .projection_statuses
                .iter()
                .enumerate()
                .find(|(_, status)| matches!(status, ForwardStatus::Refused { .. }))
            {
                return Err(ForwardError::BlockedByProjection(index));
            }
            if matches!(self.restore_status, ForwardStatus::Refused { .. }) {
                return Err(ForwardError::BlockedByRestore);
            }
            return Err(ForwardError::Blocked);
        }
        if self.next == self.operations.len() {
            return Ok(None);
        }
        let step = self.next;
        self.next += 1;
        let restore_attempted = self.restore_attempted;
        let outcome = self.attach_step(step, heap, context, budget);
        match &outcome {
            Ok(_) => self.operation_statuses[step] = ForwardStatus::Published,
            Err(error) => {
                let consumes_refused_selection = self.operations[step].inputs.iter().any(|input| {
                    matches!(input, DeclaredInput::Restored(index) if matches!(self.selection_statuses.get(*index), Some(ForwardStatus::Refused { .. })))
                });
                if !restore_attempted
                    && self.restore_attempted
                    && !cumulative_exhaustion(error)
                    && self
                        .selection_statuses
                        .iter()
                        .any(|status| matches!(status, ForwardStatus::Refused { .. }))
                    && !consumes_refused_selection
                {
                    self.next = step;
                    return outcome.map(Some);
                }
                self.operation_statuses[step] = if let Some((index, _)) = self
                    .projection_statuses
                    .iter()
                    .enumerate()
                    .find(|(_, status)| matches!(status, ForwardStatus::Refused { .. }))
                {
                    ForwardStatus::BlockedBy(ForwardProducer::Projection(index))
                } else if matches!(self.restore_status, ForwardStatus::Refused { .. })
                    && self.operations[step].inputs.iter().any(|input| matches!(input, DeclaredInput::Restored(_)))
                {
                    ForwardStatus::BlockedBy(ForwardProducer::Restore)
                } else if let Some((index, _)) = self
                    .selection_statuses
                    .iter()
                    .enumerate()
                    .find(|(index, status)| {
                        matches!(status, ForwardStatus::Refused { .. })
                            && self.operations[step].inputs.iter().any(|input| {
                                matches!(input, DeclaredInput::Restored(selected) if selected == index)
                            })
                    })
                {
                    ForwardStatus::BlockedBy(ForwardProducer::Selection(index))
                } else {
                    match error {
                    ForwardError::BlockedByProjection(index) => {
                        ForwardStatus::BlockedBy(ForwardProducer::Projection(*index))
                    }
                    ForwardError::BlockedBy(index) => {
                        ForwardStatus::BlockedBy(ForwardProducer::Operation(*index))
                    }
                    ForwardError::BlockedByRestore => {
                        ForwardStatus::BlockedBy(ForwardProducer::Restore)
                    }
                    ForwardError::BlockedBySelection(index) => {
                        ForwardStatus::BlockedBy(ForwardProducer::Selection(*index))
                    }
                    _ => ForwardStatus::Refused {
                        producer: ForwardProducer::Operation(step),
                        class: refusal_class(error),
                    },
                    }
                };
                self.blocked = cumulative_exhaustion(error);
                if self.blocked {
                    let producer = match self.operation_statuses[step] {
                        ForwardStatus::BlockedBy(producer) => producer,
                        _ => ForwardProducer::Operation(step),
                    };
                    for status in &mut self.operation_statuses[step + 1..] {
                        *status = ForwardStatus::BlockedBy(producer);
                    }
                }
            }
        }
        outcome.map(Some)
    }

    /// Authenticate and execute one operation using only its declared producers.
    fn attach_step(
        &mut self,
        step: usize,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Outcome<Vec<PublishedBundle<P>>>, ForwardError> {
        let declaration = &self.operations[step];
        budget.work(1, AT)?;
        if !self.projection_attempted {
            self.projection_attempted = true;
            for (index, projection) in self.projections.iter().enumerate() {
                match heap.attach_deterministic_reading(projection, budget) {
                    Ok(binding) => {
                        self.projected[index] = Some(binding);
                        self.projection_statuses[index] = ForwardStatus::Published;
                    }
                    Err(error) => {
                        let error = ForwardError::Coordinate(error);
                        mark_refusal(
                            &mut self.projection_statuses[index],
                            ForwardProducer::Projection(index),
                            &error,
                        );
                        for blocked in &mut self.projection_statuses[index + 1..] {
                            *blocked = ForwardStatus::BlockedBy(ForwardProducer::Projection(index));
                        }
                        return Err(error);
                    }
                }
            }
        } else if let Some((index, _)) = self
            .projection_statuses
            .iter()
            .enumerate()
            .find(|(_, status)| matches!(status, ForwardStatus::Refused { .. }))
        {
            return Err(ForwardError::BlockedByProjection(index));
        }
        let needs_restore = declaration
            .inputs
            .iter()
            .any(|input| matches!(input, DeclaredInput::Restored(_)));
        if needs_restore && !self.restore_attempted {
            self.restore_attempted = true;
            self.restore.attach(
                &mut self.restored,
                &mut self.restore_status,
                &mut self.selection_statuses,
                heap,
                context,
                budget,
            )?;
        }
        let mut inputs = Vec::new();
        inputs
            .try_reserve_exact(declaration.inputs.len())
            .map_err(|_| ForwardError::Capacity)?;
        for (slot, (input, contract)) in declaration
            .inputs
            .iter()
            .zip(declaration.operation.inputs())
            .enumerate()
        {
            budget.work(1, AT)?;
            let binding = match input {
                DeclaredInput::Existing { binding, snapshot } => {
                    snapshot.validate(heap, contract, slot)?;
                    binding.clone()
                }
                DeclaredInput::Restored(index) => self.restored_output_checked(*index)?.clone(),
                DeclaredInput::DeterministicReading(index) => self
                    .projected
                    .get(*index)
                    .and_then(Option::as_ref)
                    .ok_or(ForwardError::MissingProducer)?
                    .clone(),
                DeclaredInput::Produced { step, output } => self
                    .results
                    .get(*step)
                    .and_then(Option::as_ref)
                    .and_then(|values| values.get(*output))
                    .ok_or(ForwardError::BlockedBy(*step))?
                    .clone(),
            };
            inputs.push(binding);
        }
        let bound =
            Binding::from_symbols(declaration.operation.clone(), inputs, declaration.limits)
                .validate_declared(heap, budget, declaration.outputs.clone())?;
        let bindings = bound.result_bindings().to_vec();
        let inputs = bound.normalized_inputs()?;
        let candidate = bound
            .evaluate(inputs)
            .map_err(|failure| ForwardError::Operation(failure.into_cause()))?;
        let outcome = bound
            .publish(candidate)
            .map_err(|failure| ForwardError::Operation(failure.into_cause()))?;
        self.results[step] = Some(bindings);
        Ok(outcome)
    }

    /// A completed native output, with its published state but no exemption from heap checks.
    #[must_use]
    pub fn output(&self, step: usize, output: usize) -> Option<&ValueBinding<P>> {
        self.results.get(step)?.as_ref()?.get(output)
    }

    /// A complete deterministic projection retained after any later refusal.
    #[must_use]
    pub fn projection_output(&self, index: usize) -> Option<&ValueBinding<P>> {
        self.projected.get(index)?.as_ref()
    }

    /// Fixed status of one declared deterministic projection.
    #[must_use]
    pub fn projection_status(&self, index: usize) -> Option<ForwardStatus> {
        self.projection_statuses.get(index).copied()
    }

    /// Fixed status of the shared restore producer.
    #[must_use]
    pub const fn restore_status(&self) -> ForwardStatus {
        self.restore_status
    }

    /// A complete restored selection retained after any later refusal.
    #[must_use]
    pub fn restored_output(&self, index: usize) -> Option<&ValueBinding<P>> {
        self.restored.get(index)?.as_ref()
    }

    /// Fixed status of one declared restored selection.
    #[must_use]
    pub fn selection_status(&self, index: usize) -> Option<ForwardStatus> {
        self.selection_statuses.get(index).copied()
    }

    /// Fixed status of one declared native operation.
    #[must_use]
    pub fn operation_status(&self, index: usize) -> Option<ForwardStatus> {
        self.operation_statuses.get(index).copied()
    }

    /// Require one completed restored selection for a declared consumer.
    fn restored_output_checked(&self, index: usize) -> Result<&ValueBinding<P>, ForwardError> {
        restored_output_checked(&self.restored, &self.selection_statuses, index)
    }

    /// Exact predeclared value and companions, available before any attachment.
    #[must_use]
    pub fn symbols(&self, step: usize, output: usize) -> Option<&BindingSymbols> {
        self.operations.get(step)?.outputs.get(output)
    }

    /// The number of operations already attempted, including a refused operation.
    #[must_use]
    pub const fn attempted(&self) -> usize {
        self.next
    }
}

/// Require a completed selection and name the refused producer when one is absent.
fn restored_output_checked<'a, T>(
    values: &'a [Option<T>],
    statuses: &[ForwardStatus],
    index: usize,
) -> Result<&'a T, ForwardError> {
    if let Some(binding) = values.get(index).and_then(Option::as_ref) {
        return Ok(binding);
    }
    match statuses.get(index) {
        Some(ForwardStatus::Refused { .. }) => Err(ForwardError::BlockedBySelection(index)),
        Some(ForwardStatus::BlockedBy(ForwardProducer::Selection(producer))) => {
            Err(ForwardError::BlockedBySelection(*producer))
        }
        _ => Err(ForwardError::BlockedByRestore),
    }
}

/// Whether this refusal consumed a cumulative caller allowance.
fn cumulative_exhaustion(error: &ForwardError) -> bool {
    exhausted_fault(error).is_some()
}

/// Compare an earlier output's exact checked shape with a later input contract.
fn same_contract(
    left: &RegionContract,
    right: &RegionContract,
    budget: &mut Budget,
) -> Result<bool, ForwardError> {
    let a = left.shape();
    let b = right.shape();
    let meaning_matches = left.descriptor() == right.descriptor();
    let axes_match = a.domain() == b.domain() && a.codomain() == b.codomain();
    let layout_matches = a.extent() == b.extent()
        && a.structure_scope() == b.structure_scope()
        && a.entries().len() == b.entries().len();
    let authority_matches = std::rc::Rc::ptr_eq(&a.declarations, &b.declarations);
    let header = meaning_matches && axes_match && layout_matches && authority_matches;
    if !header {
        return Ok(false);
    }
    for (x, y) in a.entries().iter().zip(b.entries()) {
        budget.work(1, AT)?;
        let interpretation_matches = x.pairing() == y.pairing()
            && x.scalar_descriptor() == y.scalar_descriptor()
            && x.conversion() == y.conversion();
        let origin_matches = x.is_zero() == y.is_zero()
            && x.original() == y.original()
            && x.checked_expression()
                .map(nrz_bindings::CheckedExpression::snapshot_id)
                == y.checked_expression()
                    .map(nrz_bindings::CheckedExpression::snapshot_id);
        let matches = interpretation_matches && origin_matches;
        if !matches {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod restored_output_tests {
    use super::{
        AT, ForwardError, ForwardProducer, ForwardRefusalClass, ForwardStatus, OperationError,
        cumulative_exhaustion, install_selections, restored_output_checked,
    };
    use nrz_bindings::{Budget, Limits, readings::ReadingError};

    /// One refused projection does not hide a successful sibling in the retained table.
    /// ´test:unit:forward-one-refused-selection-preserves-other´
    #[test]
    fn one_refused_selection_does_not_hide_another() {
        let outcomes = [Some(7_u8), None];
        let statuses = [
            ForwardStatus::Published,
            ForwardStatus::Refused {
                producer: ForwardProducer::Selection(1),
                class: ForwardRefusalClass::Capacity,
            },
        ];
        assert!(
            matches!(restored_output_checked(&outcomes, &statuses, 0), Ok(value) if *value == 7)
        );
        assert!(matches!(
            restored_output_checked(&outcomes, &statuses, 1),
            Err(ForwardError::BlockedBySelection(1))
        ));
    }

    /// A non-exhaustion selection refusal leaves its independent sibling installed.
    /// ´test:unit:forward-selection-refusal-preserves-sibling´
    #[test]
    fn selection_refusal_preserves_sibling() {
        let mut attached = [None, None];
        let mut statuses = [ForwardStatus::Pending; 2];
        let original = install_selections(&mut attached, &mut statuses, |index| {
            if index == 0 {
                Err(ForwardError::WrongProducer)
            } else {
                Ok(7_u8)
            }
        });
        assert!(matches!(original, Err(ForwardError::WrongProducer)));
        assert_eq!(attached, [None, Some(7)]);
        assert_eq!(
            statuses,
            [
                ForwardStatus::Refused {
                    producer: ForwardProducer::Selection(0),
                    class: ForwardRefusalClass::Authentication,
                },
                ForwardStatus::Published,
            ]
        );
    }

    /// An operation's nested reading fault still stops the forward suffix.
    /// Validation returns caller exhaustion directly; evaluation and publication have no caller budget today.
    /// ´test:unit:forward-wrapped-operation-exhaustion-stops-suffix´
    #[test]
    fn wrapped_operation_exhaustion_stops_suffix() -> Result<(), Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        let fault = budget.work(1, AT).err().ok_or("expected exhaustion")?;
        let refusal =
            ForwardError::Operation(OperationError::Reading(ReadingError::Algebra(fault)));
        assert!(cumulative_exhaustion(&refusal));
        let mut exact = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        exact.work(1, AT)?;
        assert_eq!(exact.usage().work, 1);
        Ok(())
    }

    /// A map's direct fault payload must survive conversion and coordinate wrappers.
    /// ´test:unit:forward-direct-fault-wrapper-exhaustion-stops-suffix´
    #[test]
    fn direct_fault_wrapper_exhaustion_stops_suffix() -> Result<(), Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        let fault = budget.work(1, AT).err().ok_or("expected exhaustion")?;
        let refusal = ForwardError::Coordinate(crate::CoordinateError::Constant(
            crate::ConversionError::Map(nrz_bindings::MapError::Algebra(fault)),
        ));
        assert!(cumulative_exhaustion(&refusal));
        Ok(())
    }
}
