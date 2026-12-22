// SPDX-License-Identifier: AGPL-3.0-only
//! Explicit trigonometric selection retains the physical original beside a closed Real node.

use std::{convert::Infallible, rc::Rc};

use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::syntax::{AtomicSort, Draft, ExpressionDraft, Field, Operator, Sort};
use nrz_cas::{
    CheckedSincosWidth, Fault, Handle, InvalidCode, Location, Reference, SincosWidthClaim,
    check_sincos_native_width,
};

use crate::{
    CheckedDeclarations, CheckedExpression, Conversion, Descriptor, Kind, Role, SnapshotError,
};

/// Caller-ledger location for the bindings wrapper's Work and storage checks.
const AT: Location = Location::new("bindings trig lowering");
/// The closed mathematical operators consume and return a scalar Real coordinate.
const REAL: Sort = Sort::Value(AtomicSort::Scalar(Field::Real));

/// A compiled mathematical operation, selected independently of a function name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TrigBuiltin {
    /// The closed sine operator.
    Sine,
    /// The closed cosine operator.
    Cosine,
    /// The closed arctangent operator, with a generic radian angle result.
    Arctangent,
}

impl TrigBuiltin {
    /// Select the corresponding closed CAS constructor.
    const fn operator(self) -> Operator {
        match self {
            Self::Sine => Operator::Sine,
            Self::Cosine => Operator::Cosine,
            Self::Arctangent => Operator::Arctangent,
        }
    }

    /// Select the required physical input kind before any CAS admission.
    const fn input_kind(self) -> Kind {
        match self {
            Self::Sine | Self::Cosine => Kind::Angle,
            Self::Arctangent => Kind::Ratio,
        }
    }
}

/// A new built-in application to this checked physical operand.
///
/// Existing opaque calls cannot construct this request.
#[derive(Clone, Copy, Debug)]
pub struct TrigApplication<'a> {
    /// Explicit compiled operation, independent of a text spelling.
    builtin: TrigBuiltin,
    /// Previously checked physical operand and its immutable original.
    operand: &'a Rc<CheckedExpression>,
}

impl<'a> TrigApplication<'a> {
    /// Select a closed operation without inspecting or trusting a displayed name.
    #[must_use]
    pub const fn builtin(builtin: TrigBuiltin, operand: &'a Rc<CheckedExpression>) -> Self {
        Self { builtin, operand }
    }
}

/// Refusals at the explicit built-in and original-correspondence boundary.
#[derive(Debug, thiserror::Error)]
pub enum TrigLoweringError {
    /// An existing opaque application is not the selected closed function.
    #[error("opaque call cannot acquire closed trigonometric authority: {original:?}")]
    UntrustedCall {
        /// Rejected original occurrence, retained for diagnostics.
        original: Handle,
    },
    /// Reserved for a future resolved-identity route; unreachable through the closed typed selector.
    #[error("unsupported trigonometric built-in selector")]
    UnsupportedSelector,
    /// The checked operand is not a closed Real scalar coordinate.
    #[error("unsupported trigonometric operand shape")]
    UnsupportedOperandShape,
    /// Angle and ratio kinds are not interchangeable.
    #[error("trigonometric input kind mismatch")]
    KindMismatch,
    /// A physical point cannot silently become an angle or ratio difference.
    #[error("trigonometric input requires a difference role")]
    AffineRole,
    /// The retained original, context or result does not match the receiving request.
    #[error("trigonometric original or result correspondence mismatch")]
    SourceMismatch,
    /// The original-to-coherent map differs from its descriptor endpoints.
    #[error("trigonometric coordinate conversion mismatch")]
    ConversionMismatch,
    /// The mathematical context or coordinate header differs from the original owner.
    #[error("trigonometric mathematical context mismatch")]
    ContextMismatch,
    /// The checked physical declaration snapshot is foreign or stale.
    #[error(transparent)]
    Snapshot(#[from] SnapshotError),
    /// CAS admission or the caller's cumulative resource policy refused.
    #[error("trigonometric lowering algebra: {0}")]
    Algebra(#[from] Fault),
}

/// A sealed original-function correspondence and its closed CAS application.
///
/// The immutable owner retains the CAS store, declaration snapshot and original graph.
/// A copied result handle alone is not this physical witness.
#[derive(Debug)]
pub struct CheckedTrigLowering {
    /// Frozen declaration and CAS-store owner.
    owner: Rc<CheckedDeclarations>,
    /// Original checked operand and all of its source evidence.
    operand: Rc<CheckedExpression>,
    /// Explicit operation that admitted the closed node.
    builtin: TrigBuiltin,
    /// Index of the root map inside the retained checked operand.
    root_node_index: usize,
    /// Physical descriptor of the already coherent Real input coordinate.
    coherent_descriptor: Descriptor,
    /// Generic result kind and coherent coordinate measure.
    result_descriptor: Descriptor,
    /// Mathematical context retained with the original snapshot.
    context: Handle,
    /// Actual header of the checked coordinate and closed result.
    header: Handle,
    /// Closed CAS result, whose physical meaning requires this owner.
    node: Handle,
}

/// Same-original closed sine/cosine pair and its conditional exact native-width replay.
///
/// The numerical owner must still match the checked binary claim and revisions to
/// its frozen scalar program and authenticate the original input enclosure.
#[derive(Debug)]
pub struct CheckedTrigAllocation {
    /// Checked closed sine operation and its complete original correspondence.
    sine: Rc<CheckedTrigLowering>,
    /// Checked closed cosine operation over the same original coordinate.
    cosine: Rc<CheckedTrigLowering>,
    /// Exact analytic and native-width replay for the supplied numeric claim.
    width: CheckedSincosWidth,
    /// Native arithmetic environment revision to match at application.
    arithmetic_revision: u32,
    /// Distinct frozen allocation schedule identity.
    schedule_revision: u32,
}

/// Refusals at the joint original and conditional numeric replay boundary.
#[derive(Debug, thiserror::Error)]
pub enum TrigAllocationError {
    /// The supplied frozen schedule or arithmetic environment is unsupported.
    #[error("sine/cosine allocation revision mismatch")]
    RevisionMismatch,
    /// Original or kind correspondence refused.
    #[error(transparent)]
    Lowering(#[from] TrigLoweringError),
    /// Exact analytic or native-width checking refused.
    #[error("trigonometric lowering exact resources: {0}")]
    Exact(#[from] Fault),
}

impl CheckedTrigAllocation {
    /// Pair two checked closed operations with one exact whole-program width replay.
    ///
    /// This conditional record cannot certify an unpaired scalar schedule or an
    /// unproved native input map. The numerical owner compares those before use.
    /// # Errors
    /// Refuses stale originals, changed revisions, failed exact replay or Work.
    #[expect(
        clippy::too_many_arguments,
        reason = "the original and exact ledgers stay explicit"
    )]
    pub fn new(
        sine: Rc<CheckedTrigLowering>,
        cosine: Rc<CheckedTrigLowering>,
        owner: &CheckedDeclarations,
        expected: &CheckedExpression,
        arithmetic_revision: u32,
        schedule_revision: u32,
        claim: SincosWidthClaim,
        budget: &mut Budget,
    ) -> Result<Self, TrigAllocationError> {
        budget.work(1, AT)?;
        // Four metadata records and two retained original-law edges.
        budget.work(8, AT)?;
        if arithmetic_revision != 1 || schedule_revision != 2 {
            return Err(TrigAllocationError::RevisionMismatch);
        }
        sine.check_expected(
            owner,
            TrigBuiltin::Sine,
            expected,
            &Descriptor::ratio(),
            budget,
        )?;
        cosine.check_expected(
            owner,
            TrigBuiltin::Cosine,
            expected,
            &Descriptor::ratio(),
            budget,
        )?;
        let width = check_sincos_native_width(claim, budget)?;
        Ok(Self {
            sine,
            cosine,
            width,
            arithmetic_revision,
            schedule_revision,
        })
    }

    /// Checked sine operation with its retained physical original.
    #[must_use]
    pub const fn sine(&self) -> &Rc<CheckedTrigLowering> {
        &self.sine
    }

    /// Checked cosine operation over the same original argument.
    #[must_use]
    pub const fn cosine(&self) -> &Rc<CheckedTrigLowering> {
        &self.cosine
    }

    /// Independently checked finite native width and its complete checkpoint trace.
    #[must_use]
    pub const fn width(&self) -> &CheckedSincosWidth {
        &self.width
    }

    /// Frozen arithmetic environment revision.
    #[must_use]
    pub const fn arithmetic_revision(&self) -> u32 {
        self.arithmetic_revision
    }

    /// Frozen allocation schedule identity.
    #[must_use]
    pub const fn schedule_revision(&self) -> u32 {
        self.schedule_revision
    }
}

impl CheckedTrigLowering {
    /// Admit a new closed application of an already checked original physical operand.
    ///
    /// The original operand has been checked under the immutable owner; its coherent
    /// coordinate already includes the exact source measure conversion once.
    /// # Errors
    /// Refuses untrusted, foreign, wrong-kind, wrong-role or mismatched evidence and
    /// preserves the caller's spent Work on every refusal.
    pub fn new(
        owner: &Rc<CheckedDeclarations>,
        application: TrigApplication<'_>,
        budget: &mut Budget,
    ) -> Result<Self, TrigLoweringError> {
        budget.work(1, AT)?;
        // Selector, snapshot, source descriptor, conversion endpoints, original root,
        // context/header, coherent coordinate and result descriptor are eight records.
        budget.work(8, AT)?;
        let checked = application.operand.as_ref();
        let root_node_index = checked
            .nodes()
            .len()
            .checked_sub(1)
            .ok_or(TrigLoweringError::UnsupportedOperandShape)?;
        let root = &checked.nodes()[root_node_index];
        wrapper_charge(checked, &root.conversion, 0, 7, 3, true, budget)?;
        owner.validate_checked(checked)?;
        if checked.descriptor().kind() != &application.builtin.input_kind() {
            return Err(TrigLoweringError::KindMismatch);
        }
        if checked.descriptor().role() != Role::Difference {
            return Err(TrigLoweringError::AffineRole);
        }
        if root.descriptor != *checked.descriptor()
            || root.conversion.scale != *checked.descriptor().measure().scale()
            || !root.conversion.shift.is_zero()
        {
            return Err(TrigLoweringError::ConversionMismatch);
        }
        let coherent_descriptor = checked.descriptor().coherent();
        let result_descriptor = match application.builtin {
            TrigBuiltin::Sine | TrigBuiltin::Cosine => Descriptor::ratio(),
            TrigBuiltin::Arctangent => {
                Descriptor::new(Kind::Angle, crate::Measure::coherent(), Role::Difference)
                    .map_err(|_| TrigLoweringError::UnsupportedOperandShape)?
            }
        };
        let context = owner.context().semantic.clone();
        let mut cas = owner.context().engine()?;
        let walked = cas
            .walk_original(&checked.original.root, budget)
            .map_err(|error| error.fault)?;
        let original_matches = walked.events.last().is_some_and(|event| {
            matches!(event, nrz_cas::source::WalkEvent::Visit(visit) if visit.expression == checked.original.syntax)
        });
        if !original_matches {
            return Err(TrigLoweringError::SourceMismatch);
        }
        let (_, sort) = cas.expression(&checked.coordinates, budget)?;
        if sort != &REAL
            || !cas
                .expression_scope(&checked.coordinates, budget)?
                .is_empty()
        {
            return Err(TrigLoweringError::UnsupportedOperandShape);
        }
        let header = cas.expression_header(&checked.coordinates, budget)?;
        if cas.context_header(&context, budget)? != header {
            return Err(TrigLoweringError::ContextMismatch);
        }
        let draft = Draft::Expression(ExpressionDraft {
            header: Reference::Existing(header.clone()),
            space: None,
            operator: application.builtin.operator(),
            sort: REAL,
            scope: Vec::new(),
            binding: None,
            operands: vec![Reference::Existing(checked.coordinates.clone())],
        });
        let node = cas
            .admit(&[draft], budget)?
            .pop()
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?;
        Ok(Self {
            owner: Rc::clone(owner),
            operand: Rc::clone(application.operand),
            builtin: application.builtin,
            root_node_index,
            coherent_descriptor,
            result_descriptor,
            context,
            header,
            node,
        })
    }

    /// Refuse an already admitted opaque application, retaining its original identity.
    /// # Errors
    /// Returns `UntrustedCall` for a checked CAS `Call`, or a typed input refusal.
    pub fn from_opaque_call(
        owner: &CheckedDeclarations,
        checked_call: &CheckedExpression,
        budget: &mut Budget,
    ) -> Result<Infallible, TrigLoweringError> {
        budget.work(1, AT)?;
        budget.work(1, AT)?;
        owner.validate_checked(checked_call)?;
        let cas = owner.cas()?;
        let (operator, _) = cas.expression(&checked_call.original.syntax, budget)?;
        if !matches!(operator, Operator::Call(_)) {
            return Err(TrigLoweringError::UnsupportedOperandShape);
        }
        budget.work(2, AT)?;
        Err(TrigLoweringError::UntrustedCall {
            original: checked_call.original.root.clone(),
        })
    }

    /// Reauthenticate the built-in, source occurrence, snapshot, map and result meaning.
    /// # Errors
    /// Refuses every independently substituted original or interpretation.
    pub fn check_expected(
        &self,
        owner: &CheckedDeclarations,
        builtin: TrigBuiltin,
        expected: &CheckedExpression,
        result: &Descriptor,
        budget: &mut Budget,
    ) -> Result<(), TrigLoweringError> {
        budget.work(1, AT)?;
        wrapper_charge(expected, self.source_conversion(), 8, 0, 0, false, budget)?;
        owner.validate_checked(expected)?;
        if owner.id() != self.owner.id()
            || builtin != self.builtin
            || result != &self.result_descriptor
        {
            return Err(TrigLoweringError::SourceMismatch);
        }
        let source = self.operand.as_ref();
        let same_original = expected.original.root == source.original.root
            && expected.original.syntax == source.original.syntax
            && expected.snapshot_id() == source.snapshot_id();
        let same_meaning = expected.descriptor() == source.descriptor()
            && expected.coordinates == source.coordinates;
        let same_conversion =
            expected.nodes().last().map(|node| &node.conversion) == Some(self.source_conversion());
        let same_context = self.context == owner.context().semantic
            && self.header == owner.cas()?.expression_header(&self.node, budget)?;
        if !same_original || !same_meaning {
            return Err(TrigLoweringError::SourceMismatch);
        }
        if !same_conversion {
            return Err(TrigLoweringError::ConversionMismatch);
        }
        if !same_context {
            return Err(TrigLoweringError::ContextMismatch);
        }
        Ok(())
    }

    /// Selected closed operation.
    #[must_use]
    pub const fn builtin(&self) -> TrigBuiltin {
        self.builtin
    }

    /// The closed CAS result, valid only with this retained correspondence.
    #[must_use]
    pub const fn node(&self) -> &Handle {
        &self.node
    }

    /// The exact coherent Real radian-coordinate operand.
    #[must_use]
    pub fn coordinate(&self) -> &Handle {
        &self.operand.coordinates
    }

    /// The checked physical original occurrence, including hidden children.
    #[must_use]
    pub fn original(&self) -> &nrz_cas::source::OriginalForm {
        &self.operand.original
    }

    /// Source physical descriptor before conversion to coherent coordinates.
    #[must_use]
    pub fn source_descriptor(&self) -> &Descriptor {
        &self.operand.descriptor
    }

    /// Exact conversion from the physical source measure to coherent coordinates.
    #[must_use]
    pub fn source_conversion(&self) -> &Conversion {
        &self.operand.nodes[self.root_node_index].conversion
    }

    /// Coherent descriptor for the closed operator's Real operand.
    #[must_use]
    pub const fn coherent_descriptor(&self) -> &Descriptor {
        &self.coherent_descriptor
    }

    /// Generic result descriptor, including the radian angle of arctangent.
    #[must_use]
    pub const fn result_descriptor(&self) -> &Descriptor {
        &self.result_descriptor
    }

    /// Exact mathematical context retained with the original correspondence.
    #[must_use]
    pub const fn context(&self) -> &Handle {
        &self.context
    }

    /// Immutable owner of the actual CAS store and physical declaration snapshot.
    #[must_use]
    pub const fn owner(&self) -> &Rc<CheckedDeclarations> {
        &self.owner
    }

    /// Exact checked operand instance named by this lowering.
    #[must_use]
    pub const fn operand(&self) -> &Rc<CheckedExpression> {
        &self.operand
    }
}

/// Charge one wrapper record and each visited or retained logical payload byte before copying.
fn wrapper_charge(
    checked: &CheckedExpression,
    map: &Conversion,
    records: u64,
    edges: u64,
    allocations: u64,
    checks_output: bool,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(records, AT)?;
    let bytes = u64::try_from(checked.descriptor().measure().name().len())
        .unwrap_or(u64::MAX)
        .saturating_add(map.scale.structural_key_bytes())
        .saturating_add(map.shift.structural_key_bytes())
        .saturating_add(4);
    let work = bytes
        .saturating_add(2 * edges)
        .saturating_add(2 * allocations);
    budget.work(work, AT)?;
    if checks_output {
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(size_of::<CheckedTrigLowering>())
                .unwrap_or(u64::MAX)
                .saturating_add(u64::try_from(size_of::<Reference>()).unwrap_or(u64::MAX))
                .saturating_add(u64::try_from(size_of::<ExpressionDraft>()).unwrap_or(u64::MAX))
                .saturating_add(bytes),
            AT,
        )?;
    }
    Ok(())
}
mod named_point;
pub use named_point::{
    CheckedSincosInterval, CheckedSincosNamedPoint, CheckedSincosNamedPointEntries,
    NamedPointError, SincosEntryRow,
};
