// SPDX-License-Identifier: AGPL-3.0-only
//! Structured failures without expression formatting or panic conversion.

use std::fmt;

use crate::budget::BudgetKind;

/// A stable operation location, optionally naming a logical graph object.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Location {
    /// Static operation name; never contains caller-owned source text.
    pub operation: &'static str,
    /// Logical identifier when an operation concerns a graph object.
    pub logical_id: Option<u64>,
}

impl Location {
    /// Name an operation without a graph object.
    #[must_use]
    pub const fn new(operation: &'static str) -> Self {
        Self {
            operation,
            logical_id: None,
        }
    }
}

/// The reason a value cannot be admitted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InvalidCode {
    /// The prepared exponential coefficient is not the declared nearest dyadic.
    Expm1Coefficient,
    /// A prepared exponential rounding stage is absent, reordered or unsound.
    Expm1Rounding,
    /// The prepared exponential analytic remainder relation is invalid.
    Expm1Analytic,
    /// The prepared exponential input-import bound is invalid.
    Expm1Import,
    /// The prepared exponential endpoint export or restoration is invalid.
    Expm1Export,
    /// A proposed schedule fails its claimed relative endpoint target.
    Expm1Target,
    /// The original exponential-minus-one operand is outside [-2,0].
    Expm1OutsideDomain,
    /// A nonzero original operand endpoint has below-normal magnitude.
    Expm1BelowNormal,
    /// The proposed native arithmetic environment or schedule is unsupported.
    Expm1Environment,
    /// A sine/cosine Taylor radius is negative or at least one.
    SincosTaylorRadius,
    /// A guarded arctangent ratio or reduced radius is outside the checked range.
    PhaseAtanDomain,
    /// A guarded arctangent remainder claim is smaller than the checked tail.
    PhaseAtanTail,
    /// A guarded phase source does not retain its original Real or Complex shape.
    PhaseSourceMismatch,
    /// A guarded phase Defined theorem has the wrong original source or domain.
    PhaseDomainMismatch,
    /// A guarded phase sign proof has the wrong original subject, region or chart sign.
    PhaseChartMismatch,
    /// A guarded phase normalization proof changes the original pair or positive root.
    PhaseNormalizationMismatch,
    /// A guarded phase native transfer inequality or positive-root factor is invalid.
    PhaseTransfer,
    /// The proposed prepared theorem differs from the complete original claim.
    Expm1Claim,
    /// A well-formed formal-series request exceeds the admitted finite object fragment.
    SeriesUnsupported,
    /// Formal composition has an exactly nonzero inner constant.
    SeriesNonzeroConstant,
    /// The admitted rational input has zero constant and is not a finite unit.
    SeriesNonunitConstant,
    /// No admitted exact certificate checker supports this predicate or arithmetic origin.
    UnsupportedCertificate,
    /// The proposed option is not an association of the exact native case.
    DecisionOptionMismatch,
    /// The rational box is empty, repeats coordinates or has reversed endpoints.
    DecisionBox,
    /// The entire box cannot be assigned to one side of an exact region boundary.
    DecisionBoundaryIntersection,
    /// The entire box is excluded from a required case domain or option region.
    DecisionOutsideRegion,
    /// The selected value or its explicit option range is not an admissible integer cell.
    DecisionIntegerRange,
    /// An exact selected Integer exceeds the declared executable count capacity.
    DecisionMaterializationCapacity,
    /// Two declared decision options own the same exact cell, even if their values agree.
    DecisionPartitionOverlap,
    /// A declared decision option includes a point outside the exact case domain.
    DecisionPartitionOutsideDomain,
    /// A factor has no established strict sign in the requested region.
    StrictSignUnavailable,
    /// A reading map coefficient depends on a reading being substituted.
    JacobianReadingCycle,
    /// A fixed coordinate was requested as a derivative direction.
    JacobianFixedSource,
    /// A coordinate contract repeats a declaration key within one list.
    JacobianDuplicateSource,
    /// Original or differentiated expressions have unresolved whole-family domains.
    JacobianDomain,
    /// Portable key bytes disagree with their authenticated local retained relation.
    ReuseKeyMismatch,
    /// An exact square map has identically zero determinant.
    ReadingSingular,
    /// The determinant is not established nonzero throughout the admitted family.
    ReadingNonsingularity,
    /// A reading witness cache disagrees with its authenticated retained proof closure.
    DependencyWitness,
    /// An entry-set operation requires an admitted selection expression.
    SelectionExpected,
    /// Entry-set operands name different declared base symbols.
    SelectionBase,
    /// One base symbol is used under different immutable declaration snapshots.
    SelectionDeclaration,
    /// One declared base has different retained defining expressions.
    SelectionDefinition,
    /// A selection requires a different or nonliteral rectangle or malformed result shape.
    SelectionShape,
    /// A selected row or column lies outside its declared rectangle.
    SelectionOutOfRange,
    /// An injective selection repeats an entry.
    SelectionDuplicate,
    /// An explicit list violates its requested coordinate order.
    SelectionOrder,
    /// An affine map has incompatible input, output or coefficient extents.
    ReadingShape,
    /// A reading lacks its exact closed declaration or defining source.
    ReadingDefinition,
    /// Two readings have no common exact coordinate family.
    ReadingUnrelated,
    /// The complete composed coefficient maps disagree on the admitted family.
    ReadingMismatch,
    /// A declared scalar space has no installed specification.
    SpaceRegistrationUnavailable,
    /// No registered directed placement supports the requested ambient.
    SpacePlacementUnavailable,
    /// The operand spaces do not determine one registered ambient.
    AmbientSpaceAmbiguous,
    /// A declaration, binder or coordinate slot has a contradictory sort.
    SymbolSortMismatch,
    /// A stored scalar ambient contradicts the registered signature.
    AmbientSpaceMismatch,
    /// The proposed delta pullback contains a repeated or nonsimple zero.
    PullbackMultipleZero,
    /// The supplied root list does not reconstruct the complete map polynomial.
    PullbackIncompleteZeros,
    /// The map, inverse or declared interval transport fails the pullback hypotheses.
    PullbackMapMismatch,
    /// The requested limit or series gluing has incompatible checked side evidence.
    AnalyticDisagreement,
    /// Distribution point evaluation is outside the mathematical contract.
    DistributionPointValue,
    /// No admitted general distribution product or discontinuous multiplier exists.
    DistributionProductUndefined,
    /// The test or action uses a different exact distribution space.
    TestSpaceMismatch,
    /// The exact requested cover cannot be decided in the supported fragment.
    UnknownTotality,
    /// A valid operation still requires an explicit supported premise.
    PendingPremise,
    /// Applicable native associations disagree on a proved nonempty region.
    OverlapConflict,
    /// A requested finite cover omits a proved point or interval.
    CoverageHole,
    /// A numeric spelling does not follow the exact literal grammar.
    Literal,
    /// A rational denominator or divisor is zero.
    ZeroDenominator,
    /// Strict power semantics leave this power undefined.
    UndefinedPower,
    /// A span lies outside its source or splits a UTF-8 scalar.
    Span,
    /// A handle belongs to a different store.
    ForeignHandle,
    /// A reference is missing, forward, or of the wrong vertex kind.
    Reference,
    /// Bound-variable frames or free declarations do not agree.
    Scope,
    /// Mathematical sorts or operator arities do not agree.
    Sort,
    /// Context declarations or assumptions are inconsistent.
    Context,
    /// A policy or collection of limits is invalid.
    Policy,
    /// A source key was reused with different bytes.
    SourceConflict,
    /// An occurrence is reused by different original parents.
    OccurrenceParent,
    /// A receipt does not certify this root.
    Receipt,
    /// An imported representation is not canonical.
    Encoding,
    /// A primitive schema or an ordered premise does not match.
    Rule,
    /// Replay proved a different theorem than the caller requested.
    EndpointMismatch,
    /// A guarded scalar region lacks supported whole-domain transport evidence.
    ScalarTransportUnsupported,
    /// Declared residuals or hypotheses differ from checked conditions.
    ConditionMismatch,
    /// The wire format or exact primitive semantic version is unknown.
    UnsupportedVersion,
    /// A valid mathematical representation is outside this executable checker.
    UnsupportedFragment,
    /// The input does not denote the admitted univariate polynomial fragment.
    PolynomialFragment,
    /// The coefficient field is not exactly rational.
    CoefficientField,
    /// The zero polynomial has no finite square-free multiplicity decomposition.
    ZeroPolynomial,
    /// A required domain condition was refuted, so no equality is admitted.
    RefutedDomain,
    /// A requested function result has an exactly empty admissible domain.
    EmptyDomain,
}

/// Classification of a resource refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Exhaustion {
    /// An ordinary service counter or size was exceeded.
    Limit,
    /// A rational component or bigint intermediate exceeded its bit budget.
    ArithmeticRange,
    /// A fallible reservation could not allocate memory.
    Allocation,
    /// A machine index or checked size calculation could not be represented.
    Capacity,
}

/// An invalid value or a resource refusal, never a mathematical inequality.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FaultKind {
    /// A malformed or inconsistent input.
    Invalid(InvalidCode),
    /// Work stopped before exceeding a resource ceiling.
    Exhausted {
        /// Resource-refusal classification.
        reason: Exhaustion,
        /// The named ceiling involved.
        budget: BudgetKind,
        /// The permitted quantity.
        limit: u64,
        /// The requested quantity, or `u64::MAX` when it could not be represented.
        needed: u64,
    },
}

/// Historical diagnostic identity, never a capability to access a graph object.
///
/// A private shared attempt token distinguishes refusals of the same retained object
/// or matching logical identifiers in different stores. Rollback never reuses logical
/// identifiers within a store. Clones preserve diagnostic identity; no store token is retained.
///
/// ```compile_fail,E0308
/// fn lookup(cas: &nrz_cas::Cas, identity: &nrz_cas::SeriesDiagnosticIdentity) {
///     let _ = cas.series_object(identity, budget);
/// }
/// ```
#[derive(Clone, Debug)]
pub struct SeriesDiagnosticIdentity {
    /// Historical namespace and serial, without the original store token.
    id: crate::graph::LogicalId,
    /// Unique retained refusal attempt; sharing grants no graph access.
    attempt: std::sync::Arc<()>,
}

impl SeriesDiagnosticIdentity {
    /// Read the historical serial and namespace without conferring graph access.
    #[must_use]
    pub const fn logical_id(&self) -> crate::graph::LogicalId {
        self.id
    }

    /// Whether two diagnostic identities belong to the same retained refusal.
    #[must_use]
    pub fn same_attempt(&self, other: &Self) -> bool {
        std::sync::Arc::ptr_eq(&self.attempt, &other.attempt)
    }

    /// Construct one prepaid attempt identity shared by the input and coefficient.
    pub(crate) fn pair(
        input: &crate::graph::Handle,
        coefficient: &crate::graph::Handle,
    ) -> [Self; 2] {
        let attempt = std::sync::Arc::new(());
        [
            Self {
                id: input.logical_id(),
                attempt: attempt.clone(),
            },
            Self {
                id: coefficient.logical_id(),
                attempt,
            },
        ]
    }
}

impl PartialEq for SeriesDiagnosticIdentity {
    fn eq(&self, other: &Self) -> bool {
        self.id == other.id && self.same_attempt(other)
    }
}

impl Eq for SeriesDiagnosticIdentity {}

/// Owned finite refusal evidence, independent of graph transaction lifetime.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SeriesConstantEvidence {
    /// Original input object identity; descriptive even after its transaction rolls back.
    pub input: SeriesDiagnosticIdentity,
    /// Exact original coefficient identity.
    pub coefficient: SeriesDiagnosticIdentity,
    /// The constant coefficient always has index zero.
    pub index: u32,
    /// Owned exact rational, usable without dereferencing a rolled-back graph handle.
    pub value: crate::number::Rational,
}

/// Exact independently owned finite-series refusal data.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum SeriesRefusalEvidence {
    /// The offending coefficient and its descriptive original identities.
    Constant(SeriesConstantEvidence),
    /// Available outer and inner orders, followed by the requested order.
    Precision([u32; 3]),
}

/// A structured error with optional prepaid, independently owned finite refusal evidence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Fault {
    /// Failure classification and bounded metadata.
    pub kind: FaultKind,
    /// The operation that refused the value.
    pub location: Location,
    /// Exact mathematical refusal evidence; sharing does not depend on graph retention.
    pub series_evidence: Option<std::sync::Arc<SeriesRefusalEvidence>>,
}

impl Fault {
    /// Borrow the owned offending constant coefficient without any graph lookup.
    #[must_use]
    pub fn series_constant(&self) -> Option<&SeriesConstantEvidence> {
        match self.series_evidence.as_deref() {
            Some(SeriesRefusalEvidence::Constant(value)) => Some(value),
            _ => None,
        }
    }

    /// Read both available orders and the requested composition precision.
    #[must_use]
    pub fn series_precision(&self) -> Option<[u32; 3]> {
        match self.series_evidence.as_deref() {
            Some(SeriesRefusalEvidence::Precision(value)) => Some(*value),
            _ => None,
        }
    }

    /// Construct an invalid-input error.
    #[must_use]
    pub const fn invalid(code: InvalidCode, location: Location) -> Self {
        Self {
            kind: FaultKind::Invalid(code),
            location,
            series_evidence: None,
        }
    }

    /// Construct a budget refusal, classifying bit ceilings as arithmetic range.
    #[must_use]
    pub const fn exhausted(
        budget: BudgetKind,
        limit: u64,
        needed: u64,
        location: Location,
    ) -> Self {
        let reason = match budget {
            BudgetKind::ComponentBits | BudgetKind::IntermediateBits => Exhaustion::ArithmeticRange,
            _ => Exhaustion::Limit,
        };
        Self {
            kind: FaultKind::Exhausted {
                reason,
                budget,
                limit,
                needed,
            },
            location,
            series_evidence: None,
        }
    }

    /// Construct a checked host-capacity refusal.
    #[must_use]
    pub const fn capacity(budget: BudgetKind, location: Location) -> Self {
        Self {
            kind: FaultKind::Exhausted {
                reason: Exhaustion::Capacity,
                budget,
                limit: u64::MAX,
                needed: u64::MAX,
            },
            location,
            series_evidence: None,
        }
    }

    /// Construct a fallible allocation refusal.
    #[must_use]
    pub const fn allocation(location: Location) -> Self {
        Self {
            kind: FaultKind::Exhausted {
                reason: Exhaustion::Allocation,
                budget: BudgetKind::PayloadBytes,
                limit: 0,
                needed: 0,
            },
            location,
            series_evidence: None,
        }
    }
}

impl fmt::Display for Fault {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(formatter, "{:?} at {}", self.kind, self.location.operation)
    }
}

impl std::error::Error for Fault {}
