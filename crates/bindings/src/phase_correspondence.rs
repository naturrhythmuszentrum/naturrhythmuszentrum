// SPDX-License-Identifier: AGPL-3.0-only
//! Physical source attachments for an original guarded phase statement.
//!
//! The retained source is a prerequisite. Its consumer still supplies the
//! oscillation-phase or impedance-argument relation and angle interpretation.

use std::rc::Rc;

use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::proof::{Statement, VerifiedWitness};
use nrz_cas::source::{SyntaxNode, SyntaxRole};
use nrz_cas::syntax::{AtomicSort, Field, Operator, Sort};
use nrz_cas::{Cas, CheckedPhaseSource, Fault, Location, PhaseSource, check_phase_source};

use crate::readings::{PhysicalReading, ReadingError};
use crate::{
    AdmissionError, CheckedDeclarations, CheckedExpression, Descriptor, Dimension, Kind,
    LcWaveformDeclaration, LcWaveformDeclarationToken, Role, SnapshotError, UnitError,
};

mod native;
pub use native::{CheckedPhaseNativeRow, PhaseNativeRequest};
mod input;
pub use input::{CheckedPhaseInputCorrespondence, PhaseOriginalMap};
mod cover;
pub use cover::{CheckedPhasePreparationAuthority, PhaseAuthorityRequest, PhaseAuthorityStore};
mod support;
pub use support::{CheckedPhaseSupport, PhaseSupportRequest};
mod endpoint;
pub use endpoint::{CheckedPhaseEndpointPair, PhaseEndpointRequest};
mod preparation;
pub use preparation::{CheckedPhasePreparation, PhasePreparationRequest, PhasePreparationRow};

/// Resource location for the physical source wrapper.
const AT: Location = Location::new("bindings phase source correspondence");

/// A guarded source lacks its original physical coordinate correspondence.
#[derive(Debug, thiserror::Error)]
pub enum PhaseCorrespondenceError {
    /// The two original components have different kinds or a non-difference role.
    #[error("phase components need one physical difference kind")]
    Components,
    /// The supplied source or immutable owner differs from the checked original.
    #[error("phase original source mismatch")]
    Source,
    /// The original consumer expression or physical kind is different.
    #[error("phase consumer relation mismatch")]
    Consumer,
    /// The original waveform declaration or its finite comparison refused.
    #[error(transparent)]
    Waveform(#[from] AdmissionError),
    /// The requested output is not an angle difference.
    #[error("phase result needs an angle difference descriptor")]
    Angle,
    /// A physical kind cannot be constructed under the admitted dimension limits.
    #[error(transparent)]
    Unit(#[from] UnitError),
    /// The checked declarations are foreign or stale.
    #[error(transparent)]
    Snapshot(#[from] SnapshotError),
    /// The original Complex reading does not have one physical component meaning.
    #[error(transparent)]
    Reading(#[from] ReadingError),
    /// The mathematical source shape or cumulative exact resources refused.
    #[error("phase correspondence algebra: {0}")]
    Algebra(#[from] Fault),
    /// The finite native phase schedule refused.
    #[error(transparent)]
    Native(#[from] nrz_scalar::PhaseFailure),
    /// Exact decoding of a native endpoint refused.
    #[error(transparent)]
    NativeDecode(#[from] crate::LcContainmentError),
    /// Direct import of the checked rational Pi theorem refused.
    #[error(transparent)]
    Pi(#[from] nrz_scalar::PiError),
}

/// Distinct original physical interpretations of a principal phase.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PhaseConsumer {
    /// Oscillation phase joined to its original LC declaration.
    Oscillation,
    /// Original voltage and negated product pair awaiting its LC declaration join.
    OscillationCandidate,
    /// Argument of one original Complex impedance target.
    Impedance,
}

/// A checked original phase with its distinct physical consumer meaning.
///
/// The retained CAS witness supplies the principal inverse and chart authority.
/// The physical attachment supplies the original coordinates and angle role.
/// Numerical endpoint certification remains a separate preparation obligation.
#[derive(Clone, Debug)]
pub struct CheckedPhaseMeaning {
    /// Exact physical source and checked original owners.
    correspondence: CheckedPhaseCorrespondence,
    /// Oscillation uses a checked original impedance scale expression.
    scale: Option<Rc<CheckedExpression>>,
    /// Oscillation uses a checked original current expression.
    current: Option<Rc<CheckedExpression>>,
    /// Checked principal phase statement.
    argument: VerifiedWitness,
    /// Consumer-provided angle difference descriptor.
    angle: Descriptor,
    /// Physical relation that gave this phase its meaning.
    consumer: PhaseConsumer,
}

impl CheckedPhaseMeaning {
    /// Join an oscillation candidate to its exact original waveform positions.
    ///
    /// The declaration token checks v0, R and i0 at one instance. The original
    /// LC initial-state law remains an upstream obligation; this only seals the
    /// positional source correspondence. The joined declaration is verified at
    /// this call; `Oscillation` does not retain it for a later comparison.
    /// # Errors
    /// Refuses another consumer, declaration, original leaf or exhausted Work.
    pub fn join_waveform(
        mut self,
        cas: &Cas,
        declaration: &LcWaveformDeclaration,
        token: &LcWaveformDeclarationToken,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        if self.consumer != PhaseConsumer::OscillationCandidate {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        let PhaseCorrespondenceInner::RealPair { owner, a, .. } = &self.correspondence.0 else {
            return Err(PhaseCorrespondenceError::Consumer);
        };
        let scale = self
            .scale
            .as_ref()
            .ok_or(PhaseCorrespondenceError::Consumer)?;
        let current = self
            .current
            .as_ref()
            .ok_or(PhaseCorrespondenceError::Consumer)?;
        owner.validate_checked(a)?;
        owner.validate_checked(scale)?;
        owner.validate_checked(current)?;
        token.check_phase_pair(declaration, cas, a, scale, current, budget)?;
        self.consumer = PhaseConsumer::Oscillation;
        Ok(self)
    }

    /// Bind the principal theorem to an original voltage and negated product candidate.
    ///
    /// The scale's positivity belongs to the original LC relation and its
    /// checked domain. That relation must also establish that the voltage and
    /// current are its initial state. This binding preserves expression identity;
    /// it infers neither fact from a kind or dimension.
    /// # Errors
    /// Refuses a foreign theorem, changed original operand, physical kind,
    /// angle role, source, or exhausted exact resources.
    pub fn oscillation(
        cas: &Cas,
        correspondence: CheckedPhaseCorrespondence,
        scale: &Rc<CheckedExpression>,
        current: &Rc<CheckedExpression>,
        argument: VerifiedWitness,
        angle: Descriptor,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let PhaseCorrespondenceInner::RealPair { owner, a, b, .. } = &correspondence.0 else {
            return Err(PhaseCorrespondenceError::Consumer);
        };
        owner.validate_checked(a)?;
        owner.validate_checked(b)?;
        owner.validate_checked(scale)?;
        owner.validate_checked(current)?;
        let PhaseSource::RealPair {
            a: source_a,
            b: source_b,
        } = correspondence.source().source()
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if source_a != &a.coordinates || source_b != &b.coordinates {
            return Err(PhaseCorrespondenceError::Source);
        }
        let voltage = Kind::Named(
            "voltage".into(),
            Box::new(Dimension::integers([2, 1, -3, -1, 0, 0, 0])?),
        );
        let impedance = Kind::Named(
            "impedance".into(),
            Box::new(Dimension::integers([2, 1, -3, -2, 0, 0, 0])?),
        );
        let amperage = Kind::Named(
            "current".into(),
            Box::new(Dimension::integers([0, 0, 0, 1, 0, 0, 0])?),
        );
        if a.descriptor().kind() != &voltage
            || b.descriptor().kind() != &voltage
            || scale.descriptor().kind() != &impedance
            || current.descriptor().kind() != &amperage
            || !negated_product(cas, b, scale, current, budget)?
        {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        check_argument(cas, &correspondence, &argument, &angle, budget)?;
        reserve_meaning(budget, 3)?;
        Ok(Self {
            correspondence,
            scale: Some(Rc::clone(scale)),
            current: Some(Rc::clone(current)),
            argument,
            angle,
            consumer: PhaseConsumer::OscillationCandidate,
        })
    }

    /// Bind the principal theorem to one original Complex impedance reading.
    /// # Errors
    /// Refuses a foreign theorem, changed original target, physical kind,
    /// angle role or exhausted exact resources.
    pub fn impedance(
        cas: &Cas,
        correspondence: CheckedPhaseCorrespondence,
        argument: VerifiedWitness,
        angle: Descriptor,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let PhaseCorrespondenceInner::ComplexReading { reading, .. } = &correspondence.0 else {
            return Err(PhaseCorrespondenceError::Consumer);
        };
        let PhaseSource::ComplexTarget { target, .. } = correspondence.source().source() else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if target != reading.node() {
            return Err(PhaseCorrespondenceError::Source);
        }
        let impedance = Kind::Named(
            "impedance".into(),
            Box::new(Dimension::integers([2, 1, -3, -2, 0, 0, 0])?),
        );
        if reading.entries()[0].descriptor().kind() != &impedance {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        check_argument(cas, &correspondence, &argument, &angle, budget)?;
        reserve_meaning(budget, 1)?;
        Ok(Self {
            correspondence,
            scale: None,
            current: None,
            argument,
            angle,
            consumer: PhaseConsumer::Impedance,
        })
    }

    /// Distinct original consumer relation.
    #[must_use]
    pub const fn consumer(&self) -> PhaseConsumer {
        self.consumer
    }

    /// Exact checked physical source of this principal theorem.
    #[must_use]
    pub const fn correspondence(&self) -> &CheckedPhaseCorrespondence {
        &self.correspondence
    }

    /// Original scale and current expressions for an oscillation consumer.
    #[must_use]
    pub fn oscillation_operands(&self) -> Option<(&CheckedExpression, &CheckedExpression)> {
        Some((self.scale.as_deref()?, self.current.as_deref()?))
    }

    /// Exact checked principal statement retained with this consumer.
    #[must_use]
    pub const fn argument(&self) -> &VerifiedWitness {
        &self.argument
    }

    /// Physical angle descriptor chosen by the consumer.
    #[must_use]
    pub const fn angle(&self) -> &Descriptor {
        &self.angle
    }
}

/// Check the exact negated product syntax, retaining original operand order.
fn negated_product(
    cas: &Cas,
    expression: &CheckedExpression,
    scale: &CheckedExpression,
    current: &CheckedExpression,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    let outer = cas.describe_syntax(&expression.original().syntax, budget)?;
    let SyntaxNode::Expression(outer_node) = outer.node else {
        return Ok(false);
    };
    if outer_node.operator != Operator::Neg || outer.dependencies.len() != 1 {
        return Ok(false);
    }
    let product = cas.describe_syntax(&outer.dependencies[0].target, budget)?;
    let SyntaxNode::Expression(product_node) = product.node else {
        return Ok(false);
    };
    Ok(product_node.operator == Operator::Mul
        && product.dependencies.len() == 2
        && product.dependencies[0].role == SyntaxRole::Operand(0)
        && product.dependencies[1].role == SyntaxRole::Operand(1)
        && product.dependencies[0].target == scale.original().syntax
        && product.dependencies[1].target == current.original().syntax)
}

/// Authenticate the sealed theorem and exact physical angle interpretation.
fn check_argument(
    cas: &Cas,
    correspondence: &CheckedPhaseCorrespondence,
    argument: &VerifiedWitness,
    angle: &Descriptor,
    budget: &mut Budget,
) -> Result<(), PhaseCorrespondenceError> {
    budget.work(1, AT)?;
    if angle.kind() != &Kind::Angle || angle.role() != Role::Difference {
        return Err(PhaseCorrespondenceError::Angle);
    }
    let Statement::PhaseArgument(phase) = &argument.judgment().statement else {
        return Err(PhaseCorrespondenceError::Source);
    };
    if argument.judgment().context != phase.context {
        return Err(PhaseCorrespondenceError::Source);
    }
    correspondence
        .source()
        .check_expected(cas, &phase.source, budget)?;
    let _authenticated = cas.export_witness(argument, budget)?;
    Ok(())
}

/// Prepay the fixed new wrapper and retained edges; owned evidence is moved.
fn reserve_meaning(budget: &mut Budget, edges: u64) -> Result<(), Fault> {
    let bytes = u64::try_from(size_of::<CheckedPhaseMeaning>()).unwrap_or(u64::MAX);
    budget.work(bytes.saturating_add(2 * edges), AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(())
}

/// Original physical Real pair or defined Complex reading, never a float pair.
///
/// Only [`Self::real_pair`] and [`Self::complex_reading`] can construct this record.
/// ```compile_fail
/// use nrz_bindings::CheckedPhaseCorrespondence;
/// let _ = CheckedPhaseCorrespondence::RealPair;
/// ```
#[derive(Clone, Debug)]
pub struct CheckedPhaseCorrespondence(PhaseCorrespondenceInner);

/// Privately retained variant data for the checked physical attachment.
#[derive(Clone, Debug)]
enum PhaseCorrespondenceInner {
    /// Two separately checked physical expressions in one immutable owner.
    RealPair {
        /// Shared declaration and mathematical store owner.
        owner: Rc<CheckedDeclarations>,
        /// Original first physical expression.
        a: Rc<CheckedExpression>,
        /// Original second physical expression.
        b: Rc<CheckedExpression>,
        /// Checked exact mathematical coordinate source.
        source: CheckedPhaseSource,
    },
    /// One original Complex reading with exact Real and Imaginary projections.
    ComplexReading {
        /// Complete original definition, map and physical meanings.
        reading: Rc<PhysicalReading>,
        /// Checked target and projection syntax in the same CAS store.
        source: CheckedPhaseSource,
    },
}

impl CheckedPhaseCorrespondence {
    /// Attach two checked physical differences to their exact CAS coordinates.
    ///
    /// The source expressions may have distinct declared measures, since their
    /// checked coordinates are already coherent. Their physical kinds must agree.
    /// # Errors
    /// Refuses stale owners, changed kinds/roles, incompatible coordinates or
    /// exhausted exact Work.
    pub fn real_pair(
        owner: &Rc<CheckedDeclarations>,
        a: &Rc<CheckedExpression>,
        b: &Rc<CheckedExpression>,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(1, AT)?;
        owner.validate_checked(a)?;
        owner.validate_checked(b)?;
        if a.descriptor().role() != Role::Difference
            || b.descriptor().role() != Role::Difference
            || a.descriptor().kind() != b.descriptor().kind()
        {
            return Err(PhaseCorrespondenceError::Components);
        }
        let cas = owner.cas()?;
        let source = check_phase_source(
            &cas,
            PhaseSource::RealPair {
                a: a.coordinates.clone(),
                b: b.coordinates.clone(),
            },
            budget,
        )?;
        reserve_attachment(budget, 3)?;
        Ok(Self(PhaseCorrespondenceInner::RealPair {
            owner: Rc::clone(owner),
            a: Rc::clone(a),
            b: Rc::clone(b),
            source,
        }))
    }

    /// Attach the exact projections of one defined physical Complex reading.
    ///
    /// The caller's CAS source must name `reading.node()` as its original
    /// Complex target; `check_phase_source` checks both projection operators.
    /// # Errors
    /// Refuses a foreign source, changed component meaning, non-Complex target
    /// or exhausted exact Work.
    pub fn complex_reading(
        cas: &Cas,
        reading: &Rc<PhysicalReading>,
        source: &CheckedPhaseSource,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(1, AT)?;
        if reading.sort() != &Sort::Value(AtomicSort::Scalar(Field::Complex))
            || reading.entries().len() != 2
        {
            return Err(PhaseCorrespondenceError::Components);
        }
        reading.entries()[0].check(&reading.entries()[1])?;
        if reading.entries()[0].descriptor().role() != Role::Difference {
            return Err(PhaseCorrespondenceError::Components);
        }
        let PhaseSource::ComplexTarget { target, .. } = source.source() else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if target != reading.node() {
            return Err(PhaseCorrespondenceError::Source);
        }
        let checked = check_phase_source(cas, source.source().clone(), budget)?;
        reserve_attachment(budget, 1)?;
        Ok(Self(PhaseCorrespondenceInner::ComplexReading {
            reading: Rc::clone(reading),
            source: checked,
        }))
    }

    /// The exact mathematical source bound to this physical attachment.
    #[must_use]
    pub const fn source(&self) -> &CheckedPhaseSource {
        match &self.0 {
            PhaseCorrespondenceInner::RealPair { source, .. }
            | PhaseCorrespondenceInner::ComplexReading { source, .. } => source,
        }
    }

    /// Recheck the retained source against the receiving physical originals.
    /// # Errors
    /// Refuses a different owner, original occurrence, descriptor, map or CAS source.
    pub fn check_expected_real(
        &self,
        owner: &CheckedDeclarations,
        a: &CheckedExpression,
        b: &CheckedExpression,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        let PhaseCorrespondenceInner::RealPair {
            owner: retained,
            a: retained_a,
            b: retained_b,
            source,
        } = &self.0
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        owner.validate_checked(a)?;
        owner.validate_checked(b)?;
        if owner.id() != retained.id()
            || a.snapshot_id() != retained_a.snapshot_id()
            || b.snapshot_id() != retained_b.snapshot_id()
            || a.original().root != retained_a.original().root
            || b.original().root != retained_b.original().root
            || a.original().syntax != retained_a.original().syntax
            || b.original().syntax != retained_b.original().syntax
            || a.descriptor() != retained_a.descriptor()
            || b.descriptor() != retained_b.descriptor()
            || a.coordinates != retained_a.coordinates
            || b.coordinates != retained_b.coordinates
        {
            return Err(PhaseCorrespondenceError::Source);
        }
        let cas = owner.cas()?;
        source.check_expected(&cas, source.source(), budget)?;
        Ok(())
    }

    /// Recheck one original Complex definition and its exact projection source.
    /// # Errors
    /// Refuses a changed reading or a foreign/malformed CAS projection source.
    pub fn check_expected_complex(
        &self,
        cas: &Cas,
        expected: &PhysicalReading,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        let PhaseCorrespondenceInner::ComplexReading { reading, source } = &self.0 else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if reading.as_ref() != expected {
            return Err(PhaseCorrespondenceError::Source);
        }
        source.check_expected(cas, source.source(), budget)?;
        Ok(())
    }
}

/// Prepay fixed payload copying and all retained owner edges.
fn reserve_attachment(budget: &mut Budget, edges: u64) -> Result<(), Fault> {
    let bytes = u64::try_from(size_of::<CheckedPhaseCorrespondence>()).unwrap_or(u64::MAX);
    budget.work(bytes.saturating_add(2 * edges), AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
    use nrz_cas::limits::{Budget, BudgetKind, Limits as CasLimits};
    use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Primitive, Statement};
    use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};
    use nrz_cas::solving::{
        CertificateRealSign, RealSignConclusion, RealSignRule, RealSignStep, SolveCertificate,
        SolveSchema,
    };
    use nrz_cas::syntax::{
        AtomicSort, Draft, ExpressionDraft, Extent, Field, Operator, PredicateKind, Sort,
    };
    use nrz_cas::{
        Cas, CheckedPhaseChart, FaultKind, Handle, PhaseArgument, PhaseArgumentChart, PhaseChart,
        PhaseCoverEvidence, PhaseNormalizationEvidence, PhaseSource, PhaseSourceGuards, Rational,
        Reference, check_phase_chart_signs, check_phase_source,
    };
    use nrz_scalar::{
        ArithmeticContext, Enclosure, Finite, PhaseChartProgram, PhaseCoefficients, PhaseRecipe,
        PhaseRow, PhaseShift, PiBudget, PiEnclosure, PiLimits, Scalar,
    };

    use crate::readings::{CoordinateFamily, EntryMeaning, PhysicalReading, ReadingDefinition};
    use crate::{
        BinaryOp, BindingSymbols, CheckedDeclarations, CheckedExpression, CheckedNumericalInput,
        CheckedNumericalInputSources, Context, Declaration, Descriptor, Dimension, Evidence,
        ExponentPolicy, Kind, LcInterval, LcQuantity, LcRelation, LcWaveformBinding,
        LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformEmbedding,
        LcWaveformOccurrence, LcWaveformPosition, LcWaveformRole, Limits, Measure,
        NumericalInputNode, NumericalInputRequest, ReferenceDefinition, Registry, Role, Scale,
    };

    use super::{
        CheckedPhaseCorrespondence, CheckedPhaseEndpointPair, CheckedPhaseInputCorrespondence,
        CheckedPhaseMeaning, CheckedPhasePreparation, CheckedPhasePreparationAuthority,
        CheckedPhaseSupport, PhaseAuthorityRequest, PhaseAuthorityStore, PhaseConsumer,
        PhaseCorrespondenceError, PhaseEndpointRequest, PhaseNativeRequest, PhaseOriginalMap,
        PhasePreparationRequest, PhasePreparationRow, PhaseSupportRequest, negated_product,
    };

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

    /// A composite phase coordinate joins a distinct source only by proof.
    /// ´test:unit:varying-phase-coordinate-identity´
    #[test]
    #[expect(
        clippy::too_many_lines,
        reason = "the varying source and guarded phase evidence share one store"
    )]
    #[expect(
        clippy::many_single_char_names,
        reason = "CAS symbols mirror the phase argument"
    )]
    fn varying_phase_coordinate_identity() -> TestResult {
        let voltage = Kind::Named(
            "voltage".into(),
            Box::new(Dimension::integers([2, 1, -3, -1, 0, 0, 0])?),
        );
        let impedance = Kind::Named(
            "impedance".into(),
            Box::new(Dimension::integers([2, 1, -3, -2, 0, 0, 0])?),
        );
        let current = Kind::Named(
            "current".into(),
            Box::new(Dimension::integers([0, 0, 0, 1, 0, 0, 0])?),
        );
        let mut registry = Registry::new(ExponentPolicy::Rational);
        registry.register_binary(
            BinaryOp::Multiply,
            impedance.clone(),
            current.clone(),
            voltage.clone(),
        )?;
        let environment = nrz_cas::syntax::Environment {
            declarations: ["R", "i0", "j0", "k", "rho", "v0"]
                .into_iter()
                .map(|key| nrz_cas::syntax::Declaration {
                    key: key.into(),
                    display_name: key.into(),
                    sort: if key == "k" {
                        Sort::Value(AtomicSort::Integer)
                    } else {
                        Sort::Value(AtomicSort::Scalar(Field::Real))
                    },
                })
                .collect(),
            ..Default::default()
        };
        let mut context = Context::with_cas_limits(
            registry,
            Limits::default(),
            environment,
            native_budget()?.limits().clone(),
        )?;
        context.declare(
            "R".into(),
            Declaration::Constant {
                descriptor: Descriptor::new(impedance, Measure::coherent(), Role::Difference)?,
                value: Rational::from_ratio(-1, 1, &mut budget()?)?,
                evidence: Evidence::default(),
            },
        )?;
        for (name, kind) in [("v0", voltage), ("i0", current.clone()), ("j0", current)] {
            context.declare(
                name.into(),
                Declaration::Input {
                    descriptor: Descriptor::new(kind, Measure::coherent(), Role::Difference)?,
                    nonzero: false,
                    evidence: Evidence::default(),
                },
            )?;
        }
        let a = Rc::new(context.check(&context.parse("phase:varying:a", "v0")?)?);
        let r = Rc::new(context.check(&context.parse("phase:varying:r", "R")?)?);
        let b = Rc::new(context.check(&context.parse("phase:varying:b", "-(R*i0)")?)?);
        let i = Rc::new(context.check(&context.parse("phase:varying:i", "i0")?)?);
        let j = Rc::new(context.check(&context.parse("phase:varying:j", "j0")?)?);
        let mut cas = context.engine()?;
        let domain = cas.admissible_region(&context.semantic, &mut budget()?)?;
        let proof = cas.check_proof(
            &context.semantic,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: context.semantic.clone(),
                conclusion: Statement::Equality {
                    left: b.coordinates.clone(),
                    right: i.coordinates.clone(),
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        assert!(proof.is_unconditional());
        let header = cas.expression_header(&a.coordinates, &mut budget()?)?;
        let rho = term(&mut cas, &header, Operator::Free("rho".into()), &[])?;
        let a_square = term(
            &mut cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(&a.coordinates),
        )?;
        let b_square = term(
            &mut cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(&b.coordinates),
        )?;
        let rho_square = term(
            &mut cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(&rho),
        )?;
        let sum = term(&mut cas, &header, Operator::Add, &[a_square, b_square])?;
        let diff = term(
            &mut cas,
            &header,
            Operator::Sub,
            &[rho_square.clone(), sum.clone()],
        )?;
        let zero = term(&mut cas, &header, Operator::Rational(Rational::zero()), &[])?;
        let guards = [
            predicate_term(
                &mut cas,
                &header,
                PredicateKind::Positive,
                std::slice::from_ref(&a.coordinates),
            )?,
            predicate_term(
                &mut cas,
                &header,
                PredicateKind::Positive,
                std::slice::from_ref(&rho),
            )?,
            predicate_term(
                &mut cas,
                &header,
                PredicateKind::Equal,
                &[diff.clone(), zero],
            )?,
        ];
        let mut guarded = domain;
        for predicate in guards {
            guarded = cas
                .admit(
                    &[Draft::Region(RegionDraft {
                        header: Reference::Existing(header.clone()),
                        scope: Vec::new(),
                        ambient: AmbientDomain::Assignments,
                        expression: RegionExpr::GuardTrue {
                            base: Reference::Existing(guarded),
                            predicate: Reference::Existing(predicate),
                        },
                    })],
                    &mut budget()?,
                )?
                .pop()
                .ok_or("guarded phase region")?;
        }
        let k = integer_term(&mut cas, &header, Operator::Free("k".into()), &[])?;
        let zero_int = integer_term(&mut cas, &header, Operator::Rational(Rational::zero()), &[])?;
        let one_int = integer_term(&mut cas, &header, Operator::Rational(Rational::one()), &[])?;
        let range = predicate_term(
            &mut cas,
            &header,
            PredicateKind::IntegerRange,
            &[k.clone(), zero_int.clone(), one_int],
        )?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(guarded.clone()),
                        predicate: Reference::Existing(range),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase selector domain")?;
        let equal_k_zero = predicate_term(
            &mut cas,
            &header,
            PredicateKind::Equal,
            &[k.clone(), zero_int],
        )?;
        let chart_region = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(domain.clone()),
                        predicate: Reference::Existing(equal_k_zero),
                    },
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase chart region")?;
        let root = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header.clone()),
                    admissible: Reference::Existing(domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("guarded phase context")?;
        let chart_context = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(header),
                    admissible: Reference::Existing(chart_region.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase chart context")?;
        let equality = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::Solve(SolveSchema::RealSign),
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: rho_square,
                    right: sum,
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Solve(Box::new(SolveCertificate::RealSign(
                    CertificateRealSign {
                        subject: diff.clone(),
                        region: domain.clone(),
                        steps: vec![RealSignStep {
                            rule: RealSignRule::Hypothesis,
                            subject: diff,
                            conclusion: RealSignConclusion::Zero,
                            arguments: Vec::new(),
                            premises: Vec::new(),
                            exponent: 0,
                        }],
                        root: 0,
                    },
                ))),
            }],
            &mut budget()?,
        )?;
        assert!(equality.is_unconditional());
        let coordinate_proof = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: b.coordinates.clone(),
                    right: i.coordinates.clone(),
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        assert!(coordinate_proof.is_unconditional());
        let wrong_equality = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: i.coordinates.clone(),
                    right: i.coordinates.clone(),
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        let wrong_domain = cas.check_proof(
            &chart_context,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: chart_context.clone(),
                conclusion: Statement::Equality {
                    left: b.coordinates.clone(),
                    right: i.coordinates.clone(),
                    domain: chart_region.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        let wrong_context = proof;
        let defined_a = cas.defined_total(&a.coordinates, &root, &mut budget()?)?;
        let defined_b = cas.defined_total(&b.coordinates, &root, &mut budget()?)?;
        let positive_rho = cas.prove_strict_sign(&root, &rho, &mut budget()?)?;
        let chart_a = cas.prove_strict_sign(&chart_context, &a.coordinates, &mut budget()?)?;
        let source = check_phase_source(
            &cas,
            PhaseSource::RealPair {
                a: a.coordinates.clone(),
                b: b.coordinates.clone(),
            },
            &mut budget()?,
        )?;
        let chart = check_phase_chart_signs(
            &cas,
            &source,
            &chart_context,
            PhaseChart::PositiveReal,
            Some(&chart_a),
            None,
            &mut budget()?,
        )?;
        let cover = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: root.clone(),
                conclusion: Statement::Cover {
                    domain: domain.clone(),
                    members: vec![chart_region.clone()],
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::SelectorPartition(Box::new(
                    nrz_cas::enclosure::SelectorPartition {
                        context: root.clone(),
                        base: guarded,
                        domain: domain.clone(),
                        selector: k,
                        lower: Rational::zero(),
                        upper: Rational::zero(),
                        cells: vec![chart_region.clone()],
                    },
                )),
            }],
            &mut budget()?,
        )?;
        let subset = region_theorem(
            &mut cas,
            &root,
            Statement::Subset {
                subset: chart_region.clone(),
                superset: domain.clone(),
            },
        )?;
        let argument = PhaseArgument {
            source: PhaseSource::RealPair {
                a: a.coordinates.clone(),
                b: b.coordinates.clone(),
            },
            context: root.clone(),
            domain: domain.clone(),
            rho: rho.clone(),
            charts: vec![PhaseArgumentChart {
                chart: PhaseChart::PositiveReal,
                context: chart_context,
                region: chart_region,
            }],
        };
        let witness = cas.trig_phase_argument(
            argument,
            &[
                defined_a.clone(),
                defined_b.clone(),
                positive_rho.clone(),
                equality.clone(),
                chart_a,
                cover.clone(),
                subset.clone(),
            ],
            &mut budget()?,
        )?;
        drop(cas);
        let owner = Rc::new(context.freeze()?);
        let cas = owner.cas()?;
        let attached = CheckedPhaseCorrespondence::real_pair(&owner, &a, &b, &mut budget()?)?;
        let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
        let meaning = CheckedPhaseMeaning::oscillation(
            &cas,
            attached,
            &r,
            &i,
            witness,
            angle,
            &mut budget()?,
        )?;
        let charts = [chart];
        let subsets = [subset];
        let request = PhaseAuthorityRequest {
            source_guards: PhaseSourceGuards::RealPair {
                a: &defined_a,
                b: &defined_b,
            },
            normalization: PhaseNormalizationEvidence {
                context: &root,
                domain: &domain,
                rho: &rho,
                positive: &positive_rho,
                equality: &equality,
            },
            cover: PhaseCoverEvidence {
                charts: &charts,
                cover: &cover,
                subsets: &subsets,
                disjoint: &[],
            },
        };
        assert!(matches!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &meaning,
                request,
                &mut native_budget()?,
            ),
            Err(PhaseCorrespondenceError::Consumer)
        ));
        let unjoined = meaning.clone();
        let waveform_checked = [Rc::clone(&a), Rc::clone(&r), Rc::clone(&i)];
        let (declaration, token) = waveform_pair(&waveform_checked, "R")?;
        let meaning = meaning.join_waveform(&cas, &declaration, &token, &mut budget()?)?;
        let authority = Rc::new(CheckedPhasePreparationAuthority::new(
            PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
            &meaning,
            request,
            &mut native_budget()?,
        )?);
        assert_eq!(authority.cover().charts().len(), 1);
        assert!(matches!(
            authority.check_expected(&unjoined, &mut native_budget()?),
            Err(PhaseCorrespondenceError::Consumer)
        ));
        let (source_a, binding_a, root_a) =
            direct_source_row(&owner, &a, LcWaveformRole::InitialVoltage, "v0", 0)?;
        let (source_i, binding_i, root_i) =
            direct_source_row(&owner, &i, LcWaveformRole::InitialCurrent, "i0", 0)?;
        let (source_j, binding_j, root_j) =
            direct_source_row(&owner, &j, LcWaveformRole::InitialCurrent, "j0", 0)?;
        let (source_i_spare, binding_i_spare, root_i_spare) =
            direct_source_row(&owner, &i, LcWaveformRole::InitialCurrent, "i0", 128)?;
        let join = |source_b: Rc<CheckedNumericalInputSources>,
                    binding_b: &LcWaveformBinding,
                    root_b: &Handle,
                    equality: Option<nrz_cas::proof::VerifiedWitness>,
                    budget: &mut Budget| {
            CheckedPhaseSupport::with_coordinate_equalities(
                Rc::clone(&authority),
                PhaseSupportRequest {
                    sources: [Rc::clone(&source_a), source_b],
                    bindings: [&binding_a, binding_b],
                    selected_roots: [&root_a, root_b],
                    bounds: [
                        [Rational::zero(), Rational::one()],
                        [Rational::zero(), Rational::one()],
                    ],
                    chart: 0,
                },
                [None, equality],
                budget,
            )
        };
        let mut measured = native_budget()?;
        measured.work(7, nrz_cas::Location::new("prior phase source work"))?;
        let support = join(
            Rc::clone(&source_i),
            &binding_i,
            &root_i,
            Some(coordinate_proof.clone()),
            &mut measured,
        )?;
        assert_eq!(support.sources().ok_or("source rows")?.len(), 2);
        assert!(support.is_conditional());
        let mut spare_ledger = native_budget()?;
        spare_ledger.work(7, nrz_cas::Location::new("prior phase source work"))?;
        join(
            source_i_spare,
            &binding_i_spare,
            &root_i_spare,
            Some(coordinate_proof.clone()),
            &mut spare_ledger,
        )?;
        assert_eq!(spare_ledger.usage().work, measured.usage().work);
        assert!(
            join(
                Rc::clone(&source_i),
                &binding_i,
                &root_i,
                None,
                &mut native_budget()?
            )
            .is_err()
        );
        assert!(
            join(
                source_j,
                &binding_j,
                &root_j,
                Some(coordinate_proof.clone()),
                &mut native_budget()?
            )
            .is_err()
        );
        assert!(
            join(
                Rc::clone(&source_i),
                &binding_i,
                &root_a,
                Some(coordinate_proof.clone()),
                &mut native_budget()?
            )
            .is_err()
        );
        let mut wrong_conversion = binding_i.clone();
        wrong_conversion.conversion.scale = crate::ExactConstant::zero();
        assert!(
            join(
                Rc::clone(&source_i),
                &wrong_conversion,
                &root_i,
                Some(coordinate_proof.clone()),
                &mut native_budget()?
            )
            .is_err()
        );
        let wrong_snapshot = LcWaveformBinding {
            snapshot: None,
            ..binding_i.clone()
        };
        assert!(
            join(
                Rc::clone(&source_i),
                &wrong_snapshot,
                &root_i,
                Some(coordinate_proof.clone()),
                &mut native_budget()?
            )
            .is_err()
        );
        assert!(
            join(
                Rc::clone(&source_i),
                &binding_i,
                &root_i,
                Some(wrong_equality),
                &mut native_budget()?
            )
            .is_err()
        );
        assert!(
            join(
                Rc::clone(&source_i),
                &binding_i,
                &root_i,
                Some(wrong_domain),
                &mut native_budget()?
            )
            .is_err()
        );
        assert!(
            join(
                Rc::clone(&source_i),
                &binding_i,
                &root_i,
                Some(wrong_context),
                &mut native_budget()?
            )
            .is_err()
        );
        let exact_work = measured.usage().work;
        assert_eq!(exact_work, 1903);
        let mut limits = native_budget()?.limits().clone();
        limits.work = exact_work;
        let mut exact = Budget::new(limits.clone())?;
        exact.work(7, nrz_cas::Location::new("prior phase source work"))?;
        join(
            Rc::clone(&source_i),
            &binding_i,
            &root_i,
            Some(coordinate_proof.clone()),
            &mut exact,
        )?;
        limits.work -= 1;
        let mut short = Budget::new(limits)?;
        short.work(7, nrz_cas::Location::new("prior phase source work"))?;
        assert!(matches!(
            join(
                Rc::clone(&source_i),
                &binding_i,
                &root_i,
                Some(coordinate_proof.clone()),
                &mut short
            ),
            Err(PhaseCorrespondenceError::Algebra(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, ..
                })
        ));
        for kind in [BudgetKind::StagedPayloadBytes, BudgetKind::OutputBytes] {
            let mut low = 0;
            let mut high = match kind {
                BudgetKind::StagedPayloadBytes => native_budget()?.limits().staged_payload_bytes,
                BudgetKind::OutputBytes => native_budget()?.limits().output_bytes,
                _ => unreachable!(),
            };
            let attempt = |cap: u64| -> TestResult<bool> {
                let mut limits = native_budget()?.limits().clone();
                match kind {
                    BudgetKind::StagedPayloadBytes => limits.staged_payload_bytes = cap,
                    BudgetKind::OutputBytes => limits.output_bytes = cap,
                    _ => unreachable!(),
                }
                let mut ledger = Budget::new(limits)?;
                ledger.work(7, nrz_cas::Location::new("prior phase source work"))?;
                Ok(join(
                    Rc::clone(&source_i),
                    &binding_i,
                    &root_i,
                    Some(coordinate_proof.clone()),
                    &mut ledger,
                )
                .is_ok())
            };
            while low < high {
                let mid = low + (high - low) / 2;
                if attempt(mid)? {
                    high = mid;
                } else {
                    low = mid + 1;
                }
            }
            assert!(attempt(low)?);
            assert!(low > 0);
            assert!(!attempt(low - 1)?);
            assert_eq!(low, 1566);
            assert_eq!(low, u64::try_from(coordinate_proof.exported_byte_len())?);
        }
        Ok(())
    }

    fn direct_source_row(
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        role: LcWaveformRole,
        key: &str,
        spare_capacity: usize,
    ) -> TestResult<(Rc<CheckedNumericalInputSources>, LcWaveformBinding, Handle)> {
        let mut budget = native_budget()?;
        let descriptor = original.descriptor().clone();
        let relation = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
        let positions = [
            LcWaveformPosition::new(
                LcWaveformRole::Inductance,
                0,
                None,
                None,
                None,
                LcQuantity::Inductance.descriptor()?,
            )?,
            LcWaveformPosition::new(
                LcWaveformRole::Capacitance,
                0,
                None,
                None,
                None,
                LcQuantity::Capacitance.descriptor()?,
            )?,
            LcWaveformPosition::new(role, 0, None, None, Some(0), descriptor.clone())?,
        ];
        let occurrences = [LcWaveformOccurrence {
            position: 2,
            source: 0,
            support: LcInterval::unbounded(),
        }];
        let embeddings = [
            LcWaveformEmbedding {
                position: 0,
                quantity: LcQuantity::Inductance,
                root_input: None,
            },
            LcWaveformEmbedding {
                position: 1,
                quantity: LcQuantity::Capacitance,
                root_input: None,
            },
        ];
        let binding = LcWaveformBinding {
            occurrence: 0,
            selection: 0,
            symbols: selected_reading_symbols(&descriptor, spare_capacity)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some(key.into()),
            conversion: descriptor.conversion_to(&role.descriptor()?)?,
        };
        let declaration = Rc::new(LcWaveformDeclaration::new_with_requested(
            &relation,
            &positions,
            &occurrences,
            &embeddings,
            std::slice::from_ref(&binding),
            std::slice::from_ref(original),
            &mut budget,
        )?);
        let token = LcWaveformDeclarationToken::admit(
            &declaration,
            std::slice::from_ref(&binding),
            &mut budget,
        )?;
        let input = CheckedNumericalInput::new(
            NumericalInputRequest {
                owner: Rc::clone(owner),
                original: Rc::clone(original),
                requested: 0,
                declaration,
                token: &token,
                leaves: std::slice::from_ref(&binding),
                nodes: &[NumericalInputNode::Leaf(0)],
            },
            &mut budget,
        )?;
        let source = Rc::new(input.authenticate_reading_sources(&mut budget)?);
        let root = source.direct_leaf().ok_or("direct source leaf")?.0.clone();
        Ok((source, binding, root))
    }

    fn selected_reading_symbols(
        descriptor: &Descriptor,
        spare_capacity: usize,
    ) -> TestResult<BindingSymbols> {
        let mut budget = native_budget()?;
        let mut cas = Cas::new(CasLimits::default())?;
        let matrix = Sort::Value(AtomicSort::Matrix {
            field: Field::Real,
            rows: Extent::Literal(1),
            columns: Extent::Literal(1),
        });
        let scalar = Sort::Value(AtomicSort::Scalar(Field::Real));
        let mut declarations = [("z", matrix.clone()), ("v", scalar.clone())]
            .into_iter()
            .map(|(key, sort)| nrz_cas::syntax::Declaration {
                key: key.into(),
                display_name: key.into(),
                sort,
            })
            .collect::<Vec<_>>();
        declarations.reserve(spare_capacity);
        let environment = nrz_cas::syntax::Environment {
            declarations,
            ..Default::default()
        };
        let nodes = cas.admit(
            &[
                Draft::Header(HeaderDraft::Core(environment)),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Local(0),
                    admissible: Reference::Local(1),
                    assumptions: Vec::new(),
                }),
            ],
            &mut budget,
        )?;
        let header = nodes[0].clone();
        let context = nodes[2].clone();
        let symbol =
            |cas: &mut Cas, key: &str, sort: Sort, budget: &mut Budget| -> TestResult<Handle> {
                Ok(cas
                    .admit(
                        &[Draft::Expression(ExpressionDraft {
                            header: Reference::Existing(header.clone()),
                            space: None,
                            operator: Operator::Free(key.into()),
                            sort,
                            scope: Vec::new(),
                            binding: None,
                            operands: Vec::new(),
                        })],
                        budget,
                    )?
                    .pop()
                    .ok_or("reading symbol")?)
            };
        let z = symbol(&mut cas, "z", matrix, &mut budget)?;
        let v = symbol(&mut cas, "v", scalar, &mut budget)?;
        let entry = EntryMeaning::new(
            descriptor.clone(),
            ReferenceDefinition::unit("source", descriptor)?,
            None,
            &mut budget,
        )?;
        let family = CoordinateFamily::new(&cas, &context, &z, vec![entry.clone()], &mut budget)?;
        let reading = PhysicalReading::define(
            &mut cas,
            &family,
            ReadingDefinition {
                symbol: v,
                selection: SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
                map: AffineMap::identity(1, &mut budget)?,
                entries: vec![entry],
            },
            &mut budget,
        )?;
        Ok(BindingSymbols::from_reading(
            Rc::new(cas),
            &reading,
            &mut budget,
        )?)
    }

    fn budget() -> Result<Budget, nrz_cas::Fault> {
        Budget::new(CasLimits::default())
    }

    fn native_budget() -> Result<Budget, nrz_cas::Fault> {
        Budget::new(CasLimits {
            work: 100_000_000_000,
            arithmetic_steps: 10_000_000,
            component_bits: 32_768,
            intermediate_bits: 65_536,
            output_bytes: 65_536,
            ..CasLimits::default()
        })
    }

    fn waveform_pair(
        checked: &[Rc<CheckedExpression>],
        ratio_key: &str,
    ) -> TestResult<(LcWaveformDeclaration, LcWaveformDeclarationToken)> {
        let mut budget = budget()?;
        let root = LcRelation::new("epoch".into(), 0, vec![], &mut budget)?;
        let roles = [
            LcWaveformRole::Inductance,
            LcWaveformRole::Capacitance,
            LcWaveformRole::InitialVoltage,
            LcWaveformRole::ElementRatio,
            LcWaveformRole::InitialCurrent,
        ];
        let descriptors = [
            LcQuantity::Inductance.descriptor()?,
            LcQuantity::Capacitance.descriptor()?,
            checked[0].descriptor().clone(),
            checked[1].descriptor().clone(),
            checked[2].descriptor().clone(),
        ];
        let mut positions = Vec::new();
        for (index, (role, descriptor)) in roles.iter().copied().zip(descriptors).enumerate() {
            positions.push(LcWaveformPosition::new(
                role,
                0,
                None,
                None,
                (index >= 2).then(|| index - 2),
                descriptor,
            )?);
        }
        let occurrences = (0..3)
            .map(|index| LcWaveformOccurrence {
                position: index + 2,
                source: index,
                support: LcInterval::unbounded(),
            })
            .collect::<Vec<_>>();
        let embeddings = [
            LcWaveformEmbedding {
                position: 0,
                quantity: LcQuantity::Inductance,
                root_input: None,
            },
            LcWaveformEmbedding {
                position: 1,
                quantity: LcQuantity::Capacitance,
                root_input: None,
            },
        ];
        let keys = ["v0", ratio_key, "i0"];
        let mut bindings = Vec::new();
        for (index, key) in keys.into_iter().enumerate() {
            let descriptor = positions[index + 2].descriptor();
            bindings.push(LcWaveformBinding {
                occurrence: index,
                selection: 0,
                symbols: BindingSymbols::declare(descriptor, [1, 1], [false, false], &mut budget)?,
                snapshot: Some(checked[index].snapshot_id().clone()),
                original_key: Some(key.into()),
                conversion: descriptor.conversion_to(&roles[index + 2].descriptor()?)?,
            });
        }
        let declaration = LcWaveformDeclaration::new(
            &root,
            &positions,
            &occurrences,
            &embeddings,
            &bindings,
            &mut budget,
        )?;
        let token = LcWaveformDeclarationToken::admit(&declaration, &bindings, &mut budget)?;
        Ok((declaration, token))
    }

    fn term(
        cas: &mut Cas,
        header: &Handle,
        operator: Operator,
        operands: &[Handle],
    ) -> TestResult<Handle> {
        Ok(cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    header: Reference::Existing(header.clone()),
                    space: None,
                    operator,
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                    scope: Vec::new(),
                    binding: None,
                    operands: operands.iter().cloned().map(Reference::Existing).collect(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase term")?)
    }

    fn predicate_term(
        cas: &mut Cas,
        header: &Handle,
        kind: PredicateKind,
        operands: &[Handle],
    ) -> TestResult<Handle> {
        Ok(cas
            .admit(
                &[Draft::Condition {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    kind,
                    arguments: operands.iter().cloned().map(Reference::Existing).collect(),
                }],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase predicate")?)
    }

    fn integer_term(
        cas: &mut Cas,
        header: &Handle,
        operator: Operator,
        operands: &[Handle],
    ) -> TestResult<Handle> {
        Ok(cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    header: Reference::Existing(header.clone()),
                    space: None,
                    operator,
                    sort: Sort::Value(AtomicSort::Integer),
                    scope: Vec::new(),
                    binding: None,
                    operands: operands.iter().cloned().map(Reference::Existing).collect(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase integer")?)
    }

    fn region_theorem(
        cas: &mut Cas,
        context: &Handle,
        conclusion: Statement,
    ) -> TestResult<nrz_cas::proof::VerifiedWitness> {
        Ok(cas.check_proof(
            context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: context.clone(),
                conclusion,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?)
    }

    #[derive(Debug)]
    struct PhaseAuthorityProofs {
        root: Handle,
        domain: Handle,
        rho: Handle,
        defined_a: nrz_cas::proof::VerifiedWitness,
        defined_b: nrz_cas::proof::VerifiedWitness,
        positive_rho: nrz_cas::proof::VerifiedWitness,
        equality: nrz_cas::proof::VerifiedWitness,
        exact_a: nrz_cas::proof::VerifiedWitness,
        exact_b: nrz_cas::proof::VerifiedWitness,
        cover: nrz_cas::proof::VerifiedWitness,
        subset: nrz_cas::proof::VerifiedWitness,
    }

    #[expect(
        clippy::too_many_lines,
        reason = "the fixture constructs the complete original theorem inventory in one store"
    )]
    fn phase_theorem(
        cas: &mut Cas,
        context: &Handle,
        a: &Handle,
        b: &Handle,
    ) -> TestResult<(
        nrz_cas::proof::VerifiedWitness,
        CheckedPhaseChart,
        PhaseAuthorityProofs,
    )> {
        let header = cas.expression_header(a, &mut budget()?)?;
        let rho = term(
            cas,
            &header,
            Operator::Rational(Rational::from_ratio(5, 1, &mut budget()?)?),
            &[],
        )?;
        let a_square = term(
            cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(a),
        )?;
        let b_square = term(
            cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(b),
        )?;
        let rho_square = term(
            cas,
            &header,
            Operator::IntegerPower(2),
            std::slice::from_ref(&rho),
        )?;
        let sum = term(cas, &header, Operator::Add, &[a_square, b_square])?;
        let chart_region = cas.admissible_region(context, &mut budget()?)?;
        let context_header = cas.context_header(context, &mut budget()?)?;
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(context_header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Union(vec![Reference::Existing(chart_region.clone())]),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase union")?;
        let root = cas
            .admit(
                &[Draft::Context(ContextDraft::Root {
                    header: Reference::Existing(context_header),
                    admissible: Reference::Existing(domain.clone()),
                    assumptions: Vec::new(),
                })],
                &mut budget()?,
            )?
            .pop()
            .ok_or("phase root")?;
        let defined_a = cas.defined_total(a, &root, &mut budget()?)?;
        let defined_b = cas.defined_total(b, &root, &mut budget()?)?;
        let positive_rho = cas.prove_strict_sign(&root, &rho, &mut budget()?)?;
        let equality = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: rho_square,
                    right: sum,
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        let voltage_literal = term(
            cas,
            &header,
            Operator::Rational(Rational::from_ratio(3, 1, &mut budget()?)?),
            &[],
        )?;
        let product_literal = term(
            cas,
            &header,
            Operator::Rational(Rational::from_ratio(4, 1, &mut budget()?)?),
            &[],
        )?;
        let exact_a = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: a.clone(),
                    right: voltage_literal,
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        let exact_b = cas.check_proof(
            &root,
            &[ApplicationDraft {
                rule: Primitive::RationalIdentity,
                context: root.clone(),
                conclusion: Statement::Equality {
                    left: b.clone(),
                    right: product_literal,
                    domain: domain.clone(),
                    domain_contract: DomainContract::DefinedAndEqual,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        let chart_a = cas.prove_strict_sign(context, a, &mut budget()?)?;
        let source = check_phase_source(
            cas,
            PhaseSource::RealPair {
                a: a.clone(),
                b: b.clone(),
            },
            &mut budget()?,
        )?;
        let checked_chart = check_phase_chart_signs(
            cas,
            &source,
            context,
            PhaseChart::PositiveReal,
            Some(&chart_a),
            None,
            &mut budget()?,
        )?;
        let cover = region_theorem(
            cas,
            &root,
            Statement::Cover {
                domain: domain.clone(),
                members: vec![chart_region.clone()],
            },
        )?;
        let subset = region_theorem(
            cas,
            &root,
            Statement::Subset {
                subset: chart_region.clone(),
                superset: domain.clone(),
            },
        )?;
        let proofs = PhaseAuthorityProofs {
            root: root.clone(),
            domain: domain.clone(),
            rho: rho.clone(),
            defined_a: defined_a.clone(),
            defined_b: defined_b.clone(),
            positive_rho: positive_rho.clone(),
            equality: equality.clone(),
            exact_a,
            exact_b,
            cover: cover.clone(),
            subset: subset.clone(),
        };
        let argument = PhaseArgument {
            source: PhaseSource::RealPair {
                a: a.clone(),
                b: b.clone(),
            },
            context: root,
            domain,
            rho,
            charts: vec![PhaseArgumentChart {
                chart: PhaseChart::PositiveReal,
                context: context.clone(),
                region: chart_region,
            }],
        };
        let witness = cas.trig_phase_argument(
            argument,
            &[
                defined_a,
                defined_b,
                positive_rho,
                equality,
                chart_a,
                cover,
                subset,
            ],
            &mut budget()?,
        )?;
        Ok((witness, checked_chart, proofs))
    }

    /// Both sealed binary formats bind one actual row and refuse an absent sign.
    fn native_row_format<P: Scalar>(
        cas: &Cas,
        bound: &CheckedPhaseMeaning,
        chart: &CheckedPhaseChart,
    ) -> TestResult {
        let arithmetic = ArithmeticContext::new()?;
        let mut pi_budget = PiBudget::new(PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: 4096,
        });
        let tolerance = P::parse_nearest("0.001").ok_or("pi tolerance")?;
        let pi = PiEnclosure::new(Finite::new(tolerance)?, &arithmetic, &mut pi_budget)?;
        let coefficients = PhaseCoefficients::new(2, &arithmetic)?;
        let target = P::parse_nearest("0.01").ok_or("phase target")?;
        let row = PhaseRow {
            recipe: PhaseRecipe::ADenominator(PhaseShift::None),
            scale: P::ONE,
            denominator_floor: P::ONE,
            ratio_cap: P::from_u8(2),
            reduced_cap: P::parse_nearest("0.34").ok_or("radius cap")?.next_down(),
            radius_numerator: 17,
            radius_denominator: 50,
            endpoint_error: target,
            target,
        };
        let program = PhaseChartProgram::new(&row, &coefficients, pi, &arithmetic, &mut pi_budget)?;
        let a = Enclosure::singleton(Finite::new(P::from_u8(3))?);
        let b = Enclosure::singleton(Finite::new(P::from_u8(4))?);
        let native = bound.authenticate_native(
            cas,
            PhaseNativeRequest {
                chart,
                program: &program,
                pi,
                a,
                b,
                row_sign: None,
                arithmetic: &arithmetic,
            },
            &mut pi_budget,
            &mut native_budget()?,
        )?;
        assert_eq!(native.chart(), PhaseChart::PositiveReal);
        assert_eq!(native.meaning().consumer(), PhaseConsumer::Oscillation);
        assert!(
            native
                .width()
                .checked_width()
                .compare(&Rational::zero(), &mut native_budget()?)?
                .is_gt()
        );
        let b_row = PhaseRow {
            recipe: PhaseRecipe::BDenominator { positive_b: true },
            ..row
        };
        let b_program =
            PhaseChartProgram::new(&b_row, &coefficients, pi, &arithmetic, &mut pi_budget)?;
        assert!(
            bound
                .authenticate_native(
                    cas,
                    PhaseNativeRequest {
                        chart,
                        program: &b_program,
                        pi,
                        a,
                        b,
                        row_sign: None,
                        arithmetic: &arithmetic,
                    },
                    &mut pi_budget,
                    &mut native_budget()?,
                )
                .is_err()
        );
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exact and adjacent budgets share one candidate fixture"
    )]
    fn prepared_point_format<P: Scalar>(
        authority: &Rc<CheckedPhasePreparationAuthority>,
        support: &Rc<CheckedPhaseSupport>,
        chart: &CheckedPhaseChart,
        meaning: &CheckedPhaseMeaning,
        expected_bytes: u64,
    ) -> TestResult {
        let arithmetic = ArithmeticContext::new()?;
        let goals = [P::parse_nearest("0.001").ok_or("pi goal")?];
        let make_request = || -> TestResult<PhasePreparationRequest<'_, P>> {
            let native = [
                Enclosure::singleton(Finite::new(P::from_u8(3))?),
                Enclosure::singleton(Finite::new(P::from_u8(4))?),
            ];
            let endpoint = CheckedPhaseEndpointPair::new(
                PhaseEndpointRequest {
                    support: Rc::clone(support),
                    corner: 0,
                    native,
                    discrepancy: [Rational::zero(), Rational::zero()],
                },
                &mut native_budget()?,
            )?;
            let target = P::parse_nearest("0.01").ok_or("phase target")?;
            let schedule = PhaseRow {
                recipe: PhaseRecipe::ADenominator(PhaseShift::None),
                scale: P::ONE,
                denominator_floor: P::ONE,
                ratio_cap: P::from_u8(2),
                reduced_cap: P::parse_nearest("0.34").ok_or("radius cap")?.next_down(),
                radius_numerator: 17,
                radius_denominator: 50,
                endpoint_error: target,
                target,
            };
            Ok(PhasePreparationRequest {
                goals: &goals,
                max_degree: 2,
                pi_limits: PiLimits {
                    work: 100_000,
                    steps: 100,
                    staged_bytes: 1024,
                    output_bytes: 4096,
                },
                rows: vec![PhasePreparationRow {
                    chart: chart.clone(),
                    support: Rc::clone(support),
                    schedule,
                    corners: vec![endpoint],
                    row_sign: None,
                }],
            })
        };
        let mut measured = native_budget()?;
        let prepared = CheckedPhasePreparation::new(
            Rc::clone(authority),
            make_request()?,
            &arithmetic,
            &mut measured,
        )?;
        let exact_work = measured.usage().work;
        assert!(exact_work > 1);
        assert_eq!(prepared.direct_bytes(), expected_bytes);
        assert!(!prepared.is_conditional());
        let mut limits = native_budget()?.limits().clone();
        limits.work = exact_work;
        let mut exact = Budget::new(limits.clone())?;
        CheckedPhasePreparation::new(
            Rc::clone(authority),
            make_request()?,
            &arithmetic,
            &mut exact,
        )?;
        assert_eq!(exact.usage().work, exact_work);
        limits.work = exact_work - 1;
        let mut one_below = Budget::new(limits)?;
        assert!(
            CheckedPhasePreparation::new(
                Rc::clone(authority),
                make_request()?,
                &arithmetic,
                &mut one_below,
            )
            .is_err()
        );
        assert!(one_below.usage().work > 0);
        assert_eq!(prepared.checked().len(), 1);
        assert_eq!(prepared.checked()[0].len(), 1);
        let mut measured_check = native_budget()?;
        prepared.check_expected(authority, meaning, &arithmetic, &mut measured_check)?;
        let mut check_limits = native_budget()?.limits().clone();
        check_limits.work = measured_check.usage().work - 1;
        assert!(
            prepared
                .check_expected(
                    authority,
                    meaning,
                    &arithmetic,
                    &mut Budget::new(check_limits)?,
                )
                .is_err()
        );
        let copied = Rc::new(authority.as_ref().clone());
        assert!(
            prepared
                .check_expected(&copied, meaning, &arithmetic, &mut native_budget()?,)
                .is_err()
        );
        Ok(())
    }

    /// An exact width refusal at one degree still tries the next degree.
    fn later_candidate_format<P: Scalar>(
        authority: &Rc<CheckedPhasePreparationAuthority>,
        support: &Rc<CheckedPhaseSupport>,
        chart: &CheckedPhaseChart,
    ) -> TestResult {
        let arithmetic = ArithmeticContext::new()?;
        let goals = [P::parse_nearest("0.001").ok_or("pi goal")?];
        let pi_limits = PiLimits {
            work: 100_000,
            steps: 100,
            staged_bytes: 1024,
            output_bytes: 4096,
        };
        let native = [
            Enclosure::singleton(Finite::new(P::from_u8(3))?),
            Enclosure::singleton(Finite::new(P::from_u8(4))?),
        ];
        let schedule = |target: P| -> TestResult<PhaseRow<P>> {
            Ok(PhaseRow {
                recipe: PhaseRecipe::ADenominator(PhaseShift::None),
                scale: P::ONE,
                denominator_floor: P::ONE,
                ratio_cap: P::from_u8(2),
                reduced_cap: P::parse_nearest("0.34").ok_or("radius cap")?.next_down(),
                radius_numerator: 17,
                radius_denominator: 50,
                endpoint_error: target,
                target,
            })
        };
        let mut pi_budget = PiBudget::new(pi_limits);
        let pi = PiEnclosure::new(Finite::new(goals[0])?, &arithmetic, &mut pi_budget)?;
        let coefficients = PhaseCoefficients::new(1, &arithmetic)?;
        let wide = schedule(P::ONE)?;
        let program =
            PhaseChartProgram::new(&wide, &coefficients, pi, &arithmetic, &mut pi_budget)?;
        let value = program.evaluate(native[0], native[1], &arithmetic)?;
        let target = Enclosure::singleton(value.upper())
            .sub(Enclosure::singleton(value.lower()), &arithmetic)?
            .upper()
            .get();
        let endpoint = CheckedPhaseEndpointPair::new(
            PhaseEndpointRequest {
                support: Rc::clone(support),
                corner: 0,
                native,
                discrepancy: [Rational::zero(), Rational::zero()],
            },
            &mut native_budget()?,
        )?;
        let prepared = CheckedPhasePreparation::new(
            Rc::clone(authority),
            PhasePreparationRequest {
                goals: &goals,
                max_degree: 2,
                pi_limits,
                rows: vec![PhasePreparationRow {
                    chart: chart.clone(),
                    support: Rc::clone(support),
                    schedule: schedule(target)?,
                    corners: vec![endpoint],
                    row_sign: None,
                }],
            },
            &arithmetic,
            &mut native_budget()?,
        )?;
        assert_eq!(prepared.candidate().degree(), 2);
        Ok(())
    }

    fn endpoint_boundaries<P: Scalar>(
        authority: &Rc<CheckedPhasePreparationAuthority>,
        support: &Rc<CheckedPhaseSupport>,
        expected_bytes: u64,
    ) -> TestResult {
        let native = [
            Enclosure::singleton(Finite::new(P::from_u8(3))?),
            Enclosure::singleton(Finite::new(P::from_u8(4))?),
        ];
        let request = || PhaseEndpointRequest {
            support: Rc::clone(support),
            corner: 0,
            native,
            discrepancy: [Rational::zero(), Rational::zero()],
        };
        let bytes = u64::try_from(std::mem::size_of::<CheckedPhaseEndpointPair<P>>())?;
        assert_eq!(bytes, expected_bytes);
        let mut limits = native_budget()?.limits().clone();
        limits.output_bytes = bytes;
        let endpoint = CheckedPhaseEndpointPair::new(request(), &mut Budget::new(limits.clone())?)?;
        endpoint.check_expected(authority, support, 0, &mut native_budget()?)?;
        limits.output_bytes = bytes - 1;
        assert!(matches!(
            CheckedPhaseEndpointPair::new(request(), &mut Budget::new(limits)?),
            Err(PhaseCorrespondenceError::Algebra(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::OutputBytes, ..
                })
        ));
        let mut staged = native_budget()?.limits().clone();
        staged.staged_payload_bytes = bytes;
        CheckedPhaseEndpointPair::new(request(), &mut Budget::new(staged.clone())?)?;
        staged.staged_payload_bytes = bytes - 1;
        assert!(matches!(
            CheckedPhaseEndpointPair::new(request(), &mut Budget::new(staged)?),
            Err(PhaseCorrespondenceError::Algebra(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::StagedPayloadBytes, ..
                })
        ));
        let short = [Enclosure::singleton(Finite::new(P::from_u8(2))?), native[1]];
        assert!(
            CheckedPhaseEndpointPair::new(
                PhaseEndpointRequest {
                    native: short,
                    ..request()
                },
                &mut native_budget()?
            )
            .is_err()
        );
        let discrepancy = Rational::from_ratio(1, 1, &mut budget()?)?;
        assert!(
            CheckedPhaseEndpointPair::new(
                PhaseEndpointRequest {
                    discrepancy: [discrepancy, Rational::zero()],
                    ..request()
                },
                &mut native_budget()?
            )
            .is_err()
        );
        Ok(())
    }

    /// The original negated product keeps the scale and current in source order.
    /// ´test:unit:phase-consumer-original-product´
    #[expect(
        clippy::too_many_lines,
        reason = "the physical source and theorem refusals share one original fixture"
    )]
    #[test]
    fn phase_consumer_original_product() -> TestResult {
        let voltage = Kind::Named(
            "voltage".into(),
            Box::new(Dimension::integers([2, 1, -3, -1, 0, 0, 0])?),
        );
        let impedance = Kind::Named(
            "impedance".into(),
            Box::new(Dimension::integers([2, 1, -3, -2, 0, 0, 0])?),
        );
        let current = Kind::Named(
            "current".into(),
            Box::new(Dimension::integers([0, 0, 0, 1, 0, 0, 0])?),
        );
        let mut registry = Registry::new(ExponentPolicy::Rational);
        registry.register_binary(
            BinaryOp::Multiply,
            impedance.clone(),
            current.clone(),
            voltage.clone(),
        )?;
        let environment = nrz_cas::syntax::Environment {
            declarations: ["R", "i0", "other", "v0"]
                .into_iter()
                .map(|key| nrz_cas::syntax::Declaration {
                    key: key.into(),
                    display_name: key.into(),
                    sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                })
                .collect(),
            ..Default::default()
        };
        let mut context = Context::with_cas_limits(
            registry,
            Limits::default(),
            environment,
            native_budget()?.limits().clone(),
        )?;
        for (name, kind, value) in [
            ("R", impedance, 2),
            ("i0", current.clone(), -2),
            ("other", current, 1),
            ("v0", voltage, 3),
        ] {
            let (measure, coordinate) = if name == "v0" {
                (
                    Measure::new(
                        "double voltage",
                        Scale::Exact(Rational::from_ratio(2, 1, &mut budget()?)?),
                        Rational::zero(),
                    )?,
                    Rational::from_ratio(3, 2, &mut budget()?)?,
                )
            } else {
                (
                    Measure::coherent(),
                    Rational::from_ratio(value, 1, &mut budget()?)?,
                )
            };
            context.declare(
                name.into(),
                Declaration::Constant {
                    descriptor: Descriptor::new(kind, measure, Role::Difference)?,
                    value: coordinate,
                    evidence: Evidence::default(),
                },
            )?;
        }
        let checked = ["v0", "R", "i0", "other", "-(R*i0)", "-(R*other)"]
            .into_iter()
            .enumerate()
            .map(|(index, text)| -> Result<_, Box<dyn std::error::Error>> {
                Ok(Rc::new(context.check(
                    &context.parse(&format!("phase:consumer:{index}"), text)?,
                )?))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let (witness, chart, proofs) = {
            let mut cas = context.engine()?;
            phase_theorem(
                &mut cas,
                &context.semantic,
                &checked[0].coordinates,
                &checked[4].coordinates,
            )?
        };
        let owner = Rc::new(context.freeze()?);
        let cas = owner.cas()?;
        assert!(negated_product(
            &cas,
            &checked[4],
            &checked[1],
            &checked[2],
            &mut budget()?,
        )?);
        assert!(!negated_product(
            &cas,
            &checked[5],
            &checked[1],
            &checked[2],
            &mut budget()?,
        )?);
        let attached = CheckedPhaseCorrespondence::real_pair(
            &owner,
            &checked[0],
            &checked[4],
            &mut budget()?,
        )?;
        let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
        let bound = CheckedPhaseMeaning::oscillation(
            &cas,
            attached.clone(),
            &checked[1],
            &checked[2],
            witness.clone(),
            angle.clone(),
            &mut budget()?,
        )?;
        assert_eq!(bound.angle(), &angle);
        assert_eq!(bound.consumer(), PhaseConsumer::OscillationCandidate);
        let unjoined = bound;
        let (declaration, token) = waveform_pair(&checked, "R")?;
        let bound = unjoined
            .clone()
            .join_waveform(&cas, &declaration, &token, &mut budget()?)?;
        assert_eq!(bound.consumer(), PhaseConsumer::Oscillation);
        let cover_charts = [chart.clone()];
        let cover_subsets = [proofs.subset.clone()];
        let request = PhaseAuthorityRequest {
            source_guards: PhaseSourceGuards::RealPair {
                a: &proofs.defined_a,
                b: &proofs.defined_b,
            },
            normalization: PhaseNormalizationEvidence {
                context: &proofs.root,
                domain: &proofs.domain,
                rho: &proofs.rho,
                positive: &proofs.positive_rho,
                equality: &proofs.equality,
            },
            cover: PhaseCoverEvidence {
                charts: &cover_charts,
                cover: &proofs.cover,
                subsets: &cover_subsets,
                disjoint: &[],
            },
        };
        assert!(matches!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &unjoined,
                request,
                &mut native_budget()?,
            ),
            Err(PhaseCorrespondenceError::Consumer)
        ));
        let mut measured_authority = native_budget()?;
        let authority = CheckedPhasePreparationAuthority::new(
            PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
            &bound,
            request,
            &mut measured_authority,
        )?;
        let authority = Rc::new(authority);
        let support = Rc::new(CheckedPhaseSupport::exact_constants(
            Rc::clone(&authority),
            0,
            [
                Rational::from_ratio(3, 1, &mut budget()?)?,
                Rational::from_ratio(4, 1, &mut budget()?)?,
            ],
            [proofs.exact_a.clone(), proofs.exact_b.clone()],
            &mut native_budget()?,
        )?);
        support.check_expected(&authority, &mut native_budget()?)?;
        assert!(!support.is_conditional());
        let copied_authority = Rc::new(authority.as_ref().clone());
        assert!(
            support
                .check_expected(&copied_authority, &mut native_budget()?)
                .is_err()
        );
        let exact_values = [
            Rational::from_ratio(3, 1, &mut budget()?)?,
            Rational::from_ratio(4, 1, &mut budget()?)?,
        ];
        let wrong_values = [
            Rational::from_ratio(2, 1, &mut budget()?)?,
            exact_values[1].clone(),
        ];
        assert!(
            CheckedPhaseSupport::exact_constants(
                Rc::clone(&authority),
                0,
                wrong_values,
                [proofs.exact_a.clone(), proofs.exact_b.clone()],
                &mut native_budget()?,
            )
            .is_err()
        );
        assert!(
            CheckedPhaseSupport::exact_constants(
                Rc::clone(&authority),
                0,
                exact_values.clone(),
                [proofs.exact_b.clone(), proofs.exact_a.clone()],
                &mut native_budget()?,
            )
            .is_err()
        );
        let mut support_limits = native_budget()?.limits().clone();
        support_limits.work = 2;
        assert!(matches!(
            CheckedPhaseSupport::exact_constants(
                Rc::clone(&authority),
                0,
                exact_values,
                [proofs.exact_a.clone(), proofs.exact_b.clone()],
                &mut Budget::new(support_limits)?,
            ),
            Err(PhaseCorrespondenceError::Algebra(fault))
                if matches!(fault.kind, FaultKind::Exhausted {
                    budget: BudgetKind::Work, ..
                })
        ));
        prepared_point_format::<f32>(&authority, &support, &chart, &bound, 5_024)?;
        prepared_point_format::<f64>(&authority, &support, &chart, &bound, 5_336)?;
        later_candidate_format::<f32>(&authority, &support, &chart)?;
        later_candidate_format::<f64>(&authority, &support, &chart)?;
        endpoint_boundaries::<f32>(&authority, &support, 176)?;
        endpoint_boundaries::<f64>(&authority, &support, 192)?;
        assert!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &bound,
                PhaseAuthorityRequest {
                    source_guards: PhaseSourceGuards::RealPair {
                        a: &proofs.defined_b,
                        b: &proofs.defined_a,
                    },
                    ..request
                },
                &mut native_budget()?,
            )
            .is_err()
        );
        assert!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &bound,
                PhaseAuthorityRequest {
                    normalization: PhaseNormalizationEvidence {
                        rho: &proofs.root,
                        ..request.normalization
                    },
                    ..request
                },
                &mut native_budget()?,
            )
            .is_err()
        );
        assert!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &bound,
                PhaseAuthorityRequest {
                    cover: PhaseCoverEvidence {
                        subsets: &[],
                        ..request.cover
                    },
                    ..request
                },
                &mut native_budget()?,
            )
            .is_err()
        );
        assert!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &bound,
                PhaseAuthorityRequest {
                    normalization: PhaseNormalizationEvidence {
                        domain: &proofs.root,
                        ..request.normalization
                    },
                    ..request
                },
                &mut native_budget()?,
            )
            .is_err()
        );
        assert_eq!(authority.cover().charts().len(), 1);
        let exact_work = measured_authority.usage().work;
        let mut one_below_limits = native_budget()?.limits().clone();
        one_below_limits.work = exact_work;
        let mut exact = Budget::new(one_below_limits.clone())?;
        CheckedPhasePreparationAuthority::new(
            PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
            &bound,
            request,
            &mut exact,
        )?;
        assert_eq!(exact.usage().work, exact_work);
        one_below_limits.work = exact_work - 1;
        let mut one_below = Budget::new(one_below_limits)?;
        assert!(
            CheckedPhasePreparationAuthority::new(
                PhaseAuthorityStore::RealPair(Rc::clone(&owner)),
                &bound,
                request,
                &mut one_below,
            )
            .is_err()
        );
        assert!(one_below.usage().work > 0);
        authority.check_expected(&bound, &mut native_budget()?)?;

        assert!(bound.oscillation_operands().is_some());
        assert_eq!(unjoined.consumer(), PhaseConsumer::OscillationCandidate);
        assert!(
            authority
                .check_expected(&unjoined, &mut native_budget()?)
                .is_err()
        );
        let (substituted, substituted_token) = waveform_pair(&checked, "other")?;
        assert!(
            unjoined
                .join_waveform(&cas, &substituted, &substituted_token, &mut budget()?)
                .is_err()
        );
        assert!(
            bound
                .clone()
                .join_waveform(&cas, &declaration, &token, &mut budget()?)
                .is_err()
        );
        let input = CheckedPhaseInputCorrespondence::new(&cas, &bound, &mut budget()?)?;
        let PhaseOriginalMap::RealPair {
            conversions,
            snapshots,
        } = input.original_map()
        else {
            return Err("real phase input map".into());
        };
        assert_eq!(snapshots[0], *checked[0].snapshot_id());
        assert_eq!(snapshots[1], *checked[4].snapshot_id());
        assert_ne!(conversions[0], conversions[1]);
        assert_eq!(
            conversions[0],
            checked[0].nodes().last().ok_or("voltage map")?.conversion
        );
        assert_eq!(
            conversions[1],
            checked[4].nodes().last().ok_or("product map")?.conversion
        );
        native_row_format::<f32>(&cas, &bound, &chart)?;
        native_row_format::<f64>(&cas, &bound, &chart)?;
        let wrong_angle = Descriptor::new(Kind::Ratio, Measure::coherent(), Role::Difference)?;
        assert!(
            CheckedPhaseMeaning::oscillation(
                &cas,
                attached,
                &checked[1],
                &checked[2],
                witness.clone(),
                wrong_angle,
                &mut budget()?,
            )
            .is_err()
        );
        let changed = CheckedPhaseCorrespondence::real_pair(
            &owner,
            &checked[0],
            &checked[5],
            &mut budget()?,
        )?;
        assert!(
            CheckedPhaseMeaning::oscillation(
                &cas,
                changed,
                &checked[1],
                &checked[3],
                witness,
                angle,
                &mut budget()?,
            )
            .is_err()
        );
        Ok(())
    }
}
