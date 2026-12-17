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

    use nrz_cas::domain::{AmbientDomain, ContextDraft, RegionDraft, RegionExpr};
    use nrz_cas::limits::{Budget, Limits as CasLimits};
    use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Primitive, Statement};
    use nrz_cas::syntax::{AtomicSort, Draft, ExpressionDraft, Field, Operator, Sort};
    use nrz_cas::{
        Cas, CheckedPhaseChart, Handle, PhaseArgument, PhaseArgumentChart, PhaseChart, PhaseSource,
        Rational, Reference, check_phase_chart_signs, check_phase_source,
    };
    use nrz_scalar::{
        ArithmeticContext, Enclosure, Finite, PhaseChartProgram, PhaseCoefficients, PhaseRecipe,
        PhaseRow, PhaseShift, PiBudget, PiEnclosure, PiLimits, Scalar,
    };

    use crate::{
        BinaryOp, BindingSymbols, CheckedExpression, Context, Declaration, Descriptor, Dimension,
        Evidence, ExponentPolicy, Kind, LcInterval, LcQuantity, LcRelation, LcWaveformBinding,
        LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformEmbedding,
        LcWaveformOccurrence, LcWaveformPosition, LcWaveformRole, Limits, Measure, Registry, Role,
        Scale,
    };

    use super::{
        CheckedPhaseCorrespondence, CheckedPhaseInputCorrespondence, CheckedPhaseMeaning,
        PhaseConsumer, PhaseNativeRequest, PhaseOriginalMap, negated_product,
    };

    type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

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

    #[expect(
        clippy::too_many_lines,
        reason = "the fixture constructs the complete original theorem inventory in one store"
    )]
    fn phase_theorem(
        cas: &mut Cas,
        context: &Handle,
        a: &Handle,
        b: &Handle,
    ) -> TestResult<(nrz_cas::proof::VerifiedWitness, CheckedPhaseChart)> {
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
        Ok((witness, checked_chart))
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
        assert_eq!(
            native.meaning().consumer(),
            PhaseConsumer::OscillationCandidate
        );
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
        let mut context =
            Context::with_real_symbols(registry, Limits::default(), &["R", "i0", "other", "v0"])?;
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
        let (witness, chart) = {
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
        assert!(bound.oscillation_operands().is_some());
        let (declaration, token) = waveform_pair(&checked, "R")?;
        let joined = bound
            .clone()
            .join_waveform(&cas, &declaration, &token, &mut budget()?)?;
        assert_eq!(joined.consumer(), PhaseConsumer::Oscillation);
        let (substituted, substituted_token) = waveform_pair(&checked, "other")?;
        assert!(
            bound
                .clone()
                .join_waveform(&cas, &substituted, &substituted_token, &mut budget()?)
                .is_err()
        );
        assert!(
            joined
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
