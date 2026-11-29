// SPDX-License-Identifier: AGPL-3.0-only
//! Portable symbolic half-Pi recognition and guarded circular reconstruction.

use crate::budget::{Budget, BudgetKind};
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, Handle};
use crate::integer::{Claim, Frame, ResidueEdge};
use crate::model::{AtomicSort, Constant, Field, Operator, Sort};
use crate::number::Rational;
use crate::proof_model::{
    ApplicationDraft, Certificate, CheckedApplication, DomainContract, ScopedConditions, Statement,
    VerifiedWitness,
};
use crate::rule::Primitive;

/// Location of symbolic trigonometric family checks.
const AT: Location = Location::new("symbolic trigonometric family");

/// Refuse a malformed symbolic trigonometric role or premise.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::EndpointMismatch, AT)
}

/// Original half-Pi operand under one complete universal Integer frame.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HalfPiFamily {
    /// Complete context, ordered binders and exact domain.
    pub frame: Frame,
    /// Original Real operand before normalization.
    pub u: Handle,
    /// Integer expression retained by the checked Integer premise.
    pub k: Handle,
}

/// The two exact quadrant results on one guard.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuadrantEdge {
    /// Exact guard from the checked residue certificate, or the full fixed domain.
    pub guard: Handle,
    /// Nonnegative exact residue in the modulus-four interval.
    pub residue: Rational,
    /// Exact signed sine or cosine of the original base.
    pub sine_right: Handle,
    /// Exact signed cosine or sine of the original base.
    pub cosine_right: Handle,
}

/// Paired sine and cosine identities for the original sum on every residue guard.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct QuadrantFamily {
    /// Complete frame inherited from the Integer and half-Pi proofs.
    pub frame: Frame,
    /// Original argument of both circular nodes.
    pub original: Handle,
    /// Original base argument before the checked half-Pi shift.
    pub base: Handle,
    /// Shift proved equal to the symbolic half-Pi expression.
    pub shift: Handle,
    /// Integer shift coefficient, retained without selecting a family member.
    pub k: Handle,
    /// Original sine node.
    pub sine: Handle,
    /// Original cosine node.
    pub cosine: Handle,
    /// Every checked residue alternative, in certificate order.
    pub edges: Vec<QuadrantEdge>,
}

/// Exact graph dependencies for portable proof traversal.
#[must_use]
pub(crate) fn half_pi_objects(value: &HalfPiFamily) -> Vec<&Handle> {
    let mut result = vec![&value.frame.context];
    result.extend(&value.frame.binders);
    result.extend([&value.frame.domain, &value.u, &value.k]);
    result
}

/// Exact graph dependencies, including all guarded result associations.
#[must_use]
pub(crate) fn quadrant_objects(value: &QuadrantFamily) -> Vec<&Handle> {
    let mut result = vec![&value.frame.context];
    result.extend(&value.frame.binders);
    result.extend([
        &value.frame.domain,
        &value.original,
        &value.base,
        &value.shift,
        &value.k,
        &value.sine,
        &value.cosine,
    ]);
    for edge in &value.edges {
        result.extend([&edge.guard, &edge.sine_right, &edge.cosine_right]);
    }
    result
}

/// Check the original Integer coefficient in the retained frame.
fn integer_frame(cas: &Cas, frame: &Frame, k: &Handle, budget: &mut Budget) -> Result<(), Fault> {
    crate::integer::validate(
        cas,
        &crate::integer::Statement {
            frame: frame.clone(),
            claim: Claim::Defined(k.clone()),
        },
        budget,
    )
}

/// Refuse malformed symbolic half-Pi roles before checking premises.
pub(crate) fn half_pi_roles(
    cas: &Cas,
    value: &HalfPiFamily,
    budget: &mut Budget,
) -> Result<(), Fault> {
    integer_frame(cas, &value.frame, &value.k, budget)?;
    let operand = cas
        .state
        .expression(cas.checked(&value.u, budget)?, budget)?;
    let context = cas
        .state
        .context(cas.checked(&value.frame.context, budget)?, budget)?;
    if operand.sort != Sort::Value(AtomicSort::Scalar(Field::Real))
        || operand.header != context.header_id
        || !operand.scope.is_empty()
        || operand.space.is_some()
    {
        return Err(invalid());
    }
    Ok(())
}

/// Refuse malformed quadrant roles before checking its source certificates.
pub(crate) fn quadrant_roles(
    cas: &Cas,
    value: &QuadrantFamily,
    budget: &mut Budget,
) -> Result<(), Fault> {
    integer_frame(cas, &value.frame, &value.k, budget)?;
    budget.check(
        BudgetKind::ProofNodes,
        u64::try_from(quadrant_objects(value).len()).map_err(|_| invalid())?,
        AT,
    )?;
    budget.check(
        BudgetKind::RegionNodes,
        u64::try_from(value.edges.len()).map_err(|_| invalid())?,
        AT,
    )?;
    for role in [
        &value.original,
        &value.base,
        &value.shift,
        &value.sine,
        &value.cosine,
    ] {
        let term = cas.state.expression(cas.checked(role, budget)?, budget)?;
        if term.sort != Sort::Value(AtomicSort::Scalar(Field::Real))
            || !term.scope.is_empty()
            || term.space.is_some()
        {
            return Err(invalid());
        }
    }
    for (role, operator) in [
        (&value.sine, Operator::Sine),
        (&value.cosine, Operator::Cosine),
    ] {
        let operand =
            crate::rule_check::unary(&cas.state, cas.checked(role, budget)?, &operator, budget)?;
        budget.work(1, AT)?;
        if cas.handle(operand) != value.original {
            return Err(invalid());
        }
    }
    for edge in &value.edges {
        edge.residue.check(budget, AT)?;
        for right in [&edge.sine_right, &edge.cosine_right] {
            let term = cas.state.expression(cas.checked(right, budget)?, budget)?;
            if term.sort != Sort::Value(AtomicSort::Scalar(Field::Real)) {
                return Err(invalid());
            }
        }
        cas.state
            .region(cas.checked(&edge.guard, budget)?, budget)?;
    }
    Ok(())
}

/// Check the exact symbolic half-Pi expression on the equality right side.
fn rhs(cas: &Cas, right: &Handle, k: &Handle, budget: &mut Budget) -> Result<(), Fault> {
    let (pi, scaled) = crate::rule_check::binary(
        &cas.state,
        cas.checked(right, budget)?,
        &Operator::Mul,
        budget,
    )?;
    let pi = cas.state.expression(pi, budget)?;
    if pi.operator != Operator::Constant(Constant::Pi) {
        return Err(invalid());
    }
    let (embed, half) = crate::rule_check::binary(&cas.state, scaled, &Operator::Mul, budget)?;
    let embedded = cas.state.expression(embed, budget)?;
    let half = cas.state.expression(half, budget)?;
    let half_value = Rational::from_ratio(1, 2, budget)?;
    if !matches!(&half.operator, Operator::Rational(value) if *value == half_value)
        || embedded.operator != Operator::IntegerEmbed
        || embedded.operands != [cas.checked(k, budget)?]
    {
        return Err(invalid());
    }
    Ok(())
}

/// Replay original Real equality, definedness and the exact Integer family.
pub(crate) fn check_half_pi(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::SymbolicHalfPi(value) = &draft.conclusion else {
        return Err(invalid());
    };
    let [integer, defined, equality] = premises else {
        return Err(invalid());
    };
    crate::statement::no_payload(draft, InvalidCode::EndpointMismatch, AT)?;
    half_pi_roles(cas, value, budget)?;
    if draft.context != value.frame.context
        || premises
            .iter()
            .any(|premise| premise.judgment.context != value.frame.context)
    {
        return Err(invalid());
    }
    crate::integer_check::defined(integer, &value.frame, &value.k, budget)?;
    super::definedness(
        cas,
        &value.u,
        &value.frame.domain,
        &defined.judgment.statement,
        budget,
    )?;
    let Statement::Equality {
        left,
        right,
        domain,
        domain_contract: DomainContract::DefinedAndEqual,
    } = &equality.judgment.statement
    else {
        return Err(invalid());
    };
    if left != &value.u || domain != &value.frame.domain {
        return Err(invalid());
    }
    rhs(cas, right, &value.k, budget)?;
    crate::statement::premise_conditions(cas, premises, budget)
}

/// Read one checked fixed witness or complete residue cover.
fn residue_source<'a>(
    cas: &Cas,
    value: &QuadrantFamily,
    source: &'a CheckedApplication,
    budget: &mut Budget,
) -> Result<(Option<&'a [ResidueEdge]>, Option<Rational>), Fault> {
    let Statement::Integer(proof) = &source.judgment.statement else {
        return Err(invalid());
    };
    if proof.frame != value.frame {
        return Err(invalid());
    }
    if source.judgment.context != value.frame.context {
        return Err(invalid());
    }
    let four = Rational::from_ratio(4, 1, budget)?;
    match &proof.claim {
        Claim::ResidueCover { k, modulus, edges } if k == &value.k && modulus == &four => {
            Ok((Some(edges), None))
        }
        Claim::ResidueWitness {
            k,
            modulus,
            remainder,
            ..
        } if k == &value.k && modulus == &four => {
            let expression = cas
                .state
                .expression(cas.checked(remainder, budget)?, budget)?;
            let Operator::Rational(residue) = &expression.operator else {
                return Err(invalid());
            };
            residue.check(budget, AT)?;
            if !residue.is_integer() {
                return Err(invalid());
            }
            Ok((None, Some(residue.clone())))
        }
        _ => Err(invalid()),
    }
}

/// Replay the exact original equality, fixed or covering residue and both signs.
#[expect(
    clippy::too_many_lines,
    reason = "all four ordered consumer joins are explicit"
)]
pub(crate) fn check_quadrant(
    cas: &Cas,
    draft: &ApplicationDraft,
    premises: &[CheckedApplication],
    budget: &mut Budget,
) -> Result<ScopedConditions, Fault> {
    let Statement::TrigQuadrantFamily(value) = &draft.conclusion else {
        return Err(invalid());
    };
    let [defined, half_pi, equality, residue] = premises else {
        return Err(invalid());
    };
    crate::statement::no_payload(draft, InvalidCode::EndpointMismatch, AT)?;
    quadrant_roles(cas, value, budget)?;
    if draft.context != value.frame.context
        || premises
            .iter()
            .any(|premise| premise.judgment.context != value.frame.context)
    {
        return Err(invalid());
    }
    let Statement::SymbolicHalfPi(source) = &half_pi.judgment.statement else {
        return Err(invalid());
    };
    if source.frame != value.frame {
        return Err(invalid());
    }
    if source.u != value.shift {
        return Err(invalid());
    }
    if source.k != value.k {
        return Err(invalid());
    }
    super::definedness(
        cas,
        &value.original,
        &value.frame.domain,
        &defined.judgment.statement,
        budget,
    )?;
    let Statement::Equality {
        left,
        right,
        domain,
        domain_contract: DomainContract::DefinedAndEqual,
    } = &equality.judgment.statement
    else {
        return Err(invalid());
    };
    if left != &value.original || domain != &value.frame.domain {
        return Err(invalid());
    }
    let (base, shift) = crate::rule_check::binary(
        &cas.state,
        cas.checked(right, budget)?,
        &Operator::Add,
        budget,
    )?;
    if cas.handle(base) != value.base || cas.handle(shift) != value.shift {
        return Err(invalid());
    }
    let (cover, fixed) = residue_source(cas, value, residue, budget)?;
    match draft.rule {
        Primitive::TrigQuadrantCover if cover.is_some() => {}
        Primitive::TrigQuadrantFixed if fixed.is_some() => {}
        Primitive::TrigPeriodic if fixed == Some(Rational::zero()) => {}
        _ => return Err(invalid()),
    }
    let expected = cover.map_or(1, <[ResidueEdge]>::len);
    if value.edges.len() != expected {
        return Err(invalid());
    }
    budget.check(
        BudgetKind::ProofNodes,
        u64::try_from(value.edges.len()).map_err(|_| invalid())?,
        AT,
    )?;
    for (index, edge) in value.edges.iter().enumerate() {
        budget.work(1, AT)?;
        if let Some(cover) = cover {
            let source = &cover[index];
            budget.work(2, AT)?;
            if edge.guard != source.guard || edge.residue != source.residue {
                return Err(invalid());
            }
        } else if edge.guard != value.frame.domain || fixed.as_ref() != Some(&edge.residue) {
            return Err(invalid());
        }
        let mut residue = None;
        for candidate in 0_u8..4 {
            if Rational::from_ratio(i64::from(candidate), 1, budget)? == edge.residue {
                residue = Some(candidate);
                break;
            }
        }
        let residue = residue.ok_or_else(invalid)?;
        let sine_argument = super::reduction::function(
            cas,
            &value.sine,
            &edge.sine_right,
            residue,
            &value.base,
            budget,
        )?;
        let cosine_argument = super::reduction::function(
            cas,
            &value.cosine,
            &edge.cosine_right,
            residue,
            &value.base,
            budget,
        )?;
        if sine_argument != value.original || cosine_argument != value.original {
            return Err(invalid());
        }
    }
    crate::statement::premise_conditions(cas, premises, budget)
}

/// Check and publish a symbolic family from ordered proof handles.
fn publish(
    cas: &mut Cas,
    rule: Primitive,
    context: &Handle,
    conclusion: Statement,
    proofs: &[Handle],
    budget: &mut Budget,
) -> Result<VerifiedWitness, Fault> {
    cas.proof_limits(budget, |cas, budget| {
        cas.transaction(budget, |cas, budget| {
            let mut premises = Vec::new();
            for proof in proofs {
                premises.push(crate::proof_view::application(
                    cas,
                    cas.checked(proof, budget)?,
                    budget,
                )?);
            }
            let draft = ApplicationDraft {
                rule,
                context: context.clone(),
                conclusion,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            };
            let mut checked =
                crate::scoped_check::check_application(cas, &draft, &premises, budget)?;
            checked
                .premises
                .extend(proofs.iter().map(Handle::logical_id));
            let result = cas.publish_scoped(checked, budget)?;
            cas.seal_scoped(&result, budget)
        })
    })
}

impl Cas {
    /// Publish the symbolic half-Pi statement from ordered Integer, Real definedness and original equality proofs.
    /// # Errors
    /// Refuses mismatched frames, expressions, premises or exhausted resources.
    pub fn symbolic_half_pi(
        &mut self,
        value: HalfPiFamily,
        proofs: &[Handle; 3],
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        let context = value.frame.context.clone();
        publish(
            self,
            Primitive::SymbolicHalfPi,
            &context,
            Statement::SymbolicHalfPi(Box::new(value)),
            proofs,
            budget,
        )
    }

    /// Publish paired guarded circular identities from original definedness, symbolic half-Pi,
    /// original sum equality and one checked fixed or covering residue certificate.
    /// # Errors
    /// Refuses changed guards, signs, frame roles, premises or exhausted resources.
    pub fn trig_quadrant_family(
        &mut self,
        rule: Primitive,
        value: QuadrantFamily,
        proofs: &[Handle; 4],
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Fault> {
        if !matches!(
            rule,
            Primitive::TrigQuadrantFixed | Primitive::TrigQuadrantCover | Primitive::TrigPeriodic
        ) {
            return Err(invalid());
        }
        let context = value.frame.context.clone();
        publish(
            self,
            rule,
            &context,
            Statement::TrigQuadrantFamily(Box::new(value)),
            proofs,
            budget,
        )
    }
}

/// Encode the complete symbolic half-Pi family without reusing the concrete tag.
pub(crate) fn encode_half_pi(
    value: &HalfPiFamily,
    out: &mut crate::encoding::Encoder<'_>,
    write: &mut impl FnMut(&Handle, &mut crate::encoding::Encoder<'_>) -> Result<(), Fault>,
) -> Result<(), Fault> {
    out.byte(35)?;
    crate::integer_wire::write_frame(&value.frame, out, write)?;
    write(&value.u, out)?;
    write(&value.k, out)
}

/// Encode every guard and paired result in source order.
pub(crate) fn encode_quadrant(
    value: &QuadrantFamily,
    out: &mut crate::encoding::Encoder<'_>,
    write: &mut impl FnMut(&Handle, &mut crate::encoding::Encoder<'_>) -> Result<(), Fault>,
) -> Result<(), Fault> {
    out.byte(36)?;
    crate::integer_wire::write_frame(&value.frame, out, write)?;
    for role in [
        &value.original,
        &value.base,
        &value.shift,
        &value.k,
        &value.sine,
        &value.cosine,
    ] {
        write(role, out)?;
    }
    out.count(value.edges.len())?;
    for edge in &value.edges {
        write(&edge.guard, out)?;
        out.number(&edge.residue)?;
        write(&edge.sine_right, out)?;
        write(&edge.cosine_right, out)?;
    }
    Ok(())
}

/// Decode syntax; only the registered checker supplies theorem authority.
pub(crate) fn decode_half_pi(
    reader: &mut crate::wire_read::Reader<'_, '_>,
    records: &[crate::wire_decode::Decoded],
) -> Result<HalfPiFamily, Fault> {
    Ok(HalfPiFamily {
        frame: crate::integer_wire::read_frame(reader, records)?,
        u: crate::wire_decode::object(reader, records)?,
        k: crate::wire_decode::object(reader, records)?,
    })
}

/// Decode a bounded guarded quadrant inventory for subsequent independent replay.
pub(crate) fn decode_quadrant(
    reader: &mut crate::wire_read::Reader<'_, '_>,
    records: &[crate::wire_decode::Decoded],
) -> Result<QuadrantFamily, Fault> {
    let frame = crate::integer_wire::read_frame(reader, records)?;
    let original = crate::wire_decode::object(reader, records)?;
    let base = crate::wire_decode::object(reader, records)?;
    let shift = crate::wire_decode::object(reader, records)?;
    let k = crate::wire_decode::object(reader, records)?;
    let sine = crate::wire_decode::object(reader, records)?;
    let cosine = crate::wire_decode::object(reader, records)?;
    let count = reader.count(BudgetKind::RegionNodes, 1, 12)?;
    let mut edges = Vec::new();
    edges
        .try_reserve(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        edges.push(QuadrantEdge {
            guard: crate::wire_decode::object(reader, records)?,
            residue: reader.rational()?,
            sine_right: crate::wire_decode::object(reader, records)?,
            cosine_right: crate::wire_decode::object(reader, records)?,
        });
    }
    Ok(QuadrantFamily {
        frame,
        original,
        base,
        shift,
        k,
        sine,
        cosine,
        edges,
    })
}
