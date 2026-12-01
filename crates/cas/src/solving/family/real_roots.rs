// SPDX-License-Identifier: AGPL-3.0-only
//! Base-local positive square witnesses support the two Real-parameter quadratic strata.

mod transport;

use super::invalid;
use crate::budget::Budget;
use crate::error::Fault;
use crate::graph::{Cas, Draft, Handle, LogicalId, Reference};
use crate::model::{Operator, PredicateKind};
use crate::ordered_scratch::Visited;
use crate::proof_model::{ApplicationDraft, Certificate, Statement};
use crate::solving::coefficients::{
    arithmetic::Engine, model::Element, proof::fault, storage::vector,
};
use crate::solving::radicals::construction::{Construction, admit};
use crate::solving::real::construction::Frame;
use crate::solving::towers::{dense::Dense, materialize};
use crate::solving::{
    CoefficientDomainData, SolveCertificate, SolveDraft, SolveSchema, SolveStatement,
    StatementRootExistence,
};

/// An untrusted sign proposal retains the original Real guard and base stratum.
struct Base {
    /// Base-only exact coefficient algebra.
    domain: Handle,
    /// Original Real base stratum.
    stratum: Handle,
    /// Original positively oriented Real subject.
    guard: Handle,
    /// Whether a multiplicative derivation replaces a single declared hypothesis.
    derived: bool,
    /// Constant coefficient of the positive-square relation.
    constant: Element,
    /// Whether the Complex witness uses the imaginary unit.
    imaginary: bool,
}

/// Remove only unused fibre slots from an explicitly Real base polynomial.
fn project(
    cas: &Cas,
    value: &Element,
    target: &Handle,
    width: usize,
    budget: &mut Budget,
) -> Result<Option<Element>, Fault> {
    use crate::solving::coefficients::{
        fraction::Fraction,
        model::Value,
        polynomial::{Polynomial, Term},
    };
    let Value::Fraction(fraction) = &value.value else {
        return Ok(None);
    };
    let mut pair = Vec::new();
    for original in [&fraction.numerator, &fraction.denominator] {
        let mut terms = vector(original.terms.len(), budget)?;
        for term in &original.terms {
            if term
                .powers
                .get(width..)
                .ok_or_else(invalid)?
                .iter()
                .any(|power| *power != 0)
            {
                return Ok(None);
            }
            terms.push(Term {
                powers: term.powers.get(..width).ok_or_else(invalid)?.to_vec(),
                coefficient: term.coefficient.copy(budget)?,
            });
        }
        pair.push(Polynomial::new(width, original.ground, terms, budget)?);
    }
    let [numerator, denominator] = pair.as_slice() else {
        return Err(invalid());
    };
    let engine = Engine {
        state: &cas.state,
        domain: target,
    };
    Ok(Some(engine.element(Value::Fraction(Fraction::new(
        numerator,
        denominator,
        budget,
    )?))))
}

/// Match an existing positive base guard to either orientation of the actual radicand.
fn declared(
    cas: &Cas,
    stratum: &Handle,
    radicand: &Element,
    budget: &mut Budget,
) -> Result<Option<(Handle, bool)>, Fault> {
    declared_with_expansion(cas, stratum, radicand, budget, |_| {})
}

/// Observe first regional expansions in a declared-guard lookup.
fn declared_with_expansion(
    cas: &Cas,
    stratum: &Handle,
    radicand: &Element,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<Option<(Handle, bool)>, Fault> {
    let engine = Engine {
        state: &cas.state,
        domain: &radicand.domain,
    };
    let opposite = engine
        .neg(radicand, budget)
        .map_err(|error| fault(&error))?;
    let mut pending =
        crate::ordered_scratch::seed_pending(stratum.logical_id(), budget, super::AT)?;
    let mut seen = Visited::<LogicalId>::new(1);
    while let Some(id) = pending.pop() {
        if !seen.mark(id, &pending, budget, super::AT)? {
            continue;
        }
        expanded(id);
        budget.work(1, super::AT)?;
        match &cas.state.region(id, budget)?.expression {
            crate::domain_model::RegionExpr::GuardTrue { base, predicate } => {
                let (kind, arguments) =
                    crate::solving::elementary::evidence::predicate(cas, *predicate, budget)?;
                if let (PredicateKind::Positive, [subject]) = (kind, arguments) {
                    let retained = seen.retained_bytes::<LogicalId>(super::AT)?;
                    let value = budget.with_retained_payload(retained, super::AT, |budget| {
                        crate::solving::solve_search::read::expression(
                            cas, &engine, *subject, "", stratum, budget,
                        )
                        .map_err(|error| fault(&error))
                    })?;
                    if let [value] = value.coefficients.as_slice() {
                        if budget.with_retained_payload(retained, super::AT, |budget| {
                            engine
                                .formal_equal(value, radicand, budget)
                                .map_err(|error| fault(&error))
                        })? {
                            return Ok(Some((cas.handle(*subject), false)));
                        }
                        if budget.with_retained_payload(retained, super::AT, |budget| {
                            engine
                                .formal_equal(value, &opposite, budget)
                                .map_err(|error| fault(&error))
                        })? {
                            return Ok(Some((cas.handle(*subject), true)));
                        }
                    }
                }
                seen.reserve_pending(&mut pending, 1, budget, super::AT)?;
                pending.push(*base);
            }
            crate::domain_model::RegionExpr::Meet(members) => {
                seen.reserve_pending(&mut pending, members.len(), budget, super::AT)?;
                pending.extend(members);
            }
            _ => {}
        }
    }
    Ok(None)
}

/// Retain direct guard matches, then propose only the strict multiplicative fragment.
fn guard(
    cas: &mut Cas,
    stratum: &Handle,
    radicand: &Element,
    budget: &mut Budget,
) -> Result<Option<(Handle, bool, bool)>, Fault> {
    if let Some((subject, imaginary)) = declared(cas, stratum, radicand, budget)? {
        let derived = cas.state.expression(subject.logical_id(), budget)?.operator == Operator::Div;
        return Ok(Some((subject, imaginary, derived)));
    }
    transport::guard(cas, stratum, radicand, budget)
}

/// Only a monic quadratic with zero linear term and a proved base orientation qualifies.
fn candidate(
    cas: &mut Cas,
    construction: &Construction,
    source: &Dense,
    budget: &mut Budget,
) -> Result<Option<Base>, Fault> {
    let [constant, linear, leading] = source.coefficients.as_slice() else {
        return Ok(None);
    };
    let engine = Engine {
        state: &cas.state,
        domain: &source.domain,
    };
    if !engine
        .formal_zero(linear, budget)
        .map_err(|error| fault(&error))?
        || !engine
            .formal_equal(
                leading,
                &engine
                    .constant(true, budget)
                    .map_err(|error| fault(&error))?,
                budget,
            )
            .map_err(|error| fault(&error))?
    {
        return Ok(None);
    }
    let over = cas
        .state
        .region(construction.region.logical_id(), budget)?
        .lies_over
        .clone()
        .ok_or_else(invalid)?;
    let family = super::mapping::family_data(&cas.state, &cas.handle(over.family), budget)?;
    let base = super::mapping::base_data(&cas.state, &family.base, budget)?;
    let coordinates = base.coordinates.clone();
    let width = crate::solving::graph::coordinates(&cas.state, coordinates.logical_id(), budget)?
        .coordinates
        .len();
    let CoefficientDomainData::Fraction { base: ground, .. } =
        crate::solving::coefficients::storage::domain(&cas.state, &source.domain, budget)?
    else {
        return Ok(None);
    };
    if !matches!(
        crate::solving::coefficients::storage::domain(&cas.state, ground, budget)?,
        CoefficientDomainData::Rational
    ) {
        return Ok(None);
    }
    let ground = ground.clone();
    let domain = materialize::admit(
        cas,
        SolveDraft::CoefficientDomain(CoefficientDomainData::Fraction {
            base: Reference::Existing(ground),
            coordinates: Reference::Existing(coordinates),
        }),
        budget,
    )?;
    let Some(mut constant) = project(cas, constant, &domain, width, budget)? else {
        return Ok(None);
    };
    let engine = Engine {
        state: &cas.state,
        domain: &domain,
    };
    let radicand = engine
        .neg(&constant, budget)
        .map_err(|error| fault(&error))?;
    let stratum = cas.handle(over.stratum);
    let Some((mut guard, imaginary, derived)) = guard(cas, &stratum, &radicand, budget)? else {
        return Ok(None);
    };
    if imaginary {
        let engine = Engine {
            state: &cas.state,
            domain: &domain,
        };
        constant = engine
            .neg(&constant, budget)
            .map_err(|error| fault(&error))?;
    }
    if derived {
        (constant, guard) = transport::inverse_square(cas, &stratum, &constant, budget)?;
    }
    Ok(Some(Base {
        domain,
        stratum,
        guard,
        derived,
        constant,
        imaginary,
    }))
}

/// Explicit equality transports the original positive guard to the exact square-root radicand.
fn sign(
    cas: &mut Cas,
    frame: &mut Frame,
    base: &Base,
    map: &Handle,
    budget: &mut Budget,
) -> Result<(), Fault> {
    use crate::solving::{CertificateRealSign, RealSignConclusion, RealSignRule, RealSignStep};
    if base.derived {
        return transport::sign(cas, frame, &base.guard, &base.constant, map, budget);
    }
    let constant = frame.literal(cas, &base.constant, map, budget)?;
    let subject = frame.expression(cas, Operator::Neg, &[constant], false, budget)?;
    let equality = equality(cas, frame, &base.guard, &subject, &base.domain, budget)?;
    let predicate = admit(
        cas,
        &Draft::Condition {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            kind: PredicateKind::Positive,
            arguments: vec![Reference::Existing(subject.clone())],
        },
        budget,
    )?;
    let region = frame.region.clone();
    frame.append(
        crate::rule::Primitive::Solve(SolveSchema::RealSign),
        Statement::PredicateFact {
            predicate,
            region: region.clone(),
        },
        Certificate::Solve(Box::new(SolveCertificate::RealSign(CertificateRealSign {
            subject: subject.clone(),
            region,
            root: 1,
            steps: vec![
                RealSignStep {
                    rule: RealSignRule::Hypothesis,
                    subject: base.guard.clone(),
                    conclusion: RealSignConclusion::Positive,
                    arguments: Vec::new(),
                    premises: Vec::new(),
                    exponent: 0,
                },
                RealSignStep {
                    rule: RealSignRule::Identity,
                    subject,
                    conclusion: RealSignConclusion::Positive,
                    arguments: vec![0],
                    premises: vec![equality],
                    exponent: 0,
                },
            ],
        }))),
        budget,
    )?;
    Ok(())
}

/// The Real proof is built entirely over S before its existence is pulled back to T.
fn witness(
    cas: &mut Cas,
    construction: &mut Construction,
    base: &Base,
    budget: &mut Budget,
) -> Result<Handle, Fault> {
    let context = admit(
        cas,
        &Draft::Context(crate::domain_model::ContextDraft::Root {
            header: Reference::Existing(construction.header.clone()),
            admissible: Reference::Existing(base.stratum.clone()),
            assumptions: Vec::new(),
        }),
        budget,
    )?;
    let mut frame = Frame {
        inner: Construction {
            header: construction.header.clone(),
            context,
            region: base.stratum.clone(),
            steps: std::mem::take(&mut construction.steps),
        },
    };
    let images = crate::solving::real::render::images(cas, &frame, &base.domain, budget)
        .map_err(|error| fault(&error))?;
    let map = frame.mapping(cas, &base.domain, &images, budget)?;
    sign(cas, &mut frame, base, &map, budget)?;
    let sign_source = base
        .derived
        .then_some(frame.inner.steps.len().saturating_sub(1));
    let engine = Engine {
        state: &cas.state,
        domain: &base.domain,
    };
    let coefficients = vec![
        engine
            .copy(&base.constant, budget)
            .map_err(|error| fault(&error))?,
        engine
            .constant(false, budget)
            .map_err(|error| fault(&error))?,
        engine
            .constant(true, budget)
            .map_err(|error| fault(&error))?,
    ];
    let polynomial = Dense::new(&engine, coefficients, budget).map_err(|error| fault(&error))?;
    let (selection, root) = frame.named(cas, &polynomial, &map, 2, budget)?;
    construction.steps = frame.inner.steps;
    let source = u32::try_from(
        construction
            .steps
            .len()
            .checked_sub(1)
            .ok_or_else(invalid)?,
    )
    .map_err(|_| invalid())?;
    let lifted = super::recipes::pullback(cas, &construction.region, budget)?;
    let subset = u32::try_from(construction.steps.len()).map_err(|_| invalid())?;
    construction.steps.push(ApplicationDraft {
        rule: crate::rule::Primitive::RegionConstruct,
        context: construction.context.clone(),
        conclusion: Statement::Subset {
            subset: construction.region.clone(),
            superset: lifted,
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::None,
    });
    if let Some(source) = sign_source {
        transport::lift_sign(construction, source, subset, budget)?;
    }
    construction.steps.push(ApplicationDraft {
        rule: crate::rule::Primitive::ContextWeaken,
        context: construction.context.clone(),
        conclusion: Statement::Solve(Box::new(SolveStatement::RootExistence(
            StatementRootExistence {
                relation: selection,
                region: construction.region.clone(),
            },
        ))),
        premises: vec![source, subset],
        substitutions: Vec::new(),
        certificate: Certificate::None,
    });
    Ok(root)
}

/// The original Complex relation is inhabited by the explicitly placed Real witness.
pub(crate) fn choose(
    cas: &mut Cas,
    construction: &mut Construction,
    source: &Dense,
    target: &Handle,
    budget: &mut Budget,
) -> Result<Option<(Handle, Handle)>, Fault> {
    let Some(base) = candidate(cas, construction, source, budget)? else {
        return Ok(None);
    };
    let mut real = witness(cas, construction, &base, budget)?;
    if base.derived {
        real = transport::inverse_root(cas, &base.stratum, &real, budget)?;
    }
    let compatibility = if base.derived {
        transport::compatibility(construction, budget)?
    } else {
        Vec::new()
    };
    super::root_selection::include(
        cas,
        construction,
        target,
        &real,
        base.imaginary,
        compatibility,
        budget,
    )
    .map(Some)
}

/// Existing Real identity replay compares declaration expressions with their exact base interpretation.
fn equality(
    cas: &mut Cas,
    frame: &mut Frame,
    left: &Handle,
    right: &Handle,
    domain: &Handle,
    budget: &mut Budget,
) -> Result<u32, Fault> {
    use crate::solving::{CertificateRealSign, RealSignConclusion, RealSignRule, RealSignStep};
    let unit = frame.unit(cas, domain, budget)?;
    let difference = frame.expression(
        cas,
        Operator::Sub,
        &[left.clone(), right.clone()],
        false,
        budget,
    )?;
    let region = frame.region.clone();
    frame.append(
        crate::rule::Primitive::Solve(SolveSchema::RealSign),
        Statement::Equality {
            left: left.clone(),
            right: right.clone(),
            domain: region.clone(),
            domain_contract: crate::proof_model::DomainContract::DefinedAndEqual,
        },
        Certificate::Solve(Box::new(SolveCertificate::RealSign(CertificateRealSign {
            subject: difference.clone(),
            region,
            root: 0,
            steps: vec![RealSignStep {
                rule: RealSignRule::Identity,
                subject: difference,
                conclusion: RealSignConclusion::Zero,
                arguments: Vec::new(),
                premises: vec![unit],
                exponent: 0,
            }],
        }))),
        budget,
    )
}

#[cfg(test)]
mod tests;
