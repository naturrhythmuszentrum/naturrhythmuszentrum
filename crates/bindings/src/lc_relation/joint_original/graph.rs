// SPDX-License-Identifier: AGPL-3.0-only
//! Child-before-parent syntax for the complete original timing question.

use super::{LcJointOriginalError, OriginalCoordinate, OriginalOccurrence};
use crate::Budget;
use nrz_cas::{
    Cas, Handle, Rational, Reference,
    domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr},
    enclosure::{
        UnionQuestion,
        lc_affine_fibre::{TimingRequest, TimingSourceKind},
    },
    limits::Limits,
    syntax::{
        AtomicSort, Branch, Constant, Declaration, Draft, Environment, ExpressionDraft, Field,
        Operator, PredicateKind, Sort,
    },
};

/// Closed Real value sort.
const fn real() -> Sort {
    Sort::Value(AtomicSort::Scalar(Field::Real))
}
/// Closed Integer value sort.
const fn integer() -> Sort {
    Sort::Value(AtomicSort::Integer)
}
/// Closed Boolean value sort.
const fn boolean() -> Sort {
    Sort::Value(AtomicSort::Boolean)
}

/// One ordered syntax batch before atomic admission.
struct Builder {
    /// Child-before-parent draft records.
    drafts: Vec<Draft>,
}

/// Admitted graph and all independent source-position references.
pub(super) struct Elaborated {
    /// Receiving store.
    pub(super) cas: Cas,
    /// Complete original question.
    pub(super) question: UnionQuestion,
    /// Original source-to-variable positions.
    pub(super) coordinates: Vec<OriginalCoordinate>,
    /// Original source-to-constraint positions.
    pub(super) occurrences: Vec<OriginalOccurrence>,
    /// Checked finite turn-domain authority.
    pub(super) timing_receipt: nrz_cas::enclosure::lc_affine_fibre::Receipt,
}

impl Builder {
    /// Append one record and return its local reference.
    fn push(&mut self, draft: Draft) -> Result<u32, LcJointOriginalError> {
        let index =
            u32::try_from(self.drafts.len()).map_err(|_| LcJointOriginalError::Unsupported)?;
        self.drafts.push(draft);
        Ok(index)
    }

    /// Append one closed expression with earlier local operands.
    fn node(
        &mut self,
        operator: Operator,
        operands: &[u32],
        sort: Sort,
    ) -> Result<u32, LcJointOriginalError> {
        self.push(Draft::Expression(ExpressionDraft {
            space: None,
            operator,
            sort,
            header: Reference::Local(0),
            scope: Vec::new(),
            binding: None,
            operands: operands.iter().copied().map(Reference::Local).collect(),
        }))
    }

    /// Append one exact rational literal in the chosen numeric sort.
    fn rational(&mut self, value: Rational, sort: Sort) -> Result<u32, LcJointOriginalError> {
        self.node(Operator::Rational(value), &[], sort)
    }

    /// Append one Boolean expression.
    fn predicate(
        &mut self,
        kind: PredicateKind,
        operands: &[u32],
    ) -> Result<u32, LcJointOriginalError> {
        self.node(Operator::Predicate(kind), operands, boolean())
    }

    /// Keep each supplied endpoint as its own constraint occurrence.
    fn bound(
        &mut self,
        variable: u32,
        pair: &[Rational; 2],
    ) -> Result<[u32; 2], LcJointOriginalError> {
        let low = self.rational(pair[0].clone(), real())?;
        let high = self.rational(pair[1].clone(), real())?;
        let lower = self.node(Operator::Sub, &[variable, low], real())?;
        let upper = self.node(Operator::Sub, &[high, variable], real())?;
        let p = self.predicate(PredicateKind::NonNegative, &[lower])?;
        let q = self.predicate(PredicateKind::NonNegative, &[upper])?;
        Ok([p, q])
    }
}

/// Construct the exact question and its positional source maps in one fresh store.
#[expect(
    clippy::many_single_char_names,
    reason = "the affine timing formula uses a, t, k and r as mathematical coordinates"
)]
#[expect(
    clippy::too_many_lines,
    reason = "one ordered pass constructs and admits the complete original question"
)]
pub(super) fn elaborate(
    timing: &TimingRequest,
    _reference: &Rational,
    budget: &mut Budget,
) -> Result<Elaborated, LcJointOriginalError> {
    let n = timing.observations.len();
    let mut names = vec![("a".to_owned(), real()), ("alpha".to_owned(), real())];
    for i in 0..n {
        names.push((format!("t_{i}"), real()));
        names.push((format!("k_{i}"), integer()));
    }
    names.push(("r".to_owned(), real()));
    let declarations = names
        .iter()
        .map(|(name, sort)| Declaration {
            key: name.clone(),
            display_name: name.clone(),
            sort: sort.clone(),
        })
        .collect();
    let mut builder = Builder { drafts: Vec::new() };
    builder.push(Draft::Header(HeaderDraft::Core(Environment {
        field: Field::Real,
        branch: Branch::StrictReal,
        declarations,
    })))?;
    builder.push(Draft::Region(RegionDraft {
        header: Reference::Local(0),
        scope: Vec::new(),
        ambient: AmbientDomain::Assignments,
        expression: RegionExpr::Ambient,
    }))?;
    let mut variables = Vec::new();
    for (name, sort) in &names[..names.len() - 1] {
        variables.push(builder.node(Operator::Free(name.clone()), &[], sort.clone())?);
    }
    let a = variables[0];
    let alpha = variables[1];
    let r = builder.node(Operator::Free("r".to_owned()), &[], real())?;
    let mut constraints = vec![builder.predicate(PredicateKind::Positive, &[a])?];
    let mut coordinates = Vec::new();
    let mut occurrences = Vec::new();
    let pi = builder.node(Operator::Constant(Constant::Pi), &[], real())?;
    let two = builder.rational(Rational::from_ratio(2, 1, budget)?, real())?;
    let two_pi = builder.node(Operator::Mul, &[two, pi], real())?;
    let mut phase_expressions = Vec::new();
    for i in 0..n {
        let t = variables[2 + 2 * i];
        let k = variables[3 + 2 * i];
        let real_k = builder.node(Operator::IntegerEmbed, &[k], real())?;
        let turn = builder.node(Operator::Mul, &[two_pi, real_k], real())?;
        let at = builder.node(Operator::Mul, &[a, t], real())?;
        let angle = builder.node(Operator::Add, &[alpha, at], real())?;
        phase_expressions.push(builder.node(Operator::Sub, &[angle, turn], real())?);
    }
    for (source, slot) in timing.source_order.iter().enumerate() {
        let (variable, coordinate, pair) = match slot.kind {
            TimingSourceKind::Rate => (a, 0, timing.rate_declarations.get(slot.declaration)),
            TimingSourceKind::Initial => {
                (alpha, 1, timing.initial_declarations.get(slot.declaration))
            }
            TimingSourceKind::Time(i) => (
                variables[2 + 2 * i],
                2 + 2 * i,
                timing
                    .observations
                    .get(i)
                    .and_then(|row| row.time_declarations.get(slot.declaration)),
            ),
            TimingSourceKind::Phase(i) => (
                *phase_expressions
                    .get(i)
                    .ok_or(LcJointOriginalError::Unsupported)?,
                2 + 2 * i,
                timing
                    .observations
                    .get(i)
                    .and_then(|row| row.phase_declarations.get(slot.declaration)),
            ),
        };
        let pair = pair.ok_or(LcJointOriginalError::Unsupported)?;
        let [lower, upper] = builder.bound(variable, pair)?;
        let position = constraints.len();
        constraints.extend([lower, upper]);
        coordinates.push(OriginalCoordinate {
            source,
            variable: coordinate,
        });
        occurrences.push(OriginalOccurrence {
            source,
            lower: position,
            upper: position + 1,
            version: timing.source_versions[source],
        });
    }
    let mut domain = 1;
    for (i, row) in timing.observations.iter().enumerate() {
        let k = variables[3 + 2 * i];
        let low = builder.rational(
            Rational::from_ratio(row.lift_domain[0], 1, budget)?,
            integer(),
        )?;
        let end = row.lift_domain[1]
            .checked_add(1)
            .ok_or(LcJointOriginalError::Unsupported)?;
        let high = builder.rational(Rational::from_ratio(end, 1, budget)?, integer())?;
        let range = builder.predicate(PredicateKind::IntegerRange, &[k, low, high])?;
        constraints.push(range);
        domain = builder.push(Draft::Region(RegionDraft {
            header: Reference::Local(0),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Local(domain),
                predicate: Reference::Local(range),
            },
        }))?;
    }
    let context = builder.push(Draft::Context(ContextDraft::Root {
        header: Reference::Local(0),
        admissible: Reference::Local(domain),
        assumptions: Vec::new(),
    }))?;
    let ar = builder.node(Operator::Mul, &[a, r], real())?;
    let query = builder.node(Operator::Add, &[alpha, ar], real())?;
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let timing_receipt = cas.construct_lc_affine_timing(timing, budget)?;
    let handles = budget.with_retained_payload(
        timing_receipt.retained_payload_bytes(),
        super::storage::AT,
        |budget| {
            cas.admit(&builder.drafts, budget)
                .map_err(LcJointOriginalError::from)
        },
    )?;
    let get = |i: u32| -> Result<Handle, LcJointOriginalError> {
        handles
            .get(i as usize)
            .cloned()
            .ok_or(LcJointOriginalError::Unsupported)
    };
    let variables = variables
        .into_iter()
        .map(get)
        .collect::<Result<Vec<_>, _>>()?;
    let constraints = constraints
        .into_iter()
        .map(get)
        .collect::<Result<Vec<_>, _>>()?;
    let question = UnionQuestion {
        context: get(context)?,
        variables,
        predicates: constraints.clone(),
        constraints,
        denominators: vec![get(a)?],
        queries: vec![get(query)?],
        solve_problem: None,
        solve_domain: None,
    };
    Ok(Elaborated {
        cas,
        question,
        coordinates,
        occurrences,
        timing_receipt,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    const OBSERVATION: usize = 0;
    use nrz_cas::enclosure::{
        BridgeProposal, UnionBridgeClaim, UnionBridgeCoordinates, UnionBridgeObservation,
        lc_affine_fibre::{PiAffine, TimingObservation, TimingSourceSlot},
        lc_future_ray::{FutureRayBranch, FutureRayForm, FutureRayRequest, FutureRaySource},
    };
    use nrz_cas::pi_bounds::PiBoundCertificate;

    fn budget() -> Result<Budget, nrz_cas::Fault> {
        Budget::new(Limits::blind_cubic())
    }

    fn rational(value: &str) -> Result<Rational, nrz_cas::Fault> {
        Rational::parse(value, &mut budget()?)
    }

    fn term(
        cas: &mut Cas,
        header: &Handle,
        operator: Operator,
        operands: &[Handle],
        sort: Sort,
    ) -> Result<Handle, nrz_cas::Fault> {
        Ok(cas
            .admit(
                &[Draft::Expression(ExpressionDraft {
                    space: None,
                    operator,
                    sort,
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    binding: None,
                    operands: operands.iter().cloned().map(Reference::Existing).collect(),
                })],
                &mut budget()?,
            )?
            .remove(0))
    }

    /// The generated root is accepted by the public bridge preparation route.
    /// ´test:unit:lc-joint-original-union-root´
    #[expect(
        clippy::too_many_lines,
        reason = "the bridge claim must name every independent source position"
    )]
    #[test]
    fn prepared_future_union_root() -> Result<(), Box<dyn std::error::Error>> {
        let rate = [Rational::one(), rational("2")?];
        let initial = [Rational::zero(), Rational::one()];
        let time = [Rational::zero(), Rational::zero()];
        let phase = [Rational::zero(), Rational::one()];
        let timing = TimingRequest {
            epoch: "bridge epoch".into(),
            nominal: vec![Rational::zero()],
            source_order: vec![
                TimingSourceSlot {
                    kind: TimingSourceKind::Rate,
                    declaration: 0,
                },
                TimingSourceSlot {
                    kind: TimingSourceKind::Initial,
                    declaration: 0,
                },
                TimingSourceSlot {
                    kind: TimingSourceKind::Time(OBSERVATION),
                    declaration: 0,
                },
                TimingSourceSlot {
                    kind: TimingSourceKind::Phase(OBSERVATION),
                    declaration: 0,
                },
            ],
            rate: rate.clone(),
            initial: initial.clone(),
            source_versions: vec![1; 4],
            rate_declarations: vec![rate],
            initial_declarations: vec![initial],
            observations: vec![TimingObservation {
                time: time.clone(),
                phase: phase.clone(),
                time_declarations: vec![time],
                phase_declarations: vec![phase],
                lift: 0,
                lift_domain: [0, 0],
            }],
            pi: PiBoundCertificate {
                version: 1,
                terms: [2, 1],
                sums: [rational("74/375")?, rational("1/239")?],
                lower: rational("31/10")?,
                upper: rational("22/7")?,
            },
            revision: 1,
        };
        let reference = Rational::one();
        let Elaborated {
            mut cas,
            question,
            timing_receipt,
            ..
        } = elaborate(&timing, &reference, &mut budget()?)?;
        let certificate = timing_receipt.certificate(&cas, &mut budget()?)?;
        let source = FutureRayRequest {
            form: FutureRayForm::Plain,
            reference: reference.clone(),
            safe_reference: PiAffine::rational(reference.clone()),
            narrowed: false,
            epoch: timing.epoch.clone(),
            branches: vec![FutureRayBranch {
                id: 0,
                shift: 0,
                source: FutureRaySource::Timing(timing, certificate),
            }],
        };
        let ray = cas.construct_lc_future_ray(&source, &mut budget()?)?;
        let checked = cas.retain_checked_future_ray(ray, &question.context, &mut budget()?)?;
        let declarations = ["a", "alpha", "t_0", "k_0", "r"]
            .into_iter()
            .map(|name| Declaration {
                key: name.into(),
                display_name: name.into(),
                sort: if name == "k_0" { integer() } else { real() },
            })
            .collect();
        let header = cas
            .admit(
                &[Draft::Header(HeaderDraft::Core(Environment {
                    field: Field::Real,
                    branch: Branch::StrictReal,
                    declarations,
                }))],
                &mut budget()?,
            )?
            .remove(0);
        let future = term(&mut cas, &header, Operator::Free("r".into()), &[], real())?;
        let zero = term(
            &mut cas,
            &header,
            Operator::Rational(Rational::zero()),
            &[],
            integer(),
        )?;
        let equal = term(
            &mut cas,
            &header,
            Operator::Predicate(PredicateKind::Equal),
            &[question.variables[3].clone(), zero],
            boolean(),
        )?;
        let ambient = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                })],
                &mut budget()?,
            )?
            .remove(0);
        let domain = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(ambient),
                        predicate: Reference::Existing(question.constraints[9].clone()),
                    },
                })],
                &mut budget()?,
            )?
            .remove(0);
        let cell = cas
            .admit(
                &[Draft::Region(RegionDraft {
                    header: Reference::Existing(header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(domain),
                        predicate: Reference::Existing(equal),
                    },
                })],
                &mut budget()?,
            )?
            .remove(0);
        let claim = UnionBridgeClaim {
            cell,
            future_time: future,
            coordinates: UnionBridgeCoordinates {
                rate: question.variables[0].clone(),
                initial: question.variables[1].clone(),
                clock: None,
                offset: None,
                observations: vec![UnionBridgeObservation {
                    time: Some(question.variables[2].clone()),
                    error: None,
                    turn: question.variables[3].clone(),
                }],
            },
            roles: vec![0, 1, 2, 3],
            occurrences: vec![[1, 2], [3, 4], [5, 6], [7, 8], [u32::MAX, 9]],
            leaf_guards: vec![[4, 0]],
            restrictions: Vec::new(),
            branch: [0, 0],
            start: PiAffine::rational(reference),
            direction: 0,
        };
        let proposal = BridgeProposal {
            question: &question,
            sources: &source,
            child: &checked,
            claim: &claim,
            local: &[],
            root: &[],
        };
        cas.prepare_lc_future_union_bridge(&proposal, &mut budget()?)?;
        Ok(())
    }
}
