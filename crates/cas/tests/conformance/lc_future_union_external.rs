// SPDX-License-Identifier: AGPL-3.0-only
//! Independent client construction of a clipped two-child future union.

use crate::testing::common::TestResult;
use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::lc_affine_fibre::{
    PiAffine, TimingObservation, TimingRequest, TimingSourceKind, TimingSourceSlot,
};
use nrz_cas::enclosure::lc_future_ray::{
    FutureRayBranch, FutureRayForm, FutureRayRequest, FutureRaySource,
};
use nrz_cas::enclosure::{
    BridgeLinearOrder, BridgeLink, BridgePath, BridgePremise, BridgeProposal, BridgeStep,
    BridgeTurn, ExpectedUnionRequest, SelectorPartition, StagedBridgeProofProposal,
    StagedBridgeScale, StagedSelectorLevel, StagedSelectorTree, StagedUnionConstructionRequest,
    UnionBridgeClaim, UnionBridgeCoordinates, UnionBridgeEvidence, UnionConstructionRequest,
    UnionCoverEdge, UnionCoverForm, UnionCoverNode, UnionInitialRestriction, UnionQuestion,
    UnionRootBranchBinding, UnionVerdictRequest,
};
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::pi_bounds::PiBoundCertificate;
use nrz_cas::proof::{ApplicationDraft, Certificate, Primitive, Statement, VerifiedWitness};
use nrz_cas::syntax::{
    AtomicSort, Constant, Declaration, Draft, Environment, ExpressionDraft, Field, Operator,
    PredicateKind, Sort,
};
use nrz_cas::{Cas, Fault, Handle, Location, Rational, Reference};

use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};
use tracing::field::{Field as TraceField, Visit};
use tracing::span::{Attributes, Id, Record};
use tracing::subscriber::Interest;
use tracing::{Event, Metadata, Subscriber};

struct Fields(BTreeMap<String, String>);
impl Visit for Fields {
    fn record_debug(&mut self, field: &TraceField, value: &dyn std::fmt::Debug) {
        self.0.insert(field.name().to_owned(), format!("{value:?}"));
    }
}
struct Recorder(Arc<Mutex<Vec<BTreeMap<String, String>>>>);
impl Subscriber for Recorder {
    fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
        if self.enabled(metadata) {
            Interest::sometimes()
        } else {
            Interest::never()
        }
    }
    fn enabled(&self, metadata: &Metadata<'_>) -> bool {
        metadata.target() == "nrz::work" && metadata.name() == "nrz.layout"
    }
    fn new_span(&self, _: &Attributes<'_>) -> Id {
        Id::from_u64(1)
    }
    fn record(&self, _: &Id, _: &Record<'_>) {}
    fn record_follows_from(&self, _: &Id, _: &Id) {}
    fn event(&self, event: &Event<'_>) {
        let mut fields = Fields(BTreeMap::new());
        event.record(&mut fields);
        self.0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(fields.0);
    }
    fn enter(&self, _: &Id) {}
    fn exit(&self, _: &Id) {}
}
fn budget() -> Result<Budget, Fault> {
    Budget::new(Limits::blind_cubic())
}

fn admit(cas: &mut Cas, draft: Draft) -> TestResult<Handle> {
    Ok(cas.admit(&[draft], &mut budget()?)?.remove(0))
}

const fn real() -> Sort {
    Sort::Value(AtomicSort::Scalar(Field::Real))
}

fn term(
    cas: &mut Cas,
    header: &Handle,
    sort: Sort,
    operator: Operator,
    operands: &[Handle],
) -> TestResult<Handle> {
    admit(
        cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort,
            operator,
            binding: None,
            operands: operands.iter().cloned().map(Reference::Existing).collect(),
        }),
    )
}

fn binary(
    cas: &mut Cas,
    header: &Handle,
    op: Operator,
    left: &Handle,
    right: &Handle,
) -> TestResult<Handle> {
    term(cas, header, real(), op, &[left.clone(), right.clone()])
}

fn scalar(cas: &mut Cas, header: &Handle, value: Rational) -> TestResult<Handle> {
    term(cas, header, real(), Operator::Rational(value), &[])
}

fn predicate(
    cas: &mut Cas,
    header: &Handle,
    kind: PredicateKind,
    operand: &Handle,
) -> TestResult<Handle> {
    term(
        cas,
        header,
        Sort::Value(AtomicSort::Boolean),
        Operator::Predicate(kind),
        std::slice::from_ref(operand),
    )
}

fn q(n: i64, d: u64) -> TestResult<Rational> {
    Ok(Rational::from_ratio(n, d, &mut budget()?)?)
}

fn pi() -> TestResult<PiBoundCertificate> {
    Ok(PiBoundCertificate {
        version: 1,
        terms: [3, 2],
        sums: [
            q(74, 375)?.add(&q(1, 15_625)?, &mut budget()?)?,
            q(1, 239)?.sub(&q(1, 40_955_757)?, &mut budget()?)?,
        ],
        lower: q(3141, 1000)?,
        upper: q(3142, 1000)?,
    })
}

const OBSERVATION: usize = 0;

fn timing() -> TestResult<TimingRequest> {
    let rate = [Rational::one(), q(2, 1)?];
    let initial = [Rational::zero(), Rational::one()];
    let time = [Rational::zero(), Rational::zero()];
    let phase = [Rational::zero(), Rational::one()];
    Ok(TimingRequest {
        epoch: "future epoch".into(),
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
        pi: pi()?,
        revision: 1,
    })
}

#[derive(Clone)]
struct Coordinates {
    rate: Handle,
    initial: Handle,
    time: Handle,
    turn: Handle,
}

#[derive(Clone)]
struct Occurrence {
    lower: Handle,
    upper: Handle,
}

struct Fibre {
    variables: Vec<Handle>,
    occurrences: Vec<Occurrence>,
    rate_positive: Handle,
    future_phase: Handle,
}

fn interval(
    cas: &mut Cas,
    header: &Handle,
    value: &Handle,
    bounds: &[Rational; 2],
) -> TestResult<Occurrence> {
    let lower = scalar(cas, header, bounds[0].clone())?;
    let upper = scalar(cas, header, bounds[1].clone())?;
    let above = binary(cas, header, Operator::Sub, value, &lower)?;
    let below = binary(cas, header, Operator::Sub, &upper, value)?;
    Ok(Occurrence {
        lower: predicate(cas, header, PredicateKind::NonNegative, &above)?,
        upper: predicate(cas, header, PredicateKind::NonNegative, &below)?,
    })
}

fn elaborate(
    cas: &mut Cas,
    header: &Handle,
    source: &TimingRequest,
    coords: &Coordinates,
    future: &Handle,
) -> TestResult<Fibre> {
    let rate_positive = predicate(cas, header, PredicateKind::Positive, &coords.rate)?;
    let future_product = binary(cas, header, Operator::Mul, &coords.rate, future)?;
    let future_phase = binary(cas, header, Operator::Add, &coords.initial, &future_product)?;
    let rate_time = binary(cas, header, Operator::Mul, &coords.rate, &coords.time)?;
    let physical = binary(cas, header, Operator::Add, &coords.initial, &rate_time)?;
    let two = scalar(cas, header, q(2, 1)?)?;
    let pi_value = term(cas, header, real(), Operator::Constant(Constant::Pi), &[])?;
    let tau = binary(cas, header, Operator::Mul, &two, &pi_value)?;
    let turn_real = term(
        cas,
        header,
        real(),
        Operator::IntegerEmbed,
        std::slice::from_ref(&coords.turn),
    )?;
    let shift = binary(cas, header, Operator::Mul, &tau, &turn_real)?;
    let phase = binary(cas, header, Operator::Sub, &physical, &shift)?;
    let mut occurrences = Vec::new();
    for slot in &source.source_order {
        let (value, bounds) = match slot.kind {
            TimingSourceKind::Rate => (&coords.rate, &source.rate_declarations[slot.declaration]),
            TimingSourceKind::Initial => (
                &coords.initial,
                &source.initial_declarations[slot.declaration],
            ),
            TimingSourceKind::Time(OBSERVATION) => (
                &coords.time,
                &source.observations[0].time_declarations[slot.declaration],
            ),
            TimingSourceKind::Phase(OBSERVATION) => (
                &phase,
                &source.observations[0].phase_declarations[slot.declaration],
            ),
            _ => return Err("unsupported timing slot".into()),
        };
        occurrences.push(interval(cas, header, value, bounds)?);
    }
    let lift = q(source.observations[0].lift, 1)?;
    let lower = q(source.observations[0].lift_domain[0], 1)?;
    let upper = q(source.observations[0].lift_domain[1] + 1, 1)?;
    let literal = term(
        cas,
        header,
        Sort::Value(AtomicSort::Integer),
        Operator::Rational(lift),
        &[],
    )?;
    let low = term(
        cas,
        header,
        Sort::Value(AtomicSort::Integer),
        Operator::Rational(lower),
        &[],
    )?;
    let high = term(
        cas,
        header,
        Sort::Value(AtomicSort::Integer),
        Operator::Rational(upper),
        &[],
    )?;
    let equal = term(
        cas,
        header,
        Sort::Value(AtomicSort::Boolean),
        Operator::Predicate(PredicateKind::Equal),
        &[coords.turn.clone(), literal],
    )?;
    let range = term(
        cas,
        header,
        Sort::Value(AtomicSort::Boolean),
        Operator::Predicate(PredicateKind::IntegerRange),
        &[coords.turn.clone(), low, high],
    )?;
    occurrences.push(Occurrence {
        lower: equal,
        upper: range,
    });
    Ok(Fibre {
        variables: vec![
            coords.rate.clone(),
            coords.initial.clone(),
            coords.time.clone(),
            coords.turn.clone(),
        ],
        occurrences,
        rate_positive,
        future_phase,
    })
}

fn source_request(cas: &Cas) -> TestResult<FutureRayRequest> {
    let source = timing()?;
    let certificate = cas
        .construct_lc_affine_timing(&source, &mut budget()?)?
        .certificate(cas, &mut budget()?)?;
    Ok(FutureRayRequest {
        form: FutureRayForm::Plain,
        reference: Rational::one(),
        safe_reference: PiAffine::rational(Rational::one()),
        narrowed: false,
        epoch: source.epoch.clone(),
        branches: vec![FutureRayBranch {
            id: 0,
            shift: 0,
            source: FutureRaySource::Timing(source, certificate),
        }],
    })
}

struct PreparedUnion {
    header: Handle,
    base: Handle,
    range: Handle,
    equalities: Vec<Handle>,
    secondary: Option<(Handle, Handle, Vec<Handle>)>,
    expected: ExpectedUnionRequest,
    children: Vec<Handle>,
    checked_children: Vec<nrz_cas::enclosure::CheckedFutureRay>,
    bridge_paths: Vec<BridgePath>,
    bridges: Vec<nrz_cas::enclosure::ProducedBridge>,
    lifts: Vec<Handle>,
    bindings: Vec<Vec<u8>>,
    cover: Vec<UnionCoverNode>,
    authorities: Vec<VerifiedWitness>,
    selectors: Vec<VerifiedWitness>,
}

fn proof(
    cas: &mut Cas,
    context: &Handle,
    conclusion: Statement,
    certificate: Certificate,
) -> TestResult<VerifiedWitness> {
    Ok(cas.check_proof(
        context,
        &[ApplicationDraft {
            rule: if matches!(&conclusion, Statement::Subset { .. }) {
                Primitive::RegionConstruct
            } else {
                Primitive::RegionDecide
            },
            context: context.clone(),
            conclusion,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate,
        }],
        &mut budget()?,
    )?)
}

fn publish_bridge(
    cas: &mut Cas,
    proposal: &BridgeProposal<'_>,
    work: u64,
    staged: u64,
    output: u64,
) -> TestResult<nrz_cas::enclosure::ProducedBridge> {
    let prior = nrz_cas::Location::new("prior external bridge");
    for (kind, limits) in [
        (
            nrz_cas::limits::BudgetKind::Work,
            Limits {
                work: work - 1,
                ..Limits::blind_cubic()
            },
        ),
        (
            nrz_cas::limits::BudgetKind::StagedPayloadBytes,
            Limits {
                staged_payload_bytes: staged - 1,
                ..Limits::blind_cubic()
            },
        ),
        (
            nrz_cas::limits::BudgetKind::OutputBytes,
            Limits {
                output_bytes: output - 1,
                ..Limits::blind_cubic()
            },
        ),
    ] {
        let mut short = Budget::new(limits)?;
        short.work(17, prior)?;
        let Err(fault) = cas.construct_lc_future_union_bridge(proposal, &mut short) else {
            return Err(format!("one-below bridge {kind:?}").into());
        };
        assert!(
            matches!(fault.kind, nrz_cas::FaultKind::Exhausted { budget, .. } if budget == kind)
        );
        assert!(short.usage().work >= 17);
    }
    let mut exact = Budget::new(Limits {
        work,
        staged_payload_bytes: staged,
        output_bytes: output,
        ..Limits::blind_cubic()
    })?;
    exact.work(17, prior)?;
    let produced = cas.construct_lc_future_union_bridge(proposal, &mut exact)?;
    assert_eq!(exact.usage().work, work);
    assert_ne!(produced.transcript(), []);
    let mut repeat = budget()?;
    repeat.work(17, prior)?;
    let repeated = cas.construct_lc_future_union_bridge(proposal, &mut repeat)?;
    assert_eq!(repeated.judgment(), produced.judgment());
    Ok(produced)
}

fn prepare_union(cas: &mut Cas) -> TestResult<PreparedUnion> {
    prepare_union_with_selectors(cas, false, false, false)
}

#[expect(
    clippy::too_many_lines,
    reason = "source-frame fixture keeps both selector forms aligned"
)]
fn prepare_union_with_selectors(
    cas: &mut Cas,
    two_selectors: bool,
    fixed_rate: bool,
    zero_width: bool,
) -> TestResult<PreparedUnion> {
    let mut environment = Environment::default();
    for name in ["a", "alpha", "d", "s", "t", "delta", "k", "r", "z"]
        .into_iter()
        .filter(|name| two_selectors || *name != "z")
    {
        environment.declarations.push(Declaration {
            key: name.into(),
            display_name: name.into(),
            sort: if name == "k" || name == "z" {
                Sort::Value(AtomicSort::Integer)
            } else {
                real()
            },
        });
    }
    let header = admit(cas, Draft::Header(HeaderDraft::Core(environment)))?;
    let rate = term(cas, &header, real(), Operator::Free("a".into()), &[])?;
    let initial = term(cas, &header, real(), Operator::Free("alpha".into()), &[])?;
    let time = term(cas, &header, real(), Operator::Free("t".into()), &[])?;
    let turn = term(
        cas,
        &header,
        Sort::Value(AtomicSort::Integer),
        Operator::Free("k".into()),
        &[],
    )?;
    let future = term(cas, &header, real(), Operator::Free("r".into()), &[])?;
    let second_selector = two_selectors
        .then(|| {
            term(
                cas,
                &header,
                Sort::Value(AtomicSort::Integer),
                Operator::Free("z".into()),
                &[],
            )
        })
        .transpose()?;
    let coords = Coordinates {
        rate,
        initial,
        time,
        turn,
    };
    let mut root_request = source_request(cas)?;
    let reference = q(33, 10)?;
    root_request.reference = reference.clone();
    root_request.safe_reference = PiAffine::rational(reference.clone());
    let FutureRaySource::Timing(root_source, _) = &mut root_request.branches[0].source else {
        return Err("timing source".into());
    };
    let rate_bounds = if fixed_rate {
        [Rational::one(), Rational::one()]
    } else {
        [Rational::one(), q(2, 1)?]
    };
    let initial_bounds = [Rational::zero(), q(6, 1)?];
    let time_bounds = [Rational::one(), Rational::one()];
    let phase_bounds = if zero_width {
        [q(-2, 1)?, Rational::one()]
    } else {
        [q(-2, 1)?, q(2, 1)?]
    };
    root_source.nominal = vec![Rational::one()];
    root_source.rate.clone_from(&rate_bounds);
    root_source.rate_declarations = vec![rate_bounds];
    root_source.initial.clone_from(&initial_bounds);
    root_source.initial_declarations = vec![initial_bounds];
    root_source.observations[0].time.clone_from(&time_bounds);
    root_source.observations[0].time_declarations = vec![time_bounds];
    root_source.observations[0].phase.clone_from(&phase_bounds);
    root_source.observations[0].phase_declarations = vec![phase_bounds];
    root_source.pi = pi()?;
    root_source.observations[0].lift_domain = [0, 1];
    let mut sources = root_request.clone();
    sources.branches.clear();
    for index in 0..if two_selectors { 4 } else { 2 } {
        let mut branch = root_request.branches[0].clone();
        branch.id = u64::try_from(index)?;
        let FutureRaySource::Timing(source, _) = &mut branch.source else {
            return Err("timing source".into());
        };
        source.observations[0].lift = (if two_selectors { index / 2 } else { index }).into();
        source.observations[0].lift_domain = [0, 1];
        sources.branches.push(branch);
    }
    let mut fibres = Vec::new();
    for branch in &mut sources.branches {
        let FutureRaySource::Timing(source, certificate) = &mut branch.source else {
            return Err("timing source".into());
        };
        fibres.push(elaborate(cas, &header, source, &coords, &future)?);
        *certificate = cas
            .construct_lc_affine_timing(source, &mut budget()?)?
            .certificate(cas, &mut budget()?)?;
    }
    let turn_index = fibres[0].occurrences.len() - 1;
    let wide_turn = fibres[0].occurrences[turn_index].upper.clone();
    let ambient = admit(
        cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
    )?;
    let domain = admit(
        cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(ambient.clone()),
                predicate: Reference::Existing(wide_turn.clone()),
            },
        }),
    )?;
    let secondary = if let Some(selector) = &second_selector {
        let zero = term(
            cas,
            &header,
            Sort::Value(AtomicSort::Integer),
            Operator::Rational(Rational::zero()),
            &[],
        )?;
        let one = term(
            cas,
            &header,
            Sort::Value(AtomicSort::Integer),
            Operator::Rational(Rational::one()),
            &[],
        )?;
        let two = term(
            cas,
            &header,
            Sort::Value(AtomicSort::Integer),
            Operator::Rational(q(2, 1)?),
            &[],
        )?;
        let range = term(
            cas,
            &header,
            Sort::Value(AtomicSort::Boolean),
            Operator::Predicate(PredicateKind::IntegerRange),
            &[selector.clone(), zero.clone(), two],
        )?;
        let equalities = [zero, one]
            .into_iter()
            .map(|value| {
                term(
                    cas,
                    &header,
                    Sort::Value(AtomicSort::Boolean),
                    Operator::Predicate(PredicateKind::Equal),
                    &[selector.clone(), value],
                )
            })
            .collect::<TestResult<Vec<_>>>()?;
        Some((selector.clone(), range, equalities))
    } else {
        None
    };
    let domain = if let Some((_, range, _)) = &secondary {
        admit(
            cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(domain),
                    predicate: Reference::Existing(range.clone()),
                },
            }),
        )?
    } else {
        domain
    };
    let context = admit(
        cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let first = &fibres[0];
    let mut constraints = vec![first.rate_positive.clone()];
    for occurrence in first.occurrences.iter().take(turn_index) {
        constraints.extend([occurrence.lower.clone(), occurrence.upper.clone()]);
    }
    constraints.push(wide_turn.clone());
    let mut variables = first.variables.clone();
    variables.extend(second_selector.iter().cloned());
    let question = UnionQuestion {
        context: context.clone(),
        variables,
        constraints: constraints.clone(),
        predicates: constraints,
        denominators: vec![coords.rate.clone()],
        queries: vec![first.future_phase.clone()],
        solve_problem: None,
        solve_domain: None,
    };
    let roles: Vec<u32> = (0..first.variables.len())
        .map(u32::try_from)
        .collect::<Result<_, _>>()?;
    let mut positions: Vec<_> = (0..first.occurrences.len())
        .map(|index| Ok([u32::try_from(index * 2 + 1)?, u32::try_from(index * 2 + 2)?]))
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    positions[turn_index] = [u32::MAX, u32::try_from(turn_index * 2 + 1)?];
    let start = PiAffine::rational(reference);
    let mut children = Vec::new();
    let mut child_handles = Vec::new();
    let mut checked_children = Vec::new();
    let mut bridge_paths = Vec::new();
    let mut bridges = Vec::new();
    let mut lifts = Vec::new();
    let mut leaves = Vec::new();
    let mut equalities = Vec::new();
    for (index, fibre) in fibres.iter().enumerate() {
        let turn_value = if two_selectors { index / 2 } else { index };
        let mut child = root_request.clone();
        child.branches[0].id = u64::try_from(index)?;
        let FutureRaySource::Timing(source, certificate) = &mut child.branches[0].source else {
            return Err("timing child".into());
        };
        source.observations[0].lift = i64::try_from(turn_value)?;
        source.observations[0].lift_domain = [i64::try_from(turn_value)?; 2];
        source.initial = if zero_width && turn_value == 0 {
            [Rational::zero(), Rational::zero()]
        } else if turn_value == 0 {
            [Rational::zero(), Rational::one()]
        } else {
            [q(2, 1)?, q(6, 1)?]
        };
        source.initial_declarations = vec![source.initial.clone()];
        *certificate = cas
            .construct_lc_affine_timing(source, &mut budget()?)?
            .certificate(cas, &mut budget()?)?;
        let ray = cas.construct_lc_future_ray(&child, &mut budget()?)?;
        let checked = cas.retain_checked_future_ray(ray, &context, &mut budget()?)?;
        let turn_cell = admit(
            cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(domain.clone()),
                    predicate: Reference::Existing(fibre.occurrences[turn_index].lower.clone()),
                },
            }),
        )?;
        let leaf = if let Some((_, _, equalities)) = &secondary {
            admit(
                cas,
                Draft::Region(RegionDraft {
                    header: Reference::Existing(header.clone()),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: Reference::Existing(turn_cell),
                        predicate: Reference::Existing(equalities[index % 2].clone()),
                    },
                }),
            )?
        } else {
            turn_cell
        };
        let claim = UnionBridgeClaim {
            cell: leaf.clone(),
            future_time: future.clone(),
            coordinates: UnionBridgeCoordinates {
                rate: coords.rate.clone(),
                initial: coords.initial.clone(),
                clock: None,
                offset: None,
                observations: vec![nrz_cas::enclosure::UnionBridgeObservation {
                    time: Some(coords.time.clone()),
                    error: None,
                    turn: coords.turn.clone(),
                }],
            },
            roles: roles.clone(),
            occurrences: positions.clone(),
            leaf_guards: vec![[u32::try_from(turn_index)?, u32::from(two_selectors)]],
            restrictions: vec![UnionInitialRestriction {
                source_position: 1,
                source_version: 1,
                initial_role: roles[1],
                declaration: 0,
                root: positions[1],
                child_occurrence: 1,
            }],
            branch: [u32::try_from(index)?, 0],
            start: start.clone(),
            direction: 0,
        };
        let empty = BridgeProposal {
            question: &question,
            sources: &sources,
            child: &checked,
            claim: &claim,
            local: &[],
            root: &[],
        };
        let frame = cas
            .prepare_lc_future_union_bridge(&empty, &mut budget()?)
            .map_err(|fault| -> Box<dyn std::error::Error> {
                format!("bridge frame {index}: {fault:?}").into()
            })?;
        let root = frame.root_domain();
        let ordinal = |predicate: &Handle| -> TestResult<u32> {
            Ok(u32::try_from(
                frame
                    .root_targets()
                    .iter()
                    .position(|item| item == predicate)
                    .ok_or("guard ordinal")?,
            )?)
        };
        let phase = if turn_value == 0 {
            &fibre.occurrences[3].upper
        } else {
            &fibre.occurrences[3].lower
        };
        let time_bound = if turn_value == 0 {
            &fibre.occurrences[2].lower
        } else {
            &fibre.occurrences[2].upper
        };
        let rate_bound = if turn_value == 0 {
            &fibre.occurrences[0].lower
        } else {
            &fibre.occurrences[0].upper
        };
        let child_endpoint = if turn_value == 0 {
            &frame.child_occurrences()[1][1]
        } else {
            &frame.child_occurrences()[1][0]
        };
        let turn_equality = &fibre.occurrences[turn_index].lower;
        let FutureRaySource::Timing(child_source, _) = &child.branches[0].source else {
            return Err("timing child".into());
        };
        let unscaled = |predicate: &Handle| -> TestResult<BridgePremise> {
            Ok(BridgePremise {
                predicate: predicate.clone(),
                ordinal: ordinal(predicate)?,
                multiplier: Rational::one(),
                scaled: None,
            })
        };
        let staged_path = |premises: Vec<BridgePremise>| -> TestResult<Vec<BridgePath>> {
            Ok(vec![BridgePath {
                source: if turn_value == 0 { 4 } else { 3 },
                links: vec![BridgeLink {
                    source: phase.clone(),
                    target: child_endpoint.clone(),
                    domain: root.clone(),
                    step: BridgeStep::LinearOrder(Box::new(BridgeLinearOrder {
                        rate: coords.rate.clone(),
                        coordinates: frame.child_coordinates().to_vec(),
                        turn: Some(BridgeTurn {
                            coordinate: coords.turn.clone(),
                            literal: q(i64::try_from(turn_value)?, 1)?,
                            equality: turn_equality.clone(),
                            ordinal: ordinal(turn_equality)?,
                        }),
                        premises,
                        pi: Some(child_source.pi.clone()),
                    })),
                }],
            }])
        };
        let scale = StagedBridgeScale {
            path: 0,
            link: 0,
            premise: 1,
            time_bound: time_bound.clone(),
            rate: coords.rate.clone(),
        };
        // Omitting the rate bound refuses only after the scale is admitted.
        let before = cas.counts();
        assert!(
            cas.construct_staged_lc_future_union_bridge(
                StagedBridgeProofProposal {
                    bridge: empty,
                    root: staged_path(vec![unscaled(phase)?, unscaled(time_bound)?])?,
                    frame: &frame,
                    scales: std::slice::from_ref(&scale),
                    wrapper_output_bytes: 0,
                },
                &mut budget()?,
            )
            .is_err()
        );
        assert_eq!(cas.counts(), before);
        let proof_context = admit(
            cas,
            Draft::Context(ContextDraft::Root {
                header: Reference::Existing(header.clone()),
                admissible: Reference::Existing(root.clone()),
                assumptions: Vec::new(),
            }),
        )?;
        let rate_proof = cas.check_proof(
            &proof_context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: proof_context.clone(),
                conclusion: Statement::Constructor {
                    region: frame.positive_region().clone(),
                    law: nrz_cas::proof::ConstructorLaw::Membership,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?;
        let time_one = scalar(cas, &header, Rational::one())?;
        let left = if turn_value == 0 {
            coords.time.clone()
        } else {
            time_one.clone()
        };
        let right = if turn_value == 0 {
            time_one
        } else {
            coords.time.clone()
        };
        let scaled_left = binary(cas, &header, Operator::Mul, &coords.rate, &left)?;
        let scaled_right = binary(cas, &header, Operator::Mul, &coords.rate, &right)?;
        let scaled_diff = binary(cas, &header, Operator::Sub, &scaled_left, &scaled_right)?;
        let scaled_time = predicate(cas, &header, PredicateKind::NonNegative, &scaled_diff)?;
        let premises = vec![
            BridgePremise {
                predicate: phase.clone(),
                ordinal: ordinal(phase)?,
                multiplier: Rational::one(),
                scaled: None,
            },
            BridgePremise {
                predicate: time_bound.clone(),
                ordinal: ordinal(time_bound)?,
                multiplier: Rational::one(),
                scaled: Some((scaled_time, rate_proof)),
            },
            BridgePremise {
                predicate: rate_bound.clone(),
                ordinal: ordinal(rate_bound)?,
                multiplier: Rational::one(),
                scaled: None,
            },
        ];
        let path = BridgePath {
            source: if turn_value == 0 { 4 } else { 3 },
            links: vec![BridgeLink {
                source: phase.clone(),
                target: child_endpoint.clone(),
                domain: root.clone(),
                step: BridgeStep::LinearOrder(Box::new(BridgeLinearOrder {
                    rate: coords.rate.clone(),
                    coordinates: frame.child_coordinates().to_vec(),
                    turn: Some(BridgeTurn {
                        coordinate: coords.turn.clone(),
                        literal: q(i64::try_from(turn_value)?, 1)?,
                        equality: turn_equality.clone(),
                        ordinal: ordinal(turn_equality)?,
                    }),
                    premises,
                    pi: Some(child_source.pi.clone()),
                })),
            }],
        };
        let proposal = BridgeProposal {
            root: std::slice::from_ref(&path),
            ..empty
        };
        let (forward_work, forward_staged, forward_output) = if turn_value == 0 {
            (894_367, 98_470, 41_147)
        } else {
            (931_742, 169_135, 108_843)
        };
        let forward = if two_selectors || fixed_rate {
            cas.construct_lc_future_union_bridge(&proposal, &mut budget()?)
                .map_err(|fault| -> Box<dyn std::error::Error> {
                    format!("bridge proof {index}: {fault:?}").into()
                })?
        } else {
            publish_bridge(cas, &proposal, forward_work, forward_staged, forward_output)?
        };
        if !two_selectors && !fixed_rate {
            let staged = cas.construct_staged_lc_future_union_bridge(
                StagedBridgeProofProposal {
                    bridge: empty,
                    root: staged_path(vec![
                        unscaled(phase)?,
                        unscaled(time_bound)?,
                        unscaled(rate_bound)?,
                    ])?,
                    frame: &frame,
                    scales: std::slice::from_ref(&scale),
                    wrapper_output_bytes: 0,
                },
                &mut budget()?,
            )?;
            assert_eq!(staged.judgment(), forward.judgment());
            assert_eq!(staged.transcript(), forward.transcript());
        }
        bridges.push(forward);
        bridge_paths.push(path.clone());
        checked_children.push(checked.clone());
        if !two_selectors {
            let nonzero = predicate(cas, &header, PredicateKind::NonZero, &coords.rate)?;
            let source: Vec<_> = std::iter::once(fibre.rate_positive.clone())
                .chain(
                    fibre
                        .occurrences
                        .iter()
                        .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
                )
                .chain(std::iter::once(nonzero))
                .collect();
            let root_endpoint = if turn_value == 0 {
                &fibre.occurrences[1].upper
            } else {
                &fibre.occurrences[1].lower
            };
            let child_ordinal = u32::try_from(
                frame
                    .child_targets()
                    .iter()
                    .position(|item| item == child_endpoint)
                    .ok_or("child endpoint guard")?,
            )?;
            let lifting_paths: Vec<_> = frame
                .root_targets()
                .iter()
                .map(|target| {
                    if target == root_endpoint {
                        Ok(BridgePath {
                            source: path.source,
                            links: vec![BridgeLink {
                                source: child_endpoint.clone(),
                                target: target.clone(),
                                domain: frame.child_domain().clone(),
                                step: BridgeStep::LinearOrder(Box::new(BridgeLinearOrder {
                                    rate: coords.rate.clone(),
                                    coordinates: frame.child_coordinates().to_vec(),
                                    turn: None,
                                    premises: vec![BridgePremise {
                                        predicate: child_endpoint.clone(),
                                        ordinal: child_ordinal,
                                        multiplier: Rational::one(),
                                        scaled: None,
                                    }],
                                    pi: None,
                                })),
                            }],
                        })
                    } else if target
                        == &question.constraints[usize::try_from(positions[turn_index][1])?]
                    {
                        Ok(BridgePath {
                            source: 0,
                            links: Vec::new(),
                        })
                    } else {
                        Ok(BridgePath {
                            source: u32::try_from(
                                source
                                    .iter()
                                    .position(|item| item == target)
                                    .ok_or("root target in child source")?,
                            )?,
                            links: Vec::new(),
                        })
                    }
                })
                .collect::<TestResult<Vec<_>>>()?;
            let mut lifting_claim = claim.clone();
            lifting_claim.direction = 1;
            let lifting_proposal = BridgeProposal {
                claim: &lifting_claim,
                root: &lifting_paths,
                ..empty
            };
            let (lifting_work, lifting_staged, lifting_output) = if turn_value == 0 {
                (1_015_031, 110_342, 65_664)
            } else {
                (1_017_245, 215_474, 133_553)
            };
            let lifting = if fixed_rate {
                cas.construct_lc_future_union_bridge(&lifting_proposal, &mut budget()?)?
            } else {
                publish_bridge(
                    cas,
                    &lifting_proposal,
                    lifting_work,
                    lifting_staged,
                    lifting_output,
                )?
            };
            assert_eq!(lifting.claim().direction, 1);
            lifts.push(lifting.judgment().clone());
        }
        children.push(child);
        child_handles.push(checked.handle().clone());
        leaves.push(leaf);
        equalities.push(turn_equality.clone());
    }
    let base_for_tree = ambient.clone();
    let range_for_tree = wide_turn.clone();
    if two_selectors {
        let bindings = sources
            .branches
            .iter()
            .map(|branch| match &branch.source {
                FutureRaySource::Timing(_, certificate) => {
                    certificate.to_bytes(&mut budget()?).map_err(Into::into)
                }
                _ => Err("timing source".into()),
            })
            .collect::<TestResult<Vec<_>>>()?;
        let (selector, _, _) = secondary.as_ref().ok_or("second selector")?;
        let expected = ExpectedUnionRequest {
            question,
            sources,
            domain,
            rest: None,
            selectors: vec![coords.turn, selector.clone()],
            children,
            bridges: bridges
                .iter()
                .map(|bridge| bridge.claim().clone())
                .collect(),
            values: vec![
                Rational::zero(),
                Rational::zero(),
                Rational::zero(),
                Rational::one(),
                Rational::one(),
                Rational::zero(),
                Rational::one(),
                Rational::one(),
            ],
            branches: vec![[0, 0], [1, 0], [2, 0], [3, 0]],
            start,
        };
        return Ok(PreparedUnion {
            header,
            base: ambient,
            range: wide_turn,
            equalities: vec![equalities[0].clone(), equalities[2].clone()],
            secondary,
            expected,
            children: child_handles,
            checked_children,
            bridge_paths,
            bridges,
            lifts,
            bindings,
            cover: Vec::new(),
            authorities: Vec::new(),
            selectors: Vec::new(),
        });
    }
    let partition = SelectorPartition {
        context: context.clone(),
        base: ambient,
        domain: domain.clone(),
        selector: coords.turn.clone(),
        lower: Rational::zero(),
        upper: Rational::one(),
        cells: leaves.clone(),
    };
    let mut authorities = Vec::new();
    let mut selectors = Vec::new();
    authorities.push(proof(
        cas,
        &context,
        Statement::PredicateFact {
            region: domain.clone(),
            predicate: wide_turn,
        },
        Certificate::SelectorPartition(Box::new(partition.clone())),
    )?);
    authorities.push(proof(
        cas,
        &context,
        Statement::Cover {
            domain: domain.clone(),
            members: leaves.clone(),
        },
        Certificate::SelectorPartition(Box::new(partition.clone())),
    )?);
    for (cell, equality) in leaves.iter().zip(&equalities) {
        authorities.push(proof(
            cas,
            &context,
            Statement::Subset {
                subset: cell.clone(),
                superset: domain.clone(),
            },
            Certificate::None,
        )?);
        selectors.push(proof(
            cas,
            &context,
            Statement::PredicateFact {
                region: cell.clone(),
                predicate: equality.clone(),
            },
            Certificate::SelectorPartition(Box::new(partition.clone())),
        )?);
    }
    let cover = vec![
        UnionCoverNode {
            domain: domain.clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: UnionCoverForm::IntegerCells {
                binder: coords.turn.clone(),
                lower: Rational::zero(),
                upper: Rational::one(),
                bounds: 0,
                cover: 1,
                edges: vec![
                    UnionCoverEdge {
                        cell: leaves[0].clone(),
                        target: 1,
                        within_parent: Some(2),
                        into_target: None,
                    },
                    UnionCoverEdge {
                        cell: leaves[1].clone(),
                        target: 2,
                        within_parent: Some(3),
                        into_target: None,
                    },
                ],
            },
        },
        UnionCoverNode {
            domain: leaves[0].clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: UnionCoverForm::Future { child: 0 },
        },
        UnionCoverNode {
            domain: leaves[1].clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: UnionCoverForm::Future { child: 1 },
        },
    ];
    let bindings = sources
        .branches
        .iter()
        .map(|branch| match &branch.source {
            FutureRaySource::Timing(_, certificate) => {
                certificate.to_bytes(&mut budget()?).map_err(Into::into)
            }
            _ => Err("timing source".into()),
        })
        .collect::<TestResult<Vec<_>>>()?;
    let expected = ExpectedUnionRequest {
        question,
        sources,
        domain,
        rest: None,
        selectors: vec![coords.turn],
        children,
        bridges: bridges
            .iter()
            .map(|bridge| bridge.claim().clone())
            .collect(),
        values: vec![Rational::zero(), Rational::one()],
        branches: vec![[0, 0], [1, 0]],
        start,
    };
    Ok(PreparedUnion {
        header,
        base: base_for_tree,
        range: range_for_tree,
        equalities,
        secondary,
        expected,
        children: child_handles,
        checked_children,
        bridge_paths,
        bridges,
        lifts,
        bindings,
        cover,
        authorities,
        selectors,
    })
}

/// ´test:integration:lc-future-union-external-clipped-build-replay´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "external proof and refusal matrix share one fresh construction"
)]
fn external_clipped_union_constructs_and_replays() -> TestResult {
    let mut sender = Cas::new(Limits::blind_cubic())?;
    let built = prepare_union(&mut sender)?;
    let bindings: Vec<_> = built
        .bindings
        .iter()
        .map(|bytes| UnionRootBranchBinding::Own(bytes))
        .collect();
    let evidence: Vec<_> = built
        .bridges
        .iter()
        .enumerate()
        .map(|(index, bridge)| {
            Ok(UnionBridgeEvidence {
                child: u32::try_from(index)?,
                claim: bridge.claim().clone(),
                transcript: bridge.transcript(),
                paths: bridge.references(),
            })
        })
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    let authority_refs: Vec<_> = built.authorities.iter().collect();
    let selector_refs: Vec<_> = built.selectors.iter().collect();
    let request = UnionConstructionRequest {
        expected: &built.expected,
        children: &built.children,
        root_bindings: &bindings,
        bridges: &evidence,
        cover: &built.cover,
        cover_authorities: &authority_refs,
        selector_facts: &selector_refs,
    };
    let existing_proofs: Vec<_> = authority_refs
        .iter()
        .chain(&selector_refs)
        .copied()
        .collect();
    let cover_positions: Vec<_> = (0..authority_refs.len()).collect();
    let selector_positions: Vec<_> = (authority_refs.len()..existing_proofs.len()).collect();
    let before_staged = sender.counts();
    let staged_refusal = sender.construct_staged_lc_future_union(
        &StagedUnionConstructionRequest {
            expected: &built.expected,
            children: &built.children,
            root_bindings: &bindings,
            bridges: &evidence,
            cover: &built.cover,
            selector_tree: None,
            drafts: &[],
            existing_proofs: &existing_proofs,
            proofs: &[],
            cover_authorities: &cover_positions,
            selector_facts: &selector_positions,
            wrapper_output_bytes: u64::MAX,
        },
        &mut budget()?,
    );
    assert!(matches!(
        staged_refusal,
        Err(Fault {
            kind: nrz_cas::FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::OutputBytes,
                ..
            },
            ..
        })
    ));
    assert_eq!(sender.counts(), before_staged);
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let independent = prepare_union(&mut receiver)?;
    let bridge_proposal = BridgeProposal {
        question: &built.expected.question,
        sources: &built.expected.sources,
        child: &built.checked_children[0],
        claim: built.bridges[0].claim(),
        local: &[],
        root: std::slice::from_ref(&built.bridge_paths[0]),
    };
    assert!(matches!(
        sender.construct_lc_future_union_bridge(
            &BridgeProposal {
                child: &independent.checked_children[0],
                ..bridge_proposal
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::Reference),
            ..
        })
    ));
    let mut foreign_bridge_question = built.expected.question.clone();
    foreign_bridge_question.context = independent.expected.question.context.clone();
    assert!(matches!(
        sender.construct_lc_future_union_bridge(
            &BridgeProposal {
                question: &foreign_bridge_question,
                ..bridge_proposal
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        })
    ));
    let mut foreign_proof_path = built.bridge_paths[0].clone();
    foreign_proof_path.links[0].step = BridgeStep::RegionMeet(independent.authorities[0].clone());
    assert!(matches!(
        sender.construct_lc_future_union_bridge(
            &BridgeProposal {
                root: std::slice::from_ref(&foreign_proof_path),
                ..bridge_proposal
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        })
    ));
    let mut foreign_child = built.children.clone();
    foreign_child[0] = independent.children[0].clone();
    assert!(matches!(
        sender.construct_lc_future_union(
            &UnionConstructionRequest {
                children: &foreign_child,
                ..request
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        })
    ));
    let mut foreign_context = built.expected.clone();
    foreign_context.question.context = independent.expected.question.context.clone();
    assert!(matches!(
        sender.construct_lc_future_union(
            &UnionConstructionRequest {
                expected: &foreign_context,
                ..request
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        })
    ));
    let mut foreign_path = evidence.clone();
    foreign_path[0].paths = independent.bridges[0].references();
    assert!(matches!(
        sender.construct_lc_future_union(
            &UnionConstructionRequest {
                bridges: &foreign_path,
                ..request
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        })
    ));
    let mut foreign_proof = authority_refs.clone();
    foreign_proof[0] = &independent.authorities[0];
    assert!(matches!(
        sender.construct_lc_future_union(
            &UnionConstructionRequest {
                cover_authorities: &foreign_proof,
                ..request
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        })
    ));
    let mut changed_bridge = evidence.clone();
    changed_bridge[0].claim.direction = 1;
    assert!(matches!(
        sender.construct_lc_future_union(
            &UnionConstructionRequest {
                bridges: &changed_bridge,
                ..request
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::UnsupportedCertificate),
            ..
        })
    ));
    let mut changed_cover = built.cover.clone();
    changed_cover[1].domain = built.cover[2].domain.clone();
    assert!(matches!(
        sender.construct_lc_future_union(
            &UnionConstructionRequest {
                cover: &changed_cover,
                ..request
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::UnsupportedCertificate),
            ..
        })
    ));
    let mut work_short = Budget::new(Limits {
        work: 20_225_835,
        ..Limits::blind_cubic()
    })?;
    work_short.work(17, nrz_cas::Location::new("prior external union"))?;
    assert!(matches!(
        sender.construct_lc_future_union(&request, &mut work_short),
        Err(Fault {
            kind: nrz_cas::FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    assert!(work_short.usage().work >= 17);
    for (kind, limits) in [
        (
            nrz_cas::limits::BudgetKind::StagedPayloadBytes,
            Limits {
                staged_payload_bytes: 1_255_408,
                ..Limits::blind_cubic()
            },
        ),
        (
            nrz_cas::limits::BudgetKind::OutputBytes,
            Limits {
                output_bytes: 281_136,
                ..Limits::blind_cubic()
            },
        ),
    ] {
        let mut short = Budget::new(limits)?;
        short.work(17, nrz_cas::Location::new("prior external union"))?;
        let Err(fault) = sender.construct_lc_future_union(&request, &mut short) else {
            return Err(format!("one-below external {kind:?}").into());
        };
        assert!(
            matches!(fault.kind, nrz_cas::FaultKind::Exhausted { budget, .. } if budget == kind)
        );
        assert!(short.usage().work >= 17);
    }
    let mut exact = Budget::new(Limits {
        work: 20_225_836,
        staged_payload_bytes: 1_255_409,
        output_bytes: 281_137,
        ..Limits::blind_cubic()
    })?;
    exact.work(17, nrz_cas::Location::new("prior external union"))?;
    let receipt = sender.construct_lc_future_union(&request, &mut exact)?;
    assert_eq!(exact.usage().work, 20_225_836);
    let start = built.expected.start.clone();
    let end = PiAffine::rational(q(18, 5)?);
    let window = nrz_cas::enclosure::UnionWindowProposal {
        start: start.clone(),
        end: end.clone(),
        wraps: vec![
            nrz_cas::enclosure::UnionWrapRange {
                first: Rational::zero(),
                last: Rational::one(),
            },
            nrz_cas::enclosure::UnionWrapRange {
                first: Rational::one(),
                last: q(2, 1)?,
            },
        ],
        cuts: vec![
            start.clone(),
            PiAffine {
                base: q(-9, 1)?,
                pi: q(4, 1)?,
            },
            end.clone(),
        ],
        max_copies: 4,
    };
    let window_prior = Location::new("prior scoped union window");
    let mut measured_window = budget()?;
    measured_window.work(17, window_prior)?;
    let outer = sender.check_lc_future_union_window(
        &receipt,
        &built.expected,
        &window,
        nrz_cas::enclosure::UnionWindowClaim::OuterFull,
        &mut measured_window,
    )?;
    let window_work = measured_window.usage().work;
    assert_eq!(window_work, 37_443_022);
    for (limit, expected_ok) in [(window_work, true), (window_work - 1, false)] {
        let mut attempt = Budget::new(Limits {
            work: limit,
            ..Limits::blind_cubic()
        })?;
        attempt.work(17, window_prior)?;
        let result = observed_scope(&mut attempt, window_prior, |ledger| {
            sender.check_lc_future_union_window(
                &receipt,
                &built.expected,
                &window,
                nrz_cas::enclosure::UnionWindowClaim::OuterFull,
                ledger,
            )
        })?;
        if expected_ok {
            result?;
            assert_eq!(attempt.usage().work, window_work);
        } else {
            assert!(matches!(
                result,
                Err(Fault {
                    kind: nrz_cas::FaultKind::Exhausted {
                        budget: nrz_cas::limits::BudgetKind::Work,
                        ..
                    },
                    ..
                })
            ));
            assert!(attempt.usage().work >= 17);
        }
    }
    for (kind, exact_bytes) in [
        (nrz_cas::limits::BudgetKind::OutputBytes, 17_321_u64),
        (
            nrz_cas::limits::BudgetKind::StagedPayloadBytes,
            1_468_364_u64,
        ),
    ] {
        for (limit, expected_ok) in [(exact_bytes, true), (exact_bytes - 1, false)] {
            let mut limits = Limits::blind_cubic();
            match kind {
                nrz_cas::limits::BudgetKind::OutputBytes => limits.output_bytes = limit,
                nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                    limits.staged_payload_bytes = limit;
                }
                _ => unreachable!(),
            }
            let mut attempt = Budget::new(limits)?;
            attempt.work(17, window_prior)?;
            let result = observed_scope(&mut attempt, window_prior, |ledger| {
                sender.check_lc_future_union_window(
                    &receipt,
                    &built.expected,
                    &window,
                    nrz_cas::enclosure::UnionWindowClaim::OuterFull,
                    ledger,
                )
            })?;
            if expected_ok {
                result?;
            } else {
                assert!(matches!(
                    result,
                    Err(Fault {
                        kind: nrz_cas::FaultKind::Exhausted { budget, .. },
                        ..
                    }) if budget == kind
                ));
                assert!(attempt.usage().work >= 17);
            }
        }
    }
    assert_eq!(
        outer.conclusion,
        nrz_cas::enclosure::CheckedUnionWindowConclusion::OuterFull
    );
    let growth = nrz_cas::enclosure::UnionGrowthProposal {
        window: window.clone(),
        tail_leaf: 1,
    };
    let prior = Location::new("prior scoped union verdict");
    let mut measured = budget()?;
    measured.work(17, prior)?;
    let ray = sender.check_lc_future_union_growth_ray(
        &receipt,
        &built.expected,
        &growth,
        nrz_cas::enclosure::UnionGrowthClaim::OuterFullRay,
        &mut measured,
    )?;
    let exact_work = measured.usage().work;
    let mut short_work = Budget::new(Limits {
        work: exact_work - 1,
        ..Limits::blind_cubic()
    })?;
    short_work.work(17, prior)?;
    assert!(matches!(
        observed_scope(&mut short_work, prior, |ledger| {
            sender.check_lc_future_union_growth_ray(
                &receipt,
                &built.expected,
                &growth,
                nrz_cas::enclosure::UnionGrowthClaim::OuterFullRay,
                ledger,
            )
        })?,
        Err(Fault {
            kind: nrz_cas::FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::Work,
                ..
            },
            ..
        })
    ));
    assert!(short_work.usage().work >= 17);
    assert_eq!(exact_work, 55_146_064);
    let mut exact_work_budget = Budget::new(Limits {
        work: exact_work,
        ..Limits::blind_cubic()
    })?;
    exact_work_budget.work(17, prior)?;
    sender.check_lc_future_union_growth_ray(
        &receipt,
        &built.expected,
        &growth,
        nrz_cas::enclosure::UnionGrowthClaim::OuterFullRay,
        &mut exact_work_budget,
    )?;
    assert_eq!(exact_work_budget.usage().work, exact_work);
    let mut observed_budget = budget()?;
    observed_budget.work(17, prior)?;
    let growth_events = Arc::new(Mutex::new(Vec::new()));
    let observed_ray =
        tracing::subscriber::with_default(Recorder(Arc::clone(&growth_events)), || {
            tracing::callsite::rebuild_interest_cache();
            sender.check_lc_future_union_growth_ray(
                &receipt,
                &built.expected,
                &growth,
                nrz_cas::enclosure::UnionGrowthClaim::OuterFullRay,
                &mut observed_budget,
            )
        })?;
    assert_eq!(observed_ray, ray);
    assert_eq!(observed_budget.usage().work, exact_work);
    for (kind, exact_bytes) in [
        (nrz_cas::limits::BudgetKind::OutputBytes, 17_321_u64),
        (
            nrz_cas::limits::BudgetKind::StagedPayloadBytes,
            1_468_364_u64,
        ),
    ] {
        for (limit, expected_ok) in [(exact_bytes, true), (exact_bytes - 1, false)] {
            let mut limits = Limits::blind_cubic();
            match kind {
                nrz_cas::limits::BudgetKind::OutputBytes => limits.output_bytes = limit,
                nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                    limits.staged_payload_bytes = limit;
                }
                _ => unreachable!(),
            }
            let mut attempt = Budget::new(limits)?;
            attempt.work(17, prior)?;
            let result = observed_scope(&mut attempt, prior, |ledger| {
                sender.check_lc_future_union_growth_ray(
                    &receipt,
                    &built.expected,
                    &growth,
                    nrz_cas::enclosure::UnionGrowthClaim::OuterFullRay,
                    ledger,
                )
            })?;
            if expected_ok {
                result?;
            } else {
                assert!(matches!(
                    result,
                    Err(Fault {
                        kind: nrz_cas::FaultKind::Exhausted { budget, .. },
                        ..
                    }) if budget == kind
                ));
                assert!(attempt.usage().work >= 17);
            }
        }
    }
    assert_eq!(
        ray.conclusion,
        nrz_cas::enclosure::CheckedUnionRayConclusion::OuterFullRay
    );
    assert_eq!(ray.start, start);
    assert_eq!(ray.join, end);
    let mut changed_expected = built.expected.clone();
    changed_expected.branches.reverse();
    assert!(
        sender
            .check_lc_future_union_window(
                &receipt,
                &changed_expected,
                &window,
                nrz_cas::enclosure::UnionWindowClaim::OuterFull,
                &mut budget()?,
            )
            .is_err()
    );
    let mut short_wrap = window.clone();
    short_wrap.max_copies = 0;
    assert!(
        sender
            .check_lc_future_union_window(
                &receipt,
                &built.expected,
                &short_wrap,
                nrz_cas::enclosure::UnionWindowClaim::OuterFull,
                &mut budget()?,
            )
            .is_err()
    );
    let mut altered_wrap = window.clone();
    altered_wrap.wraps[0].first = q(-1, 1)?;
    assert!(
        sender
            .check_lc_future_union_window(
                &receipt,
                &built.expected,
                &altered_wrap,
                nrz_cas::enclosure::UnionWindowClaim::OuterFull,
                &mut budget()?,
            )
            .is_err()
    );
    assert!(
        sender
            .check_lc_future_union_window(
                &receipt,
                &built.expected,
                &window,
                nrz_cas::enclosure::UnionWindowClaim::PhysicalFull { lifts: &[] },
                &mut budget()?,
            )
            .is_err()
    );
    let mut disabled = budget()?;
    disabled.work(17, Location::new("prior unobserved window"))?;
    let unobserved = sender.check_lc_future_union_window(
        &receipt,
        &built.expected,
        &window,
        nrz_cas::enclosure::UnionWindowClaim::OuterFull,
        &mut disabled,
    )?;
    let mut disabled_refusal = budget()?;
    disabled_refusal.work(17, Location::new("prior unobserved window"))?;
    let refused = sender
        .check_lc_future_union_window(
            &receipt,
            &built.expected,
            &window,
            nrz_cas::enclosure::UnionWindowClaim::PhysicalFull { lifts: &[] },
            &mut disabled_refusal,
        )
        .err()
        .ok_or("missing Lift accepted")?;
    let seen = Arc::new(Mutex::new(Vec::new()));
    let mut enabled = budget()?;
    enabled.work(17, Location::new("prior observed window"))?;
    let mut enabled_refusal = budget()?;
    enabled_refusal.work(17, Location::new("prior observed window"))?;
    let (observed, observed_refusal) =
        tracing::subscriber::with_default(Recorder(Arc::clone(&seen)), || {
            tracing::callsite::rebuild_interest_cache();
            let result = sender.check_lc_future_union_window(
                &receipt,
                &built.expected,
                &window,
                nrz_cas::enclosure::UnionWindowClaim::OuterFull,
                &mut enabled,
            );
            let refusal = sender.check_lc_future_union_window(
                &receipt,
                &built.expected,
                &window,
                nrz_cas::enclosure::UnionWindowClaim::PhysicalFull { lifts: &[] },
                &mut enabled_refusal,
            );
            (result, refusal)
        });
    assert_eq!(unobserved, observed?);
    assert_eq!(
        refused.kind,
        observed_refusal.err().ok_or("Lift accepted")?.kind
    );
    assert_eq!(disabled.usage().work, enabled.usage().work);
    assert_eq!(disabled_refusal.usage().work, enabled_refusal.usage().work);
    let events: Vec<_> = seen
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .iter()
        .filter(|fields| {
            fields
                .get("operation")
                .is_some_and(|value| value.contains("check finite union window"))
        })
        .cloned()
        .collect();
    assert_eq!(events.len(), 2);
    for (fields, outcome) in events.into_iter().zip(["completed", "refused"]) {
        assert_eq!(fields.len(), 10);
        assert!(fields["outcome"].contains(outcome));
        assert!(fields["complete"].contains("true"));
        assert!(fields["loss"].contains("false"));
    }
    assert!(
        sender
            .check_lc_future_union_relative_period(
                &receipt,
                &built.expected,
                &nrz_cas::enclosure::UnionRelativePeriodProposal {
                    fundamental: window,
                    period: PiAffine {
                        base: Rational::zero(),
                        pi: q(2, 1)?,
                    },
                    drift: PiAffine::rational(Rational::one()),
                    windings: vec![Rational::zero(), Rational::one()],
                },
                nrz_cas::enclosure::UnionRelativeClaim::OuterFullRay,
                &mut budget()?,
            )
            .is_err()
    );
    let staged = sender.construct_staged_lc_future_union(
        &StagedUnionConstructionRequest {
            expected: &built.expected,
            children: &built.children,
            root_bindings: &bindings,
            bridges: &evidence,
            cover: &built.cover,
            selector_tree: None,
            drafts: &[],
            existing_proofs: &existing_proofs,
            proofs: &[],
            cover_authorities: &cover_positions,
            selector_facts: &selector_positions,
            wrapper_output_bytes: 0,
        },
        &mut budget()?,
    )?;
    assert_eq!(
        staged.claim(&sender, &mut budget()?)?,
        receipt.claim(&sender, &mut budget()?)?
    );
    let wire = receipt.certificate(&sender, &mut budget()?)?;
    portable_controls(
        &mut sender,
        &receipt,
        &built,
        UnionVerdictRequest::Window(
            &growth.window,
            nrz_cas::enclosure::UnionWindowClaim::OuterFull,
        ),
    )?;
    portable_controls(
        &mut sender,
        &receipt,
        &built,
        UnionVerdictRequest::GrowthRay(&growth, nrz_cas::enclosure::UnionGrowthClaim::OuterFullRay),
    )?;

    let physical = |lifts| {
        UnionVerdictRequest::Window(
            &growth.window,
            nrz_cas::enclosure::UnionWindowClaim::PhysicalFull { lifts },
        )
    };
    let physical_parent = sender.construct_lc_future_union_verdict(
        &receipt,
        &built.expected,
        physical(&built.lifts),
        0,
        &mut budget()?,
    )?;
    let physical_ray = UnionVerdictRequest::GrowthRay(
        &growth,
        nrz_cas::enclosure::UnionGrowthClaim::PhysicalFullRay {
            lifts: &built.lifts,
        },
    );
    let lifted = sender.construct_lc_future_union_verdict(
        &receipt,
        &built.expected,
        physical_ray,
        0,
        &mut budget()?,
    )?;
    let lifted_bytes = sender.export_lc_future_union_verdict(&lifted, &mut budget()?)?;
    receiver.check_lc_future_union_verdict(
        &independent.expected,
        UnionVerdictRequest::GrowthRay(
            &growth,
            nrz_cas::enclosure::UnionGrowthClaim::PhysicalFullRay {
                lifts: &independent.lifts,
            },
        ),
        &lifted_bytes,
        0,
        &mut budget()?,
    )?;
    let physical_bytes = sender.export_lc_future_union_verdict(&physical_parent, &mut budget()?)?;
    let mut reversed = independent.lifts.clone();
    reversed.reverse();
    for wrong in [&reversed[..], &independent.lifts[..1], &built.lifts[..]] {
        assert!(
            receiver
                .check_lc_future_union_verdict(
                    &independent.expected,
                    physical(wrong),
                    &physical_bytes,
                    0,
                    &mut budget()?
                )
                .is_err()
        );
    }
    let mut changed = physical_bytes.clone();
    changed[16 + wire.len() + 4] ^= 1;
    assert!(
        receiver
            .check_lc_future_union_verdict(
                &independent.expected,
                physical(&independent.lifts),
                &changed,
                0,
                &mut budget()?
            )
            .is_err()
    );
    let physical_copy = receiver.check_lc_future_union_verdict(
        &independent.expected,
        physical(&independent.lifts),
        &physical_bytes,
        0,
        &mut budget()?,
    )?;
    assert_eq!(
        receiver.export_lc_future_union_verdict(&physical_copy, &mut budget()?)?,
        physical_bytes
    );
    let imported = receiver.check_lc_future_union(&independent.expected, &wire, &mut budget()?)?;
    assert_eq!(
        imported.claim(&receiver, &mut budget()?)?,
        &independent.expected
    );
    assert_eq!(imported.certificate(&receiver, &mut budget()?)?, wire);
    Ok(())
}

/// A staged selector tree reuses exact leaf regions and rolls back output refusal.
/// ´test:integration:lc-future-union-staged-selector-tree´
#[test]
fn staged_selector_tree_rolls_back_and_replays() -> TestResult {
    let mut sender = Cas::new(Limits::blind_cubic())?;
    let built = prepare_union(&mut sender)?;
    let tree = StagedSelectorTree {
        header: built.header.clone(),
        base: built.base.clone(),
        levels: vec![StagedSelectorLevel {
            selector: built.expected.selectors[0].clone(),
            lower: Rational::zero(),
            upper: Rational::one(),
            range: built.range.clone(),
            equalities: built.equalities.clone(),
        }],
    };
    let bindings: Vec<_> = built
        .bindings
        .iter()
        .map(|bytes| UnionRootBranchBinding::Own(bytes))
        .collect();
    let evidence: Vec<_> = built
        .bridges
        .iter()
        .enumerate()
        .map(|(index, bridge)| {
            Ok(UnionBridgeEvidence {
                child: u32::try_from(index)?,
                claim: bridge.claim().clone(),
                transcript: bridge.transcript(),
                paths: bridge.references(),
            })
        })
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    let before = sender.counts();
    let proposal = StagedUnionConstructionRequest {
        expected: &built.expected,
        children: &built.children,
        root_bindings: &bindings,
        bridges: &evidence,
        cover: &[],
        selector_tree: Some(&tree),
        drafts: &[],
        existing_proofs: &[],
        proofs: &[],
        cover_authorities: &[],
        selector_facts: &[],
        wrapper_output_bytes: u64::MAX,
    };
    assert!(matches!(
        sender.construct_staged_lc_future_union(&proposal, &mut budget()?),
        Err(Fault {
            kind: nrz_cas::FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::OutputBytes,
                ..
            },
            ..
        })
    ));
    assert_eq!(sender.counts(), before);
    let mut exact = budget()?;
    let receipt = sender.construct_staged_lc_future_union(
        &StagedUnionConstructionRequest {
            wrapper_output_bytes: 0,
            ..proposal
        },
        &mut exact,
    )?;
    assert_eq!(exact.usage().work, 20_227_687);
    let wire = receipt.certificate(&sender, &mut budget()?)?;
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let independent = prepare_union(&mut receiver)?;
    let replayed = receiver.check_lc_future_union(&independent.expected, &wire, &mut budget()?)?;
    assert_eq!(
        replayed.claim(&receiver, &mut budget()?)?,
        &independent.expected
    );
    Ok(())
}

/// A four-leaf selector tree constructs and replays checked physical bridges.
/// ´test:integration:lc-future-union-two-selector-physical-replay´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "four-branch construction and replay share one physical fixture"
)]
fn two_selector_physical_union_constructs_and_replays() -> TestResult {
    let mut sender = Cas::new(Limits::blind_cubic())?;
    let built = prepare_union_with_selectors(&mut sender, true, false, false)?;
    let (selector, range, equalities) = built.secondary.as_ref().ok_or("second selector")?;
    let tree = StagedSelectorTree {
        header: built.header.clone(),
        base: built.base.clone(),
        levels: vec![
            StagedSelectorLevel {
                selector: built.expected.selectors[0].clone(),
                lower: Rational::zero(),
                upper: Rational::one(),
                range: built.range.clone(),
                equalities: built.equalities.clone(),
            },
            StagedSelectorLevel {
                selector: selector.clone(),
                lower: Rational::zero(),
                upper: Rational::one(),
                range: range.clone(),
                equalities: equalities.clone(),
            },
        ],
    };
    for (index, bridge) in built.bridges.iter().enumerate() {
        let kcell = admit(
            &mut sender,
            Draft::Region(RegionDraft {
                header: Reference::Existing(built.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(built.expected.domain.clone()),
                    predicate: Reference::Existing(built.equalities[index / 2].clone()),
                },
            }),
        )?;
        let leaf = admit(
            &mut sender,
            Draft::Region(RegionDraft {
                header: Reference::Existing(built.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(kcell),
                    predicate: Reference::Existing(equalities[index % 2].clone()),
                },
            }),
        )?;
        assert_eq!(leaf, bridge.claim().cell);
    }
    let bindings: Vec<_> = built
        .bindings
        .iter()
        .map(|bytes| UnionRootBranchBinding::Own(bytes))
        .collect();
    let evidence: Vec<_> = built
        .bridges
        .iter()
        .enumerate()
        .map(|(index, bridge)| {
            Ok(UnionBridgeEvidence {
                child: u32::try_from(index)?,
                claim: bridge.claim().clone(),
                transcript: bridge.transcript(),
                paths: bridge.references(),
            })
        })
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    let proposal = StagedUnionConstructionRequest {
        expected: &built.expected,
        children: &built.children,
        root_bindings: &bindings,
        bridges: &evidence,
        cover: &[],
        selector_tree: Some(&tree),
        drafts: &[],
        existing_proofs: &[],
        proofs: &[],
        cover_authorities: &[],
        selector_facts: &[],
        wrapper_output_bytes: u64::MAX,
    };
    let before = sender.counts();
    assert!(matches!(
        sender.construct_staged_lc_future_union(&proposal, &mut budget()?),
        Err(Fault {
            kind: nrz_cas::FaultKind::Exhausted {
                budget: nrz_cas::limits::BudgetKind::OutputBytes,
                ..
            },
            ..
        })
    ));
    assert_eq!(sender.counts(), before);
    let mut exact = budget()?;
    let receipt = sender.construct_staged_lc_future_union(
        &StagedUnionConstructionRequest {
            wrapper_output_bytes: 0,
            ..proposal
        },
        &mut exact,
    )?;
    let wire = sender.export_lc_future_union(&receipt, &mut budget()?)?;
    assert_eq!(exact.usage().work, 56_133_626);
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let independent = prepare_union_with_selectors(&mut receiver, true, false, false)?;
    let replayed = receiver.check_lc_future_union(&independent.expected, &wire, &mut budget()?)?;
    assert_eq!(
        replayed.claim(&receiver, &mut budget()?)?,
        &independent.expected
    );
    Ok(())
}

/// Run one isolated four-branch staged attempt with a caller ledger.
fn four_branch_attempt(limits: Limits, mutation: u8) -> TestResult<(Result<(), Fault>, u64)> {
    let mut sender = Cas::new(Limits::blind_cubic())?;
    let mut built = prepare_union_with_selectors(&mut sender, true, false, false)?;
    let (selector, range, equalities) = built.secondary.as_ref().ok_or("second selector")?;
    let mut tree = StagedSelectorTree {
        header: built.header.clone(),
        base: built.base.clone(),
        levels: vec![
            StagedSelectorLevel {
                selector: built.expected.selectors[0].clone(),
                lower: Rational::zero(),
                upper: Rational::one(),
                range: built.range.clone(),
                equalities: built.equalities.clone(),
            },
            StagedSelectorLevel {
                selector: selector.clone(),
                lower: Rational::zero(),
                upper: Rational::one(),
                range: range.clone(),
                equalities: equalities.clone(),
            },
        ],
    };
    match mutation {
        0 => {}
        1 => built.expected.selectors[1] = built.expected.question.variables[0].clone(),
        2 => built.expected.selectors[1] = built.expected.selectors[0].clone(),
        3 => {
            tree.levels[1].equalities.pop();
        }
        4 => {
            tree.levels[1].equalities.swap(0, 1);
        }
        _ => return Err("unknown selector mutation".into()),
    }
    let bindings: Vec<_> = built
        .bindings
        .iter()
        .map(|bytes| UnionRootBranchBinding::Own(bytes))
        .collect();
    let evidence: Vec<_> = built
        .bridges
        .iter()
        .enumerate()
        .map(|(index, bridge)| {
            Ok(UnionBridgeEvidence {
                child: u32::try_from(index)?,
                claim: bridge.claim().clone(),
                transcript: bridge.transcript(),
                paths: bridge.references(),
            })
        })
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    let proposal = StagedUnionConstructionRequest {
        expected: &built.expected,
        children: &built.children,
        root_bindings: &bindings,
        bridges: &evidence,
        cover: &[],
        selector_tree: Some(&tree),
        drafts: &[],
        existing_proofs: &[],
        proofs: &[],
        cover_authorities: &[],
        selector_facts: &[],
        wrapper_output_bytes: 0,
    };
    let before = sender.counts();
    let mut budget = Budget::new(limits)?;
    budget.work(17, Location::new("prior staged union"))?;
    let result = sender.construct_staged_lc_future_union(&proposal, &mut budget);
    if result.is_err() {
        assert_eq!(sender.counts(), before);
    }
    Ok((result.map(|_| ()), budget.usage().work))
}

/// The staged four-branch route has finite exact resource ceilings.
/// ´test:integration:lc-future-union-two-selector-boundaries´
#[test]
fn two_selector_staged_boundaries() -> TestResult {
    let (exact, work) = four_branch_attempt(Limits::blind_cubic(), 0)?;
    exact?;
    assert_eq!(work, 56_133_643);
    for (limits, kind) in [
        (
            Limits {
                work: 56_133_642,
                ..Limits::blind_cubic()
            },
            nrz_cas::limits::BudgetKind::Work,
        ),
        (
            Limits {
                staged_payload_bytes: 2_595_106,
                ..Limits::blind_cubic()
            },
            nrz_cas::limits::BudgetKind::StagedPayloadBytes,
        ),
        (
            Limits {
                output_bytes: 778_273,
                ..Limits::blind_cubic()
            },
            nrz_cas::limits::BudgetKind::OutputBytes,
        ),
    ] {
        let (short, _) = four_branch_attempt(limits, 0)?;
        assert!(matches!(
            short, Err(Fault { kind: nrz_cas::FaultKind::Exhausted {
                budget, ..
            }, .. }) if budget == kind
        ));
    }
    for limits in [
        Limits {
            work: 56_133_643,
            ..Limits::blind_cubic()
        },
        Limits {
            staged_payload_bytes: 2_595_107,
            ..Limits::blind_cubic()
        },
        Limits {
            output_bytes: 778_274,
            ..Limits::blind_cubic()
        },
    ] {
        let (exact, _) = four_branch_attempt(limits, 0)?;
        exact?;
    }
    Ok(())
}

/// Invalid selectors and leaf facts refuse without retaining cover graph state.
/// ´test:integration:lc-future-union-two-selector-refusals´
#[test]
fn two_selector_staged_refusals() -> TestResult {
    for mutation in 1..=4 {
        let (result, spent) = four_branch_attempt(Limits::blind_cubic(), mutation)?;
        assert!(spent > 17);
        assert!(
            matches!(
                result,
                Err(Fault {
                    kind: nrz_cas::FaultKind::Invalid(_),
                    ..
                })
            ),
            "mutation {mutation}: {result:?}"
        );
    }
    Ok(())
}

/// The staged union emits a complete bounded layout record on both outcomes.
/// ´test:integration:lc-future-union-staged-layout-outcomes´
#[test]
fn staged_union_layout_outcomes() -> TestResult {
    let seen = Arc::new(Mutex::new(Vec::new()));
    let disabled = four_branch_attempt(Limits::blind_cubic(), 0)?;
    tracing::subscriber::with_default(Recorder(Arc::clone(&seen)), || -> TestResult {
        tracing::callsite::rebuild_interest_cache();
        for (mutation, success) in [(0, true), (3, false)] {
            let (result, spend) = four_branch_attempt(Limits::blind_cubic(), mutation)?;
            assert_eq!(result.is_ok(), success);
            if success {
                assert!(disabled.0.is_ok());
                assert_eq!(spend, disabled.1);
            }
        }
        Ok(())
    })?;
    {
        let captured = seen
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        for (action, unit) in [
            ("intake", "units"),
            ("reservation", "bytes"),
            ("lookup", "bytes"),
            ("publication", "records"),
        ] {
            assert!(captured.iter().any(|event| {
                event
                    .get("family")
                    .is_some_and(|family| family.contains("cas.future-union-publication"))
                    && event["action"].contains(action)
                    && event["unit"].contains(unit)
                    && event["outcome"].contains("completed")
                    && event["complete"] == "true"
                    && event["loss"] == "false"
            }));
        }
        drop(captured);
    }
    let events: Vec<_> = seen
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        .iter()
        .filter(|fields| {
            fields
                .get("operation")
                .is_some_and(|value| value.contains("construct staged union"))
        })
        .cloned()
        .collect();
    assert_eq!(events.len(), 2);
    for (fields, outcome) in events.into_iter().zip(["completed", "refused"]) {
        assert_eq!(fields.len(), 10);
        for name in [
            "family",
            "operation",
            "tariff_revision",
            "phase",
            "action",
            "count",
            "unit",
            "outcome",
            "complete",
            "loss",
        ] {
            assert!(fields.contains_key(name), "missing {name}");
        }
        for (name, value) in [
            ("family", "cas.future-union"),
            ("operation", "construct staged union"),
            ("tariff_revision", "1"),
            ("phase", "build"),
            ("action", "record-visit"),
            ("unit", "records"),
            ("outcome", outcome),
            ("complete", "true"),
            ("loss", "false"),
        ] {
            assert!(fields[name].contains(value), "{name}: {}", fields[name]);
        }
    }
    Ok(())
}

/// A fixed-rate complete union has a checked recurring outer gap.
/// ´test:integration:lc-future-union-relative-recurring-gap´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "one authenticated source proves the period and its resource neighbours"
)]
fn fixed_rate_union_gap_recurs() -> TestResult {
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let built = prepare_union_with_selectors(&mut cas, false, true, false)?;
    let bindings: Vec<_> = built
        .bindings
        .iter()
        .map(|bytes| UnionRootBranchBinding::Own(bytes))
        .collect();
    let evidence: Vec<_> = built
        .bridges
        .iter()
        .enumerate()
        .map(|(index, bridge)| {
            Ok(UnionBridgeEvidence {
                child: u32::try_from(index)?,
                claim: bridge.claim().clone(),
                transcript: bridge.transcript(),
                paths: bridge.references(),
            })
        })
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    let authority_refs: Vec<_> = built.authorities.iter().collect();
    let selector_refs: Vec<_> = built.selectors.iter().collect();
    let receipt = cas.construct_lc_future_union(
        &UnionConstructionRequest {
            expected: &built.expected,
            children: &built.children,
            root_bindings: &bindings,
            bridges: &evidence,
            cover: &built.cover,
            cover_authorities: &authority_refs,
            selector_facts: &selector_refs,
        },
        &mut budget()?,
    )?;
    assert_eq!(receipt.claim(&cas, &mut budget()?)?, &built.expected);
    let start = built.expected.start.clone();
    let period = PiAffine {
        base: Rational::zero(),
        pi: q(2, 1)?,
    };
    let end = PiAffine {
        base: start.base.clone(),
        pi: q(2, 1)?,
    };
    let fundamental = nrz_cas::enclosure::UnionWindowProposal {
        start: start.clone(),
        end: end.clone(),
        wraps: vec![
            nrz_cas::enclosure::UnionWrapRange {
                first: Rational::zero(),
                last: Rational::one(),
            },
            nrz_cas::enclosure::UnionWrapRange {
                first: Rational::one(),
                last: q(2, 1)?,
            },
        ],
        cuts: vec![
            start,
            PiAffine {
                base: q(-1, 1)?,
                pi: q(2, 1)?,
            },
            PiAffine {
                base: Rational::zero(),
                pi: q(2, 1)?,
            },
            PiAffine {
                base: q(-6, 1)?,
                pi: q(4, 1)?,
            },
            PiAffine {
                base: q(3, 1)?,
                pi: q(2, 1)?,
            },
            end,
        ],
        max_copies: 4,
    };
    let proposal = nrz_cas::enclosure::UnionRelativePeriodProposal {
        fundamental,
        period,
        drift: PiAffine::rational(Rational::one()),
        windings: vec![Rational::zero(), Rational::zero()],
    };
    let prior = Location::new("prior relative union verdict");
    let mut measured = budget()?;
    measured.work(17, prior)?;
    let checked = cas.check_lc_future_union_relative_period(
        &receipt,
        &built.expected,
        &proposal,
        nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
            witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
        },
        &mut measured,
    )?;
    assert_eq!(checked.start, built.expected.start);
    assert_eq!(checked.period, proposal.period);
    assert!(matches!(
        checked.conclusion,
        nrz_cas::enclosure::CheckedRelativeConclusion::InfinitePhysicalHorizon(
            nrz_cas::enclosure::CheckedUnionGap::Singleton { at, phase }
        ) if at == built.expected.start && phase == PiAffine::rational(Rational::zero())
    ));
    let exact_work = measured.usage().work;
    assert_eq!(exact_work, 75_895_276);
    for (limit, expected_ok) in [(exact_work, true), (exact_work - 1, false)] {
        let mut attempt = Budget::new(Limits {
            work: limit,
            ..Limits::blind_cubic()
        })?;
        attempt.work(17, prior)?;
        let result = observed_scope(&mut attempt, prior, |ledger| {
            cas.check_lc_future_union_relative_period(
                &receipt,
                &built.expected,
                &proposal,
                nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
                    witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
                },
                ledger,
            )
        })?;
        if expected_ok {
            result?;
            assert_eq!(attempt.usage().work, exact_work);
        } else {
            assert!(matches!(
                result,
                Err(Fault {
                    kind: nrz_cas::FaultKind::Exhausted {
                        budget: nrz_cas::limits::BudgetKind::Work,
                        ..
                    },
                    ..
                })
            ));
            assert!(attempt.usage().work >= 17);
        }
    }
    for (kind, exact_bytes) in [
        (nrz_cas::limits::BudgetKind::OutputBytes, 16_456_u64),
        (
            nrz_cas::limits::BudgetKind::StagedPayloadBytes,
            1_433_648_u64,
        ),
    ] {
        for (limit, expected_ok) in [(exact_bytes, true), (exact_bytes - 1, false)] {
            let mut limits = Limits::blind_cubic();
            match kind {
                nrz_cas::limits::BudgetKind::OutputBytes => limits.output_bytes = limit,
                nrz_cas::limits::BudgetKind::StagedPayloadBytes => {
                    limits.staged_payload_bytes = limit;
                }
                _ => unreachable!(),
            }
            let mut attempt = Budget::new(limits)?;
            attempt.work(17, prior)?;
            let result = observed_scope(&mut attempt, prior, |ledger| {
                cas.check_lc_future_union_relative_period(
                    &receipt,
                    &built.expected,
                    &proposal,
                    nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
                        witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
                    },
                    ledger,
                )
            })?;
            if expected_ok {
                result?;
            } else {
                assert!(matches!(
                    result,
                    Err(Fault {
                        kind: nrz_cas::FaultKind::Exhausted { budget, .. },
                        ..
                    }) if budget == kind
                ));
                assert!(attempt.usage().work >= 17);
            }
        }
    }
    let mut changed_period = proposal.clone();
    changed_period.period.pi = Rational::one();
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &changed_period,
            nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
                witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
            },
            &mut budget()?,
        )
        .is_err()
    );
    let mut changed_drift = proposal.clone();
    changed_drift.drift = PiAffine::rational(Rational::zero());
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &changed_drift,
            nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
                witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
            },
            &mut budget()?,
        )
        .is_err()
    );
    let mut unresolved_period = proposal.clone();
    unresolved_period.period = PiAffine {
        base: q(-6283, 2000)?,
        pi: Rational::one(),
    };
    assert!(matches!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &unresolved_period,
            nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
                witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
            },
            &mut budget()?,
        ),
        Err(Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::PendingPremise),
            ..
        })
    ));
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &proposal,
            nrz_cas::enclosure::UnionRelativeClaim::OuterFullRay,
            &mut budget()?,
        )
        .is_err()
    );
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &proposal,
            nrz_cas::enclosure::UnionRelativeClaim::PhysicalFullRay { lifts: &[] },
            &mut budget()?,
        )
        .is_err()
    );
    let finite = UnionVerdictRequest::Window(
        &proposal.fundamental,
        nrz_cas::enclosure::UnionWindowClaim::OuterGap {
            witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
        },
    );
    let gap = cas.construct_lc_future_union_verdict(
        &receipt,
        &built.expected,
        finite,
        0,
        &mut budget()?,
    )?;
    let bytes = cas.export_lc_future_union_verdict(&gap, &mut budget()?)?;
    cas.check_lc_future_union_verdict(&built.expected, finite, &bytes, 0, &mut budget()?)?;
    portable_controls(
        &mut cas,
        &receipt,
        &built,
        UnionVerdictRequest::RelativePeriod(
            &proposal,
            nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
                witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
            },
        ),
    )?;
    Ok(())
}

/// A zero-width future branch leaves a recurring circular gap.
/// ´test:integration:lc-future-union-zero-width-recurring-gap´
#[expect(
    clippy::too_many_lines,
    reason = "authenticated source and whole-ray refusals share one fixture"
)]
#[test]
fn zero_width_branch_gap_recurs() -> TestResult {
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let built = prepare_union_with_selectors(&mut cas, false, true, true)?;
    let bindings: Vec<_> = built
        .bindings
        .iter()
        .map(|bytes| UnionRootBranchBinding::Own(bytes))
        .collect();
    let evidence: Vec<_> = built
        .bridges
        .iter()
        .enumerate()
        .map(|(index, bridge)| {
            Ok(UnionBridgeEvidence {
                child: u32::try_from(index)?,
                claim: bridge.claim().clone(),
                transcript: bridge.transcript(),
                paths: bridge.references(),
            })
        })
        .collect::<Result<_, std::num::TryFromIntError>>()?;
    let authority_refs: Vec<_> = built.authorities.iter().collect();
    let selector_refs: Vec<_> = built.selectors.iter().collect();
    let receipt = cas.construct_lc_future_union(
        &UnionConstructionRequest {
            expected: &built.expected,
            children: &built.children,
            root_bindings: &bindings,
            bridges: &evidence,
            cover: &built.cover,
            cover_authorities: &authority_refs,
            selector_facts: &selector_refs,
        },
        &mut budget()?,
    )?;
    let FutureRaySource::Timing(source, _) = &built.expected.children[0].branches[0].source else {
        return Err("timing child".into());
    };
    assert_eq!(source.initial, [Rational::zero(), Rational::zero()]);
    assert_eq!(built.lifts.len(), 2);
    let start = built.expected.start.clone();
    let period = PiAffine {
        base: Rational::zero(),
        pi: q(2, 1)?,
    };
    let end = PiAffine {
        base: start.base.clone(),
        pi: q(2, 1)?,
    };
    let fundamental = nrz_cas::enclosure::UnionWindowProposal {
        start: start.clone(),
        end: end.clone(),
        wraps: vec![
            nrz_cas::enclosure::UnionWrapRange {
                first: Rational::zero(),
                last: Rational::one(),
            },
            nrz_cas::enclosure::UnionWrapRange {
                first: Rational::one(),
                last: q(2, 1)?,
            },
        ],
        cuts: vec![
            start,
            PiAffine {
                base: Rational::zero(),
                pi: q(2, 1)?,
            },
            PiAffine {
                base: q(-6, 1)?,
                pi: q(4, 1)?,
            },
            PiAffine {
                base: q(3, 1)?,
                pi: q(2, 1)?,
            },
            end,
        ],
        max_copies: 4,
    };
    let proposal = nrz_cas::enclosure::UnionRelativePeriodProposal {
        fundamental,
        period,
        drift: PiAffine::rational(Rational::one()),
        windings: vec![Rational::zero(), Rational::zero()],
    };
    let checked = cas.check_lc_future_union_relative_period(
        &receipt,
        &built.expected,
        &proposal,
        nrz_cas::enclosure::UnionRelativeClaim::RecurringOuterGap {
            witness: nrz_cas::enclosure::UnionGapSelector::Singleton(0),
        },
        &mut budget()?,
    )?;
    assert!(matches!(
        checked.conclusion,
        nrz_cas::enclosure::CheckedRelativeConclusion::InfinitePhysicalHorizon(
            nrz_cas::enclosure::CheckedUnionGap::Singleton { .. }
        )
    ));
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &proposal,
            nrz_cas::enclosure::UnionRelativeClaim::OuterFullRay,
            &mut budget()?,
        )
        .is_err()
    );
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &built.expected,
            &proposal,
            nrz_cas::enclosure::UnionRelativeClaim::PhysicalFullRay {
                lifts: &built.lifts,
            },
            &mut budget()?,
        )
        .is_err()
    );
    Ok(())
}

/// Compare each scoped ceiling and refusal on the same store with a fresh ledger.
fn observed_scope<T: Eq + std::fmt::Debug>(
    ledger: &mut Budget,
    prior: Location,
    mut check: impl FnMut(&mut Budget) -> Result<T, Fault>,
) -> TestResult<Result<T, Fault>> {
    let mut observed = Budget::new(ledger.limits().clone())?;
    observed.work(17, prior)?;
    let plain = check(ledger);
    let events = Arc::new(Mutex::new(Vec::new()));
    let recorded =
        tracing::subscriber::with_default(Recorder(Arc::clone(&events)), || check(&mut observed));
    assert_layout_operation(
        &events,
        &[
            "check finite union window",
            "check growing union ray",
            "check relative union ray",
        ],
    );
    assert_eq!(plain.as_ref().ok(), recorded.as_ref().ok());
    assert_eq!(
        plain.as_ref().err().map(|e| e.kind),
        recorded.err().map(|e| e.kind)
    );
    assert_eq!(ledger.usage(), observed.usage());
    if plain.is_err() {
        check(&mut budget()?)?;
    }
    Ok(plain)
}

/// Require a named layout observation without depending on visit counts.
fn assert_layout_operation(events: &Mutex<Vec<BTreeMap<String, String>>>, names: &[&str]) {
    let events = events
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let found = events.iter().any(|event| {
        event
            .get("operation")
            .is_some_and(|op| names.iter().any(|name| op.contains(name)))
    });
    drop(events);
    assert!(found, "missing layout operation from {names:?}");
}

/// Exercise each public operation with a fresh owner and prior spend.
fn portable_boundary(
    request: UnionVerdictRequest<'_>,
    bytes: &[u8],
    operation: u8,
    limits: Limits,
) -> TestResult<(bool, u64)> {
    let mut store = Cas::new(Limits::blind_cubic())?;
    let built = prepare_union_with_selectors(
        &mut store,
        false,
        matches!(request, UnionVerdictRequest::RelativePeriod(..)),
        false,
    )?;
    let mut ledger = Budget::new(limits)?;
    ledger.work(17, Location::new("portable prior"))?;
    let inventory = bytes.get(16..).ok_or("short frame")?;
    let length = usize::try_from(u64::from_le_bytes(bytes[8..16].try_into()?))?;
    let mut prefix = (
        store.retained_judgment_count(),
        store.retained_judgment_bytes(),
    );
    let ok = if operation == 2 {
        let replay =
            store.check_lc_future_union_verdict(&built.expected, request, bytes, 0, &mut ledger);
        if let Ok(verified) = replay {
            assert_eq!(
                store.export_lc_future_union_verdict(&verified, &mut budget()?)?,
                bytes
            );
            true
        } else {
            assert_eq!(
                prefix,
                (
                    store.retained_judgment_count(),
                    store.retained_judgment_bytes()
                )
            );
            let retry = store.check_lc_future_union_verdict(
                &built.expected,
                request,
                bytes,
                0,
                &mut budget()?,
            )?;
            assert_eq!(
                store.export_lc_future_union_verdict(&retry, &mut budget()?)?,
                bytes
            );
            return Ok((false, ledger.usage().work));
        }
    } else {
        let child =
            store.check_lc_future_union(&built.expected, &inventory[..length], &mut budget()?)?;
        if operation == 0 {
            prefix = (
                store.retained_judgment_count(),
                store.retained_judgment_bytes(),
            );
            let result = store.construct_lc_future_union_verdict(
                &child,
                &built.expected,
                request,
                0,
                &mut ledger,
            );
            if let Ok(receipt) = &result {
                assert_eq!(
                    store.export_lc_future_union_verdict(receipt, &mut budget()?)?,
                    bytes
                );
            }
            result.is_ok()
        } else {
            let parent = store.construct_lc_future_union_verdict(
                &child,
                &built.expected,
                request,
                0,
                &mut budget()?,
            )?;
            prefix = (
                store.retained_judgment_count(),
                store.retained_judgment_bytes(),
            );
            let exported = store.export_lc_future_union_verdict(&parent, &mut ledger);
            if let Ok(wire) = &exported {
                assert_eq!(wire, bytes);
            }
            exported.is_ok()
        }
    };
    assert!(ledger.usage().work >= 17);
    if !ok {
        assert_eq!(
            prefix,
            (
                store.retained_judgment_count(),
                store.retained_judgment_bytes()
            )
        );
    }
    Ok((ok, ledger.usage().work))
}

/// Recheck portable boundaries with independently elaborated questions.
fn portable_controls(
    cas: &mut Cas,
    receipt: &nrz_cas::enclosure::LcFutureUnionReceipt,
    built: &PreparedUnion,
    request: UnionVerdictRequest<'_>,
) -> TestResult {
    let parent = cas.construct_lc_future_union_verdict(
        receipt,
        &built.expected,
        request,
        0,
        &mut budget()?,
    )?;
    let wire = observed_verdict(cas, receipt, &built.expected, request, &parent)?;
    let mut fresh = Cas::new(Limits::blind_cubic())?;
    let other = prepare_union_with_selectors(
        &mut fresh,
        false,
        matches!(request, UnionVerdictRequest::RelativePeriod(..)),
        false,
    )?;
    assert!(
        fresh
            .export_lc_future_union_verdict(&parent, &mut budget()?)
            .is_err()
    );
    assert!(
        fresh
            .check_lc_future_union_verdict(&built.expected, request, &wire, 0, &mut budget()?)
            .is_err()
    );
    let prefix = (
        fresh.retained_judgment_count(),
        fresh.retained_judgment_bytes(),
    );
    let child = receipt.certificate(cas, &mut budget()?)?;
    assert_eq!(&wire[16..16 + child.len()], child);
    for offset in [
        0,
        7,
        8,
        15,
        16,
        16 + child.len() - 1,
        16 + child.len() + 8,
        wire.len() - 4,
        wire.len() - 1,
    ] {
        let mut altered = wire.clone();
        altered[offset] ^= 1;
        assert!(
            fresh
                .check_lc_future_union_verdict(
                    &other.expected,
                    request,
                    &altered,
                    0,
                    &mut budget()?
                )
                .is_err()
        );
        assert_eq!(
            (
                fresh.retained_judgment_count(),
                fresh.retained_judgment_bytes()
            ),
            prefix
        );
    }
    let mut trailing = wire.clone();
    trailing.push(0);
    for altered in [&wire[..wire.len() - 1], &trailing] {
        assert!(
            fresh
                .check_lc_future_union_verdict(&other.expected, request, altered, 0, &mut budget()?)
                .is_err()
        );
    }
    let accepted =
        fresh.check_lc_future_union_verdict(&other.expected, request, &wire, 0, &mut budget()?)?;
    assert_eq!(
        fresh.export_lc_future_union_verdict(&accepted, &mut budget()?)?,
        wire
    );

    portable_limits(request, &wire)
}

/// Pin only admission ledgers measured for the three scoped fixtures.
fn portable_limits(request: UnionVerdictRequest<'_>, wire: &[u8]) -> TestResult {
    let rows = match request {
        UnionVerdictRequest::Window(..) => [
            [37_906_523, 413_679, 1_666_822],
            [66_142, 479_801, 66_122],
            [55_708_304, 413_679, 1_666_822],
        ],
        UnionVerdictRequest::GrowthRay(..) => [
            [55_609_613, 413_695, 1_666_822],
            [66_150, 479_825, 66_130],
            [73_411_394, 413_695, 1_666_822],
        ],
        UnionVerdictRequest::RelativePeriod(..) => [
            [76_349_893, 401_831, 1_627_862],
            [64_826, 466_637, 64_806],
            [93_420_313, 401_831, 1_627_862],
        ],
    };

    for (op, row) in (0_u8..).zip(rows) {
        for (slot, exact) in row.into_iter().enumerate() {
            for (limit, expected_ok) in [(exact, true), (exact - 1, false)] {
                let mut limits = Limits::blind_cubic();
                match slot {
                    0 => limits.work = limit,
                    1 => limits.output_bytes = limit,
                    _ => limits.staged_payload_bytes = limit,
                }
                let (ok, spent) = portable_boundary(request, wire, op, limits.clone())?;
                let seen = Arc::new(Mutex::new(Vec::new()));
                let observed =
                    tracing::subscriber::with_default(Recorder(Arc::clone(&seen)), || {
                        portable_boundary(request, wire, op, limits)
                    })?;
                assert_eq!(observed, (ok, spent));
                let name = match op {
                    0 => "construct portable verdict",
                    1 => "export portable verdict",
                    _ => "replay portable verdict",
                };
                assert_layout_operation(&seen, &[name]);
                assert_eq!(ok, expected_ok, "operation {op} resource {slot}");
                if ok {
                    assert_eq!(spent, row[0]);
                }
            }
        }
    }
    Ok(())
}

/// Check successful inspection and refusal before reading any verdict.
fn observed_verdict(
    cas: &mut Cas,
    receipt: &nrz_cas::enclosure::LcFutureUnionReceipt,
    expected: &ExpectedUnionRequest,
    request: UnionVerdictRequest<'_>,
    parent: &nrz_cas::enclosure::FutureUnionVerdictReceipt,
) -> TestResult<Vec<u8>> {
    let prefix = cas.retained_judgment_count();
    let mut plain = budget()?;
    let hit = cas.construct_lc_future_union_verdict(receipt, expected, request, 0, &mut plain)?;
    assert_eq!(hit.judgment(), parent.judgment());
    let seen = Arc::new(Mutex::new(Vec::new()));
    let wire = tracing::subscriber::with_default(
        Recorder(Arc::clone(&seen)),
        || -> TestResult<Vec<u8>> {
            tracing::callsite::rebuild_interest_cache();
            let mut observed = budget()?;
            let same = cas.construct_lc_future_union_verdict(
                receipt,
                expected,
                request,
                0,
                &mut observed,
            )?;
            assert_eq!(parent.judgment(), same.judgment());
            assert_eq!(observed.usage(), plain.usage());
            assert_eq!(cas.retained_judgment_count(), prefix);
            let bytes = cas.export_lc_future_union_verdict(parent, &mut budget()?)?;
            for offset in [0, 7] {
                let mut changed = bytes.clone();
                changed[offset] ^= 1;
                let refused = cas
                    .check_lc_future_union_verdict(expected, request, &changed, 0, &mut budget()?)
                    .expect_err("unknown verdict version");
                assert_eq!(
                    refused.kind,
                    nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::UnsupportedVersion)
                );
            }
            Ok(bytes)
        },
    )?;
    let events = seen
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    for (op, result) in [
        ("construct portable verdict", "completed"),
        ("export portable verdict", "completed"),
        ("replay portable verdict", "refused"),
    ] {
        assert!(
            events
                .iter()
                .any(|e| e.get("operation").is_some_and(|x| x.contains(op))
                    && e["outcome"].contains(result)
                    && e["unit"].contains("records")
                    && (result != "refused" || e["count"] == "0"))
        );
    }
    drop(events);
    Ok(wire)
}
