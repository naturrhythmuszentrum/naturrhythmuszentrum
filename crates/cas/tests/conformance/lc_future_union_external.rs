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
    BridgeTurn, ExpectedUnionRequest, SelectorPartition, UnionBridgeClaim, UnionBridgeCoordinates,
    UnionBridgeEvidence, UnionConstructionRequest, UnionCoverEdge, UnionCoverForm, UnionCoverNode,
    UnionInitialRestriction, UnionQuestion, UnionRootBranchBinding,
};
use nrz_cas::limits::{Budget, Limits};
use nrz_cas::pi_bounds::PiBoundCertificate;
use nrz_cas::proof::{ApplicationDraft, Certificate, Primitive, Statement, VerifiedWitness};
use nrz_cas::syntax::{
    AtomicSort, Constant, Declaration, Draft, Environment, ExpressionDraft, Field, Operator,
    PredicateKind, Sort,
};
use nrz_cas::{Cas, Fault, Handle, Rational, Reference};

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
    expected: ExpectedUnionRequest,
    children: Vec<Handle>,
    checked_children: Vec<nrz_cas::enclosure::CheckedFutureRay>,
    bridge_paths: Vec<BridgePath>,
    bridges: Vec<nrz_cas::enclosure::ProducedBridge>,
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

#[expect(
    clippy::too_many_lines,
    reason = "one independent public clipped request and proof assembly"
)]
fn prepare_union(cas: &mut Cas) -> TestResult<PreparedUnion> {
    let mut environment = Environment::default();
    for name in ["a", "alpha", "d", "s", "t", "delta", "k", "r"] {
        environment.declarations.push(Declaration {
            key: name.into(),
            display_name: name.into(),
            sort: if name == "k" {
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
    let rate_bounds = [Rational::one(), q(2, 1)?];
    let initial_bounds = [Rational::zero(), q(6, 1)?];
    let time_bounds = [Rational::one(), Rational::one()];
    let phase_bounds = [q(-2, 1)?, q(2, 1)?];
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
    sources.branches[0].source = root_request.branches[0].source.clone();
    let mut second_branch = sources.branches[0].clone();
    second_branch.id = 1;
    let FutureRaySource::Timing(second_source, _) = &mut second_branch.source else {
        return Err("timing source".into());
    };
    second_source.observations[0].lift = 1;
    second_source.observations[0].lift_domain = [0, 1];
    sources.branches.push(second_branch);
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
    let question = UnionQuestion {
        context: context.clone(),
        variables: first.variables.clone(),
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
    let mut leaves = Vec::new();
    let mut equalities = Vec::new();
    for (index, fibre) in fibres.iter().enumerate() {
        let mut child = root_request.clone();
        child.branches[0].id = u64::try_from(index)?;
        let FutureRaySource::Timing(source, certificate) = &mut child.branches[0].source else {
            return Err("timing child".into());
        };
        source.observations[0].lift = i64::try_from(index)?;
        source.observations[0].lift_domain = [i64::try_from(index)?; 2];
        source.initial = if index == 0 {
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
        let leaf = admit(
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
            leaf_guards: vec![[u32::try_from(turn_index)?, 0]],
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
        let frame = cas.prepare_lc_future_union_bridge(&empty, &mut budget()?)?;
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
        let phase = if index == 0 {
            &fibre.occurrences[3].upper
        } else {
            &fibre.occurrences[3].lower
        };
        let time_bound = if index == 0 {
            &fibre.occurrences[2].lower
        } else {
            &fibre.occurrences[2].upper
        };
        let rate_bound = if index == 0 {
            &fibre.occurrences[0].lower
        } else {
            &fibre.occurrences[0].upper
        };
        let time_one = scalar(cas, &header, Rational::one())?;
        let left = if index == 0 {
            coords.time.clone()
        } else {
            time_one.clone()
        };
        let right = if index == 0 {
            time_one
        } else {
            coords.time.clone()
        };
        let scaled_left = binary(cas, &header, Operator::Mul, &coords.rate, &left)?;
        let scaled_right = binary(cas, &header, Operator::Mul, &coords.rate, &right)?;
        let scaled_diff = binary(cas, &header, Operator::Sub, &scaled_left, &scaled_right)?;
        let scaled_time = predicate(cas, &header, PredicateKind::NonNegative, &scaled_diff)?;
        let child_endpoint = if index == 0 {
            &frame.child_occurrences()[1][1]
        } else {
            &frame.child_occurrences()[1][0]
        };
        let turn_equality = &fibre.occurrences[turn_index].lower;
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
        let FutureRaySource::Timing(child_source, _) = &child.branches[0].source else {
            return Err("timing child".into());
        };
        let path = BridgePath {
            source: if index == 0 { 4 } else { 3 },
            links: vec![BridgeLink {
                source: phase.clone(),
                target: child_endpoint.clone(),
                domain: root.clone(),
                step: BridgeStep::LinearOrder(Box::new(BridgeLinearOrder {
                    rate: coords.rate.clone(),
                    coordinates: frame.child_coordinates().to_vec(),
                    turn: Some(BridgeTurn {
                        coordinate: coords.turn.clone(),
                        literal: q(i64::try_from(index)?, 1)?,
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
        let (forward_work, forward_staged, forward_output) = if index == 0 {
            (894_580, 98_470, 41_147)
        } else {
            (931_955, 169_135, 108_843)
        };
        let forward = publish_bridge(cas, &proposal, forward_work, forward_staged, forward_output)?;
        bridges.push(forward);
        bridge_paths.push(path.clone());
        checked_children.push(checked.clone());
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
        let root_endpoint = if index == 0 {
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
        let (lifting_work, lifting_staged, lifting_output) = if index == 0 {
            (1_015_244, 110_342, 65_664)
        } else {
            (1_017_458, 215_474, 133_553)
        };
        let lifting = publish_bridge(
            cas,
            &lifting_proposal,
            lifting_work,
            lifting_staged,
            lifting_output,
        )?;
        assert_eq!(lifting.claim().direction, 1);
        children.push(child);
        child_handles.push(checked.handle().clone());
        leaves.push(leaf);
        equalities.push(turn_equality.clone());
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
        selector: coords.turn,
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
        expected,
        children: child_handles,
        checked_children,
        bridge_paths,
        bridges,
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
        work: 20_353_768,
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
                output_bytes: 281_112,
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
        work: 20_353_769,
        staged_payload_bytes: 1_255_409,
        output_bytes: 281_113,
        ..Limits::blind_cubic()
    })?;
    exact.work(17, nrz_cas::Location::new("prior external union"))?;
    let receipt = sender.construct_lc_future_union(&request, &mut exact)?;
    assert_eq!(exact.usage().work, 20_353_769);
    let wire = receipt.certificate(&sender, &mut budget()?)?;
    let imported = receiver.check_lc_future_union(&independent.expected, &wire, &mut budget()?)?;
    assert_eq!(
        imported.claim(&receiver, &mut budget()?)?,
        &independent.expected
    );
    assert_eq!(imported.certificate(&receiver, &mut budget()?)?, wire);
    Ok(())
}
