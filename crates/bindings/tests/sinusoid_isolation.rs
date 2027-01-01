// SPDX-License-Identifier: AGPL-3.0-only
//! Physical sinusoid isolation over paired frozen requests.

use nrz_bindings::readings::algebra as nrz_cas;
use nrz_cas::syntax::{AtomicSort, Declaration as Symbol, Environment, Field, Sort};
use std::rc::Rc;

use fixture::{Fixture, matrix, real};
use nrz_bindings::readings::{CoordinateFamily, EntryMeaning};
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};

use nrz_bindings::*;
use nrz_bindings::{
    CheckedSinusoidDerivative as Proof, LcWaveformRole as Tag, NumericalInputNode as Node,
    SinusoidOrder as Order,
};
use nrz_cas::limits::Limits;

#[path = "../../matrix/src/testing/readings.rs"]
#[expect(
    dead_code,
    clippy::redundant_pub_crate,
    reason = "only the physical input subset is needed"
)]
#[allow(
    clippy::duplicate_mod,
    reason = "both public and heap fixtures use the same physical declarations"
)]
mod fixture;
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Select a checked physical input coordinate.
fn selected_reading_symbols(
    descriptor: &Descriptor,
    budget: &mut Budget,
) -> Result<BindingSymbols, Box<dyn std::error::Error>> {
    let mut source = Fixture::new(&[("z", matrix(1, 1)), ("v", real())])?;
    let entry = EntryMeaning::new(
        descriptor.clone(),
        ReferenceDefinition::unit("selected", descriptor)?,
        None,
        budget,
    )?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &source.symbol("z")?,
        vec![entry.clone()],
        budget,
    )?;
    let reading = source.define(
        &family,
        "v",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, budget)?,
        vec![entry],
    )?;
    let graph = Rc::new(source.cas);
    if descriptor == &descriptor.coherent() {
        Ok(BindingSymbols::from_reading(graph, &reading, budget)?)
    } else {
        Ok(BindingSymbols::from_numerical_point_reading(
            graph, &reading, budget,
        )?)
    }
}

/// Independent original request with portable input order.
struct Physical {
    /// Frozen original graph.
    owner: Rc<CheckedDeclarations>,
    /// Physical positions.
    declaration: LcWaveformDeclaration,
    /// Original identity.
    token: LcWaveformDeclarationToken,
    /// Input coordinates.
    bindings: Vec<LcWaveformBinding>,
    /// Proposed schedules.
    nodes: Vec<Vec<Node>>,
}

/// Standard matching declarations.
fn circuit() -> TestResult<([Physical; 2], Environment)> {
    variant(Change::None)
}

/// Change one independent source of physical authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Change {
    /// Matched originals.
    None,
    /// Another sine expression.
    Sine,
    /// Different reading at the same position.
    Reading,
    /// Duplicate current with a different traversal.
    Schedule,
}

/// Construct a circuit with independently checked product coordinates.
#[expect(
    clippy::too_many_lines,
    reason = "one physical declaration binds its symbols and endpoint inventory together"
)]
fn variant(change: Change) -> TestResult<([Physical; 2], Environment)> {
    let mut budget = Budget::new(Limits::default())?;
    let mut registry = Registry::with_waveform(ExponentPolicy::Rational)?;
    let voltage = LcQuantity::VoltageAmplitude.descriptor()?;
    let current = LcQuantity::CurrentAmplitude.descriptor()?;
    let ratio = LcQuantity::AmplitudeRatio.descriptor()?;
    let angular = LcQuantity::AngularFrequency.descriptor()?;
    let time = LcQuantity::Time(0).descriptor()?;
    let first = Kind::voltage_per_time()?;
    let second = Kind::voltage_per_time_squared()?;
    for (left, right, result) in [
        (ratio.kind(), current.kind(), voltage.kind()),
        (angular.kind(), voltage.kind(), &first),
        (angular.kind(), &first, &second),
    ] {
        registry.register_binary(
            BinaryOp::Multiply,
            left.clone(),
            right.clone(),
            result.clone(),
        )?;
    }
    let names = ["t", "t0", "v0", "h", "a", "r", "i0"];

    let environment = Environment {
        declarations: names
            .iter()
            .map(|name| Symbol {
                key: (*name).into(),
                display_name: (*name).into(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            })
            .collect(),
        ..Environment::default()
    };
    let mut context = Context::with_cas_limits(
        registry,
        Limits::default(),
        environment.clone(),
        Limits {
            work: 1_000_000_000,
            condition_steps: 10_000_000,
            replay_work: 1_000_000_000,
            ..Limits::default()
        },
    )?;
    let mut positions = Vec::new();
    let mut occurrences = Vec::new();
    let mut embeddings = Vec::new();
    let mut inputs = Vec::new();
    for (tag, quantity) in [
        (Tag::Inductance, LcQuantity::Inductance),
        (Tag::Capacitance, LcQuantity::Capacitance),
    ] {
        embeddings.push(LcWaveformEmbedding {
            position: positions.len(),
            quantity,
            root_input: None,
        });
        positions.push(LcWaveformPosition::new(
            tag,
            0,
            None,
            None,
            None,
            quantity.descriptor()?,
        )?);
    }
    let rows = [
        (Tag::Time, &time),
        (Tag::Time, &time),
        (Tag::InitialVoltage, &voltage),
        (Tag::VoltageLevel, &voltage),
        (Tag::AngularFrequency, &angular),
        (Tag::ElementRatio, &ratio),
        (Tag::InitialCurrent, &current),
    ];
    for (index, (name, (tag, d))) in names.into_iter().zip(rows).enumerate() {
        context.declare(
            name.into(),
            Declaration::Input {
                descriptor: d.clone(),
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
        let sample = match index {
            0 => Some(0),
            1 => Some(1),
            _ => None,
        };
        let position = positions.len();
        positions.push(LcWaveformPosition::new(
            tag,
            0,
            sample,
            None,
            Some(index),
            d.clone(),
        )?);
        occurrences.push(LcWaveformOccurrence {
            position,
            source: index,
            support: LcInterval::unbounded(),
        });
        if index == 4 {
            embeddings.push(LcWaveformEmbedding {
                position,
                quantity: LcQuantity::AngularFrequency,
                root_input: None,
            });
        }
    }
    let sine = if change == Change::Schedule {
        "(-r)*i0"
    } else {
        "-(r*i0)"
    };
    let texts = ["t", "t0", "v0", "h", "a", "v0", sine];
    let nodes = vec![
        vec![Node::Leaf(0)],
        vec![Node::Leaf(1)],
        vec![Node::Leaf(2)],
        vec![Node::Leaf(3)],
        vec![Node::Leaf(4)],
        vec![Node::Leaf(2)],
        vec![Node::Leaf(5), Node::Leaf(6), Node::Mul(0, 1), Node::Neg(2)],
    ];
    let mut c = vec![
        Node::Leaf(4),
        Node::Leaf(5),
        Node::Leaf(6),
        Node::Mul(1, 2),
        Node::Neg(3),
        Node::Mul(0, 4),
    ];
    if change == Change::Schedule {
        c[2] = Node::Neg(1);
        c[3] = Node::Leaf(6);
        c[4] = Node::Mul(2, 3);
    }
    let mut s = vec![Node::Leaf(4), Node::Leaf(2), Node::Mul(0, 1), Node::Neg(2)];
    let mut first_nodes = nodes.clone();
    first_nodes.extend([c.clone(), s.clone()]);
    let mut second_nodes = nodes;
    s.push(Node::Mul(0, 3));
    c.extend([Node::Mul(0, 5), Node::Neg(6)]);
    second_nodes.extend([s, c]);
    for (index, text) in texts.into_iter().enumerate() {
        inputs.push(Rc::new(
            context.check(&context.parse(&format!("coefficient{index}"), text)?)?,
        ));
    }
    let mut first_inputs = inputs.clone();
    let dc = format!("a*({sine})");
    for (label, text) in [("dc", dc.as_str()), ("ds", "-(a*v0)")] {
        first_inputs.push(Rc::new(context.check(&context.parse(label, text)?)?));
    }
    let dds = format!("-(a*(a*({sine})))");
    for (label, text) in [("ddc", "a*(-(a*v0))"), ("dds", dds.as_str())] {
        inputs.push(Rc::new(context.check(&context.parse(label, text)?)?));
    }
    if change == Change::Sine {
        inputs[6] = Rc::new(context.check(&context.parse("changed", "(-r)*i0")?)?);
        second_nodes[6] = vec![Node::Leaf(5), Node::Neg(0), Node::Leaf(6), Node::Mul(1, 2)];
    }
    let owner = Rc::new(context.freeze()?);
    let mut bindings = Vec::new();
    for (index, (name, (_, d))) in names.into_iter().zip(rows).enumerate() {
        bindings.push(LcWaveformBinding {
            occurrence: index,
            selection: 0,
            symbols: selected_reading_symbols(d, &mut budget)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some(name.into()),
            conversion: d.conversion_to(d)?,
        });
    }
    if change == Change::Schedule {
        occurrences.push(occurrences[6].clone());
        let mut extra = bindings[6].clone();
        extra.occurrence = 7;
        bindings.push(extra);
        first_nodes[6] = vec![Node::Leaf(5), Node::Neg(0), Node::Leaf(6), Node::Mul(1, 2)];
        second_nodes[6] = vec![Node::Leaf(5), Node::Leaf(7), Node::Neg(0), Node::Mul(2, 1)];
    }
    let root = LcRelation::new("epoch".into(), 2, vec![], &mut budget)?;
    let mut make =
        |result: (Tag, Kind), inputs: &[Rc<CheckedExpression>], recipes| -> TestResult<Physical> {
            let mut bindings = bindings.clone();
            if change == Change::Reading && result.0 == Tag::VoltageSecondDerivative {
                bindings[2].symbols = selected_reading_symbols(&voltage, &mut budget)?;
            }
            let mut positions = positions.clone();
            positions.push(LcWaveformPosition::new(
                Tag::VoltageSample,
                0,
                Some(0),
                None,
                None,
                voltage.clone(),
            )?);
            positions.push(LcWaveformPosition::new(
                result.0,
                0,
                Some(0),
                None,
                None,
                Descriptor::new(result.1, Measure::coherent(), Role::Difference)?,
            )?);
            let declaration = LcWaveformDeclaration::new_with_requested(
                &root,
                &positions,
                &occurrences,
                &embeddings,
                &bindings,
                inputs,
                &mut budget,
            )?;
            let token = LcWaveformDeclarationToken::admit(&declaration, &bindings, &mut budget)?;
            Ok(Physical {
                owner: owner.clone(),
                declaration,
                token,
                bindings,
                nodes: recipes,
            })
        };
    Ok((
        [
            make((Tag::VoltageDerivative, first), &first_inputs, first_nodes)?,
            make(
                (Tag::VoltageSecondDerivative, second),
                &inputs,
                second_nodes,
            )?,
        ],
        environment,
    ))
}

use nrz_bindings::CheckedSinusoidIsolation as Isolation;
use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::sinusoid_isolation::{
    Cell, Disposition, Face, IsolationPlan, Leaf, Predicate, Quantifier, Status, ValueEvidence,
    Window,
};
use nrz_cas::enclosure::{
    CoordinateBound, EnclosureGoal, EnclosureRequest, Interval, RefinementPolicy,
};
use nrz_cas::pi_bounds::PiBoundCertificate;
use nrz_cas::syntax::Draft;
use nrz_cas::{Cas, Location, Reference, SincosTaylorClaim};
impl Physical {
    /// Keep schedule views alive through one public operation sequence.
    fn with_request<T>(
        &self,
        order: Order,
        action: impl FnOnce(&SinusoidRequest<'_>) -> TestResult<T>,
    ) -> TestResult<T> {
        let schedules = self.nodes.iter().map(Vec::as_slice).collect::<Vec<_>>();
        action(&SinusoidRequest {
            owner: &self.owner,
            declaration: &self.declaration,
            token: &self.token,
            bindings: &self.bindings,
            schedules: &schedules,
            order,
        })
    }
}

/// Independent producer in a portable graph with the same original symbol order.
fn parameters(environment: Environment, b: &mut Budget) -> TestResult<Vec<ValueEvidence>> {
    let mut environment = environment;
    for (key, arity) in [
        ("sin", 1),
        ("cos", 1),
        ("tan", 1),
        ("asin", 1),
        ("acos", 1),
        ("atan", 1),
        ("exp", 1),
        ("log", 1),
        ("sqrt", 1),
        ("count_ratio", 2),
    ] {
        environment.declarations.push(Symbol {
            key: key.into(),
            display_name: key.into(),
            sort: Sort::Function {
                inputs: vec![AtomicSort::Scalar(Field::Real); arity],
                output: AtomicSort::Scalar(Field::Real),
            },
        });
    }
    let mut cas = Cas::new(b.limits().clone())?;
    let handles = cas.admit(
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
        b,
    )?;
    let policy = RefinementPolicy {
        version: 1,
        precision: 4,
        grid_ceiling: 64,
        rounds: 2,
        reduction_ceiling: 16,
        term_ceiling: 64,
        checking_work: 10_000_000,
    };
    let parse = |cas: &mut Cas, name: &str, b: &mut Budget| {
        nrz_cas::source::parse_original(cas, name, name, &handles[0], b)
            .map(|form| form.syntax)
            .map_err(|error| format!("{error:?}"))
    };
    let mut coordinates = Vec::new();
    for key in ["t0", "v0", "h", "a", "r", "i0"] {
        coordinates.push(CoordinateBound {
            coordinate: parse(&mut cas, key, b)?,
            interval: Interval::singleton(&Rational::one(), b)?,
        });
    }
    let mut row = Vec::new();
    for name in ["t0", "v0", "h", "a", "v0", "-(r*i0)"] {
        let q = EnclosureRequest {
            target: parse(&mut cas, name, b)?,
            context: handles[2].clone(),
            coordinates: coordinates.clone(),
            goal: EnclosureGoal::Width,
        };
        let report = cas.enclose(&q, policy, b, &mut |_| false)?;
        let checked = report.checked.ok_or("missing parameter evidence")?;
        row.push(ValueEvidence::OriginalEnclosure(
            policy,
            Box::new(checked.certificate().clone()),
        ));
    }
    Ok(row)
}

/// Preserve unrelated caller spend.
fn ledger(limits: Limits) -> TestResult<Budget> {
    let mut b = Budget::new(limits)?;
    b.work(17, Location::new("physical query"))?;
    Ok(b)
}

/// Independent thresholds with identical fresh receiving stores.
fn boundaries(bytes: &[u8]) -> TestResult {
    let run = |limits: Limits| -> TestResult<(bool, u64)> {
        let ([x, y], _) = circuit()?;
        x.with_request(Order::First, |first| {
            y.with_request(Order::Second, |second| {
                let cells = boxes(first);
                let request = question(first, second, &cells);
                let mut b = ledger(limits)?;
                let before = x.owner.cas()?.retained_judgment_count();
                let replay = Isolation::replay(&request, bytes, &mut b);
                let accepted = replay.is_ok();
                if !accepted {
                    assert_eq!(before, x.owner.cas()?.retained_judgment_count());
                }
                assert!(b.usage().work > 17);
                Ok((accepted, b.usage().work))
            })
        })
    };
    let exact = Limits {
        work: 13_325_174,
        output_bytes: 241_659,
        staged_payload_bytes: 689_639,
        payload_bytes: 618_715,
        condition_steps: 10_000_000,
        replay_work: 1_000_000_000,
        ..Limits::default()
    };
    let (ok, spend) = run(exact.clone())?;
    assert!(ok, "replay refused at {spend}");
    for refusal in [
        Limits {
            work: exact.work - 1,
            ..exact
        },
        Limits {
            output_bytes: exact.output_bytes - 1,
            ..exact
        },
        Limits {
            staged_payload_bytes: exact.staged_payload_bytes - 1,
            ..exact
        },
        Limits {
            payload_bytes: exact.payload_bytes - 1,
            ..exact
        },
    ] {
        let (accepted, used) = run(refusal)?;
        assert!(!accepted);
        assert!(used <= spend);
    }
    assert_eq!(run(exact)?, (true, spend));
    Ok(())
}

/// Singleton coordinates preserve the original free symbols.
fn boxes(first: &SinusoidRequest<'_>) -> Vec<Cell> {
    let mut b = Budget::new(Limits::default()).expect("valid limits");
    let inputs = first.declaration.requested();
    let cas = first.owner.cas().expect("unborrowed graph");
    let product = cas
        .operands(&inputs[6].original().syntax, &mut b)
        .expect("negative product");
    let factors = cas.operands(&product[0], &mut b).expect("two factors");
    let bounds = inputs[1..5]
        .iter()
        .map(|x| x.original().syntax.clone())
        .chain(factors)
        .map(|coordinate| CoordinateBound {
            coordinate,
            interval: Interval::singleton(&Rational::one(), &mut b).expect("unit interval"),
        })
        .collect();
    vec![Cell {
        bounds,
        point: None,
    }]
}

/// Independent physical defaults for portable replay.
fn question<'a>(
    first: &'a SinusoidRequest<'a>,
    second: &'a SinusoidRequest<'a>,
    cells: &'a [Cell],
) -> SinusoidIsolationRequest<'a> {
    SinusoidIsolationRequest {
        first,
        second,
        cells,
        window: Window {
            lower: Face {
                a: Rational::zero(),
                b: Rational::zero(),
            },
            upper: Face {
                a: Rational::one(),
                b: Rational::zero(),
            },
            owned: [true, false],
        },
        predicate: Predicate::Level,
        quantifier: Quantifier::PerFibre,
        tau: Rational::one(),
        epsilon: Rational::one(),
        versions: &[3, 1],
    }
}

/// Check invalid question shapes against the complete pre-admission inventory.
fn preflight(
    first: &SinusoidRequest<'_>,
    second: &SinusoidRequest<'_>,
    b: &mut Budget,
) -> TestResult {
    let cells = boxes(first);
    let mut q = question(first, second, &cells);
    let before = first.owner.cas()?.counts();
    let swapped = SinusoidIsolationRequest {
        first: second,
        second: first,
        ..question(first, second, &cells)
    };
    assert!(Isolation::replay(&swapped, &[], b).is_err());
    let (foreign, _) = circuit()?;
    foreign[1].with_request(Order::Second, |other| {
        let mixed = question(first, other, &cells);
        assert!(Isolation::replay(&mixed, &[], b).is_err());
        Ok(())
    })?;
    let mut repeated = boxes(first);
    repeated[0].bounds.swap(0, 1);
    repeated[0].bounds[1] = repeated[0].bounds[0].clone();
    let duplicate = question(first, second, &repeated);
    assert!(Isolation::replay(&duplicate, &[], b).is_err());
    let mut invalid = boxes(first);
    invalid[0].point = Some(vec![Rational::zero(); invalid[0].bounds.len()]);
    let mut witness = question(first, second, &invalid);
    witness.quantifier = Quantifier::Existential;
    assert!(Isolation::replay(&witness, &[], b).is_err());
    q.tau = Rational::zero();
    assert!(Isolation::replay(&q, &[], b).is_err());
    q.tau = Rational::one();
    q.quantifier = Quantifier::Existential;
    assert!(Isolation::replay(&q, &[], b).is_err());
    q.quantifier = Quantifier::PerFibre;
    assert_eq!(before, first.owner.cas()?.counts());
    let mut short = ledger(Limits {
        output_bytes: 1,
        ..Limits::default()
    })?;
    assert!(Isolation::replay(&q, &[], &mut short).is_err());
    assert_eq!(short.usage().work, 18);
    assert_eq!(before, first.owner.cas()?.counts());
    Ok(())
}

/// Prepare a fresh proof inventory for each independent proposal.
fn plan(
    first: &SinusoidRequest<'_>,
    second: &SinusoidRequest<'_>,
    environment: Environment,
    b: &mut Budget,
) -> TestResult<IsolationPlan> {
    Ok(IsolationPlan {
        nodes: 1,
        depth: 0,
        attempts: 0,
        anchor_limit: 0,
        evidence: 0,
        anchors: vec![],
        pi: PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [Rational::parse("74/375", b)?, Rational::parse("1/239", b)?],
            lower: Rational::parse("157/50", b)?,
            upper: Rational::parse("1571/500", b)?,
        },
        schedule: vec![],
        derivatives: [Proof::generate(first, b)?, Proof::generate(second, b)?],
        parameters: vec![parameters(environment, b)?],
    })
}

/// Prove each alternate physical inventory refuses before graph expansion.
fn reject_substitutions() -> TestResult {
    for change in [Change::Sine, Change::Reading, Change::Schedule] {
        let ([x, y], _) = variant(change)?;
        x.with_request(Order::First, |first| {
            y.with_request(Order::Second, |second| {
                let cells = boxes(first);
                let request = question(first, second, &cells);
                let mut b = ledger(Limits {
                    work: 1_000_000_000,
                    ..Limits::default()
                })?;
                if change != Change::Sine {
                    Proof::generate(first, &mut b)?;
                    Proof::generate(second, &mut b)?;
                }
                let before = x.owner.cas()?.counts();
                let refusal = Isolation::replay(&request, &[], &mut b);
                assert!(
                    matches!(refusal, Err(AdmissionError::ValueMismatch)),
                    "{change:?}: {refusal:?}"
                );
                assert_eq!(before, x.owner.cas()?.counts());
                Ok(())
            })
        })?;
    }
    Ok(())
}

/// ´test:integration:sinusoid-physical-isolation´
#[test]
fn sinusoid_physical_isolation() -> TestResult {
    reject_substitutions()?;
    let ([x, y], environment) = circuit()?;
    x.with_request(Order::First, |first| {
        y.with_request(Order::Second, |second| {
            let mut b = ledger(Limits {
                work: 1_000_000_000,
                condition_steps: 10_000_000,
                replay_work: 1_000_000_000,
                ..Limits::default()
            })?;
            preflight(first, second, &mut b)?;
            let cells = boxes(first);
            let mut q = question(first, second, &cells);
            let initial = plan(first, second, environment.clone(), &mut b)?;
            let mut forest = Isolation::propose(&q, initial, &mut b)?.certificate;
            assert!(!forest.complete);
            assert_eq!(forest.nodes.len(), 1);
            let bytes = Isolation::encode(&q, &forest, &mut b)?;
            boundaries(&bytes)?;
            let checked = Isolation::replay(&q, &bytes, &mut b)?;
            let handle = checked.evidence().clone();
            let changed = SinusoidRequest {
                token: first.token,
                ..*second
            };
            let replaced = question(first, &changed, &cells);
            assert!(Isolation::attach(&replaced, &handle, &forest, &mut b).is_err());
            let mut schedules = second.schedules.to_vec();
            schedules.swap(7, 8);
            let altered = SinusoidRequest {
                schedules: &schedules,
                ..*second
            };
            let reversed = question(first, &altered, &cells);
            assert!(Isolation::replay(&reversed, &bytes, &mut b).is_err());
            let mut reordered = boxes(first);
            reordered[0].bounds.swap(0, 1);
            let reordered = question(first, second, &reordered);
            assert!(Isolation::attach(&reordered, &handle, &forest, &mut b).is_err());
            assert!(Isolation::attach(&q, checked.source_expression(), &forest, &mut b).is_err());
            let mut starved = ledger(Limits {
                work: 17,
                ..Limits::default()
            })?;
            assert!(Isolation::encode(&q, &forest, &mut starved).is_err());
            assert_eq!(starved.usage().work, 17);
            assert_eq!(bytes, Isolation::encode(&q, &forest, &mut b)?);
            assert_eq!(
                Isolation::attach(&q, &handle, &forest, &mut b)?.source_expression(),
                checked.source_expression()
            );
            q.versions = &[3, 2];
            assert!(Isolation::attach(&q, &handle, &forest, &mut b).is_err());
            q.versions = &[3, 1];
            q.predicate = Predicate::Rising;
            assert!(Isolation::replay(&q, &bytes, &mut b).is_err());
            q.predicate = Predicate::Level;
            q.window.owned[1] = true;
            assert!(Isolation::attach(&q, &handle, &forest, &mut b).is_err());
            q.window.owned[1] = false;
            q.epsilon = Rational::zero();
            assert!(Isolation::replay(&q, &bytes, &mut b).is_err());
            q.epsilon = Rational::one();
            forest.nodes.clear();
            assert!(Isolation::attach(&q, &handle, &forest, &mut b).is_err());
            assert!(Isolation::replay(&q, &bytes, &mut b).is_ok());
            let mut plan = plan(first, second, environment, &mut b)?;
            let tail = Rational::parse("1/1000000", &mut b)?;
            plan.nodes = 3;
            plan.depth = 1;
            plan.attempts = 1;
            plan.evidence = 3;
            plan.schedule.push(SincosTaylorClaim {
                degree: 4,
                radius: Rational::parse("9/10", &mut b)?,
                sine_tail: tail.clone(),
                cosine_tail: tail,
            });
            q.window.lower.a = Rational::parse("3/2", &mut b)?;
            q.window.upper.a = Rational::parse("15/8", &mut b)?;
            q.window.owned = [true, true];
            let proposal = Isolation::propose(&q, plan, &mut b)?;
            assert!(proposal.exhausted.is_none());
            let forest = proposal.certificate;
            assert!(forest.complete);
            assert_eq!(forest.nodes.len(), 1);
            let Status::Terminal(leaf) = &forest.nodes[0].status else {
                return Err("expected one terminal bracket".into());
            };
            assert!(matches!(
                leaf.as_ref(),
                Leaf::Isolated(_, Disposition::Emit)
            ));
            let bytes = Isolation::encode(&q, &forest, &mut b)?;
            let checked = Isolation::replay(&q, &bytes, &mut b)?;
            Isolation::attach(&q, checked.evidence(), &forest, &mut b)?;
            Ok(())
        })
    })
}

#[allow(
    clippy::redundant_pub_crate,
    reason = "also consumed from an embedded fixture module"
)]
/// Share the same checked physical circuit with native owner controls.
pub(crate) fn snapshot(
    publish: impl FnMut(usize, ManagedSymbol, usize) -> TestResult<[u64; 5]>,
    narrow: bool,
) -> TestResult<OwnedSinusoidIsolation> {
    checked_snapshot(publish, narrow, false, 0, |_| Ok(()))
}

/// An empty application schedule preserves the complete initial obligation.
pub(crate) fn checked_snapshot(
    mut publish: impl FnMut(usize, ManagedSymbol, usize) -> TestResult<[u64; 5]>,
    narrow: bool,
    pending: bool,
    offset: usize,
    substitute: impl FnOnce(&mut Vec<SinusoidIsolationSource>) -> TestResult,
) -> TestResult<OwnedSinusoidIsolation> {
    let ([x, y], environment) = circuit()?;
    x.with_request(Order::First, |first| {
        y.with_request(Order::Second, |second| {
            let mut b = ledger(Limits {
                work: 1_000_000_000,
                condition_steps: 10_000_000,
                replay_work: 1_000_000_000,
                ..Limits::default()
            })?;
            let mut sources = Vec::new();
            let mut versions = Vec::new();
            for row in first.bindings {
                for symbol in [
                    Some(row.symbols.value()),
                    row.symbols.bound(),
                    row.symbols.error(),
                ]
                .into_iter()
                .flatten()
                {
                    let symbol = ManagedSymbol::Quantity(symbol.clone());
                    let use_ordinal = offset + sources.len();
                    let publication = publish(use_ordinal, symbol.clone(), row.selection)?;
                    versions.extend_from_slice(&publication);
                    sources.push(SinusoidIsolationSource {
                        use_ordinal,
                        channel: 0,
                        symbol,
                        entry: row.selection,
                        publication,
                    });
                }
            }
            let cells = boxes(first);
            let mut q = question(first, second, &cells);
            q.versions = &versions;
            q.window.lower.a = Rational::parse("3/2", &mut b)?;
            q.window.upper.a = Rational::parse("15/8", &mut b)?;
            q.window.owned = [true, true];
            if narrow {
                q.window.upper.a = Rational::parse("187/100", &mut b)?;
                q.epsilon = Rational::from_ratio(1, 2, &mut b)?.pow(120, &mut b)?;
            }
            let mut proposal = plan(first, second, environment, &mut b)?;
            let tail = Rational::parse("1/1000000", &mut b)?;
            proposal.nodes = 3;
            proposal.depth = 1;
            proposal.attempts = 1;
            proposal.evidence = 3;
            proposal.schedule.push(SincosTaylorClaim {
                degree: 4,
                radius: Rational::parse("9/10", &mut b)?,
                sine_tail: tail.clone(),
                cosine_tail: tail,
            });
            if pending {
                proposal.schedule.clear();
                proposal.attempts = 0;
                proposal.depth = 0;
                proposal.nodes = 1;
            }
            let forest = Isolation::propose(&q, proposal, &mut b)?.certificate;
            let bytes = Isolation::encode(&q, &forest, &mut b)?;
            let checked = Isolation::replay(&q, &bytes, &mut b)?;
            let handle = checked.evidence().clone();
            let moved = SinusoidIsolationRequest {
                cells: &[],
                window: q.window,
                tau: q.tau,
                epsilon: q.epsilon,
                versions: &versions,
                ..question(first, second, &[])
            };
            substitute(&mut sources)?;
            Ok(OwnedSinusoidIsolation::attach(
                moved, cells, &handle, forest, sources, &mut b,
            )?)
        })
    })
}

/// Independent live publication words seal before the request borrows expire.
/// ´test:integration:sinusoid-owned-publications´
#[test]
fn sinusoid_owned_publications() -> TestResult {
    let result = snapshot(|i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]), false)?;
    for index in 0..7 {
        let refused = checked_snapshot(
            |i, _, _| Ok([u64::try_from(i)? + 1, 1, 1, 2, 1]),
            false,
            false,
            0,
            |sources| {
                match index {
                    5 => sources.swap(0, 1),
                    6 => {
                        sources.pop();
                    }
                    word => sources[0].publication[word] += 1,
                }
                Ok(())
            },
        );
        assert!(refused.is_err());
    }
    assert_eq!(result.versions().len(), result.sources().len() * 5);
    assert!(result.certificate().complete);
    Ok(())
}
