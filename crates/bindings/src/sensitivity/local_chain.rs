// SPDX-License-Identifier: AGPL-3.0-only
//! One shared checked store for local symbolic derivative continuation.

use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard, TryLockError};

use nrz_cas::limits::{Budget, BudgetKind, Limits, LimitsOverride};
use nrz_cas::proof::{
    ApplicationDraft, Certificate, LocalChain, LocalHandle, LocalMemberBuilder, LocalMemberStep,
    Primitive, Statement, VerifiedWitness,
};
use nrz_cas::syntax::Operator;
use nrz_cas::{Cas, Fault, Handle, InvalidCode, Location, Rational};

use super::chain::rebuild_judgment;
use super::graph::Graph;
use super::{CheckedSensitivity, NonzeroOperand, SensitivityError, SensitivityObligation};
use crate::{BinaryOp, Context, Descriptor, PairingWitness, Registry};

/// Local derivative continuation refusal site.
const AT: Location = Location::new("bindings local derivative chain");

/// The two unary physical laws admitted by this symbolic owner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalUnaryMember {
    /// The original power of two and its checked chain rule.
    Square,
    /// The original literal-one quotient and its checked nonzero guard.
    Reciprocal,
}

/// One store, one fixed context and the checked root source of a chain.
#[derive(Debug)]
struct LocalOwner {
    /// Checked store shared by all results of this chain.
    store: Arc<Mutex<Cas>>,
    /// Fixed-context authority for every local member step.
    chain: LocalChain,
    /// Exact receiving-store context retained for portable expected claims.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "explicit export uses the fixed context")
    )]
    context: Handle,
    /// Root proof replayed in the receiving store for explicit portable export.
    root_witness: VerifiedWitness,
    /// Checked constant-one derivative in the receiving store.
    one_judgment: LocalHandle,
    /// The constant-one value cell cited by each Reciprocal layer.
    one_value: LocalHandle,
    /// Root source whose original occurrences remain owned here.
    root: CheckedSensitivity,
    /// Physical descriptor laws for new layers.
    registry: Registry,
    /// Store-local finite resource ceilings.
    cas_limits: Limits,
    /// Original differentiation coordinate.
    coordinate: String,
    /// Original input descriptor retained for correspondence.
    input: Descriptor,
}

impl LocalOwner {
    /// A recursive call refuses instead of blocking on the store it already holds.
    fn lock_store(&self) -> Result<MutexGuard<'_, Cas>, Fault> {
        self.store.try_lock().map_err(|error| match error {
            TryLockError::WouldBlock => Fault::invalid(InvalidCode::Context, AT),
            TryLockError::Poisoned(_) => Fault::invalid(InvalidCode::Reference, AT),
        })
    }
}

/// A sealed symbolic result. Its handles have no native numerical schedule.
#[derive(Debug)]
pub struct CheckedLocalChain {
    /// Shared chain owner, independent of result lifetimes.
    owner: Rc<LocalOwner>,
    /// Previous checked result, retained without rebuilding ancestry.
    parent: Option<Rc<Self>>,
    /// Physical member law of this result, absent only at the root.
    member: Option<LocalUnaryMember>,
    /// This result's checked value, derivative and judgment handles.
    step: LocalMemberStep,
    /// Checked physical descriptor of the value.
    descriptor: Descriptor,
    /// Checked association with the original input coordinate.
    pairing: PairingWitness,
    /// Number of member applications since the root.
    depth: u64,
    /// One owner slot and every retained result slot on this parent path.
    retained_slots: u64,
}

/// Count the new result's fixed handles and its complete variable-size meanings.
fn result_slot(descriptor: &Descriptor, pairing: &PairingWitness) -> Result<u64, SensitivityError> {
    u64::try_from(std::mem::size_of::<CheckedLocalChain>())
        .ok()
        .and_then(|bytes| bytes.checked_add(descriptor.logical_extent()?))
        .and_then(|bytes| bytes.checked_add(pairing.logical_extent()?))
        .ok_or(SensitivityError::ResourceLimit)
}

/// Build one member's checked value and chain derivative in the CAS transaction.
fn member_expressions(
    member: LocalUnaryMember,
    previous: &LocalMemberStep,
    one_value: &LocalHandle,
    candidate: &mut LocalMemberBuilder<'_>,
    two: Option<&Rational>,
) -> Result<(LocalHandle, LocalHandle), Fault> {
    let value = match member {
        LocalUnaryMember::Square => candidate.expression(
            Operator::IntegerPower(2),
            std::slice::from_ref(&previous.value),
        )?,
        LocalUnaryMember::Reciprocal => {
            candidate.expression(Operator::Div, &[one_value.clone(), previous.value.clone()])?
        }
    };
    let local = match member {
        LocalUnaryMember::Square => {
            let number = two
                .cloned()
                .ok_or_else(|| Fault::invalid(InvalidCode::Rule, AT))?;
            let coefficient = candidate.expression(Operator::Rational(number), &[])?;
            let power = candidate.expression(
                Operator::IntegerPower(1),
                std::slice::from_ref(&previous.value),
            )?;
            candidate.expression(Operator::Mul, &[coefficient, power])?
        }
        LocalUnaryMember::Reciprocal => {
            let square =
                candidate.expression(Operator::IntegerPower(2), std::slice::from_ref(&value))?;
            candidate.expression(Operator::Neg, &[square])?
        }
    };
    let derivative = candidate.expression(Operator::Mul, &[local, previous.derivative.clone()])?;
    Ok((value, derivative))
}

impl CheckedLocalChain {
    /// Authenticate the exact symbolic authority retained by a native unary pair.
    ///
    /// The pair retains this result itself, including its checked cells and guard closure;
    /// this inspection grants no numerical schedule.
    /// # Errors
    /// Refuses another owner, predecessor, member, coordinate or retired cell.
    pub fn authenticate_native_pair(
        &self,
        predecessor: Option<&Self>,
        member: Option<LocalUnaryMember>,
        coordinate: &str,
        caller: &mut Budget,
    ) -> Result<(), SensitivityError> {
        caller.work(1, AT)?;
        if self.owner.coordinate != coordinate
            || self.member != member
            || Some(self.depth) != predecessor.map_or(Some(0), |prior| prior.depth.checked_add(1))
        {
            return Err(SensitivityError::WitnessMismatch);
        }
        match (self.parent.as_deref(), predecessor) {
            (None, None) => {}
            (Some(actual), Some(expected))
                if std::ptr::eq(actual, expected) && Rc::ptr_eq(&self.owner, &expected.owner) => {}
            _ => return Err(SensitivityError::WitnessMismatch),
        }
        self.owner
            .chain
            .authenticate_member_step(&self.step, caller)?;
        Ok(())
    }

    /// The root's original occurrences remain in their checked source owner.
    #[must_use]
    pub fn original_source(&self) -> &CheckedSensitivity {
        &self.owner.root
    }

    /// The most recent physical result descriptor, without a numerical accessor.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.descriptor
    }

    /// The physical output-to-original-coordinate correspondence.
    #[must_use]
    pub const fn pairing(&self) -> &PairingWitness {
        &self.pairing
    }

    /// Request-bounded number of local member applications.
    #[must_use]
    pub const fn depth(&self) -> u64 {
        self.depth
    }

    /// Register the shared graph once beside a caller's other live owners.
    ///
    /// # Errors
    /// Refuses a conflicting or poisoned store borrow, or exhausted graph allowance.
    pub fn with_retained_graph<T, E>(
        &self,
        caller: &mut Budget,
        operation: impl FnOnce(&mut Budget) -> Result<T, E>,
    ) -> Result<T, E>
    where
        E: From<Fault>,
    {
        caller.with_retained_payload(self.retained_slots, AT, |caller| {
            let old = self.owner.root.declarations().cas()?;
            old.with_retained_graph(caller, |caller| {
                let store = self.owner.lock_store()?;
                store.with_retained_graph(caller, operation)
            })
        })
    }

    /// Append a checked unary member after this result in the same store.
    ///
    /// # Errors
    /// Refuses invalid physical rules, a wrong source, a conflicting store borrow,
    /// an invalid derivative, or exhausted resources; prior Work is never refunded.
    pub fn append(
        self: &Rc<Self>,
        member: LocalUnaryMember,
        limits: &LimitsOverride,
        caller: &mut Budget,
    ) -> Result<Rc<Self>, SensitivityError> {
        self.append_from(self, member, limits, caller)
    }

    /// Cite a predecessor owned by this chain; a foreign chain refuses first.
    ///
    /// # Errors
    /// Refuses a foreign predecessor or any failed physical or local proof check.
    pub fn append_from(
        self: &Rc<Self>,
        previous: &Rc<Self>,
        member: LocalUnaryMember,
        limits: &LimitsOverride,
        caller: &mut Budget,
    ) -> Result<Rc<Self>, SensitivityError> {
        caller.with_work_phase("bindings-local-chain", "local.append", |caller| {
            caller.work(1, AT)?;
            if !Rc::ptr_eq(&self.owner, &previous.owner) {
                return Err(Fault::invalid(InvalidCode::ForeignHandle, AT).into());
            }
            let depth = previous
                .depth
                .checked_add(1)
                .ok_or(SensitivityError::ResourceLimit)?;
            caller.check(BudgetKind::Depth, depth, AT)?;
            caller.work(1, AT)?;
            let (descriptor, exponent) = match member {
                LocalUnaryMember::Square => {
                    let exponent = Rational::from_ratio(2, 1, caller)?;
                    (
                        self.owner.registry.power(&previous.descriptor, &exponent)?,
                        Some(exponent),
                    )
                }
                LocalUnaryMember::Reciprocal => (
                    self.owner.registry.binary(
                        BinaryOp::Divide,
                        &Descriptor::ratio(),
                        &previous.descriptor,
                    )?,
                    None,
                ),
            };
            caller.work(1, AT)?;
            let pairing = PairingWitness::sensitivity(&descriptor, &self.owner.input)?;
            let retained_slots = previous
                .retained_slots
                .checked_add(result_slot(&descriptor, &pairing)?)
                .ok_or(SensitivityError::ResourceLimit)?;
            caller.with_retained_payload(retained_slots, AT, |caller| {
                let old = self.owner.root.declarations().cas()?;
                old.with_retained_graph(caller, |caller| {
                    let mut store = self.owner.lock_store()?;
                    let headroom = store.with_retained_graph(caller, |budget| {
                        Ok::<_, SensitivityError>(budget.staged_payload_headroom())
                    })?;
                    // The final graph registration pays one Work after the atomic CAS step.
                    // Keep that amount available so a Work refusal occurs before publication.
                    caller.check(BudgetKind::Work, caller.usage().work.saturating_add(1), AT)?;
                    let mut child_limits = self.owner.cas_limits.resolve(limits)?;
                    child_limits.work = child_limits.work.min(
                        caller
                            .limits()
                            .work
                            .saturating_sub(caller.usage().work)
                            .saturating_sub(1),
                    );
                    child_limits.staged_payload_bytes = child_limits
                        .staged_payload_bytes
                        .min(store.counts().payload_bytes.saturating_add(headroom));
                    let mut child = Budget::new(child_limits)?;
                    let premises = [
                        self.owner.one_judgment.clone(),
                        previous.step.judgment.clone(),
                    ];
                    let selected = match member {
                        LocalUnaryMember::Square => &premises[1..],
                        LocalUnaryMember::Reciprocal => &premises[..],
                    };
                    let result = self.owner.chain.append_member_step(
                        &mut store,
                        &self.owner.coordinate,
                        selected,
                        &mut child,
                        |candidate| {
                            member_expressions(
                                member,
                                &previous.step,
                                &self.owner.one_value,
                                candidate,
                                exponent.as_ref(),
                            )
                        },
                    );
                    caller.work(child.usage().work, AT)?;
                    let step = result?;
                    store.with_retained_graph(caller, |_| Ok::<_, SensitivityError>(()))?;
                    drop(store);
                    Ok(Rc::new(Self {
                        owner: Rc::clone(&self.owner),
                        parent: Some(Rc::clone(previous)),
                        member: Some(member),
                        step,
                        descriptor,
                        pairing,
                        depth,
                        retained_slots,
                    }))
                })
            })
        })
    }

    /// The immediate generated member and predecessor retained by reference.
    #[must_use]
    pub fn generated_source(&self) -> Option<(LocalUnaryMember, &Self)> {
        Some((self.member?, self.parent.as_deref()?))
    }
}

impl Context {
    /// Replay one native scalar Jacobian into a fixed local chain exactly once.
    ///
    /// # Errors
    /// Refuses changed source evidence, a non-scalar Jacobian or exhausted
    /// admission; every child Work prefix is transferred to the caller. The
    /// context and source sensitivity are consumed on every refusal.
    #[expect(
        clippy::too_many_lines,
        reason = "root preparation replays and retains one fixed-context source"
    )]
    pub fn start_local_derivative_chain(
        self,
        previous: CheckedSensitivity,
        coordinate: &str,
        limits: &LimitsOverride,
        caller: &mut Budget,
    ) -> Result<Rc<CheckedLocalChain>, SensitivityError> {
        caller.with_work_phase("bindings-local-chain", "local.start", |caller| {
            caller.work(1, AT)?;
            if previous.coordinates().len() != 1
                || previous.coordinates()[0] != coordinate
                || previous.originals().len() != 1
                || previous.inputs().len() != 1
                || previous.outputs().len() != 1
            {
                return Err(SensitivityError::Coordinates);
            }
            self.check_all_cumulative(caller)?;
            let remaining = caller.limits().work.saturating_sub(caller.usage().work);
            let mut child_limits = limits.clone();
            child_limits.work = Some(child_limits.work.unwrap_or(u64::MAX).min(remaining));
            let mut graph = Graph::new_charged(&self, &child_limits, caller)?;
            let imported = (|| {
                for obligation in previous.obligations() {
                    match obligation {
                        SensitivityObligation::Nonzero {
                            operand: NonzeroOperand::Coordinate(0),
                        } => {
                            let input = graph.term(Operator::Free(coordinate.into()), &[])?;
                            graph.nonzero_context(&[(0, input)])?;
                        }
                        SensitivityObligation::Nonzero {
                            operand: NonzeroOperand::FixedInput(key),
                        } => {
                            if !matches!(
                                self.declarations.get(key),
                                Some(crate::Declaration::Input { .. })
                            ) {
                                return Err(SensitivityError::Coordinates);
                            }
                            let input = graph.term(Operator::Free(key.clone()), &[])?;
                            graph.nonzero_context_named(&[(
                                format!("bindings:sensitivity:nonzero:fixed:{key}"),
                                input,
                            )])?;
                        }
                        SensitivityObligation::Nonzero { .. } => {
                            return Err(SensitivityError::Coordinates);
                        }
                        _ => {}
                    }
                }
                let old = previous.declarations().cas()?;
                let witness = previous
                    .jacobian()
                    .witnesses()
                    .first()
                    .ok_or(SensitivityError::WitnessMismatch)?;
                let placeholder = Budget::new(graph.budget.limits().clone())?;
                let mut accounting = std::mem::replace(&mut graph.budget, placeholder);
                let result = old.with_retained_graph(&mut accounting, |budget| {
                    std::mem::swap(&mut graph.budget, budget);
                    let result = (|| {
                        let bytes = old.export_witness(witness, &mut graph.budget)?;
                        let expected = rebuild_judgment(&mut graph, &old, witness.judgment())?;
                        let replayed = graph.budget.with_retained_payload(
                            u64::try_from(bytes.len())
                                .map_err(|_| SensitivityError::ResourceLimit)?,
                            AT,
                            |budget| graph.cas.replay(&bytes, &expected, budget),
                        )?;
                        let one = Rational::from_ratio(1, 1, &mut graph.budget)?;
                        let one = graph.constant(one)?;
                        let zero = Rational::from_ratio(0, 1, &mut graph.budget)?;
                        let zero = graph.constant(zero)?;
                        let constant = graph.cas.check_proof(
                            &graph.context,
                            &[ApplicationDraft {
                                rule: Primitive::DifferentiateConstant,
                                context: graph.context.clone(),
                                conclusion: Statement::DerivativeOn {
                                    function: one,
                                    derivative: zero,
                                    coordinate: coordinate.into(),
                                    domain: graph.domain.clone(),
                                },
                                premises: Vec::new(),
                                substitutions: Vec::new(),
                                certificate: Certificate::None,
                            }],
                            &mut graph.budget,
                        )?;
                        let chain = graph.cas.local_chain(&graph.context, &mut graph.budget)?;
                        let root = chain.import_derivative(
                            &mut graph.cas,
                            &replayed,
                            &mut graph.budget,
                        )?;
                        let one_judgment = chain.import_derivative(
                            &mut graph.cas,
                            &constant,
                            &mut graph.budget,
                        )?;
                        let (one_value, _) = chain.derivative_endpoints(&one_judgment)?;
                        Ok::<_, SensitivityError>((chain, root, replayed, one_judgment, one_value))
                    })();
                    std::mem::swap(&mut graph.budget, budget);
                    result
                });
                graph.budget = accounting;
                result
            })();
            caller.work(graph.budget.usage().work, AT)?;
            let context = graph.context.clone();
            drop(graph);
            let (chain, judgment, root_witness, one_judgment, one_value) = imported?;
            let (value, derivative) = chain.derivative_endpoints(&judgment)?;
            let descriptor = previous.outputs()[0].clone();
            let input = previous.inputs()[0].clone();
            let pairing = PairingWitness::sensitivity(&descriptor, &input)?;
            let Self {
                cas,
                registry,
                cas_limits,
                ..
            } = self;
            let owner = Rc::new(LocalOwner {
                store: Arc::new(Mutex::new(cas.into_inner())),
                chain,
                context,
                root_witness,
                one_judgment,
                one_value,
                root: previous,
                registry,
                cas_limits,
                coordinate: coordinate.into(),
                input,
            });
            let owner_slot = u64::try_from(std::mem::size_of::<LocalOwner>())
                .ok()
                .and_then(|bytes| bytes.checked_add(u64::try_from(coordinate.len()).ok()?))
                .and_then(|bytes| bytes.checked_add(owner.input.logical_extent()?))
                .and_then(|bytes| {
                    bytes.checked_add(u64::try_from(owner.root_witness.exported_byte_len()).ok()?)
                })
                .and_then(|bytes| {
                    bytes.checked_add(
                        u64::try_from(std::mem::size_of_val(owner.root_witness.hypotheses()))
                            .ok()?,
                    )
                })
                .and_then(|bytes| {
                    bytes.checked_add(
                        u64::try_from(std::mem::size_of_val(
                            owner.root_witness.judgment().residuals.as_slice(),
                        ))
                        .ok()?,
                    )
                })
                .ok_or(SensitivityError::ResourceLimit)?;
            let retained_slots = owner_slot
                .checked_add(result_slot(&descriptor, &pairing)?)
                .ok_or(SensitivityError::ResourceLimit)?;
            caller.with_retained_payload(retained_slots, AT, |caller| {
                let old = owner.root.declarations().cas()?;
                old.with_retained_graph(caller, |caller| {
                    let store = owner.lock_store()?;
                    store.with_retained_graph(caller, |_| Ok::<_, SensitivityError>(()))
                })
            })?;
            Ok(Rc::new(CheckedLocalChain {
                owner,
                parent: None,
                member: None,
                step: LocalMemberStep {
                    value,
                    derivative,
                    judgment,
                },
                descriptor,
                pairing,
                depth: 0,
                retained_slots,
            }))
        })
    }
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;
    use std::sync::{Arc, LazyLock, Mutex};

    use tracing::field::{Field, Visit};
    use tracing::span::{Attributes, Id, Record};
    use tracing::{Event, Metadata, Subscriber};

    use nrz_cas::limits::{Budget, BudgetKind, Limits, LimitsOverride};
    use nrz_cas::proof::{
        ApplicationDraft, Certificate, ChainCell, Primitive, Statement, VerifiedWitness,
    };
    use nrz_cas::syntax::Operator;
    use nrz_cas::syntax::{AtomicSort, Draft, ExpressionDraft, PredicateKind, Sort};
    use nrz_cas::{FaultKind, InvalidCode};
    use nrz_cas::{Rational, Reference};

    use super::{CheckedLocalChain, LocalUnaryMember};
    use crate::SensitivityError;
    use crate::sensitivity::SensitivityRecipe;
    use crate::sensitivity::graph::Graph;
    use crate::{Context, Declaration, Descriptor, Evidence, ExponentPolicy, Registry};

    static OBSERVERS: Mutex<()> = Mutex::new(());
    static NOOP: LazyLock<tracing::Dispatch> =
        LazyLock::new(|| tracing::Dispatch::new(tracing::subscriber::NoSubscriber::new()));

    /// Coverage keeps the same result and admission account with observation disabled.
    /// ´test:unit:sensitivity-coverage-observation-equivalence´
    #[test]
    fn sensitivity_coverage_observation_equivalence() -> Result<(), Box<dyn std::error::Error>> {
        fn run() -> Result<(u64, u64), Box<dyn std::error::Error>> {
            let builder = builder()?;
            let original = builder.parse("coverage observation", "x^2")?;
            let checked = builder.check(&original)?;
            let mut graph = Graph::new(&builder, &LimitsOverride::default())?;
            let before = graph.budget.usage().work;
            let first = graph.cover(&checked.coordinates, &original.syntax)?;
            let cold = graph.budget.usage().work - before;
            let hit = graph.cover(&checked.coordinates, &original.syntax)?;
            assert_eq!(first.root, hit.root);
            Ok((cold, graph.budget.usage().work - before))
        }

        let _guard = OBSERVERS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        LazyLock::force(&NOOP);
        let disabled = tracing::subscriber::with_default(
            tracing::subscriber::NoSubscriber::default(),
            || {
                tracing::callsite::rebuild_interest_cache();
                run()
            },
        )?;
        let spans = Arc::new(Mutex::new(Vec::new()));
        let enabled = tracing::subscriber::with_default(WorkObserver(Arc::clone(&spans)), || {
            tracing::callsite::rebuild_interest_cache();
            run()
        })?;
        assert_eq!(enabled, disabled);
        assert!(
            spans
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner)
                .iter()
                .any(|span| span.operation == "sensitivity coverage lookup")
        );
        Ok(())
    }

    #[derive(Default)]
    struct WorkSpan {
        family: String,
        operation: String,
        entry: Option<u64>,
        exit: Option<u64>,
    }

    impl Visit for WorkSpan {
        fn record_str(&mut self, field: &Field, value: &str) {
            match field.name() {
                "family" => self.family = value.into(),
                "operation" => self.operation = value.into(),
                _ => {}
            }
        }

        fn record_u64(&mut self, field: &Field, value: u64) {
            if field.name() == "work" {
                self.exit = Some(value);
                self.entry.get_or_insert(value);
            }
        }

        fn record_debug(&mut self, _field: &Field, _value: &dyn std::fmt::Debug) {}
    }

    struct WorkObserver(Arc<Mutex<Vec<WorkSpan>>>);

    impl Subscriber for WorkObserver {
        fn enabled(&self, metadata: &Metadata<'_>) -> bool {
            metadata.name() == "nrz.work.phase"
        }

        fn new_span(&self, attributes: &Attributes<'_>) -> Id {
            let mut spans = self
                .0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            let mut span = WorkSpan::default();
            attributes.record(&mut span);
            spans.push(span);
            Id::from_u64(u64::try_from(spans.len()).unwrap_or(u64::MAX))
        }

        fn record(&self, id: &Id, values: &Record<'_>) {
            let mut spans = self
                .0
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(span) = usize::try_from(id.into_u64())
                .ok()
                .and_then(|index| index.checked_sub(1))
                .and_then(|index| spans.get_mut(index))
            {
                values.record(span);
            }
        }

        fn record_follows_from(&self, _span: &Id, _follows: &Id) {}
        fn event(&self, _event: &Event<'_>) {}
        fn enter(&self, _id: &Id) {}
        fn exit(&self, _id: &Id) {}
    }

    fn builder() -> Result<Context, Box<dyn std::error::Error>> {
        let mut builder = Context::with_real_symbols(
            Registry::new(ExponentPolicy::Rational),
            Limits::default(),
            &["x"],
        )?;
        builder.declare(
            "x".into(),
            Declaration::Input {
                descriptor: Descriptor::ratio(),
                nonzero: false,
                evidence: Evidence::default(),
            },
        )?;
        Ok(builder)
    }

    fn root_with_reciprocal_source(
        reciprocal: bool,
    ) -> Result<Rc<CheckedLocalChain>, Box<dyn std::error::Error>> {
        let first = builder()?;
        let source = if reciprocal {
            let quotient = first.parse("reciprocal", "1/x")?;
            first.check_sensitivity(
                SensitivityRecipe::Reciprocal,
                &[quotient],
                &["x".into()],
                &LimitsOverride::default(),
            )?
        } else {
            let square = first.parse("square", "x^2")?;
            first.check_square_pair(&square, "x", &LimitsOverride::default())?
        };
        let mut caller = Budget::new(Limits::default())?;
        Ok(builder()?.start_local_derivative_chain(
            source,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        )?)
    }

    fn root() -> Result<Rc<CheckedLocalChain>, Box<dyn std::error::Error>> {
        root_with_reciprocal_source(false)
    }

    /// Admit the same syntax independently in the indexed receiving graph.
    fn indexed_term(
        cas: &mut nrz_cas::Cas,
        context: &nrz_cas::Handle,
        operator: Operator,
        operands: &[nrz_cas::Handle],
        budget: &mut Budget,
    ) -> Result<nrz_cas::Handle, Box<dyn std::error::Error>> {
        let header = cas.context_header(context, budget)?;
        let draft = Draft::Expression(ExpressionDraft {
            space: None,
            operator,
            sort: Sort::Value(AtomicSort::Scalar(nrz_cas::syntax::Field::Real)),
            header: Reference::Existing(header),
            scope: Vec::new(),
            binding: None,
            operands: operands.iter().cloned().map(Reference::Existing).collect(),
        });
        Ok(cas.admit(&[draft], budget)?.remove(0))
    }

    /// Independently check the same ordered member sequence in the indexed route.
    fn indexed_members(
        root: &CheckedLocalChain,
        members: &[LocalUnaryMember],
        cas: &mut nrz_cas::Cas,
        budget: &mut Budget,
    ) -> Result<VerifiedWitness, Box<dyn std::error::Error>> {
        let context = &root.owner.context;
        let (mut value, mut derivative) = match &root.owner.root_witness.judgment().statement {
            Statement::Jacobian { input, output, .. } => {
                let values = cas.operands(input, budget)?;
                let derivatives = cas.operands(output, budget)?;
                (
                    values.first().cloned().ok_or("empty Jacobian input")?,
                    derivatives
                        .first()
                        .cloned()
                        .ok_or("empty Jacobian output")?,
                )
            }
            _ => return Err("expected Jacobian".into()),
        };
        let one_literal = Rational::from_ratio(1, 1, budget)?;
        let one = indexed_term(cas, context, Operator::Rational(one_literal), &[], budget)?;
        let zero_literal = Rational::from_ratio(0, 1, budget)?;
        let zero = indexed_term(cas, context, Operator::Rational(zero_literal), &[], budget)?;
        let domain = cas.admissible_region(context, budget)?;
        let constant = cas.check_proof(
            context,
            &[ApplicationDraft {
                rule: Primitive::DifferentiateConstant,
                context: context.clone(),
                conclusion: Statement::DerivativeOn {
                    function: one.clone(),
                    derivative: zero,
                    coordinate: "x".into(),
                    domain,
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            budget,
        )?;
        let first = ChainCell { row: 0, column: 0 };
        let mut previous = root.owner.root_witness.clone();
        for member in members {
            let (next_value, local) = match member {
                LocalUnaryMember::Square => {
                    let squared = indexed_term(
                        cas,
                        context,
                        Operator::IntegerPower(2),
                        std::slice::from_ref(&value),
                        budget,
                    )?;
                    let two = Rational::from_ratio(2, 1, budget)?;
                    let two = indexed_term(cas, context, Operator::Rational(two), &[], budget)?;
                    let power = indexed_term(
                        cas,
                        context,
                        Operator::IntegerPower(1),
                        std::slice::from_ref(&value),
                        budget,
                    )?;
                    let local = indexed_term(cas, context, Operator::Mul, &[two, power], budget)?;
                    (squared, local)
                }
                LocalUnaryMember::Reciprocal => {
                    let quotient = indexed_term(
                        cas,
                        context,
                        Operator::Div,
                        &[one.clone(), value.clone()],
                        budget,
                    )?;
                    let squared = indexed_term(
                        cas,
                        context,
                        Operator::IntegerPower(2),
                        std::slice::from_ref(&quotient),
                        budget,
                    )?;
                    let local = indexed_term(cas, context, Operator::Neg, &[squared], budget)?;
                    (quotient, local)
                }
            };
            let next_derivative =
                indexed_term(cas, context, Operator::Mul, &[local, derivative], budget)?;
            let witnesses = match member {
                LocalUnaryMember::Square => vec![(&previous, first)],
                LocalUnaryMember::Reciprocal => vec![(&constant, first), (&previous, first)],
            };
            let next = cas.check_chain_step(
                context,
                &next_value,
                &next_derivative,
                "x",
                &witnesses,
                budget,
            )?;
            value = next_value;
            derivative = next_derivative;
            previous = next;
        }
        Ok(previous)
    }

    /// The owner's Reciprocal proof exports as the same indexed theorem with its guard.
    /// ´test:unit:derivative-local-owner-reciprocal-export´
    #[test]
    fn derivative_local_owner_reciprocal_export() -> Result<(), Box<dyn std::error::Error>> {
        let root = root()?;
        let mut caller = Budget::new(Limits::default())?;
        let square = root.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        )?;
        let reciprocal = square.append(
            LocalUnaryMember::Reciprocal,
            &LimitsOverride::default(),
            &mut caller,
        )?;
        let context = root.owner.context.clone();
        let mut cas = root.owner.lock_store()?;
        let mut budget = Budget::new(Limits::default())?;
        let expected = indexed_members(
            &root,
            &[LocalUnaryMember::Square, LocalUnaryMember::Reciprocal],
            &mut cas,
            &mut budget,
        )?;
        let exported = root.owner.chain.export(
            &mut cas,
            &reciprocal.step.judgment,
            expected.judgment(),
            &mut budget,
        )?;
        assert_eq!(exported.judgment(), expected.judgment());
        let [guard] = exported.judgment().residuals.as_slice() else {
            return Err("expected one reduced nonzero guard".into());
        };
        assert_eq!(guard.home, context);
        assert_eq!(
            cas.predicate_kind(&guard.predicate, &mut budget)?,
            &PredicateKind::NonZero
        );
        let arguments = cas.predicate_arguments(&guard.predicate, &mut budget)?;
        let [subject] = arguments.as_slice() else {
            return Err("expected one nonzero subject".into());
        };
        assert!(
            matches!(cas.expression(subject, &mut budget)?.0, Operator::Free(name) if name == "x")
        );
        drop(cas);
        Ok(())
    }

    fn square_at_work_boundary(
        current: &Rc<CheckedLocalChain>,
    ) -> Result<Rc<CheckedLocalChain>, Box<dyn std::error::Error>> {
        let before = current
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        let mut below = Budget::new(Limits {
            work: 4_640,
            ..Limits::default()
        })?;
        let refusal = current.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut below,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        assert!(below.usage().work > 133);
        let after = current
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        assert_eq!(before, after);
        let mut exact = Budget::new(Limits {
            work: 4_641,
            ..Limits::default()
        })?;
        let next = current.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut exact,
        )?;
        assert_eq!(exact.usage().work, 4_641);
        Ok(next)
    }

    /// The native Jacobian enters once and local unary laws retain one owner.
    /// ´test:unit:derivative-local-owner-root-and-members´
    #[test]
    fn derivative_local_owner_root_and_members() -> Result<(), Box<dyn std::error::Error>> {
        let root = root()?;
        let mut caller = Budget::new(Limits::default())?;
        let fourth = root.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        )?;
        let reciprocal = fourth.append(
            LocalUnaryMember::Reciprocal,
            &LimitsOverride::default(),
            &mut caller,
        )?;
        assert_eq!(reciprocal.depth(), 2);
        assert_eq!(
            reciprocal.generated_source().map(|(law, _)| law),
            Some(LocalUnaryMember::Reciprocal)
        );
        assert!(Rc::ptr_eq(&root.owner, &reciprocal.owner));
        Ok(())
    }

    /// Native handoff accepts only this owner's immediate member and checked cells.
    /// ´test:unit:derivative-local-owner-native-pair-identity´
    #[test]
    fn derivative_local_owner_native_pair_identity() -> Result<(), Box<dyn std::error::Error>> {
        let first = root()?;
        let mut caller = Budget::new(Limits::default())?;
        first.authenticate_native_pair(None, None, "x", &mut caller)?;
        // One bindings entry unit and three CAS cell checks make the exact handoff 4 Work.
        for (limit, success) in [(4, true), (3, false)] {
            let mut boundary = Budget::new(Limits {
                work: limit,
                ..Limits::default()
            })?;
            let result = first.authenticate_native_pair(None, None, "x", &mut boundary);
            if success {
                result?;
                assert_eq!(boundary.usage().work, 4);
            } else {
                assert!(matches!(result, Err(SensitivityError::Algebra(fault))
                    if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })));
                assert_eq!(boundary.usage().work, 1);
            }
        }
        let square = first.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        )?;
        square.authenticate_native_pair(
            Some(&first),
            Some(LocalUnaryMember::Square),
            "x",
            &mut caller,
        )?;
        let other = root()?;
        assert!(matches!(
            square.authenticate_native_pair(
                Some(&other),
                Some(LocalUnaryMember::Square),
                "x",
                &mut caller,
            ),
            Err(SensitivityError::WitnessMismatch)
        ));
        assert!(matches!(
            square.authenticate_native_pair(
                Some(&first),
                Some(LocalUnaryMember::Reciprocal),
                "x",
                &mut caller,
            ),
            Err(SensitivityError::WitnessMismatch)
        ));
        assert!(matches!(
            square.authenticate_native_pair(
                Some(&first),
                Some(LocalUnaryMember::Square),
                "other",
                &mut caller,
            ),
            Err(SensitivityError::WitnessMismatch)
        ));
        Ok(())
    }

    /// A predecessor from another chain never enters this fixed context owner.
    /// ´test:unit:derivative-local-owner-foreign-source´
    #[test]
    fn derivative_local_owner_foreign_source() -> Result<(), Box<dyn std::error::Error>> {
        let first = root()?;
        let foreign = root()?;
        let mut caller = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        let refusal = first.append_from(
            &foreign,
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if fault.kind == FaultKind::Invalid(InvalidCode::ForeignHandle))
        );
        assert_eq!(caller.usage().work, 1);
        let mut below = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        let refusal = first.append_from(
            &foreign,
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut below,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        Ok(())
    }

    /// A callback holding the store cannot recursively append to that store.
    /// ´test:unit:derivative-local-owner-recursive-store-refusal´
    #[test]
    fn derivative_local_owner_recursive_store_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let root = root()?;
        let before = root.owner.lock_store()?.counts().payload_bytes;
        let mut caller = Budget::new(Limits::default())?;
        let refusal = root.with_retained_graph(&mut caller, |caller| {
            root.append(LocalUnaryMember::Square, &LimitsOverride::default(), caller)
        });
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if fault.kind == FaultKind::Invalid(nrz_cas::InvalidCode::Context))
        );
        assert_eq!(root.owner.lock_store()?.counts().payload_bytes, before);
        assert!(caller.usage().work > 0);
        Ok(())
    }

    /// A panic while a caller holds the shared store poisons subsequent entries.
    /// # Panics
    /// Panics inside the operation deliberately; the control catches that panic.
    /// ´test:unit:derivative-local-owner-poisoned-store´
    #[test]
    fn derivative_local_owner_poisoned_store() -> Result<(), Box<dyn std::error::Error>> {
        let root = root()?;
        let mut caller = Budget::new(Limits::default())?;
        let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _result =
                root.with_retained_graph(&mut caller, |_| -> Result<(), SensitivityError> {
                    panic!("deliberately poison the retained store")
                });
        }));
        assert!(panicked.is_err());
        let refusal = root.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if fault.kind == FaultKind::Invalid(InvalidCode::Reference))
        );
        Ok(())
    }

    /// The caller-side receipt covers the complete Square append Work.
    /// ´test:unit:derivative-local-owner-append-receipt´
    #[test]
    fn derivative_local_owner_append_receipt() -> Result<(), Box<dyn std::error::Error>> {
        let _guard = OBSERVERS
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        LazyLock::force(&NOOP);
        let root = root()?;
        let spans = Arc::new(Mutex::new(Vec::new()));
        let mut caller = Budget::new(Limits::default())?;
        tracing::subscriber::with_default(WorkObserver(Arc::clone(&spans)), || {
            tracing::callsite::rebuild_interest_cache();
            root.append(
                LocalUnaryMember::Square,
                &LimitsOverride::default(),
                &mut caller,
            )
        })?;
        assert_eq!(caller.usage().work, 4_641);
        let append = {
            let spans = spans
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            spans
                .iter()
                .filter(|span| {
                    span.family == "bindings-local-chain" && span.operation == "local.append"
                })
                .map(|span| (span.entry, span.exit))
                .collect::<Vec<_>>()
        };
        assert_eq!(append, [(Some(0), Some(4_641))]);
        Ok(())
    }

    /// One local Square layer pays the same Work at depths two and six.
    /// ´test:unit:derivative-local-owner-depth-work´
    #[test]
    fn derivative_local_owner_depth_work() -> Result<(), Box<dyn std::error::Error>> {
        let mut current = root()?;
        let mut caller = Budget::new(Limits::default())?;
        let mut second = None;
        let mut sixth = None;
        for depth in 1..=6 {
            let spent = if depth == 2 || depth == 6 {
                current = square_at_work_boundary(&current)?;
                4_641
            } else {
                let before = caller.usage().work;
                current = current.append(
                    LocalUnaryMember::Square,
                    &LimitsOverride::default(),
                    &mut caller,
                )?;
                caller.usage().work - before
            };
            if depth == 2 {
                second = Some(spent);
            }
            if depth == 6 {
                sixth = Some(spent);
            }
        }
        assert_eq!(second, Some(4_641));
        assert_eq!(sixth, second);
        Ok(())
    }

    fn reciprocal_at_work_boundary(
        current: &Rc<CheckedLocalChain>,
    ) -> Result<Rc<CheckedLocalChain>, Box<dyn std::error::Error>> {
        let before = current.owner.lock_store()?.counts().payload_bytes;
        let mut below = Budget::new(Limits {
            work: 9_602,
            ..Limits::default()
        })?;
        let refusal = current.append(
            LocalUnaryMember::Reciprocal,
            &LimitsOverride::default(),
            &mut below,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        assert_eq!(current.owner.lock_store()?.counts().payload_bytes, before);
        let mut exact = Budget::new(Limits {
            work: 9_603,
            ..Limits::default()
        })?;
        let accepted = current.append(
            LocalUnaryMember::Reciprocal,
            &LimitsOverride::default(),
            &mut exact,
        )?;
        assert_eq!(exact.usage().work, 9_603);
        Ok(accepted)
    }

    /// Unknown and discharged Reciprocal guards keep their provenance at depths two and six.
    /// A physical Square root cannot be the literal-zero denominator; the CAS
    /// `cas_local_chain_reciprocal_depth_work` control covers its refuted guard.
    /// ´test:unit:derivative-local-owner-reciprocal-depth-work´
    #[test]
    fn derivative_local_owner_reciprocal_depth_work() -> Result<(), Box<dyn std::error::Error>> {
        for discharged in [false, true] {
            let root = root_with_reciprocal_source(discharged)?;
            let mut current = Rc::clone(&root);
            let mut caller = Budget::new(Limits::default())?;
            let mut members = Vec::new();
            let mut snapshots = Vec::new();
            let mut second = None;
            let mut sixth = None;
            for depth in 1..=6 {
                let law = if depth % 2 == 0 {
                    LocalUnaryMember::Reciprocal
                } else {
                    LocalUnaryMember::Square
                };
                let spent = if !discharged && (depth == 2 || depth == 6) {
                    current = reciprocal_at_work_boundary(&current)?;
                    9_603
                } else {
                    let before = caller.usage().work;
                    current = current.append(law, &LimitsOverride::default(), &mut caller)?;
                    caller.usage().work - before
                };
                members.push(law);
                if depth == 2 || depth == 6 {
                    snapshots.push((Rc::clone(&current), members.clone()));
                }
                if depth == 2 {
                    second = Some(spent);
                }
                if depth == 6 {
                    sixth = Some(spent);
                }
            }
            assert_eq!(second, sixth);
            let mut first_guards = None;
            for (step, members) in snapshots {
                let mut cas = root.owner.lock_store()?;
                let mut meter = Budget::new(Limits::default())?;
                let expected = indexed_members(&root, &members, &mut cas, &mut meter)?;
                let exported = root.owner.chain.export(
                    &mut cas,
                    &step.step.judgment,
                    expected.judgment(),
                    &mut meter,
                )?;
                assert_eq!(exported.judgment(), expected.judgment());
                if discharged {
                    assert_eq!(exported.judgment().residuals.len(), 0);
                    assert_ne!(exported.hypotheses().len(), 0);
                } else {
                    let [guard] = exported.judgment().residuals.as_slice() else {
                        return Err("expected one reduced nonzero guard".into());
                    };
                    assert_eq!(guard.home, root.owner.context);
                    assert_eq!(
                        cas.predicate_kind(&guard.predicate, &mut meter)?,
                        &PredicateKind::NonZero
                    );
                    let arguments = cas.predicate_arguments(&guard.predicate, &mut meter)?;
                    let [subject] = arguments.as_slice() else {
                        return Err("expected one nonzero subject".into());
                    };
                    assert!(
                        matches!(cas.expression(subject, &mut meter)?.0, Operator::Free(name) if name == "x")
                    );
                    if let Some(prior) = &first_guards {
                        assert_eq!(&exported.judgment().residuals, prior);
                    } else {
                        first_guards = Some(exported.judgment().residuals.clone());
                    }
                }
                drop(cas);
            }
        }
        Ok(())
    }

    /// Unrelated checked cells do not change a cited member step's Work.
    /// ´test:unit:derivative-local-owner-unrelated-store-work´
    #[test]
    fn derivative_local_owner_unrelated_store_work() -> Result<(), Box<dyn std::error::Error>> {
        let baseline = root()?;
        let mut baseline_caller = Budget::new(Limits::default())?;
        baseline.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut baseline_caller,
        )?;
        let expanded = root()?;
        {
            let mut store = expanded.owner.store.lock().map_err(|_| "poisoned")?;
            let mut insertion = Budget::new(Limits::default())?;
            for value in 1..=128 {
                let literal = nrz_cas::Rational::from_ratio(value, 1, &mut insertion)?;
                expanded.owner.chain.append_expression(
                    &mut store,
                    Operator::Rational(literal),
                    &[],
                    &mut insertion,
                )?;
            }
        }
        let mut expanded_caller = Budget::new(Limits::default())?;
        expanded.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut expanded_caller,
        )?;
        assert_eq!(expanded_caller.usage().work, baseline_caller.usage().work);
        Ok(())
    }

    fn staged_attempt(headroom: u64, succeeds: bool) -> Result<(), Box<dyn std::error::Error>> {
        let root = root()?;
        let before = root
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        let limits = Limits {
            staged_payload_bytes: headroom + 37,
            ..Limits::default()
        };
        let mut caller = Budget::new(limits)?;
        let result = caller.with_retained_payload(37, super::AT, |budget| {
            root.append(LocalUnaryMember::Square, &LimitsOverride::default(), budget)
        });
        if succeeds {
            result?;
        } else {
            let error = result.expect_err("one-below staged headroom must refuse");
            assert!(
                matches!(error, SensitivityError::Algebra(fault) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::StagedPayloadBytes, .. }))
            );
            let after = root
                .owner
                .store
                .lock()
                .map_err(|_| "poisoned")?
                .counts()
                .payload_bytes;
            assert_eq!(before, after);
            assert!(caller.usage().work > 133);
        }
        Ok(())
    }

    /// One Square layer fits 75,017 bytes of caller headroom and refuses one below.
    /// ´test:unit:derivative-local-owner-staged-headroom´
    #[test]
    fn derivative_local_owner_staged_headroom() -> Result<(), Box<dyn std::error::Error>> {
        staged_attempt(75_017, true)?;
        staged_attempt(75_016, false)?;
        Ok(())
    }

    fn staged_with_other_owner(
        headroom: u64,
        succeeds: bool,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let other = root()?;
        let root = root()?;
        let mut measure = Budget::new(Limits::default())?;
        let ceiling = measure.limits().staged_payload_bytes;
        let unrelated = other.with_retained_graph(&mut measure, |budget| {
            Ok::<_, SensitivityError>(ceiling.saturating_sub(budget.staged_payload_headroom()))
        })?;
        let mut caller = Budget::new(Limits {
            staged_payload_bytes: unrelated
                .checked_add(headroom)
                .ok_or("staged limit overflow")?,
            ..Limits::default()
        })?;
        let before = root.owner.lock_store()?.counts().payload_bytes;
        let attempt = other.with_retained_graph(&mut caller, |budget| {
            root.append(LocalUnaryMember::Square, &LimitsOverride::default(), budget)
        });
        if succeeds {
            attempt?;
        } else {
            assert!(
                matches!(attempt, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::StagedPayloadBytes, .. }))
            );
            assert_eq!(root.owner.lock_store()?.counts().payload_bytes, before);
        }
        Ok(())
    }

    /// An unrelated registered owner is deducted before the child staged cap.
    /// ´test:unit:derivative-local-owner-registered-headroom´
    #[test]
    fn derivative_local_owner_registered_headroom() -> Result<(), Box<dyn std::error::Error>> {
        staged_with_other_owner(75_017, true)?;
        staged_with_other_owner(75_016, false)?;
        Ok(())
    }

    /// The caller pays 4,641 Work for one Square layer; its next entry cannot restart that allowance.
    /// ´test:unit:derivative-local-owner-work-boundary´
    #[test]
    fn derivative_local_owner_work_boundary() -> Result<(), Box<dyn std::error::Error>> {
        let first = root()?;
        let limits = Limits {
            work: 4_641,
            ..Limits::default()
        };
        let mut caller = Budget::new(limits)?;
        first.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        )?;
        assert_eq!(caller.usage().work, 4_641);
        let second = first.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(
            matches!(second, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        let root = root()?;
        let before = root
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        let limits = Limits {
            work: 4_640,
            ..Limits::default()
        };
        let mut caller = Budget::new(limits)?;
        let refusal = root.append(
            LocalUnaryMember::Square,
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        assert!(caller.usage().work > 133);
        let after = root
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        assert_eq!(before, after);
        Ok(())
    }

    /// A replay refusal transfers root preparation's spent prefix and publishes no owner.
    /// ´test:unit:derivative-local-owner-root-replay-work´
    #[test]
    fn derivative_local_owner_root_replay_work() -> Result<(), Box<dyn std::error::Error>> {
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let source = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let mut caller = Budget::new(Limits::default())?;
        let result = builder()?.start_local_derivative_chain(
            source,
            "x",
            &LimitsOverride {
                work: Some(10_000),
                ..LimitsOverride::default()
            },
            &mut caller,
        );
        assert!(
            matches!(result, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }) && fault.location.operation == "typed proof admission")
        );
        assert!(caller.usage().work > 10_000);
        Ok(())
    }

    /// A wrong root coordinate refuses after its prepaid entry without an owner.
    /// ´test:unit:derivative-local-owner-start-coordinate-refusal´
    #[test]
    fn derivative_local_owner_start_coordinate_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let source = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let mut caller = Budget::new(Limits::default())?;
        let refusal = builder()?.start_local_derivative_chain(
            source,
            "other",
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(matches!(refusal, Err(SensitivityError::Coordinates)));
        assert_eq!(caller.usage().work, 1);
        Ok(())
    }

    /// A child Work refusal after a partial charge transfers its spent prefix.
    /// ´test:unit:derivative-local-owner-early-child-work´
    #[test]
    fn derivative_local_owner_early_child_work() -> Result<(), Box<dyn std::error::Error>> {
        let root = root()?;
        let before = root
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        let mut zero = Budget::new(Limits::default())?;
        let empty_child = root.append(
            LocalUnaryMember::Square,
            &LimitsOverride {
                work: Some(0),
                ..LimitsOverride::default()
            },
            &mut zero,
        );
        assert!(
            matches!(empty_child, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        let mut found = false;
        for allowance in [128, 256, 512, 1_024] {
            let mut caller = Budget::new(Limits::default())?;
            let spent_child = root.append(
                LocalUnaryMember::Square,
                &LimitsOverride {
                    work: Some(allowance),
                    ..LimitsOverride::default()
                },
                &mut caller,
            );
            if matches!(spent_child, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
                && caller.usage().work > zero.usage().work
            {
                found = true;
                break;
            }
        }
        assert!(
            found,
            "a bounded child allowance must charge before refusing"
        );
        let after = root
            .owner
            .store
            .lock()
            .map_err(|_| "poisoned")?
            .counts()
            .payload_bytes;
        assert_eq!(before, after);
        Ok(())
    }
}
