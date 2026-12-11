// SPDX-License-Identifier: AGPL-3.0-only
//! Indexed and supplied scalar proof inputs over the same checked graph.

use std::borrow::Cow;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};

use super::common::{TestResult, default_budget};
use crate::budget::Budget;
use crate::conditions::{
    ConditionClosure, ConditionSource, ConditionStatus, Conditions, Evidence, GuardKind,
    IndexedConditions, Obligation, Reduction, ReductionResult,
};
use crate::derivative_check::{
    DerivativePremise, DerivativePremises, formula, ordered_derivatives,
};
use crate::error::{Fault, FaultKind, InvalidCode, Location};
use crate::graph::{Cas, Handle, LogicalId, Reference, State};
use crate::model::{AtomicSort, Declaration, Environment, Field, Operator, PredicateKind, Sort};
use crate::number::Rational;
use crate::rule::Primitive;
use crate::rule_check::{BorrowedTerm, TermReader};
use crate::scalar_model::Relation;

const AT: Location = Location::new("proof seam control");

struct Fixture {
    cas: Cas,
    header: Handle,
    context: Handle,
    domain: Handle,
    x: Handle,
    zero: Handle,
    one: Handle,
}

impl Fixture {
    fn new() -> TestResult<Self> {
        use crate::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
        use crate::syntax::Draft;

        let mut cas = Cas::new(crate::limits::Limits::default())?;
        let sort = Sort::Value(AtomicSort::Scalar(Field::Real));
        let roots = cas.admit(
            &[
                Draft::Header(HeaderDraft::Core(Environment {
                    field: Field::Real,
                    declarations: vec![Declaration {
                        key: "x".into(),
                        display_name: "x".into(),
                        sort,
                    }],
                    ..Environment::default()
                })),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Real("x".into()),
                    expression: RegionExpr::Ambient,
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Local(0),
                    admissible: Reference::Local(1),
                    assumptions: Vec::new(),
                }),
            ],
            &mut default_budget()?,
        )?;
        let header = roots.first().ok_or("header")?.clone();
        let domain = roots.get(1).ok_or("domain")?.clone();
        let context = roots.get(2).ok_or("context")?.clone();
        let mut result = Self {
            cas,
            header,
            context,
            domain,
            x: roots[0].clone(),
            zero: roots[0].clone(),
            one: roots[0].clone(),
        };
        result.x = result.term(Operator::Free("x".into()), &[])?;
        result.zero = result.number("0")?;
        result.one = result.number("1")?;
        Ok(result)
    }

    fn term(&mut self, operator: Operator, operands: &[Handle]) -> TestResult<Handle> {
        use crate::syntax::{Draft, ExpressionDraft};
        let values = self.cas.admit(
            &[Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(self.header.clone()),
                scope: Vec::new(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
                operator,
                binding: None,
                operands: operands.iter().cloned().map(Reference::Existing).collect(),
            })],
            &mut default_budget()?,
        )?;
        Ok(values.first().ok_or("expression")?.clone())
    }

    fn number(&mut self, text: &str) -> TestResult<Handle> {
        self.term(
            Operator::Rational(Rational::parse(text, &mut default_budget()?)?),
            &[],
        )
    }

    fn predicate(&mut self, kind: PredicateKind, arguments: &[Handle]) -> TestResult<Handle> {
        use crate::syntax::Draft;
        let values = self.cas.admit(
            &[Draft::Condition {
                header: Reference::Existing(self.header.clone()),
                scope: Vec::new(),
                kind,
                arguments: arguments.iter().cloned().map(Reference::Existing).collect(),
            }],
            &mut default_budget()?,
        )?;
        Ok(values.first().ok_or("predicate")?.clone())
    }

    fn region(&mut self, predicate: &Handle, truth: bool) -> TestResult<Handle> {
        use crate::domain::{AmbientDomain, RegionDraft, RegionExpr};
        use crate::syntax::Draft;
        let expression = if truth {
            RegionExpr::GuardTrue {
                base: Reference::Existing(self.domain.clone()),
                predicate: Reference::Existing(predicate.clone()),
            }
        } else {
            RegionExpr::GuardFalse {
                base: Reference::Existing(self.domain.clone()),
                predicate: Reference::Existing(predicate.clone()),
            }
        };
        let values = self.cas.admit(
            &[Draft::Region(RegionDraft {
                header: Reference::Existing(self.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Real("x".into()),
                expression,
            })],
            &mut default_budget()?,
        )?;
        Ok(values.first().ok_or("region")?.clone())
    }
}

/// A separate checked-term snapshot with outcomes captured from the indexed source.
#[derive(Default)]
struct Mirror {
    terms: BTreeMap<LogicalId, (Operator, Vec<LogicalId>)>,
    nonzero: BTreeMap<LogicalId, Evidence>,
    assumptions: BTreeMap<Obligation, Evidence>,
    reductions: BTreeMap<LogicalId, Reduction>,
    reduction_reads: Cell<usize>,
}

impl Mirror {
    fn terms(state: &State, handles: &[&Handle]) -> TestResult<Self> {
        let mut result = Self::default();
        let mut budget = default_budget()?;
        for handle in handles {
            let id = handle.logical_id();
            let term = state.expression(id, &mut budget)?;
            result
                .terms
                .insert(id, (term.operator.clone(), term.operands.clone()));
        }
        Ok(result)
    }

    fn capture(&mut self, indexed: &IndexedConditions<'_>, nodes: &[LogicalId]) -> TestResult {
        for &node in nodes {
            self.nonzero.insert(
                node,
                indexed.nonzero(node, &mut default_budget()?)?.into_owned(),
            );
        }
        Ok(())
    }

    fn capture_assumption(
        &mut self,
        indexed: &IndexedConditions<'_>,
        obligation: Obligation,
    ) -> TestResult {
        self.assumptions.insert(
            obligation,
            indexed
                .assumption(obligation, &mut default_budget()?)?
                .into_owned(),
        );
        Ok(())
    }
}

impl TermReader for Mirror {
    type Node = LogicalId;

    fn term(
        &self,
        id: LogicalId,
        _budget: &mut Budget,
    ) -> Result<BorrowedTerm<'_, LogicalId>, Fault> {
        let (operator, operands) = self
            .terms
            .get(&id)
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?;
        Ok(BorrowedTerm { operator, operands })
    }
}

impl ConditionSource for Mirror {
    type Frame = LogicalId;

    fn nonzero(&self, node: LogicalId, _budget: &mut Budget) -> Result<Cow<'_, Evidence>, Fault> {
        self.nonzero
            .get(&node)
            .map(Cow::Borrowed)
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))
    }

    fn assumption(
        &self,
        obligation: Obligation,
        _budget: &mut Budget,
    ) -> Result<Cow<'_, Evidence>, Fault> {
        self.assumptions
            .get(&obligation)
            .map(Cow::Borrowed)
            .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))
    }

    fn reduction(
        &self,
        node: LogicalId,
        _budget: &mut Budget,
    ) -> ReductionResult<'_, LogicalId, LogicalId> {
        self.reduction_reads.set(self.reduction_reads.get() + 1);
        Ok(self.reductions.get(&node))
    }
}

fn check_requirement(
    indexed: &IndexedConditions<'_>,
    mirror: &Mirror,
    obligation: Obligation,
    expected: Result<ConditionStatus, FaultKind>,
) -> TestResult<Conditions> {
    let mut ordinary = Conditions::default();
    let mut supplied = Conditions::default();
    let indexed_result = ordinary
        .require_with(indexed, obligation, &mut default_budget()?)
        .map_err(|fault| fault.kind);
    let supplied_result = supplied
        .require_with(mirror, obligation, &mut default_budget()?)
        .map_err(|fault| fault.kind);
    assert_eq!(indexed_result, supplied_result);
    assert_eq!(indexed_result, expected);
    assert_eq!(ordinary, supplied);
    Ok(ordinary)
}

fn check_endpoint(
    indexed: &IndexedConditions<'_>,
    mirror: &Mirror,
    root: LogicalId,
    expected: Result<(), FaultKind>,
) -> TestResult {
    let mut ordinary = Conditions::default();
    let mut supplied = Conditions::default();
    let indexed_result = ordinary
        .endpoint_with(indexed, root, &mut default_budget()?)
        .map_err(|fault| fault.kind);
    let supplied_result = supplied
        .endpoint_with(mirror, root, &mut default_budget()?)
        .map_err(|fault| fault.kind);
    assert_eq!(indexed_result, supplied_result);
    assert_eq!(indexed_result, expected);
    assert_eq!(ordinary, supplied);
    Ok(())
}

fn nonzero(term: LogicalId) -> Obligation {
    Obligation {
        kind: GuardKind::NonZero,
        term,
    }
}

fn check_assumption_provenance(fixture: &mut Fixture, x: &Handle) -> TestResult {
    let predicate = fixture.predicate(PredicateKind::NonZero, std::slice::from_ref(x))?;
    let root = fixture.cas.admit(
        &[crate::syntax::Draft::Context(
            crate::domain::ContextDraft::Root {
                header: Reference::Existing(fixture.header.clone()),
                admissible: Reference::Existing(fixture.domain.clone()),
                assumptions: vec![crate::domain::AssumptionDraft {
                    key: "x-nonzero".into(),
                    condition: Reference::Existing(predicate.clone()),
                }],
            },
        )],
        &mut default_budget()?,
    )?;
    let keyed = IndexedConditions {
        state: &fixture.cas.state,
        context: root[0].logical_id(),
    };
    let mut keyed_mirror = Mirror::terms(&fixture.cas.state, &[x])?;
    keyed_mirror.capture(&keyed, &[x.logical_id()])?;
    assert_eq!(
        check_requirement(
            &keyed,
            &keyed_mirror,
            nonzero(x.logical_id()),
            Ok(ConditionStatus::Assumed)
        )?
        .hypotheses
        .len(),
        1
    );

    let region = fixture.region(&predicate, true)?;
    let local = fixture.cas.admit(
        &[crate::syntax::Draft::Context(
            crate::domain::ContextDraft::Local {
                parent: Reference::Existing(fixture.context.clone()),
                region: Reference::Existing(region),
                hypotheses: vec![crate::domain::AssumptionDraft {
                    key: "local-x".into(),
                    condition: Reference::Existing(predicate),
                }],
            },
        )],
        &mut default_budget()?,
    )?;
    let qualified = IndexedConditions {
        state: &fixture.cas.state,
        context: local[0].logical_id(),
    };
    let mut qualified_mirror = Mirror::terms(&fixture.cas.state, &[x])?;
    qualified_mirror.capture(&qualified, &[x.logical_id()])?;
    assert_eq!(
        check_requirement(
            &qualified,
            &qualified_mirror,
            nonzero(x.logical_id()),
            Ok(ConditionStatus::Assumed)
        )?
        .qualified
        .len(),
        1
    );
    Ok(())
}

/// Both routes retain the same proven, assumed, qualified, refused and residual conditions.
/// ´test:unit:condition-outcome-seam´
#[test]
fn indexed_and_supplied_conditions_agree() -> TestResult {
    let mut fixture = Fixture::new()?;
    let x = fixture.x.clone();
    let one = fixture.one.clone();
    let zero = fixture.zero.clone();
    let square = fixture.term(Operator::IntegerPower(2), std::slice::from_ref(&x))?;
    let div_zero = fixture.term(Operator::Div, &[one.clone(), zero.clone()])?;
    let mut mirror = Mirror::terms(&fixture.cas.state, &[&x, &one, &zero, &square, &div_zero])?;
    let indexed = IndexedConditions {
        state: &fixture.cas.state,
        context: fixture.context.logical_id(),
    };
    mirror.capture(
        &indexed,
        &[
            x.logical_id(),
            one.logical_id(),
            zero.logical_id(),
            square.logical_id(),
        ],
    )?;
    let defined = Obligation {
        kind: GuardKind::Defined,
        term: x.logical_id(),
    };
    mirror.capture_assumption(&indexed, defined)?;
    assert_eq!(
        check_requirement(
            &indexed,
            &mirror,
            nonzero(one.logical_id()),
            Ok(ConditionStatus::Proven)
        )?
        .residuals
        .len(),
        0
    );
    assert_eq!(
        check_requirement(
            &indexed,
            &mirror,
            nonzero(square.logical_id()),
            Ok(ConditionStatus::Unknown)
        )?
        .residuals
        .len(),
        1
    );
    check_requirement(&indexed, &mirror, defined, Ok(ConditionStatus::Unknown))?;
    check_endpoint(
        &indexed,
        &mirror,
        div_zero.logical_id(),
        Err(FaultKind::Invalid(InvalidCode::RefutedDomain)),
    )?;

    check_assumption_provenance(&mut fixture, &x)
}

fn checked_reduction(
    requirements: BTreeSet<Obligation>,
    residuals: BTreeSet<Obligation>,
    children: Vec<LogicalId>,
) -> Reduction {
    Reduction {
        requirements,
        residuals,
        hypotheses: BTreeSet::new(),
        qualified: BTreeSet::new(),
        children,
    }
}

fn install_reductions(mirror: &mut Mirror, powers: &[Handle], depth: usize, ordinary: &Conditions) {
    let power = powers[depth].logical_id();
    let residuals = ordinary.residuals.clone();
    if depth == 4 {
        let shared = powers[2].logical_id();
        mirror.reductions.insert(
            shared,
            checked_reduction(
                BTreeSet::from([
                    nonzero(powers[1].logical_id()),
                    nonzero(powers[0].logical_id()),
                ]),
                residuals.clone(),
                Vec::new(),
            ),
        );
        mirror.reductions.insert(
            power,
            checked_reduction(
                BTreeSet::from([nonzero(powers[3].logical_id()), nonzero(shared)]),
                residuals,
                vec![shared, shared],
            ),
        );
    } else {
        let mut requirements = ordinary.requirements.clone();
        requirements.remove(&nonzero(power));
        mirror.reductions.insert(
            power,
            checked_reduction(requirements, residuals, Vec::new()),
        );
    }
}

fn check_reduction_refusals(
    mirror: &mut Mirror,
    root: Obligation,
    supplied: &ConditionClosure,
) -> TestResult {
    mirror
        .reductions
        .get_mut(&root.term)
        .ok_or("reduction")?
        .residuals
        .clear();
    let mut empty = ConditionClosure::default();
    assert_eq!(
        empty
            .require_with(mirror, root, &mut default_budget()?)
            .expect_err("empty reduction must refuse")
            .kind,
        FaultKind::Invalid(InvalidCode::Rule)
    );
    mirror.reductions.remove(&root.term);
    assert_eq!(
        supplied
            .materialized(mirror, &mut default_budget()?)
            .expect_err("missing reduction must refuse")
            .kind,
        FaultKind::Invalid(InvalidCode::Reference)
    );
    Ok(())
}

fn check_empty_child_refusal(
    mirror: &mut Mirror,
    root: Obligation,
    supplied: &ConditionClosure,
) -> TestResult {
    let child = *mirror
        .reductions
        .get(&root.term)
        .and_then(|reduction| reduction.children.first())
        .ok_or("child reduction")?;
    let child_reduction = mirror.reductions.get_mut(&child).ok_or("child")?;
    let residuals = std::mem::take(&mut child_reduction.residuals);
    assert!(!residuals.is_empty());
    assert_eq!(
        supplied
            .materialized(mirror, &mut default_budget()?)
            .expect_err("empty child reduction must refuse")
            .kind,
        FaultKind::Invalid(InvalidCode::Rule)
    );
    mirror.reductions.get_mut(&child).ok_or("child")?.residuals = residuals;
    Ok(())
}

fn check_irreducible_reduction_refusal(fixture: &Fixture) -> TestResult {
    let x = fixture.x.logical_id();
    let indexed = IndexedConditions {
        state: &fixture.cas.state,
        context: fixture.context.logical_id(),
    };
    let mut mirror = Mirror::terms(&fixture.cas.state, &[&fixture.x])?;
    mirror.capture(&indexed, &[x])?;
    mirror.reductions.insert(
        x,
        checked_reduction(BTreeSet::new(), BTreeSet::from([nonzero(x)]), Vec::new()),
    );
    let mut supplied = ConditionClosure::default();
    assert_eq!(
        supplied
            .require_with(&mirror, nonzero(x), &mut default_budget()?)
            .expect_err("free term cannot lend a reduction")
            .kind,
        FaultKind::Invalid(InvalidCode::Rule)
    );
    Ok(())
}

fn check_reduction_depth(
    fixture: &mut Fixture,
    powers: &[Handle],
    depth: usize,
) -> TestResult<u64> {
    let power = powers.get(depth).ok_or("power depth")?;
    let one = fixture.one.clone();
    let reciprocal = fixture.term(Operator::Div, &[one.clone(), power.clone()])?;
    let indexed = IndexedConditions {
        state: &fixture.cas.state,
        context: fixture.context.logical_id(),
    };
    let mut nodes: Vec<_> = powers.iter().collect();
    nodes.extend([&one, &reciprocal]);
    let mut mirror = Mirror::terms(&fixture.cas.state, &nodes)?;
    mirror.capture(&indexed, &[power.logical_id()])?;
    let root = nonzero(power.logical_id());
    let mut ordinary = Conditions::default();
    assert_eq!(
        ordinary.require_with(&indexed, root, &mut default_budget()?)?,
        ConditionStatus::Unknown
    );
    install_reductions(&mut mirror, powers, depth, &ordinary);
    let mut plain = Conditions::default();
    assert_eq!(
        plain
            .require_with(&mirror, root, &mut default_budget()?)
            .expect_err("flat conditions must refuse supplied reduction")
            .kind,
        FaultKind::Invalid(InvalidCode::Rule)
    );
    let mut supplied = ConditionClosure::default();
    let mut budget = default_budget()?;
    assert_eq!(
        supplied.require_with(&mirror, root, &mut budget)?,
        ConditionStatus::Unknown
    );
    let work = budget.usage().work;
    let mut repeated = ConditionClosure::default();
    repeated.extend(&supplied, &mut default_budget()?)?;
    repeated.extend(&supplied, &mut default_budget()?)?;
    let before = mirror.reduction_reads.get();
    assert_eq!(
        ordinary,
        repeated.materialized(&mirror, &mut default_budget()?)?
    );
    assert_eq!(
        mirror.reduction_reads.get() - before,
        mirror.reductions.len()
    );

    let mut indexed_endpoint = Conditions::default();
    indexed_endpoint.endpoint_with(&indexed, reciprocal.logical_id(), &mut default_budget()?)?;
    let mut supplied_endpoint = ConditionClosure::default();
    supplied_endpoint.endpoint_with(&mirror, reciprocal.logical_id(), &mut default_budget()?)?;
    assert_eq!(
        indexed_endpoint,
        supplied_endpoint.materialized(&mirror, &mut default_budget()?)?
    );

    let mut layer = ConditionClosure::default();
    layer.extend(&supplied, &mut default_budget()?)?;
    let mut layer_budget = default_budget()?;
    let term = mirror.term(reciprocal.logical_id(), &mut layer_budget)?;
    layer.layer_with(&mirror, reciprocal.logical_id(), &term, &mut layer_budget)?;
    assert_eq!(
        indexed_endpoint,
        layer.materialized(&mirror, &mut default_budget()?)?
    );

    if depth == 4 {
        check_empty_child_refusal(&mut mirror, root, &supplied)?;
    }
    check_reduction_refusals(&mut mirror, root, &supplied)?;
    Ok(work)
}

/// A cited two-level closure visits a shared child once and refuses missing evidence.
/// ´test:unit:condition-reduction-parity´
#[test]
fn supplied_reduction_matches_indexed_at_two_depths() -> TestResult {
    let mut fixture = Fixture::new()?;
    let mut powers = vec![fixture.x.clone()];
    for _ in 0..4 {
        let previous = powers.last().ok_or("power")?.clone();
        powers.push(fixture.term(Operator::IntegerPower(2), &[previous])?);
    }
    assert_eq!(
        check_reduction_depth(&mut fixture, &powers, 2)?,
        check_reduction_depth(&mut fixture, &powers, 4)?
    );
    check_irreducible_reduction_refusal(&fixture)?;
    Ok(())
}

struct Premises {
    entries: Vec<(Relation, LogicalId, LogicalId)>,
}

impl DerivativePremises<LogicalId> for Premises {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn get(&self, position: usize) -> Result<DerivativePremise<'_, LogicalId>, Fault> {
        let (relation, left, right) = self
            .entries
            .get(position)
            .ok_or_else(crate::rule_check::mismatch)?;
        Ok(DerivativePremise {
            relation,
            left,
            right,
        })
    }
}

fn check_ordered_premise_parity(
    state: &State,
    mirror: &Mirror,
    q: LogicalId,
    one: LogicalId,
    zero: LogicalId,
    x: LogicalId,
) -> TestResult {
    let relation = Relation::Derivative {
        variable: "x".into(),
    };
    let premises = Premises {
        entries: vec![(relation.clone(), one, zero), (relation.clone(), x, one)],
    };
    assert_eq!(
        ordered_derivatives(state, q, &relation, &premises, &mut default_budget()?),
        ordered_derivatives(mirror, q, &relation, &premises, &mut default_budget()?)
    );
    for refused in [
        Premises {
            entries: vec![(relation.clone(), one, zero), (relation.clone(), zero, one)],
        },
        Premises {
            entries: vec![
                (Relation::EqualOnDomain, one, zero),
                (relation.clone(), x, one),
            ],
        },
        Premises {
            entries: vec![(relation.clone(), one, zero)],
        },
    ] {
        let indexed = ordered_derivatives(state, q, &relation, &refused, &mut default_budget()?)
            .map_err(|fault| fault.kind);
        let supplied = ordered_derivatives(mirror, q, &relation, &refused, &mut default_budget()?)
            .map_err(|fault| fault.kind);
        assert_eq!(indexed, supplied);
        assert_eq!(indexed, Err(FaultKind::Invalid(InvalidCode::Rule)));
    }
    Ok(())
}

fn check_formula_parity(
    state: &State,
    mirror: &Mirror,
    primitive: Primitive,
    left: LogicalId,
    right: LogicalId,
    derivatives: &[LogicalId],
    expected: Result<bool, FaultKind>,
) -> TestResult {
    let indexed = formula(
        state,
        primitive,
        &left,
        right,
        "x",
        derivatives,
        &mut default_budget()?,
    )
    .map_err(|fault| fault.kind);
    let supplied = formula(
        mirror,
        primitive,
        &left,
        right,
        "x",
        derivatives,
        &mut default_budget()?,
    )
    .map_err(|fault| fault.kind);
    assert_eq!(indexed, supplied);
    assert_eq!(indexed, expected);
    Ok(())
}

/// Indexed and supplied terms agree on accepted, mismatched and malformed local identities.
/// ´test:unit:derivative-formula-reader´
#[test]
fn indexed_and_supplied_formulas_agree() -> TestResult {
    let mut fixture = Fixture::new()?;
    let x = fixture.x.clone();
    let one = fixture.one.clone();
    let zero = fixture.zero.clone();
    let two = fixture.number("2")?;
    let q = fixture.term(Operator::Div, &[one.clone(), x.clone()])?;
    let square_q = fixture.term(Operator::IntegerPower(2), std::slice::from_ref(&q))?;
    let local = fixture.term(Operator::Neg, std::slice::from_ref(&square_q))?;
    let correct = fixture.term(Operator::Mul, &[local.clone(), one.clone()])?;
    let wrong = fixture.term(Operator::Mul, &[local.clone(), x.clone()])?;
    let square_x = fixture.term(Operator::IntegerPower(2), std::slice::from_ref(&x))?;
    let first = fixture.term(Operator::IntegerPower(1), std::slice::from_ref(&x))?;
    let product = fixture.term(Operator::Mul, &[two.clone(), first.clone()])?;
    let power_right = fixture.term(Operator::Mul, &[product.clone(), one.clone()])?;
    let wrong_coefficient = fixture.term(Operator::Mul, &[one.clone(), first.clone()])?;
    let power_wrong = fixture.term(Operator::Mul, &[wrong_coefficient.clone(), one.clone()])?;
    let mirror = Mirror::terms(
        &fixture.cas.state,
        &[
            &x,
            &one,
            &zero,
            &two,
            &q,
            &square_q,
            &local,
            &correct,
            &wrong,
            &square_x,
            &first,
            &product,
            &power_right,
            &wrong_coefficient,
            &power_wrong,
        ],
    )?;
    for (primitive, left, right, derivatives, expected) in [
        (
            Primitive::ChainStep,
            q.logical_id(),
            correct.logical_id(),
            vec![zero.logical_id(), one.logical_id()],
            Ok(true),
        ),
        (
            Primitive::ChainStep,
            q.logical_id(),
            wrong.logical_id(),
            vec![zero.logical_id(), one.logical_id()],
            Ok(false),
        ),
        (
            Primitive::ChainStep,
            q.logical_id(),
            zero.logical_id(),
            vec![zero.logical_id(), one.logical_id()],
            Err(FaultKind::Invalid(InvalidCode::Rule)),
        ),
        (
            Primitive::DifferentiatePower,
            square_x.logical_id(),
            power_right.logical_id(),
            vec![one.logical_id()],
            Ok(true),
        ),
        (
            Primitive::DifferentiatePower,
            square_x.logical_id(),
            power_wrong.logical_id(),
            vec![one.logical_id()],
            Ok(false),
        ),
        (
            Primitive::DifferentiatePower,
            square_x.logical_id(),
            zero.logical_id(),
            vec![one.logical_id()],
            Err(FaultKind::Invalid(InvalidCode::Rule)),
        ),
    ] {
        check_formula_parity(
            &fixture.cas.state,
            &mirror,
            primitive,
            left,
            right,
            &derivatives,
            expected,
        )?;
    }
    check_ordered_premise_parity(
        &fixture.cas.state,
        &mirror,
        q.logical_id(),
        one.logical_id(),
        zero.logical_id(),
        x.logical_id(),
    )
}
