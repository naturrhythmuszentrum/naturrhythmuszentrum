// SPDX-License-Identifier: AGPL-3.0-only
//! Sealed symbolic composition, without a numerical kernel or native schedule.

use std::collections::BTreeMap;

use nrz_cas::domain::Layer;
use nrz_cas::limits::{Budget, BudgetKind, LimitsOverride};
use nrz_cas::proof::{
    ApplicationDraft, Certificate, ChainCell, GuardedObligation, Judgment, Primitive, Statement,
    VerifiedWitness,
};
use nrz_cas::source::OriginalForm;
use nrz_cas::syntax::{Draft, ExpressionDraft, Operator};
use nrz_cas::{Cas, Fault, Handle, Location, LogicalId, Rational, Reference};

use super::{CheckedSensitivity, SensitivityError, graph::Graph};
use crate::{CheckedDeclarations, CheckedExpression, Context};

/// Location of symbolic transfer and admission charges.
const AT: Location = Location::new("bindings derivative chain");

/// A checked graph-only continuation. No numerical schedule or native result is implied.
///
/// Only `Context`'s checking constructors can create this value. The latest owner
/// retains the replayed predecessor and the one local chain judgment together.
#[derive(Debug)]
pub struct CheckedSymbolicChain {
    /// One frozen owner containing the complete replay and local step.
    owner: CheckedDeclarations,
    /// Checked original with its source correspondence.
    original: CheckedExpression,
    /// Independent coordinate retained from the first source.
    coordinate: String,
    /// Authenticated predecessor replayed in this owner.
    predecessor: VerifiedWitness,
    /// Checked local chain-step theorem.
    step: VerifiedWitness,
    /// Number of checked symbolic steps since the initial source.
    depth: u64,
}

impl CheckedSymbolicChain {
    /// The checked original composite and its source correspondence.
    #[must_use]
    pub const fn original(&self) -> &CheckedExpression {
        &self.original
    }

    /// The exact independent coordinate retained by the chain.
    #[must_use]
    pub fn coordinate(&self) -> &str {
        &self.coordinate
    }

    /// The checked one-cell theorem and its complete guarded conditions.
    #[must_use]
    pub const fn judgment(&self) -> &Judgment {
        self.step.judgment()
    }

    /// The exact theorem replayed from the earlier owner.
    #[must_use]
    pub const fn predecessor_judgment(&self) -> &Judgment {
        self.predecessor.judgment()
    }

    /// Domain requirements still needing discharge by any later application.
    #[must_use]
    pub fn guards(&self) -> &[GuardedObligation] {
        &self.step.judgment().residuals
    }

    /// Register the actual self-contained graph on each admission that holds it.
    ///
    /// # Errors
    /// Refuses a conflicting store borrow or exhausted retained graph bytes.
    pub fn with_retained_graph<T, E>(
        &self,
        budget: &mut Budget,
        operation: impl FnOnce(&mut Budget) -> Result<T, E>,
    ) -> Result<T, E>
    where
        E: From<Fault>,
    {
        self.owner.cas()?.with_retained_graph(budget, operation)
    }
}

/// The two sealed predecessor forms accepted by this transfer.
trait Prior {
    /// Frozen store holding the predecessor's complete proof.
    fn owner(&self) -> &CheckedDeclarations;
    /// Exact predecessor theorem to export and replay.
    fn witness(&self) -> Result<&VerifiedWitness, SensitivityError>;
    /// Previously admitted symbolic step count.
    fn depth(&self) -> u64;
    /// Original independent coordinate.
    fn coordinate(&self) -> Option<&str>;
}

impl Prior for CheckedSensitivity {
    fn owner(&self) -> &CheckedDeclarations {
        self.declarations()
    }

    fn witness(&self) -> Result<&VerifiedWitness, SensitivityError> {
        self.jacobian()
            .witnesses()
            .first()
            .ok_or(SensitivityError::WitnessMismatch)
    }

    fn depth(&self) -> u64 {
        0
    }

    fn coordinate(&self) -> Option<&str> {
        self.coordinates().first().map(String::as_str)
    }
}

impl Prior for CheckedSymbolicChain {
    fn owner(&self) -> &CheckedDeclarations {
        &self.owner
    }

    fn witness(&self) -> Result<&VerifiedWitness, SensitivityError> {
        Ok(&self.step)
    }

    fn depth(&self) -> u64 {
        self.depth
    }

    fn coordinate(&self) -> Option<&str> {
        Some(&self.coordinate)
    }
}

impl Context {
    /// Compose one unary checked original after a published sensitivity's first cell.
    ///
    /// # Errors
    /// Refuses a changed context, coordinate, source node, unsupported member,
    /// false local relation or exhausted graph and proof resources.
    pub fn check_chain_from_sensitivity(
        self,
        previous: &CheckedSensitivity,
        original: &OriginalForm,
        coordinate: &str,
        limits: &LimitsOverride,
        caller: &mut Budget,
    ) -> Result<CheckedSymbolicChain, SensitivityError> {
        check(self, previous, original, coordinate, limits, caller)
    }

    /// Compose one more unary checked original from a sealed symbolic chain.
    ///
    /// # Errors
    /// Refuses any changed predecessor judgment or an exhausted depth allowance.
    pub fn check_chain_from_symbolic(
        self,
        previous: &CheckedSymbolicChain,
        original: &OriginalForm,
        coordinate: &str,
        limits: &LimitsOverride,
        caller: &mut Budget,
    ) -> Result<CheckedSymbolicChain, SensitivityError> {
        check(self, previous, original, coordinate, limits, caller)
    }
}

/// Keep the old graph registered throughout canonical transfer and local checking.
fn check(
    builder: Context,
    previous: &impl Prior,
    original: &OriginalForm,
    coordinate: &str,
    limits: &LimitsOverride,
    caller: &mut Budget,
) -> Result<CheckedSymbolicChain, SensitivityError> {
    caller.work(1, AT)?;
    if previous.coordinate() != Some(coordinate) {
        return Err(SensitivityError::Coordinates);
    }
    let checks = builder.check_all_cumulative(caller)?;
    let checked = builder.check_cumulative(original, caller)?;
    let remaining = caller.limits().work.saturating_sub(caller.usage().work);
    let mut child_limits = limits.clone();
    child_limits.work = Some(child_limits.work.unwrap_or(u64::MAX).min(remaining));
    let mut graph = Graph::new_charged(&builder, &child_limits, caller)?;
    let result = (|| {
        let depth = previous
            .depth()
            .checked_add(1)
            .ok_or(SensitivityError::ResourceLimit)?;
        graph.budget.check(BudgetKind::Depth, depth, AT)?;
        let old = previous.owner().cas()?;
        let witness = previous.witness()?;
        // Graph's construction ledger is temporarily lent to CAS's scoped registration.
        // The same ledger receives every replay and local step charge inside the scope.
        let placeholder = Budget::new(graph.budget.limits().clone())?;
        let mut accounting = std::mem::replace(&mut graph.budget, placeholder);
        let result = old.with_retained_graph(&mut accounting, |budget| {
            std::mem::swap(&mut graph.budget, budget);
            let result = assemble(&mut graph, &old, witness, &checked, coordinate);
            std::mem::swap(&mut graph.budget, budget);
            result
        });
        graph.budget = accounting;
        let (replayed, step) = result?;
        Ok::<_, SensitivityError>((depth, replayed, step))
    })();
    caller.work(graph.budget.usage().work, AT)?;
    let (depth, replayed, step) = result?;
    drop(graph);
    Ok(CheckedSymbolicChain {
        owner: CheckedDeclarations::new(builder, checks),
        original: checked,
        coordinate: coordinate.into(),
        predecessor: replayed,
        step,
        depth,
    })
}

/// Replay the whole prior theorem, then check exactly one local identity.
fn assemble(
    graph: &mut Graph<'_>,
    old: &Cas,
    witness: &VerifiedWitness,
    checked: &CheckedExpression,
    coordinate: &str,
) -> Result<(VerifiedWitness, VerifiedWitness), SensitivityError> {
    let bytes = old.export_witness(witness, &mut graph.budget)?;
    let expected = rebuild_judgment(graph, old, witness.judgment())?;
    let length = u64::try_from(bytes.len()).map_err(|_| SensitivityError::ResourceLimit)?;
    let replayed = graph.budget.with_retained_payload(length, AT, |budget| {
        graph.cas.replay(&bytes, &expected, budget)
    })?;
    let partial = selected_partial(graph, replayed.judgment())?;
    let operands = graph
        .cas
        .operands(&checked.original().syntax, &mut graph.budget)?;
    let operator = graph
        .cas
        .expression(&checked.original().syntax, &mut graph.budget)?
        .0
        .clone();
    let first = ChainCell { row: 0, column: 0 };
    let step = match (operator, operands.as_slice()) {
        (Operator::IntegerPower(2), [operand]) => {
            let value = Rational::from_ratio(2, 1, &mut graph.budget)?;
            let coefficient = graph.constant(value)?;
            let power = graph.term(Operator::IntegerPower(1), std::slice::from_ref(operand))?;
            let local = graph.term(Operator::Mul, &[coefficient, power])?;
            let derivative = graph.term(Operator::Mul, &[local, partial])?;
            graph.cas.check_chain_step(
                &graph.context,
                &checked.original().syntax,
                &derivative,
                coordinate,
                &[(&replayed, first)],
                &mut graph.budget,
            )?
        }
        (Operator::Div, [numerator, _denominator]) => {
            let one = Rational::from_ratio(1, 1, &mut graph.budget)?;
            if graph.cas.expression(numerator, &mut graph.budget)?.0 != &Operator::Rational(one) {
                return Err(SensitivityError::UnsupportedRecipe);
            }
            let value = Rational::from_ratio(0, 1, &mut graph.budget)?;
            let zero = graph.constant(value)?;
            let constant = graph.cas.check_proof(
                &graph.context,
                &[ApplicationDraft {
                    rule: Primitive::DifferentiateConstant,
                    context: graph.context.clone(),
                    conclusion: Statement::DerivativeOn {
                        function: numerator.clone(),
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
            let square = graph.term(
                Operator::IntegerPower(2),
                std::slice::from_ref(&checked.original().syntax),
            )?;
            let local = graph.term(Operator::Neg, &[square])?;
            let derivative = graph.term(Operator::Mul, &[local, partial])?;
            graph.cas.check_chain_step(
                &graph.context,
                &checked.original().syntax,
                &derivative,
                coordinate,
                &[(&constant, first), (&replayed, first)],
                &mut graph.budget,
            )?
        }
        _ => return Err(SensitivityError::UnsupportedRecipe),
    };
    Ok((replayed, step))
}

/// Import each old DAG node once; original occurrences are never materialized.
fn rebuild_expression(
    graph: &mut Graph<'_>,
    old: &Cas,
    source: &Handle,
    nodes: &mut BTreeMap<LogicalId, Handle>,
    depth: u64,
) -> Result<Handle, SensitivityError> {
    graph.budget.check(BudgetKind::Depth, depth, AT)?;
    if let Some(existing) = nodes.get(&source.logical_id()) {
        return Ok(existing.clone());
    }
    let (operator, sort) = old.expression(source, &mut graph.budget)?;
    let operator = operator.clone();
    let sort = sort.clone();
    let scope = old.expression_scope(source, &mut graph.budget)?.clone();
    if !scope.is_empty() {
        return Err(SensitivityError::UnsupportedRecipe);
    }
    let children = old.operands(source, &mut graph.budget)?;
    let mut operands = Vec::new();
    operands
        .try_reserve_exact(children.len())
        .map_err(|_| SensitivityError::ResourceLimit)?;
    for child in children {
        operands.push(Reference::Existing(rebuild_expression(
            graph,
            old,
            &child,
            nodes,
            depth.saturating_add(1),
        )?));
    }
    let header = graph.header.clone();
    let admitted = graph.admit(Draft::Expression(ExpressionDraft {
        space: None,
        operator,
        sort,
        header: Reference::Existing(header),
        scope,
        binding: None,
        operands,
    }))?;
    nodes.insert(source.logical_id(), admitted.clone());
    Ok(admitted)
}

/// Build the complete expected theorem before accepting the portable witness.
pub(super) fn rebuild_judgment(
    graph: &mut Graph<'_>,
    old: &Cas,
    prior: &Judgment,
) -> Result<Judgment, SensitivityError> {
    if prior.layer != Layer::Pointwise || prior.space.is_some() {
        return Err(SensitivityError::WitnessMismatch);
    }
    let mut nodes = BTreeMap::new();
    let statement = match &prior.statement {
        Statement::Jacobian {
            input,
            output,
            variables,
            ..
        } => Statement::Jacobian {
            input: rebuild_expression(graph, old, input, &mut nodes, 1)?,
            output: rebuild_expression(graph, old, output, &mut nodes, 1)?,
            variables: variables.clone(),
            domain: graph.domain.clone(),
        },
        Statement::DerivativeOn {
            function,
            derivative,
            coordinate,
            ..
        } => Statement::DerivativeOn {
            function: rebuild_expression(graph, old, function, &mut nodes, 1)?,
            derivative: rebuild_expression(graph, old, derivative, &mut nodes, 1)?,
            coordinate: coordinate.clone(),
            domain: graph.domain.clone(),
        },
        _ => return Err(SensitivityError::WitnessMismatch),
    };
    let mut residuals = Vec::new();
    residuals
        .try_reserve_exact(prior.residuals.len())
        .map_err(|_| SensitivityError::ResourceLimit)?;
    for guard in &prior.residuals {
        if guard.space.is_some() || guard.layer != Layer::Pointwise {
            return Err(SensitivityError::WitnessMismatch);
        }
        let kind = old
            .predicate_kind(&guard.predicate, &mut graph.budget)?
            .clone();
        let children = old.predicate_arguments(&guard.predicate, &mut graph.budget)?;
        let mut arguments = Vec::new();
        arguments
            .try_reserve_exact(children.len())
            .map_err(|_| SensitivityError::ResourceLimit)?;
        for child in children {
            arguments.push(Reference::Existing(rebuild_expression(
                graph, old, &child, &mut nodes, 1,
            )?));
        }
        let header = graph.header.clone();
        let predicate = graph.admit(Draft::Condition {
            kind,
            header: Reference::Existing(header),
            scope: guard.scope.clone(),
            arguments,
        })?;
        residuals.push(GuardedObligation {
            home: graph.context.clone(),
            scope: guard.scope.clone(),
            layer: guard.layer,
            space: None,
            region: graph.domain.clone(),
            predicate,
        });
    }
    Ok(Judgment {
        context: graph.context.clone(),
        layer: prior.layer,
        space: None,
        statement,
        residuals,
    })
}

/// The first profile selects the only cell of a native Jacobian or chain result.
fn selected_partial(
    graph: &mut Graph<'_>,
    judgment: &Judgment,
) -> Result<Handle, SensitivityError> {
    match &judgment.statement {
        Statement::DerivativeOn { derivative, .. } => Ok(derivative.clone()),
        Statement::Jacobian { output, .. } => graph
            .cas
            .operands(output, &mut graph.budget)?
            .into_iter()
            .next()
            .ok_or(SensitivityError::WitnessMismatch),
        _ => Err(SensitivityError::WitnessMismatch),
    }
}

#[cfg(test)]
mod tests {
    use nrz_cas::limits::{Budget, BudgetKind, Limits, LimitsOverride};
    use nrz_cas::proof::{ApplicationDraft, Certificate, DomainContract, Primitive, Statement};
    use nrz_cas::{FaultKind, InvalidCode};

    use super::{CheckedSymbolicChain, Context, SensitivityError};
    use crate::sensitivity::SensitivityRecipe;
    use crate::{Declaration, Descriptor, Evidence, ExponentPolicy, Registry};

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

    /// The receiving store replays Square's checked Jacobian before one local step.
    /// ´test:unit:derivative-chain-square-replayed-jacobian´
    #[test]
    fn derivative_chain_square_replayed_jacobian() -> Result<(), Box<dyn std::error::Error>> {
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let previous = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let second = builder()?;
        let fourth = second.parse("fourth", "(x^2)^2")?;
        let mut caller = Budget::new(Limits::default())?;
        let chain = second.check_chain_from_sensitivity(
            &previous,
            &fourth,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        )?;
        assert!(matches!(
            chain.predecessor_judgment().statement,
            Statement::Jacobian { .. }
        ));
        assert!(matches!(
            chain.judgment().statement,
            Statement::DerivativeOn { .. }
        ));
        assert_eq!(chain.guards(), &[]);
        Ok(())
    }

    /// Symbolic reciprocal retains a nonzero guard after the Square replay.
    /// ´test:unit:derivative-chain-reciprocal-retains-guard´
    #[test]
    fn derivative_chain_reciprocal_retains_guard() -> Result<(), Box<dyn std::error::Error>> {
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let previous = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let second = builder()?;
        let reciprocal = second.parse("reciprocal", "1/(x^2)")?;
        let mut caller = Budget::new(Limits::default())?;
        let chain = second.check_chain_from_sensitivity(
            &previous,
            &reciprocal,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        )?;
        assert_ne!(chain.guards(), &[]);
        Ok(())
    }

    fn reciprocal_after_square() -> Result<CheckedSymbolicChain, Box<dyn std::error::Error>> {
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let previous = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let second = builder()?;
        let reciprocal = second.parse("reciprocal", "1/(x^2)")?;
        let mut caller = Budget::new(Limits::default())?;
        Ok(second.check_chain_from_sensitivity(
            &previous,
            &reciprocal,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        )?)
    }

    /// Square → Reciprocal → Square gives x^-4 and, independently, -4/x^5.
    /// The intermediate x² must stay nonzero even after its checked proof replays.
    /// ´test:unit:derivative-chain-symbolic-depth-two´
    #[test]
    fn derivative_chain_symbolic_depth_two() -> Result<(), Box<dyn std::error::Error>> {
        let predecessor = reciprocal_after_square()?;
        let third = builder()?;
        let final_square = third.parse("final-square", "(1/(x^2))^2")?;
        let mut caller = Budget::new(Limits::default())?;
        let chain = third.check_chain_from_symbolic(
            &predecessor,
            &final_square,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        )?;
        assert!(matches!(
            chain.predecessor_judgment().statement,
            Statement::DerivativeOn { .. }
        ));
        assert_ne!(chain.guards(), &[]);
        let expected = chain.owner.context().parse("expected", "-4/(x^5)")?;
        let Statement::DerivativeOn {
            derivative, domain, ..
        } = &chain.judgment().statement
        else {
            return Err("expected derivative theorem".into());
        };
        let draft = ApplicationDraft {
            rule: Primitive::RationalIdentity,
            context: chain.judgment().context.clone(),
            conclusion: Statement::Equality {
                left: derivative.clone(),
                right: expected.syntax,
                domain: domain.clone(),
                domain_contract: DomainContract::DefinedAndEqual,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::None,
        };
        let mut budget = Budget::new(Limits::default())?;
        chain.owner.context().engine()?.check_proof(
            &chain.judgment().context,
            &[draft],
            &mut budget,
        )?;
        Ok(())
    }

    /// The second symbolic step refuses a depth allowance of one.
    /// ´test:unit:derivative-chain-symbolic-depth-refusal´
    #[test]
    fn derivative_chain_symbolic_depth_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let predecessor = reciprocal_after_square()?;
        let third = builder()?;
        let final_square = third.parse("final-square", "(1/(x^2))^2")?;
        let mut caller = Budget::new(Limits::default())?;
        let refusal = third.check_chain_from_symbolic(
            &predecessor,
            &final_square,
            "x",
            &LimitsOverride {
                depth: Some(1),
                ..LimitsOverride::default()
            },
            &mut caller,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Depth, .. }))
        );
        Ok(())
    }

    /// The symbolic predecessor cannot be relabelled with another coordinate.
    /// ´test:unit:derivative-chain-symbolic-coordinate-refusal´
    #[test]
    fn derivative_chain_symbolic_coordinate_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let predecessor = reciprocal_after_square()?;
        let third = builder()?;
        let final_square = third.parse("final-square", "(1/(x^2))^2")?;
        let mut caller = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        assert!(matches!(
            third.check_chain_from_symbolic(
                &predecessor,
                &final_square,
                "other",
                &LimitsOverride::default(),
                &mut caller,
            ),
            Err(SensitivityError::Coordinates)
        ));
        assert_eq!(caller.usage().work, 1);
        let fourth = builder()?;
        let next = fourth.parse("next", "(1/(x^2))^2")?;
        assert!(matches!(fourth.check_chain_from_symbolic(
                &predecessor,
                &next,
                "other",
                &LimitsOverride::default(),
                &mut caller,
            ), Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })));
        let fifth = builder()?;
        let zero_request = fifth.parse("zero-request", "(1/(x^2))^2")?;
        let mut zero = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(matches!(fifth.check_chain_from_symbolic(
                &predecessor,
                &zero_request,
                "other",
                &LimitsOverride::default(),
                &mut zero,
            ), Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. })));
        assert_eq!(zero.usage().work, 0);
        Ok(())
    }

    /// A native Reciprocal root keeps its assumed nonzero context, which ambient
    /// receiving-store replay cannot silently discharge.
    /// ´test:unit:derivative-chain-reciprocal-root-refusal´
    #[test]
    fn derivative_chain_reciprocal_root_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let first = builder()?;
        let reciprocal = first.parse("reciprocal", "1/x")?;
        let previous = first.check_sensitivity(
            SensitivityRecipe::Reciprocal,
            &[reciprocal],
            &["x".into()],
            &LimitsOverride::default(),
        )?;
        let root = previous
            .jacobian()
            .witnesses()
            .first()
            .ok_or("missing Reciprocal root witness")?;
        assert_eq!(root.hypotheses().len(), 1);
        assert_eq!(root.hypotheses()[0].context, root.judgment().context);
        assert_eq!(root.hypotheses()[0].slot, 0);
        let second = builder()?;
        let square = second.parse("square", "(1/x)^2")?;
        let mut caller = Budget::new(Limits::default())?;
        let refusal = second.check_chain_from_sensitivity(
            &previous,
            &square,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Invalid(InvalidCode::EndpointMismatch)) && fault.location.operation == "typed proof admission")
        );
        Ok(())
    }

    /// The receiving owner charges the replay and its local step together.
    /// ´test:unit:derivative-chain-transfer-resource-boundaries´
    #[test]
    fn derivative_chain_transfer_resource_boundaries() -> Result<(), Box<dyn std::error::Error>> {
        const WORK: u64 = 118_129;
        const STAGED_BYTES: u64 = 70_352;
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let previous = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let run = |limits: &LimitsOverride, work: u64| -> Result<u64, Box<dyn std::error::Error>> {
            let second = builder()?;
            let fourth = second.parse("fourth", "(x^2)^2")?;
            let mut caller = Budget::new(Limits {
                work,
                ..Limits::default()
            })?;
            super::check(second, &previous, &fourth, "x", limits, &mut caller)?;
            Ok(caller.usage().work)
        };
        assert_eq!(run(&LimitsOverride::default(), WORK)?, WORK);
        let below_work =
            run(&LimitsOverride::default(), WORK - 1).expect_err("one-below Work must refuse");
        assert!(
            matches!(below_work.downcast_ref::<SensitivityError>(), Some(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        assert_eq!(
            run(
                &LimitsOverride {
                    staged_payload_bytes: Some(STAGED_BYTES),
                    ..LimitsOverride::default()
                },
                Limits::default().work,
            )?,
            WORK
        );
        let below_bytes = run(
            &LimitsOverride {
                staged_payload_bytes: Some(STAGED_BYTES - 1),
                ..LimitsOverride::default()
            },
            Limits::default().work,
        )
        .expect_err("one-below staged bytes must refuse");
        assert!(
            matches!(below_bytes.downcast_ref::<SensitivityError>(), Some(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::StagedPayloadBytes, .. }))
        );
        Ok(())
    }

    /// The exact caller allowance is the successful transfer boundary above;
    /// a second request on that ledger cannot spend even its entry unit.
    /// ´test:unit:derivative-chain-cumulative-retry-boundary´
    #[test]
    fn derivative_chain_cumulative_retry_boundary() -> Result<(), Box<dyn std::error::Error>> {
        const WORK: u64 = 118_129;
        let first = builder()?;
        let square = first.parse("square", "x^2")?;
        let previous = first.check_square_pair(&square, "x", &LimitsOverride::default())?;
        let mut caller = Budget::new(Limits {
            work: WORK,
            ..Limits::default()
        })?;
        let second = builder()?;
        let fourth = second.parse("fourth", "(x^2)^2")?;
        second.check_chain_from_sensitivity(
            &previous,
            &fourth,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        )?;
        assert_eq!(caller.usage().work, WORK);
        let third = builder()?;
        let fourth_again = third.parse("fourth-again", "(x^2)^2")?;
        let refusal = third.check_chain_from_sensitivity(
            &previous,
            &fourth_again,
            "x",
            &LimitsOverride::default(),
            &mut caller,
        );
        assert!(
            matches!(refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, .. }))
        );
        assert_eq!(caller.usage().work, WORK);

        let mut refused_caller = Budget::new(Limits::default())?;
        refused_caller.work(7, super::AT)?;
        let before = refused_caller.usage().work;
        let fourth_builder = builder()?;
        let fourth_request = fourth_builder.parse("fourth-request", "(x^2)^2")?;
        let late_refusal = fourth_builder.check_chain_from_sensitivity(
            &previous,
            &fourth_request,
            "x",
            &LimitsOverride {
                depth: Some(0),
                ..LimitsOverride::default()
            },
            &mut refused_caller,
        );
        assert!(
            matches!(late_refusal, Err(SensitivityError::Algebra(fault)) if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Depth, .. }))
        );
        assert!(refused_caller.usage().work > before + 1);
        Ok(())
    }
}
