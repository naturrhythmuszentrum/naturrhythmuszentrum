// SPDX-License-Identifier: AGPL-3.0-only
//! Declared real coordinates and covered generated-operation requests.
//!
//! Compiled only in the public test target.

use crate::test_api::{Cas, Handle};

use crate::test_api::request::{Request, Task};
use crate::test_api::syntax::{Field, Operator};

use super::budgets::derivation_budget as budget;
use super::builders::{self};
use super::common::{TestResult, real};

/// A minimal independent request builder, with a complete generated occurrence walk.
#[derive(Debug)]
pub(crate) struct Fixture {
    /// Store under test.
    pub(crate) cas: Cas,
    /// Shared mathematical context.
    pub(crate) context: Handle,
    /// Explicit domain of the fixture context.
    pub(crate) domain: Handle,
}

impl Fixture {
    /// Declare only the named real coordinates.
    pub(crate) fn new(keys: &[&str]) -> TestResult<Self> {
        let mut cas = Cas::new(budget()?.limits().clone())?;
        let context = builders::core_context(
            &mut cas,
            builders::environment(Field::Real, keys),
            Vec::new(),
            &mut budget()?,
        )?;
        let domain =
            cas.admissible_region(&context, &mut crate::testing::budgets::graph_budget()?)?;
        Ok(Self {
            cas,
            context,
            domain,
        })
    }

    /// Retain the caller's exact ordered expression spelling.
    pub(crate) fn term(&mut self, operator: Operator, operands: &[Handle]) -> TestResult<Handle> {
        builders::expression(
            &mut self.cas,
            &self.context,
            operator,
            real(),
            operands,
            &mut budget()?,
        )
    }

    /// Exact scalar literal setup.
    pub(crate) fn number(&mut self, text: &str) -> TestResult<Handle> {
        builders::number(&mut self.cas, &self.context, real(), text, budget)
    }

    /// Distinct declared free identity, unaffected by display names.
    pub(crate) fn variable(&mut self, key: &str) -> TestResult<Handle> {
        self.term(Operator::Free(key.into()), &[])
    }

    /// Each request receives all its occurrence receipts before execution.
    pub(crate) fn request(&mut self, task: Task, expressions: &[Handle]) -> TestResult<Request> {
        builders::request(&mut self.cas, &self.context, task, expressions)
    }
}

/// Construct an independent ordered call with precisely the requested regularity facts.
pub(crate) fn opaque(keys: &[&str]) -> TestResult<(Fixture, Handle)> {
    opaque_in(keys, &["x", "y"])
}

/// Allow a declared axis outside the signature of the call.
pub(crate) fn opaque_in(keys: &[&str], names: &[&str]) -> TestResult<(Fixture, Handle)> {
    use crate::test_api::Reference;
    use crate::test_api::domain::AssumptionDraft;
    use crate::test_api::syntax::{AtomicSort, Declaration, Draft, PredicateKind, Sort};

    let mut f = Fixture::new(names)?;
    let mut environment = builders::environment(Field::Real, names);
    let scalar = AtomicSort::Scalar(Field::Real);
    environment.declarations.push(Declaration {
        key: "F".into(),
        display_name: "F".into(),
        sort: Sort::Function {
            inputs: vec![scalar.clone(), scalar.clone()],
            output: scalar,
        },
    });
    let mut ledger = budget()?;
    f.context = builders::core_context(&mut f.cas, environment.clone(), Vec::new(), &mut ledger)?;
    let x = f.variable("x")?;
    let y = f.variable("y")?;
    let subject = f.term(Operator::Call("F".into()), &[x.clone(), y.clone()])?;
    let order = f.number("1")?;
    let header = f.cas.context_header(&f.context, &mut ledger)?;
    let mut slots = Vec::new();
    for &key in keys {
        let axis = if key == "x" { &x } else { &y };
        let condition = builders::admit(
            &mut f.cas,
            Draft::Condition {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                kind: PredicateKind::Differentiable,
                arguments: [&subject, axis, &order]
                    .into_iter()
                    .cloned()
                    .map(Reference::Existing)
                    .collect(),
            },
            &mut ledger,
        )?;
        slots.push(AssumptionDraft {
            key: key.into(),
            condition: Reference::Existing(condition),
        });
    }
    f.context = builders::core_context(&mut f.cas, environment, slots, &mut ledger)?;
    f.domain = f.cas.admissible_region(&f.context, &mut ledger)?;
    Ok((f, subject))
}
