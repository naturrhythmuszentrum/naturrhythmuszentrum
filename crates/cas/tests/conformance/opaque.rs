// SPDX-License-Identifier: AGPL-3.0-only
//! Public regularity and fresh replay controls.

use crate::testing::common::TestResult;
use crate::testing::requests::opaque;
use nrz_cas::request::{Outcome, Task};

/// ´test:integration:opaque-coordinate-conformance´
#[test]
fn opaque_coordinate_conformance() -> TestResult {
    let (mut f, call) = opaque(&["x"])?;
    for variable in ["x", "y", "x"] {
        let request = f.request(
            Task::Differentiate {
                coordinate: variable.into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&call),
        )?;
        if variable == "y" {
            assert!(matches!(f.cas.run(&request), Outcome::Unresolved { .. }));
            continue;
        }
        let Outcome::Proved { result, .. } = f.cas.run(&request) else {
            return Err("missing x result".into());
        };
        assert_eq!(result.witness.hypotheses().len(), 1);
        assert_eq!(result.witness.judgment().residuals, Vec::new());
        let policy = nrz_cas::request::SearchPolicy {
            allow_conditional: false,
            ..Default::default()
        };
        assert!(matches!(
            f.cas.run_with_policy(&request, &policy),
            Outcome::Unresolved { .. }
        ));
    }
    let x = f.variable("x")?;
    let y = f.variable("y")?;
    let two = f.number("2")?;
    let xx = f.term(nrz_cas::syntax::Operator::Mul, &[x.clone(), x.clone()])?;
    for a in [xx, x.clone(), two] {
        let b = if a == x { x.clone() } else { y.clone() };
        let subject = f.term(nrz_cas::syntax::Operator::Call("F".into()), &[a, b])?;
        let request = f.request(
            Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            &[subject],
        )?;
        assert!(matches!(f.cas.run(&request), Outcome::Unresolved { .. }));
    }
    let policy = nrz_cas::request::SearchPolicy {
        allow_conditional: false,
        ..Default::default()
    };
    let zero = f.number("0")?;
    let difference = f.term(
        nrz_cas::syntax::Operator::Sub,
        &[call.clone(), call.clone()],
    )?;
    let request = f.request(
        Task::Equal {
            domain: f.domain.clone(),
            domain_contract: nrz_cas::proof::DomainContract::DefinedAndEqual,
        },
        &[difference, zero],
    )?;
    assert!(matches!(
        f.cas.run_with_policy(&request, &policy),
        Outcome::Unresolved { .. }
    ));
    let simplify = f.request(Task::Simplify, &[call])?;
    assert!(matches!(
        f.cas.run_with_policy(&simplify, &policy),
        Outcome::Unresolved { .. }
    ));
    restricted_coordinate()?;
    Ok(())
}

fn restricted_coordinate() -> TestResult {
    use crate::test_api::Reference;
    use crate::test_api::domain::ContextDraft;
    use crate::test_api::syntax::Draft;
    use crate::testing::common::default_budget;

    let (mut f, call) = crate::testing::requests::opaque_in(&["x"], &["x", "y", "z"])?;
    for key in ["z", "x"] {
        if key == "x" {
            let frame = Draft::Context(ContextDraft::Local {
                parent: Reference::Existing(f.context.clone()),
                region: Reference::Existing(f.domain.clone()),
                hypotheses: Vec::new(),
            });
            f.context = f
                .cas
                .admit(&[frame], &mut default_budget()?)?
                .pop()
                .ok_or("restricted frame")?;
            f.domain = f
                .cas
                .admissible_region(&f.context, &mut default_budget()?)?;
        }
        let request = f.request(
            Task::Differentiate {
                coordinate: key.into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            },
            std::slice::from_ref(&call),
        )?;
        assert!(matches!(f.cas.run(&request), Outcome::Unresolved { .. }));
    }
    Ok(())
}
