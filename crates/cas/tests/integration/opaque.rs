// SPDX-License-Identifier: AGPL-3.0-only
//! Public regularity and fresh replay controls.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::requests::opaque;
use nrz_cas::request::{Outcome, Task};
use nrz_cas::syntax::Operator;

/// ´test:integration:opaque-coordinate-integration´
#[test]
fn opaque_coordinate_integration() -> TestResult {
    let (mut origin, call) = opaque(&["x", "y"])?;
    let subject = origin.term(Operator::Exponential, &[call])?;
    for coordinate in ["x", "y"] {
        let request = origin.request(
            Task::Differentiate {
                coordinate: coordinate.into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: origin.domain.clone(),
            },
            std::slice::from_ref(&subject),
        )?;
        let Outcome::Proved { result, .. } = origin.cas.run(&request) else {
            return Err("missing opaque chain".into());
        };
        let bytes = origin
            .cas
            .export_witness(&result.witness, &mut default_budget()?)?;
        let (mut fresh, sigma) = opaque(&["x", "y"])?;
        let p = fresh.term(Operator::Exponential, std::slice::from_ref(&sigma))?;
        let v = fresh.term(Operator::Derivative(coordinate.into()), &[sigma])?;
        let derivative = fresh.term(Operator::Mul, &[p.clone(), v])?;
        let expected = nrz_cas::proof::Judgment {
            context: fresh.context.clone(),
            layer: nrz_cas::domain::Layer::Pointwise,
            space: None,
            statement: nrz_cas::proof::Statement::DerivativeOn {
                function: p,
                derivative,
                coordinate: coordinate.into(),
                domain: fresh.domain.clone(),
            },
            residuals: Vec::new(),
        };
        let proof = fresh
            .cas
            .replay(&bytes, &expected, &mut default_budget()?)?;
        assert_eq!(proof.hypotheses().len(), 1);
        assert!(!proof.is_unconditional());
    }
    Ok(())
}

/// ´test:integration:opaque-admission´
#[test]
fn opaque_admission() -> TestResult {
    use nrz_cas::FaultKind;
    use nrz_cas::limits::BudgetKind;

    for (resource, exact) in [
        (BudgetKind::Work, 14_787_u64),
        (BudgetKind::ReplayWork, 38_185),
        (BudgetKind::WitnessBytes, 749),
        (BudgetKind::Depth, 3),
        (BudgetKind::ComponentBits, 1),
        (BudgetKind::PayloadBytes, 14_954),
        (BudgetKind::StagedPayloadBytes, 19_344),
        (BudgetKind::ProofNodes, 2),
        (BudgetKind::IntermediateBits, 4_096),
        (BudgetKind::NameBytes, 14),
    ] {
        for amount in [exact - 1, exact] {
            let (mut f, call) = opaque(&["x", "y"])?;
            let task = Task::Differentiate {
                coordinate: "x".into(),
                order: 1,
                layer: nrz_cas::domain::Layer::Pointwise,
                domain: f.domain.clone(),
            };
            let mut request = f.request(task, &[call])?;
            match resource {
                BudgetKind::Work => request.limits.work = Some(amount),
                BudgetKind::ReplayWork => request.limits.replay_work = Some(amount),
                BudgetKind::WitnessBytes => request.limits.witness_bytes = Some(amount),
                BudgetKind::Depth => request.limits.depth = Some(amount),
                BudgetKind::ComponentBits => request.limits.component_bits = Some(amount),
                BudgetKind::PayloadBytes => request.limits.payload_bytes = Some(amount),
                BudgetKind::StagedPayloadBytes => {
                    request.limits.staged_payload_bytes = Some(amount);
                }
                BudgetKind::ProofNodes => request.limits.proof_nodes = Some(amount),
                BudgetKind::IntermediateBits => request.limits.intermediate_bits = Some(amount),
                BudgetKind::NameBytes => request.limits.name_bytes = Some(amount),
                _ => return Err("unrelated resource".into()),
            }
            let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
            let outcome = f.cas.run(&request);
            // Zero width and an intermediate narrower than the default
            // component width are inconsistent policies at admission.
            if amount < exact
                && matches!(
                    resource,
                    BudgetKind::ComponentBits | BudgetKind::IntermediateBits
                )
            {
                let Outcome::Invalid { fault, .. } = outcome else {
                    return Err(format!("invalid limit {resource:?}").into());
                };
                assert!(matches!(fault.kind, FaultKind::Invalid(_)));
                assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
                continue;
            }
            if amount < exact {
                let Outcome::Exhausted { fault, .. } = outcome else {
                    return Err(format!("short {resource:?}").into());
                };
                let FaultKind::Exhausted { budget, .. } = fault.kind else {
                    return Err("wrong fault".into());
                };
                assert_eq!(budget, resource);
                assert_eq!(f.cas.canonical_snapshot(&mut default_budget()?)?, before);
                continue;
            }
            let Outcome::Proved { result, usage, .. } = outcome else {
                return Err(format!("exact {resource:?}").into());
            };
            if resource == BudgetKind::Work {
                assert_eq!(usage.work, 14_787);
            } else {
                assert_eq!(
                    usage.work,
                    if result.response.is_some() {
                        16_814
                    } else {
                        14_787
                    }
                );
            }
            assert_eq!(result.replay_usage.work, 38_185);
            assert_eq!(result.witness.exported_byte_len(), 749);
        }
    }
    response_limits()
}

fn response_limits() -> TestResult {
    let (mut f, call) = opaque(&["x", "y"])?;
    let task = Task::Differentiate {
        coordinate: "x".into(),
        order: 1,
        layer: nrz_cas::domain::Layer::Pointwise,
        domain: f.domain.clone(),
    };
    let mut request = f.request(task, &[call])?;
    for capacity in [2_027, 2_026, 0] {
        request.limits.output_bytes = Some(capacity);
        let Outcome::Proved { result, usage, .. } = f.cas.run(&request) else {
            return Err("output boundary".into());
        };
        let expected = match capacity {
            0 => 14_629,
            2_026 => 16_655,
            _ => 16_814,
        };
        assert_eq!(usage.work, expected);
        assert_eq!(
            result.response.as_ref().map(Vec::len),
            (capacity >= 2_027).then_some(2_027)
        );
    }
    Ok(())
}
