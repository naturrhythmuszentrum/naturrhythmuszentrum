// SPDX-License-Identifier: AGPL-3.0-only
//! The complete policy manifest is independent expected data.

use crate::testing::common::TestResult;
use nrz_cas::proof::PRIMITIVES;
use nrz_cas::request::CostPolicy;

/// Complete independent expected weights for all registered semantic-version-one schemas.
const EXPECTED: [(&str, u64); 125] = [
    ("case.congruence", 4),
    ("case.domain", 2),
    ("case.eliminate", 4),
    ("case.ordered", 4),
    ("case.select", 2),
    ("coeff.evaluate", 4),
    ("coeff.identity", 4),
    ("complex.conjugate", 4),
    ("ctx.close", 2),
    ("ctx.hypothesis", 1),
    ("ctx.weaken", 1),
    ("defined.total", 1),
    ("diff.add", 2),
    ("diff.case-boundary", 4),
    ("diff.case-interior", 2),
    ("diff.chain-step", 2),
    ("diff.constant", 2),
    ("diff.cos", 2),
    ("diff.exp", 2),
    ("diff.integer-power", 2),
    ("diff.jacobian", 2),
    ("diff.log", 2),
    ("diff.neg", 2),
    ("diff.opaque", 2),
    ("diff.product", 2),
    ("diff.quotient", 2),
    ("diff.sigmoid", 2),
    ("diff.sin", 2),
    ("diff.sqrt", 2),
    ("diff.sub", 2),
    ("diff.tanh", 2),
    ("diff.transport", 1),
    ("diff.variable", 2),
    ("dist.ae", 4),
    ("dist.affine-pullback", 12),
    ("dist.delta-multiply", 8),
    ("dist.delta-pair", 4),
    ("dist.derivative", 2),
    ("dist.jump", 8),
    ("dist.linear", 2),
    ("dist.primitive-unique", 8),
    ("dist.regular", 8),
    ("dist.simple-zero-pullback", 12),
    ("dist.smooth", 8),
    ("dist.support-action", 8),
    ("eq.add-associate", 2),
    ("eq.add-commute", 2),
    ("eq.add-inverse", 2),
    ("eq.add-zero", 2),
    ("eq.cancel", 2),
    ("eq.congruence", 1),
    ("eq.distribute", 2),
    ("eq.integer-power", 2),
    ("eq.mul-associate", 2),
    ("eq.mul-commute", 2),
    ("eq.mul-one", 2),
    ("eq.mul-zero", 2),
    ("eq.refl", 1),
    ("eq.substitute", 1),
    ("eq.sym", 1),
    ("eq.trans", 1),
    ("exact.rational", 1),
    ("exp.defined", 2),
    ("extension.adjoin", 8),
    ("extension.split", 12),
    ("extension.unit", 8),
    ("integer.affine", 4),
    ("integer.euclidean-division", 4),
    ("integer.residue-cover", 4),
    ("integer.residue-transport", 4),
    ("integer.residue-witness", 4),
    ("integral.case-split", 8),
    ("jet.polynomial", 4),
    ("limit.case-restrict", 2),
    ("linear.equivalent", 8),
    ("log.defined", 2),
    ("orbit.cover", 8),
    ("poly.jets-equal", 4),
    ("poly.rational-equal", 4),
    ("poly.square-free", 8),
    ("real.cell-exists", 2),
    ("real.root-count", 8),
    ("real.sign", 2),
    ("region.construct", 2),
    ("region.decide", 4),
    ("root.binomial", 8),
    ("root.isolate", 12),
    ("root.select", 8),
    ("series.add", 4),
    ("series.case-restrict", 4),
    ("series.coefficient", 2),
    ("series.compose", 8),
    ("series.derive", 4),
    ("series.integrate", 4),
    ("series.mul", 8),
    ("series.reciprocal", 8),
    ("series.residual", 8),
    ("series.scale", 4),
    ("series.source", 8),
    ("series.truncate", 2),
    ("solve.family", 8),
    ("solve.local-branch", 16),
    ("solve.member", 4),
    ("solve.multiplicity", 8),
    ("solve.product", 8),
    ("solve.split", 4),
    ("solve.substitute", 4),
    ("sum.case-split", 4),
    ("trig.atan-odd", 2),
    ("trig.atan-one", 2),
    ("trig.atan-zero", 2),
    ("trig.cos-even", 2),
    ("trig.cos-half-pi", 2),
    ("trig.defined", 2),
    ("trig.half-pi-symbolic", 4),
    ("trig.half-pi-witness", 2),
    ("trig.periodic", 4),
    ("trig.phase-argument", 1),
    ("trig.pythagorean", 2),
    ("trig.quadrant-cover", 4),
    ("trig.quadrant-fixed", 4),
    ("trig.reduction", 2),
    ("trig.sin-half-pi", 2),
    ("trig.sin-odd", 2),
    ("trig.support", 2),
];

/// The current logical policy includes the closed registered schemas, with availability separate.
/// ´test:integration:active-policy-complete-manifest´
#[test]
fn active_policy_complete_manifest() -> TestResult {
    let policy = CostPolicy::default();
    assert_eq!(policy.version(), 32);
    assert_eq!(PRIMITIVES.len(), EXPECTED.len());
    let actual: Vec<_> = PRIMITIVES
        .iter()
        .map(|primitive| {
            let rule = primitive.specification();
            assert_eq!(
                rule.version,
                if matches!(
                    *primitive,
                    nrz_cas::proof::Primitive::RegionDecide
                        | nrz_cas::proof::Primitive::TrigPhaseArgument
                        | nrz_cas::proof::Primitive::Solve(
                            nrz_cas::solving::SolveSchema::TotalPredicateSplit
                        )
                ) {
                    2
                } else {
                    1
                }
            );
            assert_eq!(
                rule.available,
                match primitive {
                    nrz_cas::proof::Primitive::Solve(schema) => matches!(
                        schema.availability(),
                        nrz_cas::solving::Availability::Available
                    ),
                    _ => true,
                }
            );
            (rule.key, rule.weight)
        })
        .collect();
    assert_eq!(actual, EXPECTED);
    assert_eq!(
        policy
            .rules()
            .iter()
            .map(|entry| entry.weight)
            .collect::<Vec<_>>(),
        EXPECTED
            .iter()
            .map(|(_, weight)| *weight)
            .collect::<Vec<_>>()
    );
    let mut fixture = crate::testing::cases::Fixture::new()?;
    let one = fixture.one.clone();
    let request = fixture.request(nrz_cas::request::Task::Simplify, std::slice::from_ref(&one))?;
    let costs = fixture.cas.admit_cost_policy(
        "residual-custom".into(),
        24,
        &[nrz_cas::request::PolicyRule {
            primitive: nrz_cas::proof::Primitive::Reflexivity,
            weight: 1,
        }],
        &mut nrz_cas::limits::Budget::new(nrz_cas::limits::Limits::default())?,
    )?;
    let search = nrz_cas::request::SearchPolicy {
        costs,
        ..Default::default()
    };
    assert!(!matches!(
        fixture.cas.run_with_policy(&request, &search),
        nrz_cas::request::Outcome::Invalid { .. }
    ));
    assert!(!matches!(
        fixture
            .cas
            .run_with_policy(&request, &nrz_cas::request::SearchPolicy::default()),
        nrz_cas::request::Outcome::Invalid { .. }
    ));
    Ok(())
}

/// Unused admitted rules do not change a complete request's first or retained charge.
/// ´test:integration:policy-catalog-unused-rule-request-work´
#[test]
fn policy_catalog_unused_rule_request_work() -> TestResult {
    use nrz_cas::limits::{Budget, Limits};
    use nrz_cas::request::{Outcome, SearchPolicy, Task};

    fn measured(large: bool) -> TestResult<(u64, u64)> {
        let mut fixture = crate::testing::cases::Fixture::new()?;
        let rules = if large {
            CostPolicy::default().rules().to_vec()
        } else {
            CostPolicy::default()
                .rules()
                .iter()
                .copied()
                .filter(|rule| {
                    matches!(
                        rule.primitive,
                        nrz_cas::proof::Primitive::Reflexivity
                            | nrz_cas::proof::Primitive::RationalIdentity
                    )
                })
                .collect()
        };
        let costs = fixture.cas.admit_cost_policy(
            if large { "large-ids" } else { "small-ids" }.into(),
            1,
            &rules,
            &mut Budget::new(Limits::default())?,
        )?;
        let search = SearchPolicy {
            costs,
            ..SearchPolicy::default()
        };
        let one = fixture.one.clone();
        let request = fixture.request(Task::Simplify, std::slice::from_ref(&one))?;
        let mut work = Vec::new();
        for _ in 0..2 {
            let outcome = fixture.cas.run_with_policy(&request, &search);
            match outcome {
                Outcome::Proved { usage, .. } => work.push(usage.work),
                other => return Err(format!("policy request did not prove: {other:?}").into()),
            }
        }
        Ok((work[0], work[1]))
    }

    assert_eq!(measured(false)?, measured(true)?);
    Ok(())
}
