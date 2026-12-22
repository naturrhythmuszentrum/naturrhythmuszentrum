// SPDX-License-Identifier: AGPL-3.0-only
//! Literal outcomes and independently obtained publication receipts check trace evidence.

use super::{
    Snapshot, TestResult,
    subscriber::{Entry, Records},
};
use crate::{HostChannel, LcInputInventory, LcShapeTile};
use nrz_scalar::Scalar;

/// Verify one actual production attempt against literal costs and original publication locators.
pub(super) fn check<P: Scalar + 'static>(
    records: &Records,
    case: usize,
    demand: crate::LcQuantityDemand,
    snapshot: &Snapshot<P>,
    tiles: &[&LcShapeTile<'_, P>],
    inventory: &LcInputInventory<P, 5>,
) -> TestResult<u64> {
    let required = super::work_spec(demand);
    let label = super::label(demand);
    let work = if matches!(case, 8 | 9) { 0 } else { required };
    assert_eq!(snapshot.work, work);
    assert_eq!(
        snapshot.refusal,
        match case {
            5 => Some("arithmetic"),
            6 => Some("coverage"),
            7 => Some("capacity-or-layout"),
            8 => Some("foreign-account"),
            9 => Some("budget"),
            10 => Some("unsupported-contract"),
            _ => None,
        }
    );
    let (barrier_index, barrier) = records
        .spans
        .iter()
        .enumerate()
        .find(|(_, span)| span.name == "nrz.barrier")
        .ok_or("barrier")?;
    let barrier_id = u64::try_from(barrier_index + 1)?;
    assert_eq!(barrier.name, "nrz.barrier");
    assert_eq!(barrier.fields["family"], "lc");
    assert_eq!(barrier.fields["revision"], "2");
    assert_eq!(barrier.fields["question"], "frequency");
    assert_eq!(barrier.fields["operation"], "positive-domain");
    assert_eq!(barrier.fields["consumer"], "requested");
    assert_eq!(barrier.fields["demand"], label);
    assert_eq!(
        barrier.fields["schema"],
        inventory
            .input(0)
            .ok_or("schema")?
            .specialization_key()
            .to_string()
    );
    assert_eq!(barrier.fields["axes"], format!("{:?}", tiles[0].axes()));
    assert_eq!(barrier.fields["format"], format!("{:?}", P::PRECISION));
    assert_eq!(barrier.fields["inductance"], "0");
    assert_eq!(barrier.fields["capacitance"], "1");
    assert_eq!(barrier.fields["cell"], if case == 7 { "12" } else { "3" });
    let attempt = barrier.fields["attempt"].parse::<u64>()?;
    assert_ne!(attempt, 0);
    let interval = barrier.work.ok_or("barrier work")?;
    assert_eq!(interval[1] - interval[0], work);
    if case == 8 {
        assert!(
            records
                .spans
                .iter()
                .all(|span| span.name != "nrz.work.phase")
        );
    } else {
        let phase = records
            .spans
            .iter()
            .find(|span| {
                span.name == "nrz.work.phase"
                    && span
                        .fields
                        .get("operation")
                        .is_some_and(|operation| operation == "LC requested quantities")
            })
            .ok_or("work phase")?;
        assert_eq!(phase.parent, Some(barrier_id));
        let interval = phase.work.ok_or("phase work")?;
        assert_eq!(interval[1] - interval[0], work);
        assert_ne!(phase.fields["ledger"], "0");
    }
    assert!(!records.events.is_empty());
    for event in &records.events {
        assert_eq!(event.parent, Some(barrier_id));
        assert_eq!(event.fields["attempt"], attempt.to_string());
    }
    let decisions: Vec<_> = records
        .events
        .iter()
        .filter(|event| event.name == "nrz.decision")
        .collect();
    let [attempted, last] = decisions.as_slice() else {
        return Err("one attempted and one terminal decision".into());
    };
    assert_eq!(attempted.fields["outcome"], "attempted");
    assert_eq!(attempted.fields["work"], interval[0].to_string());
    claims(records, attempt, tiles, inventory)?;
    terminal(last, barrier, case, snapshot)?;
    Ok(attempt)
}

/// Every current publication, including the unused repeated role, has its exact original schema.
fn claims<P: Scalar + 'static>(
    records: &Records,
    attempt: u64,
    tiles: &[&LcShapeTile<'_, P>],
    inventory: &LcInputInventory<P, 5>,
) -> TestResult {
    let claims: Vec<_> = records
        .events
        .iter()
        .filter(|event| {
            event.name == "nrz.claim" && event.fields.get("attempt") == Some(&attempt.to_string())
        })
        .collect();
    assert_eq!(claims.len(), tiles.len());
    for (position, tile) in tiles.iter().enumerate() {
        let matched: Vec<_> = claims
            .iter()
            .filter(|event| event.fields.get("position") == Some(&position.to_string()))
            .collect();
        assert_eq!(matched.len(), 1);
        let event = matched[0];
        assert_eq!(event.fields["position"], position.to_string());
        assert_eq!(
            event.fields["schema"],
            inventory
                .input(position)
                .ok_or("original schema")?
                .specialization_key()
                .to_string()
        );
        assert_eq!(
            event.fields["occupation"],
            format!("{:?}", tile.receipt().ticket().identity)
        );
        assert_eq!(
            event.fields["companions"],
            format!(
                "{:?}",
                HostChannel::ALL.map(|channel| tile.receipt().filled(channel))
            )
        );
        assert!(event.fields["source"].starts_with("Some("));
        assert!(event.fields["source_companions"].starts_with("Some("));
        assert_eq!(event.fields["error_scope"], "HostInput");
    }
    Ok(())
}

/// Literal conclusions distinguish domain outcomes from capability, availability and budget refusal.
fn terminal<P: Scalar + 'static>(
    event: &Entry,
    barrier: &Entry,
    case: usize,
    snapshot: &Snapshot<P>,
) -> TestResult {
    let (outcome, target, reason, continuation) = match case {
        0 => ("completed", "none", "positive", "local-ready"),
        1 => (
            "undecided",
            "inductance",
            "no-strict-positive-separation",
            "retain-unresolved-inputs",
        ),
        2 => (
            "undecided",
            "capacitance",
            "no-strict-positive-separation",
            "retain-unresolved-inputs",
        ),
        3 => (
            "undecided",
            "product",
            "no-strict-positive-separation",
            "retain-unresolved-inputs",
        ),
        4 => (
            "invalid",
            "inductance",
            "strict-negative-box",
            "invalid-domain",
        ),
        5 => ("refused", "none", "arithmetic", "none"),
        6 => ("refused", "none", "coverage", "none"),
        7 => ("refused", "none", "capacity-or-layout", "none"),
        8 => ("refused", "none", "foreign-account", "none"),
        9 => ("refused", "none", "budget", "none"),
        _ => ("refused", "none", "unsupported-contract", "none"),
    };
    for (field, value) in [
        ("outcome", outcome),
        ("target", target),
        ("reason", reason),
        ("continuation", continuation),
    ] {
        assert_eq!(event.fields[field], value);
    }
    assert_eq!(barrier.fields["outcome"], outcome);
    assert_eq!(barrier.fields["reason"], reason);
    assert_eq!(
        event.fields["work"],
        barrier.work.ok_or("final work")?[1].to_string()
    );
    if case < 5 {
        let image = snapshot
            .image
            .as_ref()
            .map_err(|_| "successful sign result")?;
        assert_eq!(
            image.state,
            [
                "Ready",
                "Undecided(Inductance)",
                "Undecided(Capacitance)",
                "Undecided(Product)",
                "Invalid(Inductance)"
            ][case]
        );
        assert_eq!(image.values.is_some(), case == 0);
    } else {
        assert!(snapshot.image.is_err());
    }
    Ok(())
}
