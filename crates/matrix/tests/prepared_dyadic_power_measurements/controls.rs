// SPDX-License-Identifier: AGPL-3.0-only
//! # Test index
//!
//! | Test | Claim |
//! |------|-------|
//! | `retained_dyadic_power_measurement_boundaries` | Constructor and bindings timing reads follow setup and reset; complete consumption precedes stop. |
//! | `retained_dyadic_power_measurement_receipts` | Observer mode preserves results and Work; loss refuses complete counts. |
//! | `retained_dyadic_power_measurement_cases` | Full, sparse, empty and refused recipes retain original associations. |

use super::{Clock, EVENTS, Row, require_complete, run};

type ComparableRow = (
    String,
    Option<u64>,
    String,
    Vec<(usize, u64, Option<[u64; 2]>)>,
);
use super::{phases::Mask, trace};
use std::time::Duration;

struct ScriptedClock<const N: usize> {
    reads: [Duration; N],
    next: usize,
}
impl<const N: usize> Clock for ScriptedClock<N> {
    fn now(&mut self, phase: &'static str) -> Duration {
        super::checkpoint(phase, "read");
        let value = self.reads[self.next];
        self.next += 1;
        value
    }
}

/// The test checks event order; its scripted duration is not a live timing claim.
/// # Panics
/// Panics only if the harness reads outside the two scripted boundaries or changes event order.
/// ´test:integration:retained-dyadic-power-measurement-boundaries´
#[test]
fn retained_dyadic_power_measurement_boundaries() -> Result<(), Box<dyn std::error::Error>> {
    EVENTS.with_borrow_mut(|events| {
        *events = Some(Vec::new());
    });
    let mut clock = ScriptedClock {
        reads: [Duration::from_secs(3), Duration::from_secs(7)],
        next: 0,
    };
    let rows = super::phases::control_prepare(&mut clock)?;
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0].name, "prepare-cold");
    assert_eq!(rows[0].seconds, Some(4.0));
    assert_eq!(clock.next, 2);
    let events = EVENTS
        .with_borrow_mut(Option::take)
        .expect("installed callback");
    assert_eq!(
        events,
        [
            ("prepare-cold", "generated"),
            ("prepare-cold", "reset"),
            ("prepare-cold", "start"),
            ("prepare-cold", "read"),
            ("prepare-cold", "consumed"),
            ("prepare-cold", "complete"),
            ("prepare-cold", "stop"),
            ("prepare-cold", "read"),
        ]
    );
    EVENTS.with_borrow_mut(|events| *events = Some(Vec::new()));
    let mut clock = ScriptedClock {
        reads: [
            Duration::from_secs(3),
            Duration::from_secs(7),
            Duration::from_secs(10),
            Duration::from_secs(14),
        ],
        next: 0,
    };
    let rows = super::phases::control_bindings(&mut clock)?;
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].name, "bindings-cold");
    assert_eq!(rows[1].name, "bindings-warm");
    assert_eq!(rows[0].seconds, Some(4.0));
    assert_eq!(rows[1].seconds, Some(4.0));
    assert_eq!(clock.next, 4);
    let events = EVENTS
        .with_borrow_mut(Option::take)
        .expect("installed callback");
    let mut expected = Vec::new();
    for phase in ["bindings-cold", "bindings-warm"] {
        expected.extend([
            (phase, "generated"),
            (phase, "reset"),
            (phase, "start"),
            (phase, "read"),
            (phase, "consumed"),
            (phase, "complete"),
            (phase, "stop"),
            (phase, "read"),
        ]);
    }
    assert_eq!(events, expected);
    Ok(())
}

fn common(rows: Vec<Row>) -> Vec<ComparableRow> {
    rows.into_iter()
        .filter(|row| !row.name.starts_with("phase:") && !row.name.starts_with("sampled-"))
        .map(|row| {
            let result = if row.name == "retained-inventory" {
                String::new()
            } else {
                row.result
            };
            (row.name, row.work, result, row.evidence)
        })
        .collect()
}

/// Observation is diagnostic, while missing evidence cannot assert a complete counter.
/// # Panics
/// Panics only if observation changes a result or Work, or loss is accepted as complete.
/// ´test:integration:retained-dyadic-power-measurement-receipts´
#[test]
fn retained_dyadic_power_measurement_receipts() -> Result<(), Box<dyn std::error::Error>> {
    let (disabled, _) = run(4, 1, 2, Mask::Full, false)?;
    let (enabled, receipt) = run(4, 1, 2, Mask::Full, true)?;
    assert_eq!(common(disabled), common(enabled));
    assert!(receipt.expect("enabled receipt").complete);
    assert!(require_complete(&trace::Report::default()).is_err());
    Ok(())
}

/// The selected population remains attached to its original outcome and denominator.
/// # Panics
/// Panics only if mask selection, empty denominators or refused-cell association changes.
/// ´test:integration:retained-dyadic-power-measurement-cases´
#[test]
fn retained_dyadic_power_measurement_cases() -> Result<(), Box<dyn std::error::Error>> {
    for (count, mask, selected_count, completed, refused_cells) in [
        (4, Mask::Full, 4, 4, vec![]),
        (4, Mask::Sparse, 1, 1, vec![]),
        (0, Mask::Empty, 0, 0, vec![]),
        (4, Mask::Refused, 4, 3, vec![0]),
    ] {
        let (rows, _) = run(count, 1, 2, mask, false)?;
        let inputs = super::support::inputs(count)?;
        let selected = mask.selected(count);
        assert_eq!(selected.len(), selected_count);
        let import = rows
            .iter()
            .find(|row| row.name == "host-import")
            .expect("import row");
        assert!(
            import
                .result
                .contains(&format!("selected_cells={selected_count}"))
        );
        let answer = rows
            .iter()
            .find(|row| row.name == "answer-reading")
            .expect("reading row");
        assert!(answer.result.contains(&format!("completed={completed}")));
        assert!(answer.result.contains(&format!(
            "refused={}/{selected_count}/selected",
            refused_cells.len()
        )));
        assert!(
            answer
                .result
                .contains(&format!("refused_cells={refused_cells:?}"))
        );
        assert!(answer.result.contains("exponent=1/2"));
        assert_eq!(answer.evidence.len(), selected_count);
        for ((cell, input, output), selected_cell) in answer.evidence.iter().zip(selected) {
            assert_eq!(*cell, selected_cell);
            let represented = if mask == Mask::Refused && *cell == 0 {
                0.0
            } else {
                inputs[*cell]
            };
            assert_eq!(*input, represented.to_bits());
            assert_eq!(output.is_none(), refused_cells.contains(cell));
        }
        assert!(
            rows.iter()
                .any(|row| row.name == "graph-flush-warm-reimport" && row.seconds.is_none())
        );
    }
    let distinct = super::support::inputs(65)?;
    assert_eq!(
        distinct
            .iter()
            .map(|value| value.to_bits())
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        65
    );
    Ok(())
}
