// SPDX-License-Identifier: AGPL-3.0-only
//! Live, unrecorded measurements of the retained dyadic-power member.

#[path = "prepared_dyadic_power/phases.rs"]
#[allow(
    clippy::redundant_pub_crate,
    reason = "private example helpers share the integration target"
)]
mod phases;
#[path = "prepared_sigmoid_tanh/protocol.rs"]
#[allow(
    clippy::redundant_pub_crate,
    reason = "the existing process protocol is shared unchanged"
)]
mod protocol;
#[path = "prepared_dyadic_power/sampling.rs"]
#[allow(
    clippy::redundant_pub_crate,
    reason = "private adapter shares the integration target"
)]
mod sampling;
#[path = "prepared_dyadic_power/support.rs"]
#[allow(
    clippy::redundant_pub_crate,
    reason = "private fixture shares the integration target"
)]
mod support;
#[path = "prepared_exponential/trace.rs"]
#[allow(
    clippy::redundant_pub_crate,
    reason = "the existing bounded observer is shared unchanged"
)]
mod trace;

use std::{
    io::{self, Write},
    time::{Duration, Instant},
};
use support::TestResult;

/// Finite observer storage independent of numerical limits.
const OBSERVER_CAPACITY: usize = 100_000;

/// One operation boundary and the state declared beside its actual Work delta.
#[derive(Clone, Debug, PartialEq)]
struct Row {
    /// Boundary or explicitly absent phase.
    name: String,
    /// Complete elapsed time, absent for unavailable phases.
    seconds: Option<f64>,
    /// Exact charged Work, absent for the platform reference.
    work: Option<u64>,
    /// Ordinary result and complete-counter evidence.
    result: String,
    /// Read public state and known construction history.
    state: String,
    /// Ordered selected cell, represented input bits and complete output bits.
    #[cfg(test)]
    evidence: Vec<(usize, u64, Option<[u64; 2]>)>,
}
impl Row {
    /// Preserve a completed operation beside its actual clock and Work.
    fn observed(
        name: impl Into<String>,
        seconds: f64,
        work: Option<u64>,
        result: impl Into<String>,
        state: impl Into<String>,
    ) -> Self {
        Self {
            name: name.into(),
            seconds: Some(seconds),
            work,
            result: result.into(),
            state: state.into(),
            #[cfg(test)]
            evidence: Vec::new(),
        }
    }
    /// A missing member phase has neither a clock nor a Work figure.
    fn absent(name: &'static str, cause: &'static str) -> Self {
        Self {
            name: name.into(),
            seconds: None,
            work: None,
            result: "absent".into(),
            state: cause.into(),
            #[cfg(test)]
            evidence: Vec::new(),
        }
    }
}

/// Clock reads can be scripted in controls; production uses a monotonic clock.
trait Clock {
    /// Monotonic elapsed time from a clock-owned epoch.
    fn now(&mut self, phase: &'static str) -> Duration;
    /// Couple the start checkpoint to its actual reading.
    fn start(&mut self, phase: &'static str) -> Duration {
        checkpoint(phase, "start");
        self.now(phase)
    }
    /// Couple the stop checkpoint to its actual reading.
    fn stop(&mut self, phase: &'static str) -> Duration {
        checkpoint(phase, "stop");
        self.now(phase)
    }
}
/// Production monotonic clock with no wall-time calibration.
struct LiveClock(Instant);
impl Default for LiveClock {
    fn default() -> Self {
        Self(Instant::now())
    }
}
impl Clock for LiveClock {
    fn now(&mut self, _phase: &'static str) -> Duration {
        self.0.elapsed()
    }
}

/// Every operation finishes and consumes its result before the second clock read.
fn timed<T>(
    clock: &mut impl Clock,
    name: &'static str,
    operation: impl FnOnce() -> TestResult<T>,
) -> TestResult<(T, f64)> {
    let start = clock.start(name);
    // The seed owns a separate budget; the future warm account is still unused.
    // The subscriber reserves `native-*` for its separate native sampling epoch.
    let family = if name == "native-reuse" {
        "retained-reuse"
    } else {
        name
    };
    let span = (name != "cache-seed")
        .then(|| tracing::trace_span!("nrz.measure", family, revision = 1_u64).entered());
    let result = operation()?;
    drop(span);
    checkpoint(name, "complete");
    let stop = clock.stop(name);
    Ok((
        result,
        stop.checked_sub(start)
            .ok_or("clock reversed")?
            .as_secs_f64(),
    ))
}

#[cfg(test)]
thread_local! {
    static EVENTS: std::cell::RefCell<Option<Vec<(&'static str, &'static str)>>> = const { std::cell::RefCell::new(None) };
}
#[cfg(test)]
fn checkpoint(name: &'static str, event: &'static str) {
    EVENTS.with_borrow_mut(|events| {
        if let Some(events) = events {
            events.push((name, event));
        }
    });
}
#[cfg(not(test))]
/// Production has no test event recorder.
const fn checkpoint(_: &'static str, _: &'static str) {}

/// A lost observer cannot justify a complete phase or construction counter.
fn require_complete(receipt: &trace::Report) -> TestResult {
    if receipt.complete && receipt.observer.capacity == OBSERVER_CAPACITY {
        Ok(())
    } else {
        Err(format!(
            "incomplete observation receipt: callbacks={}; capacity={}",
            receipt.observer.callbacks, receipt.observer.capacity
        )
        .into())
    }
}

/// The existing subscriber owns subphase timing and ledger attribution.
fn phase_rows(receipt: &trace::Report, parents: &[Row]) -> TestResult<Vec<Row>> {
    let mut result = Vec::new();
    for ((boundary, operation, family), (elapsed, count)) in &receipt.clocks {
        if !matches!(operation.as_str(), "nrz.prepare" | "nrz.lookup") {
            continue;
        }
        if !matches!(family.as_str(), "dyadic-power" | "enclosure") {
            continue;
        }
        if boundary.is_empty() {
            continue;
        }
        let parent = parents
            .iter()
            .find(|row| row.name == *boundary)
            .ok_or("phase parent missing")?;
        let ledgers = receipt
            .boundary_work
            .keys()
            .filter(|(name, _)| name == boundary)
            .map(|(_, ledger)| *ledger)
            .collect::<Vec<_>>();
        if ledgers.len() != 1 {
            return Err("phase ledger attribution incomplete".into());
        }
        // This guard compares only named measurement boundaries with recorded Work.
        // A preparation phase outside every boundary, or with zero Work, is not
        // compared; Work of such an outside phase on this ledger would still be summed.
        if receipt
            .clocks
            .keys()
            .any(|(other, other_operation, other_family)| {
                other != boundary
                    && matches!(other_operation.as_str(), "nrz.prepare" | "nrz.lookup")
                    && matches!(other_family.as_str(), "dyadic-power" | "enclosure")
                    && receipt
                        .boundary_work
                        .contains_key(&(other.clone(), ledgers[0]))
            })
        {
            return Err("phase ledger serves two preparation boundaries".into());
        }
        let matches = receipt
            .receipts
            .iter()
            .filter(|((ledger, _, receipt_family, _, _, where_), _)| {
                *ledger == ledgers[0] && receipt_family == family && where_ == operation
            })
            .map(|(_, value)| value)
            .collect::<Vec<_>>();
        let work = matches.iter().map(|value| value.inclusive).sum();
        let refused: u64 = matches.iter().map(|value| value.refused).sum();
        result.push(Row::observed(
            format!("phase:{boundary}:{family}:{operation}"),
            elapsed.as_secs_f64(),
            Some(work),
            format!(
                "scope=inclusive time and Work; intervals={count}; refused={refused}; ledger_guard=named boundaries with recorded Work only (phases outside a boundary or with zero Work are not compared); construction_events=absent (no nrz.construct event); cas_calls=absent (no nrz.cas.call event); contains={}",
                if family == "dyadic-power" {
                    "enclosure lookup and any enclosure construction"
                } else if operation == "nrz.prepare" {
                    "enclosure construction"
                } else {
                    "cache lookup and decision"
                }
            ),
            parent.state.clone(),
        ));
    }
    Ok(result)
}

/// Construct one fully labelled case with or without the bounded observer.
fn run(
    count: usize,
    numerator: i64,
    denominator: u64,
    mask: phases::Mask,
    enabled: bool,
) -> TestResult<(Vec<Row>, Option<trace::Report>)> {
    let values = support::inputs(count)?;
    let measure = || phases::measure(&values, numerator, denominator, mask);
    if enabled {
        let (rows, receipt) = trace::observed(OBSERVER_CAPACITY, measure);
        require_complete(&receipt)?;
        let mut rows = rows?;
        let phases = phase_rows(&receipt, &rows)?;
        rows.extend(phases);
        Ok((rows, Some(receipt)))
    } else {
        tracing::subscriber::with_default(tracing::subscriber::NoSubscriber::default(), || {
            Ok((measure()?, None))
        })
    }
}

/// Print live rows without placing measured durations in the repository.
fn print_rows(
    out: &mut impl Write,
    rows: &[Row],
    protocol: &protocol::Protocol,
    environment: &str,
    sampling_source: Option<(u128, u32)>,
    exponent: (i64, u64),
    mask: phases::Mask,
) -> io::Result<()> {
    writeln!(
        out,
        "operation=retained-dyadic-power; exponent={}/{}; inputs=positive-permuted-represented; count={}; mask={mask:?}; date={}; environment={}; command={}; commit={}; source={}; comparison=completion-boundary-and-environment-required",
        exponent.0,
        exponent.1,
        protocol.count,
        protocol.date,
        environment,
        protocol.command,
        protocol.commit,
        protocol.source(sampling_source)
    )?;
    for row in rows {
        match row.seconds {
            Some(seconds) => writeln!(
                out,
                "phase={}; seconds={seconds:.9}; work={}; outcome={}; state={}",
                row.name,
                row.work
                    .map_or_else(|| "not-applicable".to_owned(), |value| value.to_string()),
                row.result,
                row.state
            )?,
            None => writeln!(
                out,
                "phase={}; status=absent; reason={}; work=absent",
                row.name, row.state
            )?,
        }
    }
    Ok(())
}

/// The process protocol is shared with the existing standalone harness.
fn main() -> TestResult {
    let args = std::env::args().skip(1).collect::<Vec<_>>();
    if args.len() != 15 {
        return Err("expected protocol's 12 arguments, numerator, denominator and mask".into());
    }
    let protocol = protocol::Protocol::parse(&args[..12])?;
    let status = std::fs::read_to_string("/proc/self/status")?;
    protocol.check_affinity(&status)?;
    let numerator: i64 = args[12].parse()?;
    let denominator: u64 = args[13].parse()?;
    support::exponent_value(numerator, denominator)?;
    let mask = phases::Mask::parse(&args[14])?;
    let (rows, _) = run(
        protocol.count as usize,
        numerator,
        denominator,
        mask,
        protocol.enabled,
    )?;
    let sampling_source = sampling::source(protocol.count as usize)?;
    print_rows(
        &mut io::stdout().lock(),
        &rows,
        &protocol,
        &args[11],
        sampling_source,
        (numerator, denominator),
        mask,
    )?;
    Ok(())
}

#[cfg(test)]
#[path = "../tests/prepared_dyadic_power_measurements/controls.rs"]
mod controls;
