// SPDX-License-Identifier: AGPL-3.0-only
//! Public retained construction and selected application boundaries.

use super::{Clock, LiveClock, Row, checkpoint, sampling, support, timed};
use nrz_bindings::readings::algebra::Rational;
use nrz_bindings::readings::algebra::enclosure::{
    CoordinateBound, EnclosureGoal, EnclosureRequest, Interval,
};
use nrz_bindings::{BindingSymbols, Budget, DyadicPowerPreparation};
use nrz_matrix::{
    ApplicationEvaluation, ApplicationPublication, CellOutcome, Coverage,
    DyadicPowerApplicationRequest, ExecutionLimits, HandbackOutcome, Heap, HostChannel,
    HostTileDeclaration, LoanRequest, OperationDraft, PointwiseDyadicPowerRequest,
    PreparedDyadicPowerOperation, RetainedDyadicPower,
};
use nrz_scalar::ArithmeticContext;
use std::hint::black_box;
use support::TestResult;

/// Selected source/demand relation, deliberately including absent and refusing cells.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Mask {
    /// Every cell is demanded and supplied.
    Full,
    /// Only the first and a word-boundary cell are demanded.
    Sparse,
    /// No cell is demanded.
    Empty,
    /// Undemanded source cells are deliberately absent.
    Holes,
    /// The first demanded point is outside the positive domain.
    Refused,
}
impl Mask {
    /// Parse the finite public mask vocabulary.
    pub(super) fn parse(text: &str) -> TestResult<Self> {
        match text {
            "full" => Ok(Self::Full),
            "sparse" => Ok(Self::Sparse),
            "empty" => Ok(Self::Empty),
            "holes" => Ok(Self::Holes),
            "refused" => Ok(Self::Refused),
            _ => Err("mask must be full, sparse, empty, holes or refused".into()),
        }
    }
    /// Return original coordinates, not compacted result positions.
    pub(super) fn selected(self, count: usize) -> Vec<usize> {
        match self {
            Self::Full | Self::Refused => (0..count).collect(),
            Self::Sparse | Self::Holes => {
                [0, 64].into_iter().filter(|cell| *cell < count).collect()
            }
            Self::Empty => Vec::new(),
        }
    }
}

/// Represent the one deliberately refused point beside its original coordinate.
fn input_at(values: &[f64], mask: Mask, cell: usize) -> f64 {
    if mask == Mask::Refused && cell == 0 {
        0.0
    } else {
        values[cell]
    }
}

/// The history is known because every row starts with fresh owners and follows these calls.
#[derive(Clone, Copy, Debug, Default)]
struct History {
    /// Original graph nodes admitted before the case.
    admissions: usize,
    /// Exact enclosure preparations already attempted.
    preparations: usize,
    /// Checked host source and destination declarations.
    heap_declarations: usize,
    /// Public host source imports.
    imports: usize,
    /// Masked application evaluations.
    applications: usize,
    /// Completed result publications.
    publications: usize,
    /// Released owners and outputs.
    releases: usize,
    /// Local reclamation passes reached.
    reclaim_passes: usize,
    /// Residence requests reached.
    residence_passes: usize,
}
impl History {
    /// Keep known construction history separate from public store readings.
    fn text(self, store: Option<&str>, allowance: usize) -> String {
        format!(
            "by construction: fresh heap and CAS; original_admissions={}; preparations={}; heap_declarations={}; imports={}; applications={}; publications={}; releases={}; reclaim_passes={}; residence_passes={}; installed_heap_limits={:?}; slot_allowance={allowance}; store_counts_read={store:?}",
            self.admissions,
            self.preparations,
            self.heap_declarations,
            self.imports,
            self.applications,
            self.publications,
            self.releases,
            self.reclaim_passes,
            self.residence_passes,
            nrz_matrix::HeapLimits::default()
        )
    }
    /// Binding and replay cases have a CAS but never construct a heap.
    fn no_heap(self, store: &str) -> String {
        format!(
            "by construction: no heap; fresh CAS; original_admissions={}; preparations={}; store_counts_read={store}",
            self.admissions, self.preparations
        )
    }
}

/// Attribute a timed public call to its enclosing budget delta and state.
fn row(
    name: &'static str,
    seconds: f64,
    before: u64,
    after: u64,
    result: impl Into<String>,
    state: String,
) -> Row {
    Row::observed(name, seconds, Some(after - before), result, state)
}

/// One fresh public constructor, optionally after seeding the same graph's enclosure cache.
fn prepare(
    numerator: i64,
    denominator: u64,
    warm: bool,
    rows: &mut Vec<Row>,
    history: &mut History,
) -> TestResult<(Heap, nrz_matrix::ExecutionAccount, RetainedDyadicPower, u64)> {
    let mut clock = LiveClock::default();
    prepare_with_clock(&mut clock, numerator, denominator, warm, rows, history)
}

/// Share the public construction boundary with the scripted-clock control.
fn prepare_with_clock(
    clock: &mut impl Clock,
    numerator: i64,
    denominator: u64,
    warm: bool,
    rows: &mut Vec<Row>,
    history: &mut History,
) -> TestResult<(Heap, nrz_matrix::ExecutionAccount, RetainedDyadicPower, u64)> {
    let family = if warm { "prepare-warm" } else { "prepare-cold" };
    let (mut cas, target, context) = support::original(numerator, denominator)?;
    history.admissions += 6;
    checkpoint(family, "generated");
    if warm {
        let mut seed_budget = Budget::new(support::limits())?;
        let mut work = 0;
        let seed_store = format!("{:?}", cas.counts());
        let mut clock = LiveClock::default();
        let (_, seconds) = timed(&mut clock, "cache-seed", || {
            Ok(DyadicPowerPreparation::prepare(
                &mut cas,
                &target,
                &context,
                [1.0, 2.0],
                support::policy(),
                &mut seed_budget,
                &mut |_| false,
                &mut work,
            )?)
        })?;
        rows.push(Row::observed(
            "cache-seed",
            seconds,
            Some(seed_budget.usage().work),
            format!("bindings_work={work}"),
            history.no_heap(&seed_store),
        ));
        history.preparations += 1;
    }
    let store = format!("{:?}", cas.counts());
    let span = tracing::trace_span!("nrz.measure", family, revision = 1_u64).entered();
    let (mut heap, mut account) = support::owners()?;
    checkpoint(family, "reset");
    let before = account.usage().work;
    let start = clock.start(family);
    let law = heap
        .prepare_retained_dyadic_power(
            cas,
            &target,
            &context,
            [1.0, 2.0],
            support::policy(),
            support::scalar_limits(),
            &ArithmeticContext::new()?,
            &mut |_| false,
            &mut account,
        )
        .map_err(|(error, _)| error)?;
    black_box(&law);
    checkpoint(family, "consumed");
    checkpoint(family, "complete");
    let stop = clock.stop(family);
    let seconds = stop
        .checked_sub(start)
        .ok_or("clock reversed")?
        .as_secs_f64();
    drop(span);
    let after = account.usage().work;
    rows.push(row(
        if warm { "prepare-warm" } else { "prepare-cold" },
        seconds,
        before,
        after,
        format!("checked_bytes={}", law.authority()?.retained_bytes()),
        history.text(Some(&store), 0),
    ));
    history.preparations += 1;
    Ok((heap, account, law, before))
}

/// Execute a small real cold constructor with the control's clock.
#[cfg(test)]
pub(super) fn control_prepare(clock: &mut impl Clock) -> TestResult<Vec<Row>> {
    let mut rows = Vec::new();
    let mut history = History::default();
    let (_heap, _account, _law, _) =
        prepare_with_clock(clock, 1, 2, false, &mut rows, &mut history)?;
    Ok(rows)
}

/// A separate diagnostic pair never substitutes for the retained constructor comparison.
fn bindings_diagnostic(numerator: i64, denominator: u64, rows: &mut Vec<Row>) -> TestResult {
    let mut clock = LiveClock::default();
    bindings_diagnostic_with_clock(&mut clock, numerator, denominator, rows)
}

/// Share both real diagnostic operations with the scripted timed-path control.
fn bindings_diagnostic_with_clock(
    clock: &mut impl Clock,
    numerator: i64,
    denominator: u64,
    rows: &mut Vec<Row>,
) -> TestResult {
    let (mut cas, target, context) = support::original(numerator, denominator)?;
    for warm in [false, true] {
        let name = if warm {
            "bindings-warm"
        } else {
            "bindings-cold"
        };
        checkpoint(name, "generated");
        let mut budget = Budget::new(support::limits())?;
        let before = budget.usage().work;
        let store = format!("{:?}", cas.counts());
        let mut work = 0;
        checkpoint(name, "reset");
        let (authority, seconds) = timed(clock, name, || {
            let authority = DyadicPowerPreparation::prepare(
                &mut cas,
                &target,
                &context,
                [1.0, 2.0],
                support::policy(),
                &mut budget,
                &mut |_| false,
                &mut work,
            )?;
            black_box(&authority);
            checkpoint(name, "consumed");
            Ok(authority)
        })?;
        rows.push(row(
            name,
            seconds,
            before,
            budget.usage().work,
            format!(
                "diagnostic=bindings-only; receipt_work={work}; checked_bytes={}",
                authority.retained_bytes()
            ),
            History {
                admissions: 6,
                preparations: usize::from(warm),
                ..History::default()
            }
            .no_heap(&store),
        ));
    }
    Ok(())
}

/// Exercise a real `timed` preparation under the control's scripted clock.
#[cfg(test)]
pub(super) fn control_bindings(clock: &mut impl Clock) -> TestResult<Vec<Row>> {
    let mut rows = Vec::new();
    bindings_diagnostic_with_clock(clock, 1, 2, &mut rows)?;
    Ok(rows)
}

/// Replay the actual certificate on an independently reconstructed request.
fn replay(numerator: i64, denominator: u64, rows: &mut Vec<Row>) -> TestResult {
    let (mut producer, source_target, source_context) = support::original(numerator, denominator)?;
    let mut producer_budget = Budget::new(support::limits())?;
    let mut work = 0;
    let authority = DyadicPowerPreparation::prepare(
        &mut producer,
        &source_target,
        &source_context,
        [1.0, 2.0],
        support::policy(),
        &mut producer_budget,
        &mut |_| false,
        &mut work,
    )?;
    let (mut cas, target, context) = support::original(numerator, denominator)?;
    let mut budget = Budget::new(support::limits())?;
    let base = cas.operands(&target, &mut budget)?.remove(0);
    let request = EnclosureRequest {
        target,
        context,
        goal: EnclosureGoal::Width,
        coordinates: vec![CoordinateBound {
            coordinate: base,
            interval: Interval::new(
                Rational::from_ratio(1, 1, &mut budget)?,
                Rational::from_ratio(2, 1, &mut budget)?,
                &mut budget,
            )?,
        }],
    };
    let store = format!("{:?}", cas.counts());
    let before = budget.usage().work;
    let mut clock = LiveClock::default();
    let (report, seconds) = timed(&mut clock, "replay", || {
        Ok(cas.check_enclosure(
            &request,
            support::policy(),
            authority.judgment().certificate(),
            &mut budget,
            &mut |_| false,
        )?)
    })?;
    rows.push(row(
        "replay",
        seconds,
        before,
        budget.usage().work,
        format!(
            "outcome={:?}; completed_rounds={}",
            report.outcome, report.completed_rounds
        ),
        History {
            admissions: 6,
            ..History::default()
        }
        .no_heap(&store),
    ));
    Ok(())
}

/// Imported source, checked destination and original coordinate identities.
type Imported = (
    nrz_matrix::BundlePin<f64>,
    nrz_matrix::HostTileDeclaration<f64>,
    BindingSymbols,
    BindingSymbols,
    nrz_matrix::CellAxis,
    nrz_matrix::MaskVersion,
    u64,
);

/// Distinguish the generated source recipe from host import and selected demand.
fn import(
    heap: &mut Heap,
    account: &mut nrz_matrix::ExecutionAccount,
    values: &[f64],
    mask: Mask,
    rows: &mut Vec<Row>,
    history: &mut History,
) -> TestResult<Imported> {
    let mut symbolic = Budget::new(nrz_bindings::Limits::default())?;
    let selected = mask.selected(values.len());
    let before = account.usage().work;
    let symbolic_before = symbolic.usage().work;
    let mut clock = LiveClock::default();
    let ((source, destination, axis, source_declaration, destination_declaration), seconds) =
        timed(&mut clock, "host-declarations", || {
            let (source, destination) = support::symbols(values.len(), 1, &mut symbolic)?;
            let axis = heap.create_cell_axis(values.len(), &mut symbolic)?;
            let source_declaration = HostTileDeclaration::check(
                source.clone(),
                axis,
                Coverage::RepresentedInputs,
                account,
            )?;
            let destination_declaration = HostTileDeclaration::check(
                destination.clone(),
                axis,
                Coverage::RepresentedInputs,
                account,
            )?;
            Ok((
                source,
                destination,
                axis,
                source_declaration,
                destination_declaration,
            ))
        })?;
    let account_work = account.usage().work - before;
    let symbolic_work = symbolic.usage().work - symbolic_before;
    rows.push(Row::observed(
        "host-declarations",
        seconds,
        Some(account_work + symbolic_work),
        format!("source and destination checked; account_work={account_work}; symbolic_work={symbolic_work}"),
        history.text(None, 0),
    ));
    history.heap_declarations += 2;
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let ((pin, layout), seconds) = timed(&mut clock, "host-import", || {
        let mut loan = match heap.request_loan(source_declaration, account) {
            LoanRequest::Granted(loan) => loan,
            other @ LoanRequest::Refused(_) => return Err(format!("{other:?}").into()),
        };
        for (cell, _) in values.iter().enumerate() {
            if mask == Mask::Holes && !selected.contains(&cell) {
                continue;
            }
            let value = input_at(values, mask, cell);
            loan.write_component(HostChannel::Center, cell, 0, value, account)?;
        }
        let (tile, receipt) = match heap.handback(loan, account) {
            HandbackOutcome::Published(tile, receipt) => (tile, receipt),
            other => return Err(format!("{other:?}").into()),
        };
        let layout = receipt
            .filled(HostChannel::Center)
            .ok_or("source attachment")?
            .native()
            .layout();
        Ok((tile.into_pin(), layout))
    })?;
    let account_work = account.usage().work - before;
    rows.push(Row::observed(
        "host-import",
        seconds,
        Some(account_work),
        format!(
            "source_cells={}; selected_cells={}; account_work={account_work}",
            values.len(),
            selected.len()
        ),
        history.text(None, 0),
    ));
    history.imports += 1;
    let before = symbolic.usage().work;
    let mut clock = LiveClock::default();
    let (demand, seconds) = timed(&mut clock, "demand-mask", || {
        Ok(heap.create_mask(layout, &selected, &mut symbolic)?)
    })?;
    rows.push(Row::observed(
        "demand-mask",
        seconds,
        Some(symbolic.usage().work - before),
        format!("selected_cells={}", selected.len()),
        history.text(None, 0),
    ));
    Ok((
        pin,
        destination_declaration,
        source,
        destination,
        axis,
        demand,
        symbolic.usage().work,
    ))
}

/// One complete local lifecycle; graph flush remains absent by contract.
#[expect(
    clippy::too_many_lines,
    reason = "each adjacent boundary transfers a public owner to its next phase"
)]
pub(super) fn measure(
    values: &[f64],
    numerator: i64,
    denominator: u64,
    mask: Mask,
) -> TestResult<Vec<Row>> {
    let mut rows = Vec::new();
    bindings_diagnostic(numerator, denominator, &mut rows)?;
    replay(numerator, denominator, &mut rows)?;
    let mut warm_history = History::default();
    let (_warm_heap, _warm_account, warm_law, _) =
        prepare(numerator, denominator, true, &mut rows, &mut warm_history)?;
    if sampling::enabled(values.len()) {
        // Repeated sampler iterations are a separate diagnostic population, not
        // intervals of this one-shot lifecycle receipt.
        rows.extend(tracing::subscriber::with_default(
            tracing::subscriber::NoSubscriber::default(),
            || sampling::sample_blocks(&warm_law, values, numerator, denominator),
        )?);
    }
    drop(warm_law);
    let mut history = History::default();
    let lifecycle_first_row = rows.len();
    let (mut heap, mut account, law, lifecycle_account_before) =
        prepare(numerator, denominator, false, &mut rows, &mut history)?;
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let (inventory, seconds) = timed(&mut clock, "retained-inventory", || {
        Ok(heap.retained_dyadic_power_inventory(&law, &mut account)?)
    })?;
    rows.push(row(
        "retained-inventory",
        seconds,
        before,
        account.usage().work,
        format!("read={inventory:?}"),
        history.text(None, 0),
    ));
    let original = law.authority()?.judgment().request();
    let original_target = original.target.clone();
    let original_context = original.context.clone();
    let original_base = original.coordinates[0].coordinate.clone();
    let (pin, destination_declaration, source, destination, axis, demand, symbolic_work) = import(
        &mut heap,
        &mut account,
        values,
        mask,
        &mut rows,
        &mut history,
    )?;
    let selected = mask.selected(values.len());
    let arithmetic = ArithmeticContext::new()?;
    let mut native = Vec::with_capacity(selected.len());
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let ((), seconds) = timed(&mut clock, "native-reuse", || {
        for cell in &selected {
            let input = if mask == Mask::Refused && *cell == 0 {
                0.0
            } else {
                values[*cell]
            };
            native.push(
                black_box(law.evaluate(black_box(input), &arithmetic))
                    .map(|value| value.reading().endpoints.map(f64::to_bits)),
            );
        }
        black_box(&native);
        Ok(())
    })?;
    rows.push(row(
        "native-reuse",
        seconds,
        before,
        account.usage().work,
        format!(
            "evaluated={}; refused={}",
            native.len(),
            native.iter().filter(|r| r.is_err()).count()
        ),
        history.text(None, 0),
    ));
    #[cfg(test)]
    if let Some(row) = rows.last_mut() {
        row.evidence = selected
            .iter()
            .zip(&native)
            .map(|(cell, result)| {
                (
                    *cell,
                    input_at(values, mask, *cell).to_bits(),
                    result.as_ref().ok().copied(),
                )
            })
            .collect();
    }
    let shape = support::shape(values.len(), 1)?;
    let operation = OperationDraft::copy(vec![shape]).check(ExecutionLimits::default())?;
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let (operation, seconds) = timed(&mut clock, "dyadic-power-correspondence", || {
        Ok(PreparedDyadicPowerOperation::check(
            &law,
            &original_target,
            &original_context,
            &original_base,
            [1.0, 2.0],
            arithmetic.revision(),
            operation.inputs()[0].clone(),
            operation.outputs()[0].clone(),
            source,
            destination,
            axis,
            &mut account,
        )?)
    })?;
    rows.push(row(
        "dyadic-power-correspondence",
        seconds,
        before,
        account.usage().work,
        "checked original operation against retained law",
        history.text(None, 0),
    ));
    let request = PointwiseDyadicPowerRequest {
        operation,
        law,
        input: pin,
        destination: destination_declaration,
        demand,
        limits: ExecutionLimits::default(),
    };
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let (owner, seconds) = timed(&mut clock, "application-admission", || {
        match heap.request_pointwise_dyadic_power(request, &mut account) {
            DyadicPowerApplicationRequest::ApplicationReady(owner) => Ok(owner),
            other @ DyadicPowerApplicationRequest::ApplicationRefused(..) => {
                Err(format!("{other:?}").into())
            }
        }
    })?;
    rows.push(row(
        "application-admission",
        seconds,
        before,
        account.usage().work,
        "ready",
        history.text(None, 0),
    ));
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let (candidate, seconds) = timed(&mut clock, "masked-application", || {
        match owner.evaluate(&mut account) {
            ApplicationEvaluation::ApplicationCandidate(candidate) => Ok(candidate),
            other => Err(format!("{other:?}").into()),
        }
    })?;
    rows.push(row(
        "masked-application",
        seconds,
        before,
        account.usage().work,
        format!("selected={}", selected.len()),
        history.text(None, 0),
    ));
    history.applications += 1;
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let (tile, seconds) = timed(&mut clock, "publication", || {
        match heap.publish_application(candidate, &mut account) {
            ApplicationPublication::ApplicationPublished(tile, _) => Ok(tile),
            other => Err(format!("{other:?}").into()),
        }
    })?;
    rows.push(row(
        "publication",
        seconds,
        before,
        account.usage().work,
        "published",
        history.text(None, 0),
    ));
    history.publications += 1;
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let mut refused_cells = Vec::with_capacity(selected.len());
    #[cfg(test)]
    let mut answer_evidence = Vec::with_capacity(selected.len());
    let ((completed, refused), seconds) = timed(&mut clock, "answer-reading", || {
        let reader = tile.reader(&heap, &mut account)?;
        let mut completed = 0;
        let mut refused = 0;
        for cell in 0..values.len() {
            let outcome = reader.application_outcome(cell, &mut account)?;
            if matches!(outcome, CellOutcome::Completed) {
                completed += 1;
                let endpoints = reader.dyadic_power_endpoints(cell, 0, &mut account)?;
                black_box(endpoints);
                #[cfg(test)]
                answer_evidence.push((
                    cell,
                    input_at(values, mask, cell).to_bits(),
                    Some(endpoints.map(f64::to_bits)),
                ));
            } else if selected.contains(&cell) {
                refused += 1;
                refused_cells.push(cell);
                #[cfg(test)]
                answer_evidence.push((cell, input_at(values, mask, cell).to_bits(), None));
            }
        }
        Ok((completed, refused))
    })?;
    rows.push(row(
        "answer-reading",
        seconds,
        before,
        account.usage().work,
        format!(
            "completed={completed}; refused={refused}/{}/selected; refused_cells={refused_cells:?}; exponent={numerator}/{denominator}",
            selected.len(),
        ),
        history.text(None, 0),
    ));
    #[cfg(test)]
    if let Some(row) = rows.last_mut() {
        row.evidence = answer_evidence;
    }
    let before = account.usage().work;
    let mut clock = LiveClock::default();
    let (residence, seconds) = timed(&mut clock, "release-local-reclaim", || {
        drop(tile);
        let result = heap.residence(&mut account, 100_000)?;
        Ok(result)
    })?;
    rows.push(row("release-local-reclaim", seconds, before, account.usage().work,
        format!("residence={residence:?}; Work charged per pass and reached phase; slot population affects time"),
        history.text(None, 100_000)));
    let measured_rows = &rows[lifecycle_first_row..];
    let lifecycle_seconds = measured_rows.iter().filter_map(|row| row.seconds).sum();
    let lifecycle_work: u64 = measured_rows.iter().filter_map(|row| row.work).sum();
    let account_work = account
        .usage()
        .work
        .checked_sub(lifecycle_account_before)
        .ok_or("lifecycle account Work reversed")?;
    let expected_work = account_work
        .checked_add(symbolic_work)
        .ok_or("lifecycle Work overflow")?;
    if lifecycle_work != expected_work {
        return Err(format!("lifecycle Work mismatch: rows={lifecycle_work}, account={account_work}, symbolic={symbolic_work}").into());
    }
    rows.push(Row::observed(
        "local-lifecycle",
        lifecycle_seconds,
        Some(lifecycle_work),
        format!("sum of timed local public phases; reconciled account_work={account_work} plus symbolic_work={symbolic_work}; excludes fixture setup that charges no ledger and formatting"),
        "by construction: no heap or CAS before local lifecycle; configured heap limits supplied on construction".to_owned(),
    ));
    rows.push(Row::absent(
        "coefficient-prelude",
        "center-only member has no coefficient prelude",
    ));
    rows.push(Row::absent(
        "post-kernel-barrier-refinement",
        "candidate returns directly; CAS refinement belongs to preparation",
    ));
    rows.push(Row::absent(
        "graph-flush-warm-reimport",
        "graph-level flush is outside this member",
    ));
    let q = support::exponent_value(numerator, denominator)?;
    let mut baseline = Vec::with_capacity(selected.len());
    let mut clock = LiveClock::default();
    let ((), seconds) = timed(&mut clock, "binary64-powf", || {
        for cell in &selected {
            let input = if mask == Mask::Refused && *cell == 0 {
                0.0
            } else {
                values[*cell]
            };
            baseline.push(black_box(input).powf(black_box(q)).to_bits());
        }
        black_box(&baseline);
        Ok(())
    })?;
    rows.push(Row::observed("binary64-powf", seconds, None,
        format!("materialized_outputs={}; selected_inputs={}; operation=x.powf({q})", baseline.len(), selected.len()),
        format!("reference only; input_recipe=positive-permuted-represented; mask={mask:?}; completion=all selected outputs materialized and consumed; environment=process header; by construction: platform has no exact store or heap")));
    Ok(rows)
}
