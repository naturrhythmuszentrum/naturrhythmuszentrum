// SPDX-License-Identifier: AGPL-3.0-only
//! Repeated native and platform blocks use the matrix host sampler directly.

use super::{Row, support::TestResult};
use nrz_matrix::RetainedDyadicPower;
use nrz_matrix::sampling::{
    AdapterBounds, HostOperation, ReceiptStatus, Representative, SamplerBounds, SamplingDeadline,
    SamplingIdentity, SamplingSettings, SamplingStop, WorkReceipt, sample,
};
use nrz_matrix::sampling::{AnalysisCaps, AnalysisSettings};
use nrz_scalar::{ArithmeticContext, DyadicPowerFailure};
use std::{hint::black_box, time::Duration};

/// Same-input comparison scopes with distinct authority semantics.
#[derive(Clone, Copy)]
enum Mode {
    /// Funded, certified numerical program.
    Native,
    /// Uncertified binary64 reference expression.
    Platform,
}

/// One isolated immutable-block adapter.
struct Adapter<'a> {
    /// Selected arithmetic route.
    mode: Mode,
    /// Explicit native instruction context.
    arithmetic: &'a ArithmeticContext,
    /// Exactly represented dyadic exponent for `powf`.
    exponent: f64,
}
/// Preallocated, fully consumed outputs owned by one sampler iteration.
struct Context {
    /// Materialized result bits in original order.
    outputs: Vec<u64>,
}

impl HostOperation<RetainedDyadicPower, [f64]> for Adapter<'_> {
    type Context = Context;
    type Output = ();
    type Error = DyadicPowerFailure;
    type Work = u64;

    fn bounds(&self) -> Option<AdapterBounds> {
        Some(AdapterBounds {
            uninterrupted: Duration::from_secs(2),
            receipt: Duration::from_secs(2),
            disposal: Duration::from_secs(2),
            cleanup: Duration::from_secs(2),
        })
    }
    fn reset(
        &mut self,
        _: &RetainedDyadicPower,
        item: &[f64],
        _: &SamplingDeadline<'_>,
    ) -> Result<Self::Context, Self::Error> {
        Ok(Context {
            outputs: vec![0; item.len()],
        })
    }
    fn snapshot(&mut self, _: &Self::Context, _: &SamplingDeadline<'_>) -> Option<Self::Work> {
        Some(0)
    }
    fn run(
        &mut self,
        prepared: &RetainedDyadicPower,
        item: &[f64],
        context: &mut Self::Context,
        _: &SamplingDeadline<'_>,
    ) -> Result<Self::Output, Self::Error> {
        for (result, input) in context.outputs.iter_mut().zip(item) {
            *result = match self.mode {
                Mode::Native => prepared
                    .evaluate(black_box(*input), self.arithmetic)?
                    .reading()
                    .center
                    .to_bits(),
                Mode::Platform => black_box(*input).powf(black_box(self.exponent)).to_bits(),
            };
        }
        black_box(&context.outputs);
        Ok(())
    }
    fn receipt(
        &mut self,
        _: &Self::Context,
        _: &Result<Self::Output, Self::Error>,
        _: &SamplingDeadline<'_>,
    ) -> WorkReceipt<Self::Work> {
        WorkReceipt {
            exit: Some(0),
            operation: Some(0),
            status: ReceiptStatus::Complete,
        }
    }
    fn dispose(
        &mut self,
        _: Result<Self::Output, Self::Error>,
        _: &SamplingDeadline<'_>,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
    fn cleanup(&mut self, _: Self::Context, _: &SamplingDeadline<'_>) -> Result<(), Self::Error> {
        Ok(())
    }
}

/// At a deliberately short 2 ns per cell, the linear schedule rounds to 455
/// iterations per increment: 55 * 455 = 25,025 in total and 4,550 in its
/// largest sample. Geometric warm-up needs at most 8,191 iterations.
/// The 50 ms ceiling preserves the established long-block sampling window.
pub(super) fn settings(count: usize) -> TestResult<SamplingSettings> {
    let analysis_caps = AnalysisCaps {
        report_bytes: 65_536,
        scratch_bytes: 262_144,
    };
    let warm_up = Duration::from_micros(u64::try_from(count)?.saturating_mul(10).min(10_000));
    let measurement = Duration::from_micros(u64::try_from(count)?.saturating_mul(50).min(50_000));
    Ok(SamplingSettings {
        analysis: AnalysisSettings::new(10, 1000, 0.95, 20_261_203, analysis_caps)?,
        warm_up,
        measurement,
        wall_budget: Duration::from_secs(30),
        max_total_iterations: 200_000,
        max_iterations_per_sample: 20_000,
        caps: AnalysisCaps {
            report_bytes: 67_108_864,
            scratch_bytes: 262_144,
        },
        bounds: SamplerBounds {
            uninterrupted: Duration::from_secs(2),
            finalization: Duration::from_secs(2),
        },
    })
}

/// Share the sampling condition and configured provenance with the header.
pub(super) const fn enabled(count: usize) -> bool {
    count >= 4
}

/// Report the seed and requested resamples from the sampler's actual settings.
pub(super) fn source(count: usize) -> TestResult<Option<(u128, u32)>> {
    if !enabled(count) {
        return Ok(None);
    }
    let analysis = settings(count)?.analysis;
    Ok(Some((analysis.seed(), analysis.resamples())))
}

/// Sample only immutable native reuse and its same-input uncertified platform reference.
pub(super) fn sample_blocks(
    law: &RetainedDyadicPower,
    values: &[f64],
    numerator: i64,
    denominator: u64,
) -> TestResult<Vec<Row>> {
    let arithmetic = ArithmeticContext::new()?;
    let shape = [values.len()];
    let mut rows = Vec::new();
    for mode in [Mode::Native, Mode::Platform] {
        let (name, scope) = match mode {
            Mode::Native => ("sampled-native-reuse", "complete preallocated native block"),
            Mode::Platform => (
                "sampled-binary64-powf",
                "complete preallocated platform block",
            ),
        };
        let representative = Representative {
            item: values,
            elements_per_item: if values.is_empty() {
                None
            } else {
                Some(u64::try_from(values.len())?)
            },
            identity: SamplingIdentity {
                representative: "positive-permuted-represented",
                shape: &shape,
                operation_revision: "dyadic-power-1",
                workload: "retained-dyadic-power",
                scope,
                trace_configuration: "disabled",
            },
        };
        let mut adapter = Adapter {
            mode,
            arithmetic: &arithmetic,
            exponent: super::support::exponent_value(numerator, denominator)?,
        };
        let report = sample(law, &representative, &mut adapter, settings(values.len())?)?;
        if !matches!(report.stop(), SamplingStop::Complete) {
            return Err(format!("incomplete {name} sampling: {:?}", report.stop()).into());
        }
        let block_estimate = report
            .analysis()
            .ok_or("complete sampling lacks analysis")?
            .estimates()
            .slope;
        let interval = block_estimate.confidence_interval;
        let step = report
            .linear_step()
            .ok_or("complete sampling lacks linear step")?;
        let warm_up_iterations = usize::try_from(report.warm_up_iterations())?;
        let measured_iterations = report
            .iterations()
            .len()
            .checked_sub(warm_up_iterations)
            .ok_or("warm-up attempts exceed all attempts")?;
        rows.push(Row::observed(name, block_estimate.point_estimate,
            if matches!(mode, Mode::Native) { Some(0) } else { None },
            format!("time_scope=estimated seconds per complete block; confidence={}; interval_seconds=[{},{}]; standard_error_seconds={}; linear_step={step}; iterations={measured_iterations} (measurement attempts, excludes warm-up); warm_up_iterations={warm_up_iterations}; samples={}; resamples={}; scope={scope}", interval.confidence_level, interval.lower_bound, interval.upper_bound, block_estimate.standard_error, report.rows().len(), report.achieved_resamples()),
            "by construction: immutable funded law; preallocated outputs per reset; no new exact construction; store and heap unchanged"));
    }
    Ok(rows)
}
