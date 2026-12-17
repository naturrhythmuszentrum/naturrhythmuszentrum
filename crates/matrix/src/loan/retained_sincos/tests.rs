// SPDX-License-Identifier: AGPL-3.0-only
//! # Test index
//!
//! | Test | Area | Claim |
//! |------|------|-------|
//! | [`retained_sincos_owner_and_use`] | matrix | Both formats retain their original graph and separately fund each use. |

use super::{Attachment, Binding, NativeGuards, NativeLaw, SincosPreparationSpec};
use crate::{ExecutionAccount, Heap, HeapLimits, TrigNativeDomain, TrigSourceRow};
use nrz_bindings::readings::algebra::{
    CriticalIndexRange, FaultKind, Location, SupportInterval, WaveformSupport, limits::BudgetKind,
    pi_bounds::PiBoundCertificate,
};
use nrz_bindings::{
    Budget, CheckedDeclarations, CheckedExpression, Context, Declaration, Descriptor, Evidence,
    ExponentPolicy, Kind, Limits, Measure, Rational, Registry, Role,
};
use nrz_scalar::{ArithmeticContext, PiBudget, PiLimits};
use std::rc::Rc;

type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

fn limits() -> Limits {
    Limits {
        work: 4_000_000_000,
        arithmetic_steps: 40_000_000,
        component_bits: 32_768,
        intermediate_bits: 65_536,
        output_bytes: 4_194_304,
        staged_payload_bytes: 64_000_000,
        ..Limits::default()
    }
}

fn exact(value: i64, denominator: u64) -> TestResult<Rational> {
    Ok(Rational::from_ratio(
        value,
        denominator,
        &mut Budget::new(limits())?,
    )?)
}

fn original() -> TestResult<(
    Rc<CheckedDeclarations>,
    Rc<CheckedExpression>,
    WaveformSupport,
)> {
    let radian = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let mut context = Context::with_real_symbols(
        Registry::new(ExponentPolicy::Rational),
        limits(),
        &["angle"],
    )?;
    context.declare(
        "angle".into(),
        Declaration::Input {
            descriptor: radian,
            nonzero: false,
            evidence: Evidence::default(),
        },
    )?;
    let expression = Rc::new(context.check(&context.parse("trig:retained:angle", "angle")?)?);
    let owner = Rc::new(context.freeze()?);
    let coordinate = nrz_bindings::CheckedTrigLowering::new(
        &owner,
        nrz_bindings::TrigApplication::builtin(nrz_bindings::TrigBuiltin::Sine, &expression),
        &mut Budget::new(limits())?,
    )?
    .coordinate()
    .clone();
    let mut pi_terms = Budget::new(limits())?;
    let support = WaveformSupport {
        argument: coordinate.clone(),
        domain: coordinate,
        intervals: vec![SupportInterval {
            lower: exact(0, 1)?,
            upper: exact(1, 1)?,
            lower_closed: true,
            upper_closed: true,
        }],
        sine: vec![CriticalIndexRange {
            first: exact(0, 1)?,
            last: exact(0, 1)?,
        }],
        cosine: vec![CriticalIndexRange {
            first: exact(0, 1)?,
            last: exact(0, 1)?,
        }],
        pi: PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::parse("74/375", &mut pi_terms)?,
                Rational::parse("1/239", &mut pi_terms)?,
            ],
            lower: Rational::parse("640/205", &mut pi_terms)?,
            upper: Rational::parse("640/203", &mut pi_terms)?,
        },
    };
    Ok((owner, expression, support))
}

/// Both selected formats retain the identical producing graph and prepay each added use.
/// # Panics
/// Panics if one original graph is replaced or if the fixed further-use Work pin moves.
/// ´test:unit:retained-sincos-owner-and-use´
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the two formats share one authority and resource fixture"
)]
fn retained_sincos_owner_and_use() -> TestResult {
    macro_rules! run {
        ($format:ident, $float:ty, $goal:expr, $bits:expr) => {{
            let (owner, original, support) = original()?;
            let mut heap = Heap::new(HeapLimits::default())?;
            let mut account = ExecutionAccount::new(Budget::new(limits())?)?;
            let arithmetic = ArithmeticContext::new()?;
            let domains = [TrigSourceRow::Represented(TrigNativeDomain {
                lower: 0.0 as $float,
                upper: 1.0 as $float,
            })];
            let mut pi_budget = PiBudget::new(PiLimits {
                work: 2_000_000,
                steps: 100,
                staged_bytes: 4096,
                output_bytes: 8192,
            });
            let law = heap.prepare_retained_sincos(
                &owner,
                &original,
                support,
                SincosPreparationSpec::$format {
                    pi_goals: &[$goal],
                    domains: &domains,
                    max_degree: 12,
                    sine_target: Some(1.0 as $float),
                    cosine_target: Some(1.0 as $float),
                },
                &mut pi_budget,
                &arithmetic,
                &mut account,
            )?;
            assert_eq!(law.format()?, $bits);
            assert!(Rc::ptr_eq(law.frozen()?.native.graph(), &owner));
            assert_eq!(law.frozen()?.critical.rows().len(), 2);
            let operation = super::PreparedSincosOperation::new(
                &law,
                Rc::clone(&original),
                &mut account.ledger,
            )?;
            assert!(Rc::ptr_eq(operation.original(), &original));
            assert!(matches!(
                super::PreparedSincosOperation::new(
                    &law,
                    Rc::new((*original).clone()),
                    &mut account.ledger,
                ),
                Err(super::RetainedSincosError::Ownership(
                    crate::LoanError::TargetMismatch
                ))
            ));
            let exchanged = heap.retain_retained_sincos(&law, &mut account)?;
            assert!(matches!(
                operation.authenticate(&exchanged, &mut account.ledger),
                Err(crate::LoanError::TargetMismatch)
            ));
            heap.release_retained_sincos(exchanged, &mut account)
                .map_err(|(error, _)| error)?;
            match &law.frozen()?.guards {
                NativeGuards::Binary32(rows) if $bits == 32 => {
                    assert_eq!(rows[0].ok_or("zero guard")?.quadrant(), 0);
                    assert_eq!(rows[1].ok_or("quarter turn guard")?.quadrant(), 1);
                    assert!(rows[1].ok_or("quarter turn guard")?.unrepresentable());
                }
                NativeGuards::Binary64(rows) if $bits == 64 => {
                    assert_eq!(rows[0].ok_or("zero guard")?.quadrant(), 0);
                    assert_eq!(rows[1].ok_or("quarter turn guard")?.quadrant(), 1);
                    assert!(rows[1].ok_or("quarter turn guard")?.unrepresentable());
                }
                _ => panic!("foreign critical guard format"),
            }
            let owner_slot = law.owner()?.token.slot;
            let owner_key = heap.loans.debits[owner_slot]
                .as_ref()
                .ok_or("owner debit")?
                .key;
            heap.loans.debits[owner_slot]
                .as_mut()
                .ok_or("owner debit")?
                .key = owner_key ^ 1;
            assert!(matches!(
                super::retention::authenticate(&heap, &law),
                Err(crate::LoanError::WrongLoan)
            ));
            heap.loans.debits[owner_slot]
                .as_mut()
                .ok_or("owner debit")?
                .key = owner_key;
            let use_slot = law.record.token.slot;
            let use_key = heap.loans.debits[use_slot].as_ref().ok_or("use debit")?.key;
            heap.loans.debits[use_slot].as_mut().ok_or("use debit")?.key = use_key ^ 1;
            assert!(matches!(
                super::retention::authenticate(&heap, &law),
                Err(crate::LoanError::WrongLoan)
            ));
            heap.loans.debits[use_slot].as_mut().ok_or("use debit")?.key = use_key;
            let evidence = law.owner()?.evidence;
            let staged = crate::loan::rc_bytes::<super::PreparedSincosOwner>()
                + evidence
                + crate::loan::rc_bytes::<super::PreparedSincosUseRecord>()
                + 2 * std::mem::size_of::<Option<crate::loan::registry::Debit>>();
            assert_eq!(staged, if $bits == 32 { 56_728 } else { 100_496 });
            for short in [false, true] {
                let candidate = Heap::new(HeapLimits::default())?;
                let mut bounded = limits();
                bounded.staged_payload_bytes = u64::try_from(staged - usize::from(short))?;
                let mut bounded_budget = Budget::new(bounded)?;
                let attempt = super::admission::Plan::new(
                    &candidate,
                    1,
                    Some(evidence),
                    1,
                    &mut bounded_budget,
                );
                if short {
                    let crate::LoanError::Budget(fault) =
                        attempt.err().ok_or("one below staged owner bytes")?
                    else {
                        return Err("typed staged-byte refusal".into());
                    };
                    assert!(matches!(
                        fault.kind,
                        FaultKind::Exhausted {
                            budget: BudgetKind::StagedPayloadBytes,
                            ..
                        }
                    ));
                } else {
                    assert!(attempt.is_ok(), "exact private owner staged bytes");
                }
            }
            match &law.frozen()?.native {
                NativeLaw::Binary32(_) if $bits == 32 => {}
                NativeLaw::Binary64(_) if $bits == 64 => {}
                _ => panic!("foreign binary format"),
            }
            let mut foreign_account = ExecutionAccount::new(Budget::new(limits())?)?;
            assert!(matches!(
                heap.retain_retained_sincos(&law, &mut foreign_account),
                Err(crate::LoanError::ForeignAccount)
            ));
            let mut foreign_heap = Heap::new(HeapLimits::default())?;
            assert!(matches!(
                foreign_heap.retain_retained_sincos(&law, &mut account),
                Err(crate::LoanError::ForeignOwner)
            ));
            let (foreign_release, law) = foreign_heap
                .release_retained_sincos(law, &mut account)
                .expect_err("foreign heap must return the funded use");
            assert!(matches!(foreign_release, crate::LoanError::ForeignOwner));
            let before = account.usage().work;
            let extra = heap.retain_retained_sincos(&law, &mut account)?;
            assert_eq!(account.usage().work - before, 13);
            let binding = Binding::of(&extra)?;
            Attachment::prepare_validation(&extra, binding, &heap, &mut account.ledger)?;
            let mut exact_validation = Budget::new(Limits {
                work: 6,
                ..limits()
            })?;
            Attachment::prepare_validation(&extra, binding, &heap, &mut exact_validation)?;
            assert_eq!(exact_validation.usage().work, 6);
            let mut short_validation = Budget::new(Limits {
                work: 5,
                ..limits()
            })?;
            let crate::LoanError::Budget(fault) =
                Attachment::prepare_validation(&extra, binding, &heap, &mut short_validation)
                    .expect_err("one below mapped use authentication Work")
            else {
                return Err("typed mapped use Work refusal".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(short_validation.usage().work, 0);
            heap.release_retained_sincos(extra, &mut account)
                .map_err(|(error, _)| error)?;
            let remaining = account.limits().work - account.usage().work;
            account
                .ledger
                .work(remaining - 12, Location::new("sincos use pin"))?;
            let before_refusal = account.usage().work;
            let error = heap
                .retain_retained_sincos(&law, &mut account)
                .expect_err("one below use Work");
            let crate::LoanError::Budget(fault) = error else {
                return Err("typed Work refusal".into());
            };
            assert!(matches!(
                fault.kind,
                FaultKind::Exhausted {
                    budget: BudgetKind::Work,
                    ..
                }
            ));
            assert_eq!(account.usage().work - before_refusal, 9);
            let mut attached = crate::loan::retained_law::RetainedLawAttachment::empty();
            attached.install_sincos(law);
            assert!(attached.validate_current(&heap).is_ok());
            assert!(attached.expm1().is_err());
            assert!(attached.dyadic_power().is_err());
            assert!(attached.sincos().is_ok());
            assert!(attached.validate_sincos_binding(binding).is_err());
            drop(attached);
            let mut scanner = ExecutionAccount::new(Budget::new(limits())?)?;
            assert!(matches!(
                heap.reconcile_detached(&mut scanner, 1000, None),
                crate::ScanOutcome::Complete
            ));
            assert!(matches!(
                heap.residence(&mut scanner, 1000)?,
                crate::Residence::Empty { .. }
            ));
        }};
    }
    run!(Binary32, f32, 0.000_000_3_f32, 32);
    run!(Binary64, f64, 5e-16_f64, 64);
    let (_, _, dyadic) = crate::loan::retained_dyadic_power::tests::fixture::prepare()?;
    let mut foreign = crate::loan::retained_law::RetainedLawAttachment::empty();
    foreign.install_dyadic_power(dyadic);
    assert!(foreign.sincos().is_err());
    Ok(())
}
