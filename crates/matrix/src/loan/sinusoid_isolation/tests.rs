// SPDX-License-Identifier: AGPL-3.0-only
//! Independent snapshot layout controls.
use super::*;

/// Check measured outcome and status widths separately from common loan shells.
/// ´test:unit:isolation-native-widths´
#[test]
fn isolation_native_widths() {
    assert_eq!(size_of::<IsolationStatus>(), 32);
    assert_eq!(size_of::<IsolationOutcome>(), 24);
    assert_eq!(
        size_of::<IsolationRetained<f32>>(),
        size_of::<IsolationRetained<f64>>()
    );
}

/// Check both directions with independent exact thirds, including the refusal boundary.
fn directions<P: nrz_scalar::Scalar>() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Budget, IsolationFace, Limits, Rational};
    let mut budget = Budget::new(Limits::default())?;
    let context = nrz_scalar::ArithmeticContext::new()?;
    let bounds = [
        &Rational::from_ratio(3, 1, &mut budget)?,
        &Rational::from_ratio(4, 1, &mut budget)?,
    ];
    let third = Rational::from_ratio(1, 3, &mut budget)?;
    let tiny = Rational::from_ratio(1, 2, &mut budget)?.pow(100, &mut budget)?;
    let z = IsolationFace {
        a: third.clone(),
        b: Rational::zero(),
    };
    for upper in [false, true] {
        let (point, error) =
            export::directed::<P>(bounds, &Rational::one(), &z, upper, &context, &mut budget)?
                .ok_or(LoanError::WrongLoan)?;
        let actual = export::exact(nrz_scalar::Finite::new(point)?, &mut budget)?;
        let deviation = if upper {
            actual.sub(&third, &mut budget)?
        } else {
            third.sub(&actual, &mut budget)?
        };
        assert!(!deviation.is_negative());
        assert!(!deviation.is_zero());
        let target = export::exact(nrz_scalar::Finite::new(error)?, &mut budget)?;
        assert!(!deviation.compare(&target, &mut budget)?.is_gt());
        assert!(
            export::directed::<P>(bounds, &target, &z, upper, &context, &mut budget)?.is_some()
        );
        assert!(export::directed::<P>(bounds, &tiny, &z, upper, &context, &mut budget)?.is_none());
    }
    let negative = IsolationFace {
        a: Rational::zero(),
        b: Rational::from_ratio(-1, 1, &mut budget)?,
    };
    let left = export::directed::<P>(
        bounds,
        &Rational::one(),
        &negative,
        false,
        &context,
        &mut budget,
    )?;
    let right = export::directed::<P>(
        bounds,
        &Rational::one(),
        &negative,
        true,
        &context,
        &mut budget,
    )?;
    assert_eq!(left, Some((P::from_f64_nearest(-4.0), P::ONE)));
    assert_eq!(right, Some((P::from_f64_nearest(-3.0), P::ONE)));
    Ok(())
}

#[path = "../../../../bindings/tests/support/sinusoid_isolation.rs"]
mod physical;

use crate::loan::{GeneralHandbackOutcome, GeneralLoanRequest};
use crate::{
    Extent, GeneralChannelGeometry, GeneralScalarFormat, GeneralTileDeclaration, HeapLimits,
    Layout, ManagedMembershipOutcome, ManagedMembershipRequest,
};
use nrz_bindings::{BindingSymbols, Budget, Limits, ManagedChannel, ManagedInventory};
use nrz_scalar::{ArithmeticContext, Scalar};
type TestResult<T = ()> = Result<T, Box<dyn std::error::Error>>;

/// Each run has an independent admission account.
fn owner_budget() -> TestResult<Budget> {
    Ok(Budget::new(Limits {
        work: 100_000_000,
        ..Limits::default()
    })?)
}

/// Instantiate the four channels in the checked heap.
fn native(
    heap: &Heap,
    account: &mut ExecutionAccount,
    channels: Vec<ManagedChannel>,
    format: GeneralScalarFormat,
    uses: Vec<GeneralInputUse>,
    roots: Vec<bool>,
) -> TestResult<GeneralNativeRequest> {
    let mut budget = owner_budget()?;
    let selected: Vec<_> = channels.iter().map(|item| item.symbol().clone()).collect();
    let inventory = ManagedInventory::check(channels, &mut budget)?;
    let membership = match heap.prepare_managed_membership(
        ManagedMembershipRequest::new(selected.clone(), inventory),
        account,
    ) {
        ManagedMembershipOutcome::Prepared(checked) => checked,
        ManagedMembershipOutcome::Refused(error, _) => return Err(error.into()),
    };
    let rows = roots.len() / selected.len();
    let axis = heap.create_cell_axis(rows, &mut budget)?;
    let geometry = (0..selected.len())
        .map(|_| {
            Ok(GeneralChannelGeometry::new(
                axis,
                Layout::contiguous(Extent::new(rows, 1)?)?,
                format,
            ))
        })
        .collect::<Result<Vec<_>, LoanError>>()?;
    Ok(GeneralNativeRequest::new(
        GeneralTileDeclaration::from_membership(membership),
        selected,
        geometry,
        roots,
        uses,
        Vec::new(),
    ))
}

/// Independent funded publication carrying the exact selected graph symbol.
fn publish<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    symbol: ManagedSymbol,
    entry: usize,
) -> TestResult<crate::loan::GeneralPublishedTile> {
    let request = native(
        heap,
        account,
        vec![ManagedChannel::new(
            symbol,
            ManagedRole::Value,
            vec![vec![]],
        )],
        format,
        vec![],
        vec![true],
    )?;
    let mut loan = match heap.request_general_loan(request, account) {
        GeneralLoanRequest::Granted(loan) => loan,
        GeneralLoanRequest::Refused(error, _) => return Err(error.into()),
    };
    loan.write(0, entry, 0, P::ZERO, account)?;
    let tile = match heap.handback_general_loan(loan, account) {
        GeneralHandbackOutcome::Published(tile) => tile,
        GeneralHandbackOutcome::Repair(error, _) => return Err(error.into()),
    };

    Ok(tile)
}

/// Publish each original coordinate before requesting the physical receipt.
fn snapshot<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    tight: bool,
) -> TestResult<GeneralNativeRequest> {
    profile::<P>(heap, account, format, tight, Profile::Active)
}

/// Keep one deliberate declaration change per counterexample.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Profile {
    /// Original bracket.
    Active,
    /// Unsettled second terminal.
    Partial,
    /// Foreign output dimension.
    Voltage,
    /// Duplicate output graph occupations.
    Repeated,
}

/// Supply a checked declaration even when the member must reject its interpretation.
fn profile<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    tight: bool,
    profile: Profile,
) -> TestResult<GeneralNativeRequest> {
    Ok(publication::<P>(heap, account, format, tight, profile)?.0)
}

/// Pair the original graph with the revisions captured at publication.
type ReplayInput = (physical::Original, Vec<u64>);

/// Keep each producer graph alive until its reader exports the exact result.
fn publication<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    tight: bool,
    profile: Profile,
) -> TestResult<(GeneralNativeRequest, Vec<ReplayInput>)> {
    let mut uses = Vec::new();
    let mut revisions = Vec::new();
    let attach = if profile == Profile::Partial {
        physical::publication
    } else {
        physical::ordinary
    };
    let (question, original) = attach(
        |index, symbol, entry| {
            let tile = publish::<P>(heap, account, format, symbol, entry)?;
            assert_eq!(uses.len(), index);
            let identity = tile.channel_identity(0)?;
            revisions.extend(identity);
            uses.push(GeneralInputUse::General(tile.into_pin()));
            Ok(identity)
        },
        tight,
        false,
        0,
        |_: &mut Vec<nrz_bindings::SinusoidIsolationSource>| Ok(()),
    )?;
    let mut originals = vec![(original, revisions)];
    let question_count = uses.len();
    let mut questions = vec![question];
    if profile == Profile::Partial {
        let mut revisions = Vec::new();
        let (pending, original) = physical::publication(
            |ordinal, symbol, entry| {
                assert_eq!(uses.len(), ordinal);
                let tile = publish::<P>(heap, account, format, symbol, entry)?;
                let identity = tile.channel_identity(0)?;
                revisions.extend(identity);
                uses.push(GeneralInputUse::General(tile.into_pin()));
                Ok(identity)
            },
            false,
            true,
            question_count,
            |_| Ok(()),
        )?;
        questions.push(pending);
        originals.push((original, revisions));
    }
    let request = refinement_destination(heap, account, format, uses, questions, profile)?;
    Ok((request, originals))
}

/// Declare fresh output symbols for a checked ordered question inventory.
fn refinement_destination(
    heap: &Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    uses: Vec<GeneralInputUse>,
    questions: Vec<nrz_bindings::OwnedSinusoidIsolation>,
    profile: Profile,
) -> TestResult<GeneralNativeRequest> {
    let parents = uses.len();
    let mut channels = Vec::new();
    let mut errors = Vec::new();
    let descriptor = if profile == Profile::Voltage {
        nrz_bindings::LcQuantity::VoltageAmplitude
    } else {
        nrz_bindings::LcQuantity::NaturalTime
    }
    .descriptor()?;
    let first = BindingSymbols::declare(&descriptor, [3, 1], [true, true], &mut owner_budget()?)?;
    for channel in 0..2 {
        let next =
            BindingSymbols::declare(&descriptor, [3, 1], [true, true], &mut owner_budget()?)?;
        let pair = if channel == 0 || profile == Profile::Repeated {
            &first
        } else {
            &next
        };
        channels.push(ManagedChannel::new(
            ManagedSymbol::Quantity(pair.value().clone()),
            ManagedRole::Value,
            vec![vec![]; 3],
        ));
        errors.push(ManagedChannel::new(
            ManagedSymbol::Quantity(pair.error().ok_or("companion")?.clone()),
            ManagedRole::NumericalError,
            (0..3)
                .map(|entry| vec![ManagedTarget::Local { channel, entry }])
                .collect(),
        ));
    }
    channels.extend(errors);
    Ok(
        native(heap, account, channels, format, uses, vec![true; 12])?.with_isolation(
            SinusoidIsolationApplicationRequest::new(
                questions,
                3,
                format,
                IsolationAncestryAllowance {
                    nodes: parents,
                    edges: 0,
                },
            ),
        ),
    )
}

/// Repair and then retire a live parent while reading the original publication.
fn replaced<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(owner_budget()?)?;
    let mut originals = Vec::new();
    let heap_cell = std::cell::RefCell::new((&mut heap, &mut account));
    let mut swapped = false;
    let refused = physical::checked_snapshot(
        |_, symbol, entry| {
            let (store, ledger) = &mut *heap_cell.borrow_mut();
            let tile = publish::<P>(store, ledger, format, symbol, entry)?;
            let id = tile.channel_identity(0)?;
            originals.push(tile.into_pin());
            Ok(id)
        },
        false,
        false,
        0,
        |sources| {
            let first = &mut sources[0];
            let (store, ledger) = &mut *heap_cell.borrow_mut();
            let replacement =
                publish::<P>(store, ledger, format, first.symbol.clone(), first.entry)?;
            let fresh = replacement.channel_identity(0)?;
            assert_eq!(fresh[4], first.publication[4]);
            assert_ne!(fresh[3], first.publication[3]);
            assert_ne!(fresh[0], first.publication[0]);
            first.publication = fresh;
            swapped = true;
            Ok(())
        },
    );
    assert!(swapped && refused.is_err());
    assert!(!originals.is_empty());
    Ok(())
}

/// Repair a premature handback, then compare views across retirement.
fn historical<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(owner_budget()?)?;
    let context = ArithmeticContext::new()?;
    for tight in [false, true] {
        let mut request = snapshot::<P>(&mut heap, &mut account, format, tight)?;
        let GeneralInputUse::General(first) = &request.external[0] else {
            return Err("source".into());
        };
        let funded = heap.retain_general_pin(first, &mut account)?;
        let inventory = request.isolation[0].inventory()?;
        let backing = request.isolation[0].queries[0].retained_payload_bytes();
        assert_eq!(
            inventory.bundle_bytes,
            size_of::<RetainedPayload>()
                + 16
                + size_of::<IsolationRetained::<P>>()
                + 24
                + 3 * 32
                + usize::try_from(backing)?
        );
        let source = &request.isolation[0].queries[0].sources()[0];
        let replacement = publish::<P>(
            &mut heap,
            &mut account,
            format,
            source.symbol.clone(),
            source.entry,
        )?;
        assert_eq!(replacement.channel_version(0)?, source.publication[4]);
        let old = std::mem::replace(
            &mut request.external[0],
            GeneralInputUse::General(replacement.into_pin()),
        );
        let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
            heap.request_general_loan(request, &mut account)
        else {
            return Err("fresh occupation".into());
        };
        request.external[0] = old;
        request.external.swap(0, 1);
        let GeneralLoanRequest::Refused(LoanError::TargetMismatch, mut request) =
            heap.request_general_loan(request, &mut account)
        else {
            return Err("swapped pins".into());
        };
        request.external.swap(0, 1);
        let GeneralLoanRequest::Granted(loan) = heap.request_general_loan(request, &mut account)
        else {
            return Err("admission".into());
        };
        let (debits, _, _, bytes) = loan.sincos_debit(&heap)?;
        assert_eq!(debits, 41);
        let (_, _, _, core) =
            loan.member_debit(&heap, crate::loan::registry::GeneralHeaderDebit::Core)?;
        assert_eq!(core, 616 + 16);
        assert_eq!(
            bytes,
            inventory.bundle_bytes + size_of::<super::super::registry::GeneralBundleOwner>() + 16
        );

        let GeneralHandbackOutcome::Repair(LoanError::CoverageMismatch, mut loan) =
            heap.handback_general_loan(loan, &mut account)
        else {
            return Err("premature publication".into());
        };
        loan.export_isolation(&context, &mut account)?;
        let GeneralHandbackOutcome::Published(tile) =
            heap.handback_general_loan(loan, &mut account)
        else {
            return Err("publication".into());
        };
        let historical = tile.into_pin();
        let checked = historical.historical_reader(&mut account)?;
        let reader = checked.isolation()?;
        let (proof, conclusion) = reader.outcome(0).ok_or("missing proof")?;
        assert_eq!(conclusion.complete, proof.certificate().complete);
        assert_eq!(reader.status(0).ok_or("lost slot")?.numerical, !tight);
        let event = reader.event::<P>(0, &mut account)?;
        if let Some([l, u, ..]) = event {
            assert!(!tight);
            let root = 1.0 + std::f64::consts::FRAC_PI_4;
            assert!(l.to_f64() <= root && u.to_f64() >= root);
        } else {
            assert!(tight);
        }

        heap.supersede_horizon_source(&funded, &mut account)?;
        let past = historical.historical_reader(&mut account)?;
        assert_eq!(past.isolation()?.event::<P>(0, &mut account)?, event);
    }
    Ok(())
}

/// Stale receipt repair still owns all prepaid cancellation fuel.
fn stale<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(owner_budget()?)?;
    let context = ArithmeticContext::new()?;
    let request = snapshot::<P>(&mut heap, &mut account, format, false)?;
    let GeneralInputUse::General(first) = &request.external[0] else {
        return Err("source".into());
    };
    let funded = heap.retain_general_pin(first, &mut account)?;
    let GeneralLoanRequest::Granted(mut loan) = heap.request_general_loan(request, &mut account)
    else {
        return Err("second admission".into());
    };
    loan.export_isolation(&context, &mut account)?;
    heap.supersede_horizon_source(&funded, &mut account)?;
    let GeneralHandbackOutcome::Repair(LoanError::StaleOccupation, loan) =
        heap.handback_general_loan(loan, &mut account)
    else {
        return Err("retired source".into());
    };
    let remaining = account.limits().work - account.usage().work;
    account.ledger.work(remaining, super::super::AT)?;
    let before = account.usage().work;
    assert!(matches!(
        heap.cancel_general_loan(loan, &mut account),
        crate::loan::GeneralCancelOutcome::Cancelled(_)
    ));
    assert_eq!(before, account.usage().work);
    Ok(())
}

/// ´test:unit:isolation-live-cover´
#[test]
fn isolation_live_cover() -> TestResult {
    replaced::<f32>(GeneralScalarFormat::Binary32)?;
    replaced::<f64>(GeneralScalarFormat::Binary64)?;
    stale::<f32>(GeneralScalarFormat::Binary32)?;
    stale::<f64>(GeneralScalarFormat::Binary64)?;
    historical::<f32>(GeneralScalarFormat::Binary32)?;
    historical::<f64>(GeneralScalarFormat::Binary64)
}

/// ´test:unit:isolation-directed-export´
#[test]
fn isolation_directed_export() -> Result<(), Box<dyn std::error::Error>> {
    for upper in [false, true] {
        for owned in [false, true] {
            let mut endpoint = IsolationStatus {
                numerical: true,
                kind: IsolationKind::Endpoint(upper, owned, Disposition::Emit),
                ..EMPTY
            };
            assert_eq!(endpoint.emits(), owned);
            endpoint.numerical = false;
            assert!(!endpoint.emits());
            endpoint.kind = IsolationKind::Endpoint(upper, owned, Disposition::Excluded);
            endpoint.numerical = true;
            assert!(!endpoint.emits());
        }
    }
    missing_publication::<f32>()?;
    missing_publication::<f64>()?;
    batch::check_rows::<f32>()?;
    batch::check_rows::<f64>()?;
    directions::<f32>()?;
    directions::<f64>()
}

/// Physical reentry must preserve a complete obligation when the joint result is absent.
fn missing_publication<P: Scalar + 'static>() -> TestResult {
    use nrz_bindings::readings::algebra::SincosTaylorClaim;
    use nrz_bindings::{PhysicalIsolationContinuation, Rational, SinusoidOrder};
    let ([x, y], environment) = physical::circuit()?;
    x.with_request(SinusoidOrder::First, |first| {
        y.with_request(SinusoidOrder::Second, |second| {
            let mut b = physical::ledger(physical::allowance())?;
            let cells = physical::boxes(first);
            let mut q = physical::question(first, second, &cells);
            q.window.lower.a = Rational::parse("3/2", &mut b)?;
            q.window.upper.a = Rational::parse("15/8", &mut b)?;
            let mut plan = physical::plan(first, second, environment, &mut b)?;
            let tail = Rational::parse("1/1000000", &mut b)?;
            plan.nodes = 1;
            plan.depth = 0;
            plan.attempts = 1;
            plan.evidence = 9;
            plan.schedule.push(SincosTaylorClaim {
                degree: 4,
                radius: Rational::parse("9/10", &mut b)?,
                sine_tail: tail.clone(),
                cosine_tail: tail,
            });
            let mut owner = PhysicalIsolationContinuation::begin(&q, plan, &mut b)?;
            let mut account = ExecutionAccount::new(owner_budget()?)?;
            let start = account.usage().work;
            assert!(
                account
                    .advance_isolation::<P>(&mut owner, 1, 0, 0, &[])
                    .is_err()
            );
            assert!(account.usage().work > start);
            assert!(
                account
                    .advance_isolation::<P>(&mut owner, 1, 1, 0, &[])?
                    .is_none()
            );
            let (pending, _) = owner.checkpoint(&[], &mut b)?;
            assert!(!pending.complete);
            assert_eq!(pending.nodes.len(), 1);
            assert_eq!(pending.nodes[0].window, q.window);
            Ok(())
        })
    })
}

/// Independent mask boundaries and exact owner payload for two parent words.
/// ´test:unit:isolation-parent-boundaries´
#[test]
fn isolation_parent_boundaries() -> Result<(), LoanError> {
    for (parents, words) in [(1, 1), (64, 1), (65, 2), (129, 3)] {
        let slots = parents * 3;
        let inventory =
            SinusoidIsolationApplicationRequest::snapshot_inventory(parents, slots, parents)?;
        assert_eq!(inventory.core_bytes, 16 * words);
        assert_eq!(inventory.initialization, 2 * words + parents + slots);
        assert_eq!(inventory.elements, 0);
        assert_eq!(
            inventory.bundle_bytes,
            size_of::<RetainedPayload>()
                + 16
                + size_of::<IsolationRetained<f32>>()
                + parents * (size_of::<OwnedSinusoidIsolation>() + 24)
                + slots * 32
        );
        assert_eq!(super::super::registry::GeneralHeaderDebit::total(4)?, 41);
    }
    assert!(SinusoidIsolationApplicationRequest::snapshot_inventory(1, usize::MAX, 1).is_err());
    Ok(())
}

/// Fresh descriptor and mask generations can match on different occupations.
/// ´test:unit:isolation-ordered-occupations´
#[test]
fn isolation_ordered_occupations() {
    let sealed = [19, 3, 1, 5, 1];
    assert!(matches_source(1, sealed, 1, sealed));
    assert!(!matches_source(0, sealed, 1, sealed));
    for changed in [
        [20, 3, 1, 5, 1],
        [19, 4, 1, 5, 1],
        [19, 3, 2, 5, 1],
        [19, 3, 1, 6, 1],
        [19, 3, 1, 5, 2],
    ] {
        assert!(!matches_source(1, changed, 1, sealed));
    }
}

/// The smallest binary64 subnormal needs four full exponent chunks and a remainder.
/// ´test:unit:isolation-smallest-face´
#[test]
fn isolation_smallest_face() -> Result<(), Box<dyn std::error::Error>> {
    let mut budget = nrz_bindings::Budget::new(nrz_bindings::Limits::default())?;
    let lifted = export::exact(nrz_scalar::Finite::new(f64::from_bits(1))?, &mut budget)?;
    let mut recovered = lifted;
    let two = nrz_bindings::Rational::from_ratio(2, 1, &mut budget)?;
    for shift in [200, 200, 200, 200, 200, 74] {
        recovered = recovered.mul(&two.pow(shift, &mut budget)?, &mut budget)?;
    }
    assert_eq!(recovered, nrz_bindings::Rational::one());
    Ok(())
}

/// Price a fresh graph for each point so a successful consumption never funds a retry.
fn admit_limit<P: Scalar + 'static>(
    format: GeneralScalarFormat,
    limits: &Limits,
) -> TestResult<(u64, bool)> {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(Budget::new(limits.clone())?)?;
    let request = snapshot::<P>(&mut heap, &mut account, format, false)?;
    let granted = match heap.request_general_loan(request, &mut account) {
        GeneralLoanRequest::Granted(loan) => {
            let used = account.usage().work;
            assert!(matches!(
                heap.cancel_general_loan(loan, &mut account),
                crate::loan::GeneralCancelOutcome::Cancelled(_)
            ));
            assert_eq!(account.usage().work, used);
            true
        }
        GeneralLoanRequest::Refused(LoanError::Budget(_), _) => {
            assert_eq!(limits.work, 331);
            false
        }
        GeneralLoanRequest::Refused(
            LoanError::Heap(crate::HeapError::ResourceBytes {
                staged,
                used,
                limit,
            }),
            _,
        ) => {
            assert_eq!(used, limit + 1);
            let ceiling = if staged {
                limits.staged_payload_bytes
            } else {
                limits.output_bytes
            };
            assert_eq!(limit, ceiling);
            false
        }
        GeneralLoanRequest::Refused(reason, _) => return Err(reason.into()),
    };
    Ok((account.usage().work, granted))
}

/// Admit exactly on the ledger frontier and refuse the immediately preceding point.
fn ceilings<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let exact = Limits {
        work: 332,
        output_bytes: 124_431,
        staged_payload_bytes: 238_235,
        ..Limits::default()
    };
    assert_eq!(admit_limit::<P>(format, &exact)?, (exact.work, true));
    for short in [
        Limits {
            work: exact.work - 1,
            ..exact.clone()
        },
        Limits {
            output_bytes: exact.output_bytes - 1,
            ..exact.clone()
        },
        Limits {
            staged_payload_bytes: exact.staged_payload_bytes - 1,
            ..exact
        },
    ] {
        assert!(!admit_limit::<P>(format, &short)?.1);
    }
    Ok(())
}

/// ´test:unit:isolation-funded-limits´
#[test]
fn isolation_funded_limits() -> TestResult {
    let publication = physical::capacity_control(131_072, physical::allowance())?;
    assert_eq!(publication.retained_payload_bytes(), 97_703);
    ceilings::<f32>(GeneralScalarFormat::Binary32)?;
    ceilings::<f64>(GeneralScalarFormat::Binary64)
}

/// Reject nonphysical targets and retain a later unresolved original.
fn partition<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(owner_budget()?)?;
    let voltage = profile::<P>(&mut heap, &mut account, format, false, Profile::Voltage)?;
    assert!(matches!(
        heap.request_general_loan(voltage, &mut account),
        GeneralLoanRequest::Refused(LoanError::TargetMismatch, _)
    ));
    let repeated = profile::<P>(&mut heap, &mut account, format, false, Profile::Repeated)?;
    assert!(matches!(
        repeated.isolation[0].validate_layout(&repeated, &mut owner_budget()?),
        Err(LoanError::TargetMismatch)
    ));
    let request = profile::<P>(&mut heap, &mut account, format, false, Profile::Partial)?;
    let GeneralLoanRequest::Granted(mut loan) = heap.request_general_loan(request, &mut account)
    else {
        return Err("partial admission".into());
    };
    loan.export_isolation(&ArithmeticContext::new()?, &mut account)?;
    let GeneralHandbackOutcome::Published(tile) = heap.handback_general_loan(loan, &mut account)
    else {
        return Err("partial publication".into());
    };
    let view = tile.reader(&heap, &mut account)?;
    let exact = view.isolation()?;
    assert!(exact.event::<P>(0, &mut account)?.is_some());
    assert!(!exact.outcome(1).ok_or("lost parent")?.1.complete);
    assert_eq!(
        exact.status(1).ok_or("lost terminal")?.kind,
        IsolationKind::Unresolved
    );
    assert_eq!(exact.event::<P>(1, &mut account)?, None);
    assert_eq!(
        exact.status(2).ok_or("lost spare")?.kind,
        IsolationKind::Inactive
    );
    Ok(())
}

/// ´test:unit:isolation-partial-publication´
#[test]
fn isolation_partial_publication() -> TestResult {
    partition::<f32>(GeneralScalarFormat::Binary32)?;
    partition::<f64>(GeneralScalarFormat::Binary64)
}

/// Check both the current mixed cover and its retained historical proof.
fn portable<P: Scalar + 'static>(format: GeneralScalarFormat) -> TestResult {
    for tight in [false, true] {
        let mut heap = Heap::new(HeapLimits::default())?;
        let mut account = ExecutionAccount::new(owner_budget()?)?;
        let (request, originals) =
            publication::<P>(&mut heap, &mut account, format, tight, Profile::Partial)?;
        let GeneralInputUse::General(first) = &request.external[0] else {
            return Err("missing input".into());
        };
        let funded = heap.retain_general_pin(first, &mut account)?;
        let GeneralLoanRequest::Granted(mut loan) =
            heap.request_general_loan(request, &mut account)
        else {
            return Err("partial admission".into());
        };
        loan.export_isolation(&ArithmeticContext::new()?, &mut account)?;
        let GeneralHandbackOutcome::Published(tile) =
            heap.handback_general_loan(loan, &mut account)
        else {
            return Err("partial publication".into());
        };
        let historical = tile.into_pin();
        let mut packets = Vec::new();
        let mut frames = Vec::new();
        for retired in [false, true] {
            if retired {
                heap.supersede_horizon_source(&funded, &mut account)?;
            }
            let checked = historical.historical_reader(&mut account)?;
            let reader = checked.isolation()?;
            for (index, (original, revisions)) in originals.iter().enumerate() {
                let (proof, conclusion) = reader.outcome(index).ok_or("missing proof")?;
                assert_eq!(conclusion.complete, index == 0);
                assert_eq!(proof.certificate().complete, conclusion.complete);
                assert_eq!(
                    reader.event::<P>(index, &mut account)?.is_some(),
                    index == 0 && !tight
                );
                let bytes = original.export(proof)?;
                let frame = proof.export_snapshot(&mut owner_budget()?)?;
                if retired {
                    assert_eq!(frames[index], frame);
                    assert_eq!(packets[index], bytes);
                } else {
                    frames.push(frame);
                    packets.push(bytes.clone());
                }
                physical::receive(revisions, tight && index == 0, |q, b| {
                    nrz_bindings::CheckedSinusoidIsolation::replay(q, &bytes, b)?;
                    Ok(())
                })?;
            }
        }
        let originals_versions = originals
            .iter()
            .map(|(_, versions)| versions.clone())
            .collect::<Vec<_>>();
        drop((originals, historical, funded, heap, account));
        for (index, frame) in frames.iter().enumerate() {
            let mut b = physical::ledger(physical::allowance())?;
            let history = nrz_bindings::CheckedSinusoidIsolation::replay_snapshot(frame, &mut b)?;
            assert_eq!(history.certificate().complete, index == 0);
            assert_eq!(history.question().versions(), originals_versions[index]);
        }
    }
    Ok(())
}

/// ´test:unit:isolation-portable-replay´
#[test]
fn isolation_portable_replay() -> TestResult {
    assert!(physical::detached_variant(true).is_err());
    physical::incompatible(physical::Change::Unused)?;
    physical::incompatible(physical::Change::Display)?;
    let owner = physical::portable_control(physical::allowance())?;
    let bytes = owner.export_snapshot(&mut owner_budget()?)?;
    drop(owner);
    let mut budget = physical::ledger(physical::allowance())?;
    let result = nrz_bindings::CheckedSinusoidIsolation::replay_snapshot(&bytes, &mut budget)?;
    assert!(!result.certificate().complete);
    portable::<f32>(GeneralScalarFormat::Binary32)?;
    portable::<f64>(GeneralScalarFormat::Binary64)
}

/// Two sets of live occupations of the same original values.
struct RefinementInputs {
    /// Original authentic publications.
    sources: Vec<nrz_bindings::SinusoidIsolationSource>,
    /// Flattened identity words in declaration order.
    versions: Vec<u64>,
    /// Initial attachment.
    uses: Vec<GeneralInputUse>,
    /// Additional funded uses for the replacement.
    staged: Vec<GeneralInputUse>,
}

/// Publish each physical row once and retain the second set of pins.
fn refinement_sources<P: Scalar + 'static>(
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
    first: &nrz_bindings::SinusoidRequest<'_>,
) -> TestResult<RefinementInputs> {
    use nrz_bindings::{ManagedSymbol, SinusoidIsolationSource};

    let mut sources = Vec::new();
    let mut versions = Vec::new();
    let mut uses = Vec::new();
    let mut staged = Vec::new();
    for row in first.bindings {
        for symbol in [
            Some(row.symbols.value()),
            row.symbols.bound(),
            row.symbols.error(),
        ]
        .into_iter()
        .flatten()
        {
            let symbol = ManagedSymbol::Quantity(symbol.clone());
            let use_ordinal = sources.len();
            let tile = publish::<P>(heap, account, format, symbol.clone(), row.selection)?;
            let publication = tile.channel_identity(0)?;
            let pin = tile.into_pin();
            let other = heap.retain_general_pin(&pin, account)?;
            uses.push(GeneralInputUse::General(pin));
            staged.push(GeneralInputUse::General(other));
            versions.extend_from_slice(&publication);
            sources.push(SinusoidIsolationSource {
                use_ordinal,
                channel: 0,
                symbol,
                entry: row.selection,
                publication,
            });
        }
    }
    Ok(RefinementInputs {
        sources,
        versions,
        uses,
        staged,
    })
}

/// Independently accepted variations of the same graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Revision {
    /// A step toward full coverage.
    Refine,
    /// Another threshold expression.
    Level,
    /// Different face ownership.
    Window,
    /// Different face accuracy.
    Precision,
    /// Another parameter guard.
    Cell,
    /// Different source channel.
    Source,
    /// Different immutable generation.
    Version,
    /// Lose a previously established conclusion.
    Regression,
}

/// Retain the same analytic endpoints with the initial amplitude as the new threshold.
fn alternate_level(
    first: &nrz_bindings::SinusoidRequest<'_>,
    b: &mut Budget,
) -> TestResult<(
    nrz_bindings::LcWaveformDeclaration,
    nrz_bindings::LcWaveformDeclarationToken,
)> {
    use nrz_bindings::{LcWaveformDeclaration, LcWaveformDeclarationToken, LcWaveformPosition};
    let d = first.declaration;
    let mut inputs = d.requested().to_vec();
    inputs[3] = inputs[2].clone();
    let mut positions = d.positions().to_vec();
    let source = &positions[4];
    positions[4] = LcWaveformPosition::new(
        positions[5].role(),
        0,
        Some(0),
        None,
        source.source(),
        source.descriptor().clone(),
    )?;
    let declaration = LcWaveformDeclaration::new_with_requested(
        d.root(),
        &positions,
        d.occurrences(),
        d.embeddings(),
        first.bindings,
        &inputs,
        b,
    )?;
    let token = LcWaveformDeclarationToken::admit(&declaration, first.bindings, b)?;
    Ok((declaration, token))
}

/// Authenticate a new pending witness independently of the incumbent.
fn changed_cover(
    first: &nrz_bindings::SinusoidRequest<'_>,
    second: &nrz_bindings::SinusoidRequest<'_>,
    initial: &OwnedSinusoidIsolation,
    mut sources: Vec<nrz_bindings::SinusoidIsolationSource>,
    change: Revision,
) -> TestResult<OwnedSinusoidIsolation> {
    use nrz_bindings::{
        PhysicalIsolationContinuation, Rational, SinusoidIsolationRequest, SinusoidRequest,
    };
    let mut b = physical::ledger(physical::allowance())?;
    let alternate = (change == Revision::Level)
        .then(|| alternate_level(first, &mut b))
        .transpose()
        .map_err(|error| format!("threshold {error:?}"))?;
    let mut schedules = first.schedules.to_vec();
    schedules[3] = schedules[2];
    let other = alternate
        .as_ref()
        .map(|(declaration, token)| SinusoidRequest {
            declaration,
            token,
            schedules: &schedules,
            ..*first
        });
    let mut cells = physical::boxes(first);
    let mut second_rows = second.schedules.to_vec();
    second_rows[3] = second_rows[2];
    let secondary = (change == Revision::Level)
        .then(|| alternate_level(second, &mut b))
        .transpose()?;
    let paired = secondary
        .as_ref()
        .map(|(declaration, token)| SinusoidRequest {
            declaration,
            token,
            schedules: &second_rows,
            ..*second
        });
    let second = paired.as_ref().unwrap_or(second);
    let first = other.as_ref().unwrap_or(first);
    assert!(matches!(change, Revision::Level) || alternate.is_none());
    let mut versions = initial.versions().to_vec();
    let mut q = physical::question(first, second, &[]);
    q.window = initial.window().clone();
    match change {
        Revision::Window => q.window.owned[0] = false,
        Revision::Precision => q.tau = Rational::parse("1/2", &mut b)?,
        Revision::Cell => cells.extend(physical::boxes(first)),
        Revision::Source => sources[0].channel += 1,
        Revision::Version => {
            versions[1] += 1;
            sources[0].publication[1] = versions[1];
        }
        Revision::Level => {}
        _ => return Err("expected a changed physical declaration".into()),
    }
    q.versions = &versions;
    let active = SinusoidIsolationRequest {
        cells: &cells,
        window: q.window.clone(),
        tau: q.tau.clone(),
        epsilon: q.epsilon.clone(),
        ..q
    };
    let mut plan = physical::plan(first, second, physical::circuit()?.1, &mut b)
        .map_err(|error| format!("plan {error:?}"))?;
    if change == Revision::Level {
        let mut donor = physical::plan(first, second, physical::circuit()?.1, &mut b)
            .map_err(|error| format!("level {error:?}"))?;
        plan.parameters[0][2] = donor.parameters[0].swap_remove(1);
    } else if change == Revision::Cell {
        let donor = physical::plan(first, second, physical::circuit()?.1, &mut b)?;
        plan.parameters.extend(donor.parameters);
        plan.nodes = 2;
    }
    let owner = PhysicalIsolationContinuation::begin(&active, plan, &mut b)
        .map_err(|error| format!("admit {error:?}"))?;
    let (pending, checked) = owner
        .checkpoint(&[initial], &mut b)
        .map_err(|error| format!("checkpoint {error:?}"))?;
    let proof = checked.evidence().clone();
    drop(owner);
    OwnedSinusoidIsolation::attach(q, cells, &proof, pending, sources, &mut b)
        .map_err(|(error, ..)| format!("attach {error:?}").into())
}

/// Share the unchanged physical publications with independently owned proof storage.
fn retained_sources(
    initial: &OwnedSinusoidIsolation,
) -> Vec<nrz_bindings::SinusoidIsolationSource> {
    use nrz_bindings::SinusoidIsolationSource;
    initial
        .sources()
        .iter()
        .map(|source| SinusoidIsolationSource {
            use_ordinal: source.use_ordinal,
            channel: source.channel,
            symbol: source.symbol.clone(),
            entry: source.entry,
            publication: source.publication,
        })
        .collect()
}

/// Capture the initial and refined declarations before either one reaches the heap.
fn refinement_pair<P: Scalar + 'static>(
    change: Revision,
    heap: &mut Heap,
    account: &mut ExecutionAccount,
    format: GeneralScalarFormat,
) -> TestResult<(GeneralNativeRequest, GeneralNativeRequest)> {
    use nrz_bindings::readings::algebra::SincosTaylorClaim;
    use nrz_bindings::{
        OwnedSinusoidIsolation, PhysicalIsolationContinuation, Rational, SinusoidIsolationRequest,
        SinusoidOrder,
    };

    let ([x, y], environment) = physical::circuit()?;
    x.with_request(SinusoidOrder::First, |first| {
        y.with_request(SinusoidOrder::Second, |second| {
            let mut b = physical::ledger(physical::allowance())?;
            let RefinementInputs {
                sources,
                versions,
                uses,
                staged,
            } = refinement_sources::<P>(heap, account, format, first)?;
            let cells = physical::boxes(first);
            let mut q = physical::question(first, second, &cells);
            q.versions = &versions;
            q.window.lower.a = Rational::parse("3/2", &mut b)?;
            q.window.upper.a = Rational::parse("15/8", &mut b)?;
            q.window.owned = [true, true];
            let mut plan = physical::plan(first, second, environment, &mut b)?;
            let tail = Rational::parse("1/1000000", &mut b)?;
            plan.nodes = 3;
            plan.depth = 1;
            plan.attempts = 1;
            plan.evidence = 9;
            plan.schedule.push(SincosTaylorClaim {
                degree: 4,
                radius: Rational::parse("9/10", &mut b)?,
                sine_tail: tail.clone(),
                cosine_tail: tail,
            });
            let mut owner = PhysicalIsolationContinuation::begin(&q, plan, &mut b)?;
            let moved = || SinusoidIsolationRequest {
                cells: &[],
                window: q.window.clone(),
                tau: q.tau.clone(),
                epsilon: q.epsilon.clone(),
                versions: &versions,
                ..physical::question(first, second, &[])
            };
            let (pending, first_proof) = owner.checkpoint(&[], &mut b)?;
            assert!(!pending.complete);
            let initial = OwnedSinusoidIsolation::attach(
                moved(),
                physical::boxes(first),
                first_proof.evidence(),
                pending,
                sources,
                &mut b,
            )
            .map_err(|(error, ..)| error)?;
            let sources = retained_sources(&initial);
            let refined = if matches!(change, Revision::Refine | Revision::Regression) {
                assert!(owner.advance(3, &mut b)?.is_none());
                let (finished, second_proof) = owner.checkpoint(&[&initial], &mut b)?;
                assert!(finished.complete);
                OwnedSinusoidIsolation::attach(
                    moved(),
                    physical::boxes(first),
                    second_proof.evidence(),
                    finished,
                    sources,
                    &mut b,
                )
                .map_err(|(error, ..)| error)?
            } else {
                changed_cover(first, second, &initial, sources, change)?
            };
            let (initial, refined) = if change == Revision::Regression {
                (refined, initial)
            } else {
                (initial, refined)
            };
            Ok((
                refinement_destination(
                    heap,
                    account,
                    format,
                    uses,
                    vec![initial],
                    Profile::Active,
                )?,
                refinement_destination(
                    heap,
                    account,
                    format,
                    staged,
                    vec![refined],
                    Profile::Active,
                )?,
            ))
        })
    })
}

/// Read a retained conclusion without relying on numerical export.
fn complete(pin: &GeneralBundlePin, account: &mut ExecutionAccount) -> TestResult<bool> {
    let view = pin.historical_reader(account)?;
    let reader = view.isolation()?;
    let (_, summary) = reader.outcome(0).ok_or("lost root")?;
    Ok(summary.complete)
}

/// Keep an extra historical pin while moving the active publication.
fn replacement<P: Scalar + 'static>(
    format: GeneralScalarFormat,
    cancel: bool,
    change: Revision,
) -> TestResult {
    let mut heap = Heap::new(HeapLimits::default())?;
    let mut account = ExecutionAccount::new(owner_budget()?)?;
    let context = ArithmeticContext::new()?;
    let (initial, refined) = refinement_pair::<P>(change, &mut heap, &mut account, format)?;
    let GeneralLoanRequest::Granted(mut loan) = heap.request_general_loan(initial, &mut account)
    else {
        return Err("initial admission".into());
    };
    loan.export_isolation(&context, &mut account)?;
    let GeneralHandbackOutcome::Published(tile) = heap.handback_general_loan(loan, &mut account)
    else {
        return Err("initial publication".into());
    };
    let mut current = tile.into_pin();
    let held = heap.retain_general_pin(&current, &mut account)?;
    if change != Revision::Refine {
        let expected = refined.isolation[0].queries[0].sources().as_ptr();
        let pins = refined.external.as_ptr();
        let Err((LoanError::LayoutMismatch, returned)) =
            IsolationReplacement::begin(&mut current, refined, &mut heap, &mut account)
        else {
            return Err("accepted changed obligation".into());
        };
        assert_eq!(
            expected,
            returned.isolation[0].queries[0].sources().as_ptr()
        );
        assert_eq!(pins, returned.external.as_ptr());
        assert_eq!(
            complete(&current, &mut account)?,
            change == Revision::Regression
        );
        return Ok(());
    }
    let candidate = IsolationReplacement::begin(&mut current, refined, &mut heap, &mut account)
        .map_err(|(error, _)| error)?;
    let Err((LoanError::CoverageMismatch, mut repair)) = candidate.publish(&mut heap, &mut account)
    else {
        return Err("premature replacement".into());
    };
    if cancel {
        assert!(matches!(
            heap.cancel_general_loan(repair.into_loan(), &mut account),
            crate::loan::GeneralCancelOutcome::Cancelled(_)
        ));
        assert!(!complete(&current, &mut account)?);
    } else {
        repair.export(&context, &mut account)?;
        let prior = repair
            .publish(&mut heap, &mut account)
            .map_err(|(error, _)| error)?;
        assert!(!complete(&prior, &mut account)?);
        assert!(complete(&current, &mut account)?);
        drop(prior);
    }
    drop(current);
    assert!(!complete(&held, &mut account)?);
    Ok(())
}

/// ´test:unit:isolation-refined-cover´
#[test]
fn isolation_refined_cover() -> TestResult {
    replacement::<f32>(GeneralScalarFormat::Binary32, false, Revision::Refine)
}

/// ´test:unit:isolation-replacement-lifetime´
#[test]
fn isolation_replacement_lifetime() -> TestResult {
    replacement::<f64>(GeneralScalarFormat::Binary64, false, Revision::Refine)
}

/// ´test:unit:isolation-replacement-refusal´
#[test]
fn isolation_replacement_refusal() -> TestResult {
    for change in [
        Revision::Level,
        Revision::Window,
        Revision::Precision,
        Revision::Cell,
        Revision::Source,
        Revision::Version,
        Revision::Regression,
        Revision::Refine,
    ] {
        replacement::<f32>(GeneralScalarFormat::Binary32, true, change)
            .map_err(|error| format!("{change:?} {error}"))?;
    }
    Ok(())
}
