// SPDX-License-Identifier: AGPL-3.0-only
//! Exact zero and nonzero facts entailed by contained regional guards.

use super::polynomial::Polynomial;
use super::storage::{AT, domain, invalid, product, reserve, vector};
use crate::budget::{Budget, BudgetKind};
use crate::domain_model::RegionExpr;
use crate::error::Fault;
use crate::graph::{Handle, LogicalId, State, Vertex, size};
use crate::model::PredicateKind;
use crate::ordered_scratch::{Map, Visited};
use crate::solving::{CoefficientDomainData, SolveDraft};
use std::cell::Cell;

/// Logical result-vector backing retained beside the regional walk.
fn slots<T>(count: usize) -> Result<u64, Fault> {
    product(size(count, AT)?, size(std::mem::size_of::<T>(), AT)?)
}

/// Only intersections and guard bases imply containment; unions and differences are not decided.
fn bases(
    expression: &RegionExpr<LogicalId>,
    pending: &mut Vec<LogicalId>,
    seen: &mut Visited<LogicalId>,
    budget: &mut Budget,
) -> Result<(), Fault> {
    match expression {
        RegionExpr::GuardTrue { base, .. } | RegionExpr::GuardFalse { base, .. } => {
            seen.reserve_pending(pending, 1, budget, AT)?;
            pending.push(*base);
        }
        RegionExpr::Meet(members) => {
            seen.reserve_pending(pending, members.len(), budget, AT)?;
            pending.extend(members);
        }
        _ => {}
    }
    Ok(())
}

/// Check containment structurally without inventing a general region decision procedure.
pub(crate) fn contained(
    state: &State,
    region: LogicalId,
    target: LogicalId,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    contained_with_expansion(state, region, target, budget, |_| {})
}

/// Observe each distinct regional expansion in the shared-path control.
fn contained_with_expansion(
    state: &State,
    region: LogicalId,
    target: LogicalId,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<bool, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut pending = vector(1, budget)?;
        pending.push(region);
        let mut seen = Visited::<LogicalId>::new(1);
        while let Some(id) = pending.pop() {
            if !seen.mark(id, &pending, budget, AT)? {
                continue;
            }
            expanded(id);
            budget.work(1, AT)?;
            if id == target {
                return Ok(true);
            }
            bases(
                &state.region(id, budget)?.expression,
                &mut pending,
                &mut seen,
                budget,
            )?;
        }
        Ok(false)
    })
}

/// Equality recognizes exact zero; true positivity and explicit nonzero supply nonvanishing.
fn guard(
    state: &State,
    source: &Handle,
    region: LogicalId,
    predicate: LogicalId,
    truth: bool,
    budget: &mut Budget,
) -> Result<Option<(Polynomial, bool)>, Fault> {
    let Vertex::Condition(condition) = state.node(predicate, budget)? else {
        return Ok(None);
    };
    let frame = state.region(region, budget)?;
    if (condition.header, &condition.scope) != (frame.header, &frame.scope) {
        return Ok(None);
    }
    match (&condition.kind, condition.arguments.as_slice()) {
        (PredicateKind::NonZero | PredicateKind::Positive, [argument])
            if condition.kind == PredicateKind::NonZero || truth =>
        {
            let Some(value) =
                super::guard_polynomial::read(state, source, region, *argument, budget)?
            else {
                return Ok(None);
            };
            Ok(Some((value, false)))
        }
        (PredicateKind::Equal, [left, right]) => {
            let Some(first) = super::guard_polynomial::read(state, source, region, *left, budget)?
            else {
                return Ok(None);
            };
            let Some(second) =
                super::guard_polynomial::read(state, source, region, *right, budget)?
            else {
                return Ok(None);
            };
            if first.zero(budget)? {
                Ok(Some((second, true)))
            } else if second.zero(budget)? {
                Ok(Some((first, true)))
            } else {
                Ok(None)
            }
        }
        _ => Ok(None),
    }
}

/// Inspect exact contained guards, preserving the region's header and binder frame.
fn at_source(
    state: &State,
    source: &Handle,
    region: &Handle,
    extra_bytes: &Cell<u64>,
    visitor: &mut impl FnMut(Polynomial, bool, &Cell<u64>, &mut Budget) -> Result<bool, Fault>,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    at_source_with_expansion(state, source, region, extra_bytes, visitor, budget, |_| {})
}

/// Observe first regional expansions in one fixed source-domain interpretation.
fn at_source_with_expansion(
    state: &State,
    source: &Handle,
    region: &Handle,
    extra_bytes: &Cell<u64>,
    visitor: &mut impl FnMut(Polynomial, bool, &Cell<u64>, &mut Budget) -> Result<bool, Fault>,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<bool, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut pending = vector(1, budget)?;
        pending.push(region.logical_id());
        let mut seen = Visited::<LogicalId>::new(1);
        let frame = state.region(region.logical_id(), budget)?;
        while let Some(id) = pending.pop() {
            if !budget.with_retained_payload(extra_bytes.get(), AT, |budget| {
                seen.mark(id, &pending, budget, AT)
            })? {
                continue;
            }
            expanded(id);
            budget.work(1, AT)?;
            let current = state.region(id, budget)?;
            if (current.header, &current.scope, &current.ambient)
                != (frame.header, &frame.scope, &frame.ambient)
            {
                return Err(invalid());
            }
            let guarded = match &current.expression {
                RegionExpr::GuardTrue { predicate, .. } => Some((*predicate, true)),
                RegionExpr::GuardFalse { predicate, .. } => Some((*predicate, false)),
                _ => None,
            };
            if let Some((predicate, truth)) = guarded
                && let Some((value, when_true)) = budget.with_retained_payload(
                    super::storage::add(seen.retained_bytes::<LogicalId>(AT)?, extra_bytes.get())?,
                    AT,
                    |budget| guard(state, source, id, predicate, truth, budget),
                )?
                && budget.with_retained_payload(
                    seen.retained_bytes::<LogicalId>(AT)?,
                    AT,
                    |budget| visitor(value, when_true == truth, extra_bytes, budget),
                )?
            {
                return Ok(true);
            }
            budget.with_retained_payload(extra_bytes.get(), AT, |budget| {
                bases(&current.expression, &mut pending, &mut seen, budget)
            })?;
        }
        Ok(false)
    })
}

/// Independently recompute a regional fact, including canonical parent-field inclusions.
fn visit(
    state: &State,
    source: &Handle,
    region: &Handle,
    mut visitor: impl FnMut(Polynomial, bool, &Cell<u64>, &mut Budget) -> Result<bool, Fault>,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    crate::work_observation::observe!(budget, AT, {
        let mut current = source;
        let extra_bytes = Cell::new(0);
        loop {
            budget.work(1, AT)?;
            if at_source(state, current, region, &extra_bytes, &mut visitor, budget)? {
                return Ok(true);
            }
            let CoefficientDomainData::Quotient { level } = domain(state, current, budget)? else {
                return Ok(false);
            };
            let SolveDraft::ExtensionLevel(extension) =
                crate::solving::graph::object(state, level.logical_id(), budget)?
            else {
                return Err(invalid());
            };
            current = &extension.parent;
        }
    })
}

/// A checked zero guard also annihilates its exact polynomial multiples; nonzero facts stay exact.
pub(crate) fn proves(
    state: &State,
    source: &Handle,
    polynomial: &Polynomial,
    region: &Handle,
    zero: bool,
    budget: &mut Budget,
) -> Result<bool, Fault> {
    visit(
        state,
        source,
        region,
        |value, is_zero, _, ledger| {
            if is_zero != zero {
                return Ok(false);
            }
            if polynomial.equals(&value, ledger)? {
                return Ok(true);
            }
            if !zero || value.zero(ledger)? {
                return Ok(false);
            }
            Ok(super::gcd::exact(polynomial, &value, ledger)?.is_some())
        },
        budget,
    )
}

/// Collect only total polynomials whose exact contained guard asserts nonvanishing.
pub(crate) fn factors(
    state: &State,
    source: &Handle,
    region: &Handle,
    result: &mut super::nonzero::Factors,
    budget: &mut Budget,
) -> Result<(), Fault> {
    visit(
        state,
        source,
        region,
        |value, zero, extra_bytes, ledger| {
            if !zero {
                result.insert(value, ledger)?;
                extra_bytes.set(result.retained_slot_bytes()?);
            }
            Ok(false)
        },
        budget,
    )?;
    Ok(())
}

/// Only zero identities contained in the exact frame may reduce a queried polynomial.
pub(crate) fn zeros(
    state: &State,
    source: &Handle,
    polynomial: &Polynomial,
    region: &Handle,
    budget: &mut Budget,
) -> Result<Vec<Polynomial>, Fault> {
    zeros_with_source(state, source, polynomial, region, budget, |_| {})
}

/// Observe the exact outer-to-inner source sequence without changing its output domain.
fn zeros_with_source(
    state: &State,
    source: &Handle,
    polynomial: &Polynomial,
    region: &Handle,
    budget: &mut Budget,
    mut visited: impl FnMut(LogicalId),
) -> Result<Vec<Polynomial>, Fault> {
    let mut result = vector(0, budget)?;
    let mut current = source;
    loop {
        budget.work(1, AT)?;
        visited(current.logical_id());
        zero_source(
            state,
            current,
            polynomial,
            region,
            &mut result,
            budget,
            |_| {},
        )?;
        let CoefficientDomainData::Quotient { level } = domain(state, current, budget)? else {
            break;
        };
        let SolveDraft::ExtensionLevel(extension) =
            crate::solving::graph::object(state, level.logical_id(), budget)?
        else {
            return Err(invalid());
        };
        current = &extension.parent;
    }
    Ok(result)
}

/// A completed region records whether its subtree emitted any relation. Productive
/// repeated occurrences are rebuilt at their original positions; empty ones stop.
#[derive(Clone, Copy)]
struct ZeroMemo {
    /// The first traversal has returned from every child.
    complete: bool,
    /// This guard emitted a zero relation on the first traversal.
    local_emits: bool,
    /// No guard in this subtree emitted a relation.
    empty: bool,
}

/// A 32-byte continuation walks children in the original stack-pop order.
struct ZeroFrame {
    /// Region whose children are being visited.
    id: LogicalId,
    /// Exclusive index of the next child in stack-pop order.
    next: usize,
    /// An emitted relation in this occurrence's subtree.
    productive: bool,
    /// Whether this occurrence owns the memo completion update.
    first: bool,
}

/// Count retained memo, continuation, and already emitted result slots.
fn zero_bytes(
    memo: &Map<LogicalId, ZeroMemo>,
    capacity: usize,
    result: &[Polynomial],
) -> Result<u64, Fault> {
    let frames = product(
        size(capacity, AT)?,
        size(std::mem::size_of::<ZeroFrame>(), AT)?,
    )?;
    super::storage::add(
        super::storage::add(memo.reserved_bytes(AT)?, frames)?,
        slots::<Polynomial>(result.len())?,
    )
}

/// Count retained scratch metadata without the output vector's own reservation.
fn zero_metadata(memo: &Map<LogicalId, ZeroMemo>, capacity: usize) -> Result<u64, Fault> {
    super::storage::add(
        memo.reserved_bytes(AT)?,
        product(
            size(capacity, AT)?,
            size(std::mem::size_of::<ZeroFrame>(), AT)?,
        )?,
    )
}

/// Stage an output slot while retaining the memo and continuation backing.
fn reserve_zero_result(
    result: &mut Vec<Polynomial>,
    metadata: u64,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.with_retained_payload(metadata, AT, |ledger| reserve(result, 1, ledger))
}

/// Stage the complete backing before growing the continuation stack.
fn push_zero_frame(
    frames: &mut Vec<ZeroFrame>,
    capacity: &mut usize,
    memo: &Map<LogicalId, ZeroMemo>,
    result: &[Polynomial],
    frame: ZeroFrame,
    budget: &Budget,
) -> Result<(), Fault> {
    let target = frames
        .len()
        .checked_add(1)
        .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
    if target > *capacity {
        budget.check(
            BudgetKind::StagedPayloadBytes,
            zero_bytes(memo, target, result)?,
            AT,
        )?;
        frames
            .try_reserve_exact(target - frames.len())
            .map_err(|_| Fault::allocation(AT))?;
        *capacity = target;
    }
    frames.push(frame);
    Ok(())
}

/// Emit one source domain's ordered occurrences with an identity and emptiness memo.
#[allow(clippy::too_many_lines)]
fn zero_source(
    state: &State,
    source: &Handle,
    polynomial: &Polynomial,
    region: &Handle,
    result: &mut Vec<Polynomial>,
    budget: &mut Budget,
    mut expanded: impl FnMut(LogicalId),
) -> Result<(), Fault> {
    let mut memo = Map::<LogicalId, ZeroMemo>::new();
    let mut frames = Vec::<ZeroFrame>::new();
    let mut capacity = 0;
    let frame = state.region(region.logical_id(), budget)?;
    let mut pending = Some(region.logical_id());
    loop {
        if let Some(id) = pending.take() {
            budget.work(3, AT)?;
            if let Some(entry) = memo.get_prepaid(&id) {
                if !entry.complete {
                    return Err(invalid());
                }
                if entry.empty {
                    continue;
                }
            } else {
                let projected = memo.projected_bytes(1, AT)?;
                let stack = product(
                    size(capacity, AT)?,
                    size(std::mem::size_of::<ZeroFrame>(), AT)?,
                )?;
                let retained = super::storage::add(
                    super::storage::add(projected, stack)?,
                    slots::<Polynomial>(result.len())?,
                )?;
                budget.check(BudgetKind::StagedPayloadBytes, retained, AT)?;
                memo.insert_prepaid(
                    id,
                    ZeroMemo {
                        complete: false,
                        local_emits: false,
                        empty: true,
                    },
                    budget,
                    AT,
                )?;
                budget.work(1, AT)?;
                expanded(id);
            }
            let first = !memo.get_prepaid(&id).expect("inserted").complete;
            let retained = zero_bytes(&memo, capacity, result)?;
            let current =
                budget.with_retained_payload(retained, AT, |ledger| state.region(id, ledger))?;
            if (current.header, &current.scope, &current.ambient)
                != (frame.header, &frame.scope, &frame.ambient)
            {
                return Err(invalid());
            }
            let guarded = match &current.expression {
                RegionExpr::GuardTrue { predicate, .. } => Some((*predicate, true)),
                RegionExpr::GuardFalse { predicate, .. } => Some((*predicate, false)),
                _ => None,
            };
            let mut local_emits = false;
            if let Some((predicate, truth)) = guarded
                .filter(|_| first || memo.get_prepaid(&id).is_some_and(|entry| entry.local_emits))
            {
                let value = budget.with_retained_payload(retained, AT, |ledger| {
                    guard(state, source, id, predicate, truth, ledger)
                })?;
                if let Some((value, when_true)) = value {
                    let same_ring = (value.variables, value.ground)
                        == (polynomial.variables, polynomial.ground);
                    if when_true == truth
                        && same_ring
                        && !budget
                            .with_retained_payload(retained, AT, |ledger| value.zero(ledger))?
                    {
                        reserve_zero_result(result, zero_metadata(&memo, capacity)?, budget)?;
                        result.push(value);
                        local_emits = true;
                    }
                }
            }
            if first {
                memo.get_mut_prepaid(&id).expect("inserted").local_emits = local_emits;
            }
            push_zero_frame(
                &mut frames,
                &mut capacity,
                &memo,
                result,
                ZeroFrame {
                    id,
                    next: match &current.expression {
                        RegionExpr::Meet(members) => members.len(),
                        RegionExpr::GuardTrue { .. } | RegionExpr::GuardFalse { .. } => 1,
                        _ => 0,
                    },
                    productive: local_emits,
                    first,
                },
                budget,
            )?;
            continue;
        }
        let Some(top) = frames.last_mut() else {
            break;
        };
        if top.next == 0 {
            let done = frames.pop().expect("frame");
            if done.first {
                let entry = memo.get_mut_prepaid(&done.id).expect("inserted");
                entry.complete = true;
                entry.empty = !done.productive;
            }
            if let Some(parent) = frames.last_mut() {
                parent.productive |= done.productive;
            }
            continue;
        }
        top.next -= 1;
        // The next child's 3L event is the fixed tariff for this parent index
        // lookup and the child memo lookup; there is no separate per-edge unit.
        let current =
            budget.with_retained_payload(zero_bytes(&memo, capacity, result)?, AT, |ledger| {
                state.region(top.id, ledger)
            })?;
        pending = match &current.expression {
            RegionExpr::Meet(members) => Some(members[top.next]),
            RegionExpr::GuardTrue { base, .. } | RegionExpr::GuardFalse { base, .. } => Some(*base),
            _ => None,
        };
    }
    Ok(())
}

/// Divide once by each supplied relation, in its original occurrence order.
pub(crate) fn reduces_to_zero(
    mut remainder: Polynomial,
    relations: &[Polynomial],
    budget: &mut Budget,
) -> Result<bool, Fault> {
    for relation in relations {
        let (_, reduced) = super::gcd::division(&remainder, relation, budget)?;
        remainder = reduced;
    }
    remainder.zero(budget)
}

#[cfg(test)]
mod tests {
    use super::{
        ZeroFrame, ZeroMemo, at_source_with_expansion, contained_with_expansion, reduces_to_zero,
        reserve_zero_result, zero_source, zeros, zeros_with_source,
    };
    use crate::budget::{Budget, BudgetKind};
    use crate::error::FaultKind;
    use crate::graph::LogicalId;
    use crate::limits::Limits;
    use crate::model::PredicateKind;
    use crate::number::Rational;
    use crate::solving::coefficients::polynomial::{Polynomial, Term};
    use crate::solving::coefficients::scalar::{Ground, Scalar};
    use crate::test_api::domain::{AmbientDomain, RegionDraft, RegionExpr};
    use crate::test_api::syntax::Draft;
    use crate::testing::common::TestResult;
    use crate::testing::sorts::{Fixture, admit, reference};
    use std::cell::Cell;

    fn exhausted(error: &crate::Fault, kind: BudgetKind) {
        assert!(
            matches!(error.kind, FaultKind::Exhausted { budget, .. } if budget == kind),
            "{error:?}"
        );
    }

    /// One source and one empty lookup cost S+3L+V+N = 1+3+1+0.
    /// The phase debit precedes source discovery, while solving counters remain live.
    /// ´test:unit:regional-zero-small-work-phase-boundary´
    #[test]
    fn regional_zero_small_work_phase_boundary() -> TestResult {
        use crate::testing::solve_coefficients::Fixture as CoefficientFixture;
        let fixture = CoefficientFixture::new()?;
        let mut setup = Budget::new(Limits::blind_cubic())?;
        let query = Polynomial::new(2, Ground::Rational, Vec::new(), &mut setup)?;
        for (limit, succeeds) in [(5, true), (4, false)] {
            let mut budget = Budget::new(Limits {
                work: limit,
                ..Limits::blind_cubic()
            })?;
            let outcome = zeros(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fixture.region,
                &mut budget,
            );
            if succeeds {
                assert!(outcome?.is_empty());
                assert_eq!(budget.usage().work, 5);
            } else {
                exhausted(
                    &outcome.expect_err("one below source phase"),
                    BudgetKind::Work,
                );
            }
        }
        let mut zero = Budget::new(Limits {
            work: 0,
            ..Limits::blind_cubic()
        })?;
        exhausted(
            &zeros(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fixture.region,
                &mut zero,
            )
            .expect_err("zero phase entry"),
            BudgetKind::Work,
        );
        let mut prior = Budget::new(Limits {
            work: 12,
            ..Limits::blind_cubic()
        })?;
        prior.work(5, super::AT)?;
        prior.solving(BudgetKind::CoefficientOps, 1, super::AT)?;
        prior.solving(BudgetKind::GcdSteps, 1, super::AT)?;
        let counts = prior.usage();
        assert!(
            zeros(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fixture.region,
                &mut prior
            )?
            .is_empty()
        );
        assert_eq!(prior.usage().work, 12);
        assert_eq!(prior.usage().coefficient_ops, counts.coefficient_ops);
        assert_eq!(prior.usage().gcd_steps, counts.gcd_steps);
        Ok(())
    }

    /// Memo and emitted-result backing share one staged limit without counting
    /// the result vector twice during its own reservation.
    /// ´test:unit:regional-zero-memo-output-byte-boundary´
    #[test]
    fn regional_zero_memo_output_byte_boundary() -> TestResult {
        use super::{ZeroFrame, ZeroMemo, zero_bytes};
        use crate::ordered_scratch::Map;
        use crate::testing::solve_coefficients::Fixture as CoefficientFixture;
        assert_eq!(
            std::mem::size_of::<(crate::graph::LogicalId, ZeroMemo)>(),
            24
        );
        assert_eq!(std::mem::size_of::<ZeroFrame>(), 32);
        let fixture = CoefficientFixture::new()?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let mut memo = Map::new();
        memo.insert_prepaid(
            fixture.region.logical_id(),
            ZeroMemo {
                complete: true,
                local_emits: true,
                empty: false,
            },
            &budget,
            super::AT,
        )?;
        let output = vec![Polynomial::new(
            2,
            Ground::Rational,
            Vec::new(),
            &mut budget,
        )?];
        // The map's first allocation is four rows. Two retained frames add 64.
        let metadata = 4 * 24 + 2 * 32;
        assert_eq!(zero_bytes(&memo, 2, &[])?, metadata);
        let complete = metadata + crate::graph::size(std::mem::size_of::<Polynomial>(), super::AT)?;
        assert_eq!(zero_bytes(&memo, 2, &output)?, complete);
        Budget::new(Limits {
            staged_payload_bytes: complete,
            ..Limits::blind_cubic()
        })?
        .check(
            BudgetKind::StagedPayloadBytes,
            zero_bytes(&memo, 2, &output)?,
            super::AT,
        )?;
        exhausted(
            &Budget::new(Limits {
                staged_payload_bytes: complete - 1,
                ..Limits::blind_cubic()
            })?
            .check(
                BudgetKind::StagedPayloadBytes,
                zero_bytes(&memo, 2, &output)?,
                super::AT,
            )
            .expect_err("one below output slot"),
            BudgetKind::StagedPayloadBytes,
        );
        Ok(())
    }

    /// A later relation can restore an earlier divisor's leading term.
    /// ´test:unit:regional-zero-relations-single-pass-reduction´
    #[test]
    fn regional_zero_relations_single_pass_reduction() -> TestResult {
        fn polynomial(terms: &[([u32; 2], &str)], budget: &mut Budget) -> TestResult<Polynomial> {
            let terms = terms
                .iter()
                .map(|(powers, coefficient)| {
                    Ok(Term {
                        powers: powers.to_vec(),
                        coefficient: Scalar::Rational(Rational::parse(coefficient, budget)?),
                    })
                })
                .collect::<Result<Vec<_>, crate::Fault>>()?;
            Ok(Polynomial::new(2, Ground::Rational, terms, budget)?)
        }
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let x = polynomial(&[([1, 0], "1")], &mut budget)?;
        let y = polynomial(&[([0, 1], "1")], &mut budget)?;
        let x_minus_y = polynomial(&[([1, 0], "1"), ([0, 1], "-1")], &mut budget)?;
        let (_, after_y) = super::super::gcd::division(&x, &y, &mut budget)?;
        let (_, after_x_minus_y) = super::super::gcd::division(&after_y, &x_minus_y, &mut budget)?;
        assert!(!after_x_minus_y.zero(&mut budget)?);
        let (_, after_repeated_y) = super::super::gcd::division(&after_x_minus_y, &y, &mut budget)?;
        assert!(after_repeated_y.zero(&mut budget)?);
        assert!(!reduces_to_zero(x, &[y, x_minus_y], &mut budget)?);
        Ok(())
    }

    /// Ordered single passes keep a proof that restarting would lose and leave
    /// a remainder where restarting would gain a proof.
    /// ´test:unit:regional-zero-single-pass-direction-twins´
    #[test]
    fn regional_zero_single_pass_direction_twins() -> TestResult {
        fn polynomial(terms: &[([u32; 3], i64)], budget: &mut Budget) -> TestResult<Polynomial> {
            let terms = terms
                .iter()
                .map(|(powers, coefficient)| {
                    Ok(Term {
                        powers: powers.to_vec(),
                        coefficient: Scalar::Rational(Rational::parse(
                            &coefficient.to_string(),
                            budget,
                        )?),
                    })
                })
                .collect::<Result<Vec<_>, crate::Fault>>()?;
            Ok(Polynomial::new(3, Ground::Rational, terms, budget)?)
        }
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let p = polynomial(&[([1, 0, 0], 1), ([0, 0, 1], -1)], &mut budget)?;
        let x_minus_one = polynomial(&[([0, 1, 0], 1), ([0, 0, 0], -1)], &mut budget)?;
        let w_minus_x = polynomial(&[([1, 0, 0], 1), ([0, 1, 0], -1)], &mut budget)?;
        let x_minus_y = polynomial(&[([0, 1, 0], 1), ([0, 0, 1], -1)], &mut budget)?;
        assert!(reduces_to_zero(
            p.copy(&mut budget)?,
            &[
                x_minus_one.copy(&mut budget)?,
                w_minus_x.copy(&mut budget)?,
                x_minus_y
            ],
            &mut budget
        )?);
        let y_minus_one = polynomial(&[([0, 0, 1], 1), ([0, 0, 0], -1)], &mut budget)?;
        assert!(!reduces_to_zero(
            p,
            &[y_minus_one, x_minus_one, w_minus_x],
            &mut budget
        )?);
        Ok(())
    }

    /// Productive shared paths emit every occurrence in DFS pop order.
    /// ´test:unit:regional-zero-ordered-productive-diamond´
    #[test]
    #[allow(clippy::too_many_lines)]
    fn regional_zero_ordered_productive_diamond() -> TestResult {
        use crate::test_api::syntax::Operator;
        use crate::testing::solve_coefficients::Fixture as CoefficientFixture;
        let mut fixture = CoefficientFixture::new()?;
        let x = fixture.guard_expression(Operator::Free("x".into()), &[])?;
        let y = fixture.guard_expression(Operator::Free("y".into()), &[])?;
        let difference = fixture.guard_expression(Operator::Sub, &[x, y.clone()])?;
        let zero = fixture.guard_expression(Operator::Rational(Rational::zero()), &[])?;
        let y_condition = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![reference(&y), reference(&zero)],
            },
        )?;
        let difference_condition = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![reference(&difference), reference(&zero)],
            },
        )?;
        let y_guard = fixture.region_expression(RegionExpr::GuardTrue {
            base: reference(&fixture.region),
            predicate: reference(&y_condition),
        })?;
        let difference_guard = fixture.region_expression(RegionExpr::GuardTrue {
            base: reference(&y_guard),
            predicate: reference(&difference_condition),
        })?;
        let branch_condition = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Named("branch".into()),
                arguments: Vec::new(),
            },
        )?;
        let branch = fixture.region_expression(RegionExpr::GuardTrue {
            base: reference(&y_guard),
            predicate: reference(&branch_condition),
        })?;
        let top = fixture.region_expression(RegionExpr::Meet(vec![
            reference(&difference_guard),
            reference(&branch),
        ]))?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let RegionExpr::Meet(stored) = &fixture
            .cas
            .state
            .region(top.logical_id(), &mut budget)?
            .expression
        else {
            return Err("missing ordered meet".into());
        };
        assert_eq!(
            stored.as_slice(),
            &[difference_guard.logical_id(), branch.logical_id()]
        );
        let query = Polynomial::new(
            2,
            Ground::Rational,
            vec![Term {
                powers: vec![1, 0],
                coefficient: Scalar::Rational(Rational::parse("1", &mut budget)?),
            }],
            &mut budget,
        )?;
        let relations = zeros(
            &fixture.cas.state,
            &fixture.fractions,
            &query,
            &top,
            &mut budget,
        )?;
        assert_eq!(relations.len(), 3);
        // This one-source productive diamond has L=6 lookup attempts, V=5
        // first expansions, and N=3 emitted ordered occurrences.
        let mut first = Vec::new();
        let mut direct = Vec::new();
        let before = budget.usage().work;
        zero_source(
            &fixture.cas.state,
            &fixture.fractions,
            &query,
            &top,
            &mut direct,
            &mut budget,
            |id| first.push(id),
        )?;
        // L=6 lookups, V=5 first expansions and N=3 emitted relations;
        // guard-polynomial arithmetic accounts for the remaining 214 Work.
        assert_eq!(budget.usage().work - before, 240);
        assert_eq!(first.len(), 5);
        assert_eq!(direct.len(), 3);
        // The peak is 1,512 bytes: 192 memo + 128 continuation + one
        // 40-byte emitted relation retained during 1,152 bytes of guard
        // polynomial scratch. It occurs before the next result append.
        for (limit, succeeds) in [(1512, true), (1511, false)] {
            let mut bounded = Budget::new(Limits {
                staged_payload_bytes: limit,
                ..Limits::blind_cubic()
            })?;
            let mut at_boundary = Vec::new();
            match zero_source(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &top,
                &mut at_boundary,
                &mut bounded,
                |_| {},
            ) {
                Ok(()) if succeeds => assert_eq!(at_boundary.len(), 3),
                Err(fault) => {
                    assert!(!succeeds);
                    assert_eq!(at_boundary.len(), 1);
                    exhausted(&fault, BudgetKind::StagedPayloadBytes);
                }
                Ok(()) => return Err("one below productive memo/output boundary".into()),
            }
        }
        // Isolate result-vector growth: three 40-byte slots plus the same
        // 320 bytes of memo and continuation backing require exactly 440.
        assert_eq!(
            8 * std::mem::size_of::<(LogicalId, ZeroMemo)>() + 4 * std::mem::size_of::<ZeroFrame>(),
            320
        );
        for (limit, succeeds) in [(440, true), (439, false)] {
            let mut bounded = Budget::new(Limits {
                staged_payload_bytes: limit,
                ..Limits::blind_cubic()
            })?;
            let mut outputs = vec![query.copy(&mut budget)?, query.copy(&mut budget)?];
            match reserve_zero_result(&mut outputs, 320, &mut bounded) {
                Ok(()) if succeeds => {}
                Err(fault) => {
                    assert!(!succeeds);
                    exhausted(&fault, BudgetKind::StagedPayloadBytes);
                }
                Ok(()) => return Err("one below ordered zero result growth".into()),
            }
        }
        assert!(!reduces_to_zero(
            query.copy(&mut budget)?,
            &relations[..2],
            &mut budget
        )?);
        assert!(reduces_to_zero(query, &relations, &mut budget)?);
        let difference_base = fixture.region_expression(RegionExpr::GuardTrue {
            base: reference(&fixture.region),
            predicate: reference(&difference_condition),
        })?;
        let y_over_difference = fixture.region_expression(RegionExpr::GuardTrue {
            base: reference(&difference_base),
            predicate: reference(&y_condition),
        })?;
        let query = Polynomial::new(
            2,
            Ground::Rational,
            vec![Term {
                powers: vec![1, 0],
                coefficient: Scalar::Rational(Rational::parse("1", &mut budget)?),
            }],
            &mut budget,
        )?;
        let ordered = zeros(
            &fixture.cas.state,
            &fixture.fractions,
            &query,
            &y_over_difference,
            &mut budget,
        )?;
        assert_eq!(ordered.len(), 2);
        let mut member_orders = Vec::new();
        for region in [&difference_guard, &y_over_difference] {
            let mut phase = Budget::new(Limits {
                work: 1,
                ..Limits::blind_cubic()
            })?;
            let rows = phase.with_prepaid_work_at_limit(1, 1, super::AT, |phase| {
                zeros(
                    &fixture.cas.state,
                    &fixture.fractions,
                    &query,
                    region,
                    phase,
                )
            })?;
            let mut ordinary = Budget::new(Limits::blind_cubic())?;
            let closes = reduces_to_zero(query.copy(&mut ordinary)?, &rows, &mut ordinary)?;
            member_orders.push((rows.len(), phase.usage().work, closes));
        }
        assert_eq!(member_orders, [(2, 1, true), (2, 1, false)]);
        assert!(!reduces_to_zero(
            query.copy(&mut budget)?,
            &ordered,
            &mut budget
        )?);
        assert!(reduces_to_zero(
            query,
            &[ordered[1].copy(&mut budget)?, ordered[0].copy(&mut budget)?],
            &mut budget
        )?);
        Ok(())
    }

    /// Reversing prior condition admission preserves the supplied guard chain and its phase Work.
    #[test]
    fn regional_prior_condition_admission_phase_twin() -> TestResult {
        use crate::test_api::syntax::Operator;
        use crate::testing::solve_coefficients::Fixture as CoefficientFixture;
        let mut outcomes = Vec::new();
        for reverse in [false, true] {
            let mut fixture = CoefficientFixture::new()?;
            let x = fixture.guard_expression(Operator::Free("x".into()), &[])?;
            let y = fixture.guard_expression(Operator::Free("y".into()), &[])?;
            let difference = fixture.guard_expression(Operator::Sub, &[x, y.clone()])?;
            let zero = fixture.guard_expression(Operator::Rational(Rational::zero()), &[])?;
            let x_draft = Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![reference(&difference), reference(&zero)],
            };
            let y_draft = Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![reference(&y), reference(&zero)],
            };
            let (x_condition, y_condition) = if reverse {
                let y = admit(&mut fixture.cas, y_draft)?;
                let x = admit(&mut fixture.cas, x_draft)?;
                (x, y)
            } else {
                let x = admit(&mut fixture.cas, x_draft)?;
                let y = admit(&mut fixture.cas, y_draft)?;
                (x, y)
            };
            let difference_guard = fixture.region_expression(RegionExpr::GuardTrue {
                base: reference(&fixture.region),
                predicate: reference(&x_condition),
            })?;
            let top = fixture.region_expression(RegionExpr::GuardTrue {
                base: reference(&difference_guard),
                predicate: reference(&y_condition),
            })?;
            let mut setup = Budget::new(Limits::blind_cubic())?;
            let query = Polynomial::new(
                2,
                Ground::Rational,
                vec![Term {
                    powers: vec![1, 0],
                    coefficient: Scalar::Rational(Rational::parse("1", &mut setup)?),
                }],
                &mut setup,
            )?;
            let mut budget = Budget::new(Limits {
                work: 1,
                ..Limits::blind_cubic()
            })?;
            let result = budget.with_prepaid_work_at_limit(1, 1, super::AT, |budget| {
                let rows = zeros(&fixture.cas.state, &fixture.fractions, &query, &top, budget)?;
                let closes = reduces_to_zero(query.copy(budget)?, &rows, budget)?;
                let consequence = super::super::consequence::search(
                    &fixture.cas.state,
                    &fixture.fractions,
                    &query,
                    &top,
                    budget,
                )?;
                Ok::<_, crate::Fault>((rows.len(), closes, consequence.is_some()))
            })?;
            assert_eq!(budget.usage().work, 1);
            outcomes.push((result, budget.usage().work));
        }
        assert_eq!(outcomes[0], outcomes[1]);
        let ((count, closes, consequence), _) = outcomes[0];
        assert_eq!(count, 2);
        assert!(!closes);
        // The one-pass remainder is nonzero, so search reaches its pivot retry;
        // without an independent nonzero inventory neither order may claim a consequence.
        assert!(!consequence);
        Ok(())
    }

    /// Empty shared subtrees stop after first completion even with many siblings.
    /// ´test:unit:regional-zero-empty-diamond-fanout´
    #[test]
    #[allow(clippy::too_many_lines)]
    fn regional_zero_empty_diamond_fanout() -> TestResult {
        use crate::testing::solve_coefficients::Fixture as CoefficientFixture;
        let mut fixture = CoefficientFixture::new()?;
        let shared = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Named("empty-shared".into()),
                arguments: Vec::new(),
            },
        )?;
        let mut top = fixture.region.clone();
        for _ in 0..6 {
            let left = fixture.region_expression(RegionExpr::GuardTrue {
                base: reference(&top),
                predicate: reference(&shared),
            })?;
            let right = fixture.region_expression(RegionExpr::GuardFalse {
                base: reference(&top),
                predicate: reference(&shared),
            })?;
            top = fixture
                .region_expression(RegionExpr::Meet(vec![reference(&left), reference(&right)]))?;
        }
        let mut siblings = Vec::new();
        for index in 0..10 {
            let predicate = admit(
                &mut fixture.cas,
                Draft::Condition {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    kind: PredicateKind::Named(format!("empty-{index}")),
                    arguments: Vec::new(),
                },
            )?;
            siblings.push(fixture.region_expression(RegionExpr::GuardTrue {
                base: reference(&top),
                predicate: reference(&predicate),
            })?);
        }
        let fanout = fixture
            .region_expression(RegionExpr::Meet(siblings.iter().map(reference).collect()))?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let query = Polynomial::new(2, Ground::Rational, Vec::new(), &mut budget)?;
        let mut result = Vec::new();
        let mut expanded = Vec::new();
        let before = budget.usage().work;
        zero_source(
            &fixture.cas.state,
            &fixture.fractions,
            &query,
            &fanout,
            &mut result,
            &mut budget,
            |id| expanded.push(id),
        )?;
        assert!(result.is_empty());
        assert_eq!(expanded.len(), 30);
        // S=0 here; the six nested diamonds and ten siblings make L=45,
        // V=30 and N=0. The source entry is tested through `zeros` below.
        assert_eq!(budget.usage().work - before, 3 * 45 + 30);
        let mut whole = Budget::new(Limits {
            work: 166,
            ..Limits::blind_cubic()
        })?;
        assert!(
            zeros(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fanout,
                &mut whole
            )?
            .is_empty()
        );
        assert_eq!(whole.usage().work, 166);
        let query = Polynomial::new(
            2,
            Ground::Rational,
            Vec::new(),
            &mut Budget::new(Limits::blind_cubic())?,
        )?;
        for (limit, succeeds) in [(165, true), (164, false)] {
            let mut bounded = Budget::new(Limits {
                work: limit,
                ..Limits::blind_cubic()
            })?;
            let outcome = zero_source(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fanout,
                &mut Vec::new(),
                &mut bounded,
                |_| {},
            );
            if succeeds {
                outcome?;
            } else {
                exhausted(&outcome.expect_err("one below Work"), BudgetKind::Work);
            }
        }
        let mut prior = Budget::new(Limits {
            work: 172,
            ..Limits::blind_cubic()
        })?;
        prior.work(7, super::AT)?;
        zero_source(
            &fixture.cas.state,
            &fixture.fractions,
            &query,
            &fanout,
            &mut Vec::new(),
            &mut prior,
            |_| {},
        )?;
        assert_eq!(prior.usage().work, 172);
        let mut prior_low = Budget::new(Limits {
            work: 171,
            ..Limits::blind_cubic()
        })?;
        prior_low.work(7, super::AT)?;
        exhausted(
            &zero_source(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fanout,
                &mut Vec::new(),
                &mut prior_low,
                |_| {},
            )
            .expect_err("prior spend"),
            BudgetKind::Work,
        );
        // C=32 memo slots and K=15 retained continuation slots: 24C+32K.
        for (limit, succeeds) in [(1248, true), (1247, false)] {
            let mut bounded = Budget::new(Limits {
                staged_payload_bytes: limit,
                ..Limits::blind_cubic()
            })?;
            let outcome = zero_source(
                &fixture.cas.state,
                &fixture.fractions,
                &query,
                &fanout,
                &mut Vec::new(),
                &mut bounded,
                |_| {},
            );
            if succeeds {
                outcome?;
            } else {
                exhausted(
                    &outcome.expect_err("one below memo backing"),
                    BudgetKind::StagedPayloadBytes,
                );
            }
        }
        Ok(())
    }

    /// Two quotient parents are visited before their Fraction source; only the
    /// latter can interpret a scalar parameter guard.
    /// ´test:unit:regional-zero-quotient-source-order´
    #[test]
    fn regional_zero_quotient_source_order() -> TestResult {
        use crate::test_api::syntax::Operator;
        use crate::testing::solve_coefficients::Fixture as CoefficientFixture;
        let mut fixture = CoefficientFixture::new()?;
        let x = fixture.guard_expression(Operator::Free("x".into()), &[])?;
        let zero = fixture.guard_expression(Operator::Rational(Rational::zero()), &[])?;
        let predicate = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Equal,
                arguments: vec![reference(&x), reference(&zero)],
            },
        )?;
        let region = fixture.region_expression(RegionExpr::GuardTrue {
            base: reference(&fixture.region),
            predicate: reference(&predicate),
        })?;
        let one = fixture.polynomial(2, &[(vec![0, 0], 1)])?;
        let minus_one = fixture.polynomial(2, &[(vec![0, 0], -1)])?;
        let unit_draft = fixture.fraction(&one, &one);
        let unit = admit(&mut fixture.cas, unit_draft)?;
        let negative_draft = fixture.fraction(&minus_one, &one);
        let negative = admit(&mut fixture.cas, negative_draft)?;
        let fractions = fixture.fractions.clone();
        let modulus =
            fixture.univariate(&fractions, &[(0, negative.clone()), (2, unit.clone())])?;
        let (_, inner) = fixture.tower(&fractions, &modulus)?;
        let inner_negative = fixture.tower_value(&inner, &[negative])?;
        let inner_unit = fixture.tower_value(&inner, &[unit])?;
        let inner_modulus = fixture.univariate(&inner, &[(0, inner_negative), (2, inner_unit)])?;
        let (_, outer) = fixture.tower(&inner, &inner_modulus)?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let query = Polynomial::new(2, Ground::Rational, Vec::new(), &mut budget)?;
        let mut visited = Vec::new();
        let relations = zeros_with_source(
            &fixture.cas.state,
            &outer,
            &query,
            &region,
            &mut budget,
            |id| visited.push(id),
        )?;
        assert_eq!(
            visited,
            vec![
                outer.logical_id(),
                inner.logical_id(),
                fractions.logical_id()
            ]
        );
        assert_eq!(relations.len(), 1);
        assert!(
            super::super::guard_polynomial::read(
                &fixture.cas.state,
                &outer,
                region.logical_id(),
                x.logical_id(),
                &mut budget
            )?
            .is_none()
        );
        assert!(
            super::super::guard_polynomial::read(
                &fixture.cas.state,
                &inner,
                region.logical_id(),
                x.logical_id(),
                &mut budget
            )?
            .is_none()
        );
        Ok(())
    }

    /// ´test:unit:regional-contained-shared-diamond-expansions´
    #[test]
    fn regional_contained_shared_diamond_expansions() -> TestResult {
        let mut fixture = Fixture::new()?;
        let mut top = admit(
            &mut fixture.cas,
            Draft::Region(RegionDraft {
                header: reference(&fixture.header),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
        )?;
        let predicate = admit(
            &mut fixture.cas,
            Draft::Condition {
                header: reference(&fixture.header),
                scope: Vec::new(),
                kind: PredicateKind::Named("shared".into()),
                arguments: Vec::new(),
            },
        )?;
        for _ in 0..6 {
            let left = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardTrue {
                        base: reference(&top),
                        predicate: reference(&predicate),
                    },
                }),
            )?;
            let right = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::GuardFalse {
                        base: reference(&top),
                        predicate: reference(&predicate),
                    },
                }),
            )?;
            top = admit(
                &mut fixture.cas,
                Draft::Region(RegionDraft {
                    header: reference(&fixture.header),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Meet(vec![reference(&left), reference(&right)]),
                }),
            )?;
        }
        let mut expanded = Vec::new();
        let found = contained_with_expansion(
            &fixture.cas.state,
            top.logical_id(),
            fixture.real_space.logical_id(),
            &mut Budget::new(Limits::blind_cubic())?,
            |id| expanded.push(id),
        )?;
        assert!(!found);
        assert_eq!(expanded.len(), 19);
        let mut source_expanded = Vec::new();
        let source_found = at_source_with_expansion(
            &fixture.cas.state,
            &fixture.real_space,
            &top,
            &Cell::new(0),
            &mut |_, _, _, _| Ok(false),
            &mut Budget::new(Limits::blind_cubic())?,
            |id| source_expanded.push(id),
        )?;
        assert!(!source_found);
        assert_eq!(source_expanded.len(), 19);
        Ok(())
    }
}
