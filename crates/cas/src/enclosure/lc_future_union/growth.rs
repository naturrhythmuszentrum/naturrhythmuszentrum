// SPDX-License-Identifier: AGPL-3.0-only
//! A private, one-sided whole-ray growth premise for the future union.

use super::{AT, authenticated_ray_lines, faces::EndpointLine, faces::invalid};
use crate::budget::Budget;
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::enclosure::lc_future_fibre_map::relation::Conclusion;
use crate::enclosure::lc_future_ray::FutureRayRequest;
use crate::enclosure::lc_joint::Question;
use crate::graph::CheckedFutureRay;
use crate::pi_bounds::CheckedPiBounds;
use crate::{Cas, Fault, Handle, Rational};
use std::cmp::Ordering;

/// A checked outer image after one exact time; this is not a union receipt.
#[derive(Clone, Debug)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) struct PendingOuterTail {
    /// Child that owns the complete one-branch interval image.
    child: CheckedFutureRay,
    /// First time at which its interval covers a full turn.
    begin: PiAffine,
}

/// A checked lift of one sufficient child image into its original leaf cell.
/// The enclosing receipt still binds this cell to its independent root.
#[derive(Clone, Debug)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) struct PendingPhysicalTail {
    /// Outer tail whose image is lifted.
    tail: PendingOuterTail,
    /// Guarded original cell proved by the bridge.
    cell: Handle,
    /// Authenticated bridge judgment.
    bridge: Handle,
}

impl PendingPhysicalTail {
    /// Begin of the lifted sufficient tail.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn begin(&self) -> &PiAffine {
        self.tail.begin()
    }

    /// Guarded original cell on which lifting was checked.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn cell(&self) -> &Handle {
        &self.cell
    }

    /// Bridge whose authenticated direction supplies the Lift.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn bridge(&self) -> &Handle {
        &self.bridge
    }
}

/// Lift a complete one-branch outer tail through a checked bridge.
///
/// A Forward bridge cannot turn outer coverage into physical Full. The child
/// branch must be the sole branch whose connected image proved the tail.
///
/// # Errors
/// Refuses a premature tail, wrong child branch, changed leaf or missing Lift.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
#[expect(
    clippy::too_many_arguments,
    reason = "root, leaf, bridge and exact time are independent premises"
)]
pub(crate) fn check_physical_growth_tail(
    cas: &Cas,
    expected_question: &Question,
    expected_cell: Handle,
    bridge: Handle,
    branch: [u32; 2],
    tail: PendingOuterTail,
    root_start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PendingPhysicalTail, Fault> {
    budget.work(1, AT)?;
    check_tail_after_root(&tail, root_start, pi, budget)?;
    super::attachment::check_leaf_bridge(
        cas,
        expected_question,
        &expected_cell,
        &bridge,
        tail.child(),
        branch,
        Conclusion::Lifting,
        budget,
    )?;
    Ok(PendingPhysicalTail {
        tail,
        cell: expected_cell,
        bridge,
    })
}

impl PendingOuterTail {
    /// Borrow the checked child without granting original lifting.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn child(&self) -> &CheckedFutureRay {
        &self.child
    }

    /// Borrow the first proved outer-full time.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn begin(&self) -> &PiAffine {
        &self.begin
    }
}

/// Bind a checked sufficient tail to the independently requested original ray.
///
/// # Errors
/// Refuses a proposed sufficient start before the original question begins.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) fn check_tail_after_root(
    tail: &PendingOuterTail,
    root_start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(1, AT)?;
    if tail.begin.compare(root_start, pi, budget)? == Ordering::Less {
        return Err(invalid());
    }
    Ok(())
}

/// Check the first closed-endpoint growing-image law against a retained ray.
///
/// A single checked branch has affine extrema throughout its final ray. Its
/// connected interval covers the circular chart once its width reaches tau.
/// This grants only outer assurance; original lifting is checked separately.
///
/// # Errors
/// Refuses a changed child, a premature start, narrowing width or a width
/// below one turn at the proposed beginning.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) fn check_outer_growth_tail(
    cas: &Cas,
    expected: &FutureRayRequest,
    child: &CheckedFutureRay,
    begin: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PendingOuterTail, Fault> {
    budget.work(1, AT)?;
    let mut lines = authenticated_ray_lines(
        cas,
        std::slice::from_ref(expected),
        std::slice::from_ref(child),
        begin,
        pi,
        budget,
    )?;
    let pair = lines.pop().ok_or_else(invalid)?;
    check_outer_growth_tail_from_lines(expected, child, begin, &pair, pi, budget)
}

/// Consume endpoint lines already authenticated by the union inventory.
pub(crate) fn check_outer_growth_tail_from_lines(
    expected: &FutureRayRequest,
    child: &CheckedFutureRay,
    begin: &PiAffine,
    pair: &[EndpointLine; 2],
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PendingOuterTail, Fault> {
    check_one_branch(expected)?;
    check_closed_growth(pair, begin, pi, budget)?;
    Ok(PendingOuterTail {
        child: child.clone(),
        begin: begin.clone(),
    })
}

/// A hull from several branches need not fill the space between extrema.
const fn check_one_branch(expected: &FutureRayRequest) -> Result<(), Fault> {
    if expected.branches.len() != 1 {
        return Err(invalid());
    }
    Ok(())
}

/// Check a complete affine interval has nondecreasing width at least tau.
fn check_closed_growth(
    pair: &[EndpointLine; 2],
    begin: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(2, AT)?;
    let slope = pair[1].slope.sub(&pair[0].slope, budget)?;
    if slope.compare(&Rational::zero(), budget)? == Ordering::Less {
        return Err(invalid());
    }
    let lower = pair[0]
        .intercept
        .add(&begin.mul(&pair[0].slope, budget)?, budget)?;
    let upper = pair[1]
        .intercept
        .add(&begin.mul(&pair[1].slope, budget)?, budget)?;
    let width = upper.sub(&lower, budget)?;
    let tau = PiAffine {
        base: Rational::zero(),
        pi: Rational::from_ratio(2, 1, budget)?,
    };
    if width.compare(&tau, pi, budget)? == Ordering::Less {
        return Err(invalid());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::pi_bounds::PiBoundCertificate;

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    fn budget() -> Result<Budget, Fault> {
        Budget::new(Limits::blind_cubic())
    }

    fn pi(b: &mut Budget) -> Result<CheckedPiBounds, Fault> {
        PiBoundCertificate {
            version: 1,
            terms: [2, 1],
            sums: [
                Rational::from_ratio(74, 375, b)?,
                Rational::from_ratio(1, 239, b)?,
            ],
            lower: Rational::from_ratio(128, 41, b)?,
            upper: Rational::from_ratio(640, 203, b)?,
        }
        .check(b)
    }

    /// ´test:unit:lc-future-union-growing-outer-tail´
    #[test]
    fn closed_growth_needs_full_width_and_nonnegative_slope() -> TestResult {
        let pi = pi(&mut budget()?)?;
        let start = PiAffine::rational(Rational::zero());
        let lower = EndpointLine {
            intercept: PiAffine::rational(Rational::zero()),
            slope: Rational::zero(),
        };
        let upper = EndpointLine {
            intercept: PiAffine {
                base: Rational::zero(),
                pi: Rational::from_ratio(2, 1, &mut budget()?)?,
            },
            slope: Rational::one(),
        };
        check_closed_growth(&[lower.clone(), upper.clone()], &start, &pi, &mut budget()?)?;
        let short = EndpointLine {
            intercept: PiAffine::rational(Rational::one()),
            ..upper.clone()
        };
        assert!(check_closed_growth(&[lower.clone(), short], &start, &pi, &mut budget()?).is_err());
        let shrinking = EndpointLine {
            slope: Rational::from_ratio(-1, 1, &mut budget()?)?,
            ..upper
        };
        assert!(check_closed_growth(&[lower, shrinking], &start, &pi, &mut budget()?).is_err());
        Ok(())
    }

    /// ´test:unit:lc-future-union-growing-one-branch´
    #[test]
    fn growing_hull_needs_one_connected_branch() -> TestResult {
        let cas = Cas::new(Limits::blind_cubic())?;
        let mut request = crate::enclosure::lc_future_ray::future_ray_test_request(&cas)?;
        check_one_branch(&request)?;
        request.branches.push(request.branches[0].clone());
        check_one_branch(&request).expect_err("separate branches do not fill their hull");
        Ok(())
    }
}
