// SPDX-License-Identifier: AGPL-3.0-only
//! Finite phase candidate search joined to every original chart row.

use std::{mem::size_of, rc::Rc};

use nrz_cas::{
    CheckedPhaseChart, FaultKind, InvalidCode, Location,
    limits::{Budget, BudgetKind},
    proof::VerifiedWitness,
};
use nrz_scalar::{
    ArithmeticContext, KernelBudget, PhaseCandidate, PhaseChartProgram, PhaseFailure, PhaseRow,
    PhaseSearch, PiBudget, PiLimits, Scalar,
};

use super::{
    CheckedPhaseEndpointPair, CheckedPhaseMeaning, CheckedPhaseNativeRow,
    CheckedPhasePreparationAuthority, CheckedPhaseSupport, PhaseCorrespondenceError,
    PhaseNativeRequest,
};

/// Caller-ledger location of bounded phase preparation.
const AT: Location = Location::new("bindings checked phase preparation");

/// One original chart and every required closure corner.
#[derive(Debug)]
pub struct PhasePreparationRow<P: Scalar> {
    /// Checked original sign chart and its proof roots.
    pub chart: CheckedPhaseChart,
    /// Original source association and declared conditional rectangle.
    pub support: Rc<CheckedPhaseSupport>,
    /// Frozen scalar ratio recipe and numerical guards.
    pub schedule: PhaseRow<P>,
    /// One point corner, or all four rectangle corners in fixed order.
    pub corners: Vec<CheckedPhaseEndpointPair<P>>,
    /// Additional proved axis or denominator sign, when required.
    pub row_sign: Option<VerifiedWitness>,
}

/// Bounded search policy and complete original chart inventory.
#[derive(Debug)]
pub struct PhasePreparationRequest<'a, P: Scalar> {
    /// Strictly decreasing positive Pi goals.
    pub goals: &'a [P],
    /// Maximum inclusive polynomial degree.
    pub max_degree: usize,
    /// Explicit Pi provider resource limits.
    pub pi_limits: PiLimits,
    /// Original chart rows and their required corners.
    pub rows: Vec<PhasePreparationRow<P>>,
}

/// Accepted numerical material and independent checked results for each row.
#[derive(Debug)]
pub struct CheckedPhasePreparation<P: Scalar> {
    /// Retained original physical and mathematical authority.
    authority: Rc<CheckedPhasePreparationAuthority>,
    /// Accepted finite Pi and coefficient material.
    candidate: PhaseCandidate<P>,
    /// Original ordered chart and conditional corner inventory.
    rows: Vec<PhasePreparationRow<P>>,
    /// Independent exact native results for required corners.
    checked: Vec<Vec<CheckedPhaseNativeRow>>,
    /// Frozen arithmetic environment revision.
    arithmetic_revision: u32,
}

impl<P: Scalar> CheckedPhasePreparation<P> {
    /// Search finite candidates and authenticate every required row and corner.
    ///
    /// Wrapper Work prepays 1 + 3*S + Q for row/corner inspection and
    /// 3*S + Q for each considered candidate (S rows, Q corners).
    /// The scalar search and Pi children transfer actual cumulative Work to
    /// the same caller ledger, including failed attempts. CAS native checks
    /// retain their own reached exact Work there.
    ///
    /// # Errors
    /// Refuses unsupported geometry, foreign chart, failed exact checker,
    /// exhausted child resources or a target with no accepted candidate.
    #[expect(
        clippy::too_many_lines,
        reason = "the finite search and checked row joins form one preparation transaction"
    )]
    pub fn new(
        authority: Rc<CheckedPhasePreparationAuthority>,
        request: PhasePreparationRequest<'_, P>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let requested_rows =
            u64::try_from(request.rows.len()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.work(
            1_u64
                .checked_add(
                    requested_rows
                        .checked_mul(3)
                        .ok_or(PhaseCorrespondenceError::Source)?,
                )
                .ok_or(PhaseCorrespondenceError::Source)?,
            AT,
        )?;
        let (candidate, rows, checked) = authority.with_cas(|cas| {
            let PhasePreparationRequest {
                goals,
                max_degree,
                pi_limits,
                rows,
            } = request;
            if rows.len() != authority.cover().charts().len()
                || rows.is_empty()
                || rows.iter().any(|row| {
                    let bounds = row.support.bounds();
                    let point = bounds
                        .iter()
                        .all(|coordinate| coordinate[0] == coordinate[1]);
                    row.corners.len() != if point { 1 } else { 4 }
                })
            {
                return Err(PhaseCorrespondenceError::Source);
            }
            let row_count =
                u64::try_from(rows.len()).map_err(|_| PhaseCorrespondenceError::Source)?;
            let corner_count = rows
                .iter()
                .try_fold(0_u64, |sum, row| {
                    sum.checked_add(u64::try_from(row.corners.len()).ok()?)
                })
                .ok_or(PhaseCorrespondenceError::Source)?;
            budget.work(corner_count, AT)?;
            let per_candidate = row_count
                .checked_mul(3)
                .and_then(|n| n.checked_add(corner_count))
                .ok_or(PhaseCorrespondenceError::Source)?;
            let minimum_bytes = size_of::<Self>()
                .checked_add(
                    rows.len()
                        .checked_mul(size_of::<PhasePreparationRow<P>>())
                        .ok_or(PhaseCorrespondenceError::Source)?,
                )
                .and_then(|n| {
                    n.checked_add(
                        rows.len()
                            .checked_mul(size_of::<Vec<CheckedPhaseNativeRow>>())?,
                    )
                })
                .and_then(|n| {
                    n.checked_add(
                        usize::try_from(corner_count)
                            .ok()?
                            .checked_mul(size_of::<CheckedPhaseEndpointPair<P>>())?,
                    )
                })
                .and_then(|n| {
                    n.checked_add(
                        usize::try_from(corner_count)
                            .ok()?
                            .checked_mul(size_of::<CheckedPhaseNativeRow>())?,
                    )
                })
                .ok_or(PhaseCorrespondenceError::Source)?;
            let minimum_bytes =
                u64::try_from(minimum_bytes).map_err(|_| PhaseCorrespondenceError::Source)?;
            budget.check(BudgetKind::StagedPayloadBytes, minimum_bytes, AT)?;
            budget.check(BudgetKind::OutputBytes, minimum_bytes, AT)?;
            for (index, row) in rows.iter().enumerate() {
                authority.check_chart_join(index)?;
                let expected = authority
                    .cover()
                    .charts()
                    .get(index)
                    .ok_or(PhaseCorrespondenceError::Source)?;
                if row.chart.chart() != expected.chart()
                    || row.support.chart() != index
                    || !Rc::ptr_eq(row.support.authority(), &authority)
                    || row.corners.iter().enumerate().any(|(ordinal, corner)| {
                        corner.corner() != ordinal || !Rc::ptr_eq(corner.support(), &row.support)
                    })
                {
                    return Err(PhaseCorrespondenceError::Source);
                }
                row.chart.check_expected(
                    cas,
                    authority.input().meaning().correspondence().source(),
                    expected.context(),
                    expected.chart(),
                    budget,
                )?;
            }
            let limit = budget.limits().work.saturating_sub(budget.usage().work);
            let mut scalar = KernelBudget::new(limit);
            let search_result = PhaseSearch::new(
                goals,
                max_degree,
                rows.len(),
                pi_limits,
                size_of::<PhaseCandidate<P>>(),
                &mut scalar,
            );
            budget.work(scalar.usage().work, AT)?;
            let mut search = search_result?;
            loop {
                let limit = budget.limits().work.saturating_sub(budget.usage().work);
                let mut scalar = KernelBudget::new(limit);
                let attempted = search.next(context, &mut scalar);
                budget.work(scalar.usage().work, AT)?;
                let Some(candidate) = attempted? else {
                    return Err(PhaseFailure::Target.into());
                };
                budget.work(per_candidate, AT)?;
                let mut checked = Vec::new();
                checked
                    .try_reserve_exact(rows.len())
                    .map_err(|_| PhaseCorrespondenceError::Source)?;
                let mut rejected = false;
                for row in &rows {
                    let mut pi_limits = pi_limits;
                    pi_limits.work = pi_limits
                        .work
                        .min(budget.limits().work.saturating_sub(budget.usage().work));
                    let mut pi_budget = PiBudget::new(pi_limits);
                    let program_result = PhaseChartProgram::new(
                        &row.schedule,
                        candidate.coefficients(),
                        candidate.pi(),
                        context,
                        &mut pi_budget,
                    );
                    budget.work(pi_budget.usage().work, AT)?;
                    let program = match program_result {
                        Ok(program) => program,
                        Err(PhaseFailure::Target) => {
                            rejected = true;
                            break;
                        }
                        Err(error) => return Err(error.into()),
                    };
                    let mut native = Vec::new();
                    native
                        .try_reserve_exact(row.corners.len())
                        .map_err(|_| PhaseCorrespondenceError::Source)?;
                    for corner in &row.corners {
                        let mut pi_limits = pi_limits;
                        pi_limits.work = pi_limits
                            .work
                            .min(budget.limits().work.saturating_sub(budget.usage().work));
                        let mut pi_budget = PiBudget::new(pi_limits);
                        let result = authority.input().meaning().authenticate_native(
                            cas,
                            PhaseNativeRequest {
                                chart: &row.chart,
                                program: &program,
                                pi: candidate.pi(),
                                a: corner.native()[0],
                                b: corner.native()[1],
                                row_sign: row.row_sign.as_ref(),
                                arithmetic: context,
                            },
                            &mut pi_budget,
                            budget,
                        );
                        budget.work(pi_budget.usage().work, AT)?;
                        match result {
                            Ok(value) => native.push(value),
                            Err(error) if candidate_refused(&error) => {
                                rejected = true;
                                break;
                            }
                            Err(error) => return Err(error),
                        }
                    }
                    if rejected {
                        break;
                    }
                    checked.push(native);
                }
                if !rejected {
                    let bytes = retained_bytes(&rows, &checked)?;
                    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
                    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
                    return Ok((candidate, rows, checked));
                }
            }
        })?;
        Ok(Self {
            authority,
            candidate,
            rows,
            checked,
            arithmetic_revision: context.revision(),
        })
    }

    /// Check exact original authority and all ordered support associations.
    ///
    /// Wrapper Work is 1 + 2*S + Q for S rows and Q corners.
    ///
    /// # Errors
    /// Refuses another member, environment or reached cumulative limit.
    pub fn check_expected(
        &self,
        authority: &Rc<CheckedPhasePreparationAuthority>,
        meaning: &CheckedPhaseMeaning,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        let rows = u64::try_from(self.rows.len()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.work(
            1_u64
                .checked_add(
                    rows.checked_mul(2)
                        .ok_or(PhaseCorrespondenceError::Source)?,
                )
                .ok_or(PhaseCorrespondenceError::Source)?,
            AT,
        )?;
        let corners = self
            .rows
            .iter()
            .try_fold(0_u64, |sum, row| {
                sum.checked_add(u64::try_from(row.corners.len()).ok()?)
            })
            .ok_or(PhaseCorrespondenceError::Source)?;
        budget.work(corners, AT)?;
        if !Rc::ptr_eq(&self.authority, authority) || self.arithmetic_revision != context.revision()
        {
            return Err(PhaseCorrespondenceError::Source);
        }
        authority.check_expected(meaning, budget)?;
        for row in &self.rows {
            row.support.check_expected(authority, budget)?;
            for corner in &row.corners {
                corner.check_expected(authority, &row.support, corner.corner(), budget)?;
            }
        }
        Ok(())
    }

    /// Actual inline owner and retained row/corner vector storage.
    #[must_use]
    pub fn direct_bytes(&self) -> u64 {
        retained_bytes(&self.rows, &self.checked).unwrap_or(u64::MAX)
    }

    /// Original checked statement and complete cover.
    #[must_use]
    pub const fn authority(&self) -> &Rc<CheckedPhasePreparationAuthority> {
        &self.authority
    }

    /// Accepted Pi theorem, degree and signed coefficient imports.
    #[must_use]
    pub const fn candidate(&self) -> &PhaseCandidate<P> {
        &self.candidate
    }

    /// Ordered original chart and corner inventory.
    #[must_use]
    pub fn rows(&self) -> &[PhasePreparationRow<P>] {
        &self.rows
    }

    /// Whether any row still requires a live numerical publication.
    #[must_use]
    pub fn is_conditional(&self) -> bool {
        self.rows.iter().any(|row| row.support.is_conditional())
    }

    /// Exact checked native result for each required corner.
    #[must_use]
    pub fn checked(&self) -> &[Vec<CheckedPhaseNativeRow>] {
        &self.checked
    }

    /// Frozen arithmetic environment revision.
    #[must_use]
    pub const fn arithmetic_revision(&self) -> u32 {
        self.arithmetic_revision
    }
}

/// A native or exact width can refuse one candidate while a later one fits.
///
/// Treating the exact mismatch as a candidate refusal admits nothing: the
/// finite search still ends in an accepted exact check or a target refusal.
const fn candidate_refused(error: &PhaseCorrespondenceError) -> bool {
    match error {
        PhaseCorrespondenceError::Native(PhaseFailure::Target) => true,
        PhaseCorrespondenceError::Algebra(fault) => matches!(
            fault.kind,
            FaultKind::Invalid(InvalidCode::EndpointMismatch)
        ),
        _ => false,
    }
}

/// Retained direct storage, separated from request-derived Work.
fn retained_bytes<P: Scalar>(
    rows: &Vec<PhasePreparationRow<P>>,
    checked: &Vec<Vec<CheckedPhaseNativeRow>>,
) -> Result<u64, PhaseCorrespondenceError> {
    let count = size_of::<CheckedPhasePreparation<P>>()
        .checked_add(
            rows.capacity()
                .checked_mul(size_of::<PhasePreparationRow<P>>())
                .ok_or(PhaseCorrespondenceError::Source)?,
        )
        .and_then(|n| {
            n.checked_add(
                checked
                    .capacity()
                    .checked_mul(size_of::<Vec<CheckedPhaseNativeRow>>())?,
            )
        })
        .ok_or(PhaseCorrespondenceError::Source)?;
    let count = rows
        .iter()
        .try_fold(count, |total, row| {
            total.checked_add(
                row.corners
                    .capacity()
                    .checked_mul(size_of::<CheckedPhaseEndpointPair<P>>())?,
            )
        })
        .ok_or(PhaseCorrespondenceError::Source)?;
    let count = checked
        .iter()
        .try_fold(count, |total, row| {
            total.checked_add(
                row.capacity()
                    .checked_mul(size_of::<CheckedPhaseNativeRow>())?,
            )
        })
        .ok_or(PhaseCorrespondenceError::Source)?;
    u64::try_from(count).map_err(|_| PhaseCorrespondenceError::Source)
}
