// SPDX-License-Identifier: AGPL-3.0-only
//! Private finite-window and whole-ray composition for one checked image.

use super::{
    AT, RayPieceInput, check_ray_piece, faces::PieceFaces, faces::copy_endpoint, faces::invalid,
    growth,
};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::graph::CheckedFutureRay;
use crate::pi_bounds::CheckedPiBounds;
use crate::{Cas, Fault};

/// Every canonical angular face is outer Full throughout one closed window.
#[derive(Clone, Debug)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) struct PendingOuterWindow {
    /// First checked original time.
    start: PiAffine,
    /// Last checked original time, included.
    end: PiAffine,
    /// Sole checked child whose interval supplies every retained face.
    child: CheckedFutureRay,
    /// Complete independent singleton and open-stratum replay.
    faces: PieceFaces,
}

impl PendingOuterWindow {
    /// Borrow the checked face transcript retained for later receipt replay.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn faces(&self) -> &PieceFaces {
        &self.faces
    }
}

/// Outer Full on every original time from the window start onward.
#[derive(Clone, Debug)]
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) struct PendingOuterFullRay {
    /// Checked closed finite prefix.
    window: PendingOuterWindow,
    /// Checked connected sufficient tail.
    tail: growth::PendingOuterTail,
}

impl PendingOuterFullRay {
    /// Beginning of the independently checked full ray.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn start(&self) -> &PiAffine {
        &self.window.start
    }

    /// Exact point where the closed window meets the tail.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "cited only by the pending union receipt owner")
    )]
    pub(crate) const fn join(&self) -> &PiAffine {
        self.tail.begin()
    }
}

/// Replay every finite time and angular face for one retained child image.
///
/// The result is pending because the independently expected child request is
/// not yet bound to the complete original branch and alias cover.
///
/// # Errors
/// Refuses a second child, nonpositive window or unresolved/uncovered face.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) fn check_outer_full_window(
    cas: &Cas,
    input: &RayPieceInput<'_>,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PendingOuterWindow, Fault> {
    budget.work(1, AT)?;
    if input.children.len() != 1 || input.expected.len() != 1 {
        return Err(invalid());
    }
    let faces = check_ray_piece(cas, input, pi, budget)?;
    check_all_faces_full(&faces, budget)?;
    Ok(PendingOuterWindow {
        start: copy_endpoint(input.start, budget)?,
        end: copy_endpoint(input.end, budget)?,
        child: input.children[0].clone(),
        faces,
    })
}

/// Reject missing time strata and any uncovered angular face.
pub(super) fn check_all_faces_full(faces: &PieceFaces, budget: &mut Budget) -> Result<(), Fault> {
    budget.work(1, AT)?;
    budget.check(BudgetKind::StagedVertices, faces.strata.len() as u64, AT)?;
    budget.work(faces.strata.len() as u64, AT)?;
    let statuses = faces.strata.iter().try_fold(0_u64, |sum, stratum| {
        sum.checked_add(
            stratum
                .as_ref()
                .map_or(0, |face| face.statuses.len() as u64),
        )
        .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
    })?;
    budget.work(statuses, AT)?;
    if faces.strata.is_empty()
        || faces.strata.iter().any(|stratum| {
            !stratum
                .as_ref()
                .is_some_and(|faces| !faces.statuses.is_empty() && faces.outer_full())
        })
    {
        return Err(invalid());
    }
    Ok(())
}

/// Join a checked closed window to the same child's sufficient outer tail.
///
/// # Errors
/// Refuses a changed original start, child or join point.
#[cfg_attr(
    not(test),
    expect(dead_code, reason = "cited only by the pending union receipt owner")
)]
pub(crate) fn check_outer_full_ray(
    window: PendingOuterWindow,
    tail: growth::PendingOuterTail,
    root_start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<PendingOuterFullRay, Fault> {
    check_window_tail_join(&window, &tail, root_start, pi, budget)?;
    Ok(PendingOuterFullRay { window, tail })
}

/// Validate a window/tail join without taking ownership of either premise.
pub(super) fn check_window_tail_join(
    window: &PendingOuterWindow,
    tail: &growth::PendingOuterTail,
    root_start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    check_join_times(&window.start, &window.end, tail, root_start, pi, budget)?;
    if window.child.handle() != tail.child().handle() {
        return Err(invalid());
    }
    Ok(())
}

/// Check the common closed-window and sufficient-tail time boundary.
pub(super) fn check_join_times(
    start: &PiAffine,
    end: &PiAffine,
    tail: &growth::PendingOuterTail,
    root_start: &PiAffine,
    pi: &CheckedPiBounds,
    budget: &mut Budget,
) -> Result<(), Fault> {
    budget.work(4, AT)?;
    if start != root_start || end != tail.begin() {
        return Err(invalid());
    }
    growth::check_tail_after_root(tail, root_start, pi, budget)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::enclosure::lc_future_union::faces::{FaceStatus, Faces};
    use crate::{FaultKind, InvalidCode};

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    /// ´test:unit:lc-future-union-all-time-angular-faces´
    #[test]
    fn full_window_requires_every_checked_face() -> TestResult {
        let full = Faces {
            statuses: vec![FaceStatus::Outer],
            gaps: Vec::new(),
        };
        let mut piece = PieceFaces {
            strata: vec![Some(full.clone()), Some(full.clone()), Some(full)],
            singleton_gaps: Vec::new(),
            open_gaps: Vec::new(),
        };
        let mut budget = Budget::new(Limits::blind_cubic())?;
        check_all_faces_full(&piece, &mut budget)?;
        assert_eq!(budget.usage().work, 7);
        let mut one_below = Limits::blind_cubic();
        one_below.work = 6;
        assert!(
            check_all_faces_full(&piece, &mut Budget::new(one_below)?).is_err_and(
                |fault| matches!(
                    fault.kind,
                    FaultKind::Exhausted {
                        budget: BudgetKind::Work,
                        ..
                    }
                )
            )
        );
        piece.strata[1] = None;
        assert!(check_all_faces_full(&piece, &mut budget).is_err_and(
            |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        ));
        piece.strata[1] = Some(Faces {
            statuses: vec![FaceStatus::Gap],
            gaps: Vec::new(),
        });
        assert!(check_all_faces_full(&piece, &mut budget).is_err_and(
            |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        ));
        piece.strata[1] = Some(Faces {
            statuses: Vec::new(),
            gaps: Vec::new(),
        });
        assert!(check_all_faces_full(&piece, &mut budget).is_err_and(
            |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        ));
        piece.strata.clear();
        assert!(check_all_faces_full(&piece, &mut budget).is_err_and(
            |fault| fault.kind == FaultKind::Invalid(InvalidCode::UnsupportedCertificate)
        ));
        Ok(())
    }
}
