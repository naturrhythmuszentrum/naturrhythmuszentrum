// SPDX-License-Identifier: AGPL-3.0-only
//! Original trigonometric correspondence before general native admission.

use super::{Binding, NativeLaw, RetainedSincos, RetainedSincosError};
use crate::loan::LoanError;
use nrz_bindings::readings::algebra::Location;
use nrz_bindings::{Budget, CheckedExpression, Descriptor, TrigBuiltin};
use std::rc::Rc;

/// Fixed wrapper Work for matching the retained use and original occurrence.
const AT: Location = Location::new("masked sine cosine original correspondence");

/// One checked original operation, sealed to a particular funded native use.
#[derive(Debug)]
pub struct PreparedSincosOperation {
    /// The very checked original used to prepare the lowerings.
    original: Rc<CheckedExpression>,
    /// Owner/use and native schedule identity of that original.
    binding: Binding,
}

impl PreparedSincosOperation {
    /// Check both built-in lowerings through bindings before native admission.
    ///
    /// A single requested output still uses the shared sine/cosine reduction, so
    /// both original lowerings are reauthenticated here.
    /// # Errors
    /// Refuses a substituted original, graph, kind, context or funded use and
    /// keeps the bindings child's reached Work on the caller ledger.
    pub fn new(
        law: &RetainedSincos,
        original: Rc<CheckedExpression>,
        budget: &mut Budget,
    ) -> Result<Self, RetainedSincosError> {
        budget.work(1, AT)?;
        let frozen = law.frozen()?;
        let prepared_original = match &frozen.native {
            NativeLaw::Binary32(native) => native.original_argument(),
            NativeLaw::Binary64(native) => native.original_argument(),
        };
        if !Rc::ptr_eq(&original, prepared_original) {
            return Err(LoanError::TargetMismatch.into());
        }
        let (sine, cosine) = match &frozen.native {
            NativeLaw::Binary32(native) => native.originals(),
            NativeLaw::Binary64(native) => native.originals(),
        };
        let owner = frozen.native.graph().as_ref();
        let ratio = Descriptor::ratio();
        sine.check_expected(owner, TrigBuiltin::Sine, &original, &ratio, budget)?;
        cosine.check_expected(owner, TrigBuiltin::Cosine, &original, &ratio, budget)?;
        Ok(Self {
            original,
            binding: Binding::of(law)?,
        })
    }

    /// Recheck the sealed use and original without constructing another expression.
    /// # Errors
    /// Refuses an exchanged funded use or original occurrence before allocation.
    #[cfg_attr(
        not(test),
        expect(dead_code, reason = "general admission authenticates this seal")
    )]
    pub(in crate::loan) fn authenticate(
        &self,
        law: &RetainedSincos,
        budget: &mut Budget,
    ) -> Result<(), LoanError> {
        budget.work(1, AT)?;
        let frozen = law.frozen()?;
        let expected = match &frozen.native {
            NativeLaw::Binary32(native) => native.original_argument(),
            NativeLaw::Binary64(native) => native.original_argument(),
        };
        if self.binding != Binding::of(law)? || !Rc::ptr_eq(&self.original, expected) {
            return Err(LoanError::TargetMismatch);
        }
        Ok(())
    }

    /// Original checked source occurrence for a mapped input comparison.
    #[must_use]
    pub const fn original(&self) -> &Rc<CheckedExpression> {
        &self.original
    }
}
