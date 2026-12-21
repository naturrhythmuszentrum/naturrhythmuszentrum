// SPDX-License-Identifier: AGPL-3.0-only
//! Original trigonometric correspondence before general native admission.

use super::{Binding, NativeLaw, RetainedSincos, RetainedSincosError};
use crate::loan::LoanError;
use nrz_bindings::readings::algebra::Location;
use nrz_bindings::{
    Budget, CheckedExpression, CheckedSincosInterval, CheckedSincosNamedPoint, Descriptor,
    ManagedInventory, ManagedRole, ManagedSymbol, NamedPointRole, TrigBuiltin,
};
use nrz_scalar::{ArithmeticContext, Enclosure};
use std::rc::Rc;

/// Fixed wrapper Work for matching the retained use and original occurrence.
const AT: Location = Location::new("masked sine cosine original correspondence");

/// Preparation-imported native enclosures of the declared exact endpoints.
#[derive(Clone, Copy, Debug)]
pub enum SincosEndpointPair {
    /// Ordered lower and upper binary32 imports.
    Binary32([Enclosure<f32>; 2]),
    /// Ordered lower and upper binary64 imports.
    Binary64([Enclosure<f64>; 2]),
}

/// One checked original operation, sealed to a particular funded native use.
#[derive(Debug)]
pub struct PreparedSincosOperation {
    /// The very checked original used to prepare the lowerings.
    original: Rc<CheckedExpression>,
    /// Owner/use and native schedule identity of that original.
    binding: Binding,
    /// One shared receiving declaration for the singleton published route.
    named_point: Option<Rc<CheckedSincosNamedPoint>>,
    /// Conditional closed interval over the same named source, exclusive with a singleton.
    interval: Option<Rc<CheckedSincosInterval>>,
    /// Checked outward imports retained beside the interval identity.
    endpoints: Option<SincosEndpointPair>,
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
            named_point: None,
            interval: None,
            endpoints: None,
        })
    }

    /// Attach the exact named-point receiver to this already checked operation.
    /// # Errors
    /// Refuses a foreign source map, original or requested function order.
    pub fn with_named_point(
        mut self,
        law: &RetainedSincos,
        point: Rc<CheckedSincosNamedPoint>,
    ) -> Result<Self, LoanError> {
        if self.interval.is_some() {
            return Err(LoanError::UnsupportedContract);
        }
        self.check_point(law, &point)?;
        self.named_point = Some(point);
        Ok(self)
    }

    /// Attach one checked interval and authenticate it within the frozen law support.
    /// # Errors
    /// Refuses a foreign source, operation, declared support or exact resources.
    pub fn with_interval(
        mut self,
        law: &RetainedSincos,
        interval: Rc<CheckedSincosInterval>,
        endpoints: SincosEndpointPair,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Self, RetainedSincosError> {
        if self.named_point.is_some() {
            return Err(LoanError::UnsupportedContract.into());
        }
        self.check_point(law, interval.point())?;
        let nrz_bindings::NamedPointSupport::DeclaredInterval {
            lower,
            upper,
            lower_closed: true,
            upper_closed: true,
        } = interval.support()
        else {
            return Err(LoanError::TargetMismatch.into());
        };
        let frozen = law.frozen()?;
        match &frozen.native {
            NativeLaw::Binary32(native) => {
                native.check_declared_interval(&frozen.support, lower, upper, budget)?;
                let SincosEndpointPair::Binary32([left, right]) = endpoints else {
                    return Err(LoanError::TargetMismatch.into());
                };
                native.check_endpoint_import(lower, left, context, budget)?;
                native.check_endpoint_import(upper, right, context, budget)?;
            }
            NativeLaw::Binary64(native) => {
                native.check_declared_interval(&frozen.support, lower, upper, budget)?;
                let SincosEndpointPair::Binary64([left, right]) = endpoints else {
                    return Err(LoanError::TargetMismatch.into());
                };
                native.check_endpoint_import(lower, left, context, budget)?;
                native.check_endpoint_import(upper, right, context, budget)?;
            }
        }
        self.interval = Some(interval);
        self.endpoints = Some(endpoints);
        Ok(self)
    }

    /// Common pointer, original and function-order authentication of one receiver.
    fn check_point(
        &self,
        law: &RetainedSincos,
        point: &CheckedSincosNamedPoint,
    ) -> Result<(), LoanError> {
        let frozen = law.frozen()?;
        let matches = match &frozen.native {
            NativeLaw::Binary32(native) => native.matches_named_point(point),
            NativeLaw::Binary64(native) => native.matches_named_point(point),
        };
        let (targets, sine, cosine) = match &frozen.native {
            NativeLaw::Binary32(native) => {
                let (sine, cosine) = native.originals();
                (
                    native
                        .program()
                        .component_targets()
                        .map(|(s, c)| (s.is_some(), c.is_some())),
                    sine,
                    cosine,
                )
            }
            NativeLaw::Binary64(native) => {
                let (sine, cosine) = native.originals();
                (
                    native
                        .program()
                        .component_targets()
                        .map(|(s, c)| (s.is_some(), c.is_some())),
                    sine,
                    cosine,
                )
            }
        };
        let expected = match targets {
            Some((true, true)) => {
                point.functions().len() == 2
                    && Rc::ptr_eq(&point.functions()[0], sine)
                    && Rc::ptr_eq(&point.functions()[1], cosine)
            }
            Some((true, false)) => {
                point.functions().len() == 1 && Rc::ptr_eq(&point.functions()[0], sine)
            }
            Some((false, true)) => {
                point.functions().len() == 1 && Rc::ptr_eq(&point.functions()[0], cosine)
            }
            _ => false,
        };
        if !matches || !expected || !Rc::ptr_eq(point.original(), &self.original) {
            return Err(LoanError::TargetMismatch);
        }
        Ok(())
    }

    /// Named singleton declaration, if this operation carries one.
    pub(in crate::loan) const fn named_point(&self) -> Option<&Rc<CheckedSincosNamedPoint>> {
        self.named_point.as_ref()
    }

    /// Conditional interval declaration, when this operation carries one.
    pub(in crate::loan) const fn interval(&self) -> Option<&Rc<CheckedSincosInterval>> {
        self.interval.as_ref()
    }

    /// Authenticated endpoint imports of the same conditional declaration.
    pub(in crate::loan) const fn endpoints(&self) -> Option<SincosEndpointPair> {
        self.endpoints
    }

    /// Authenticate all endpoint and nominal role selections before planning.
    /// # Errors
    /// Refuses a substituted output channel or a missing original role attachment.
    pub(in crate::loan) fn authenticate_named_point(
        &self,
        inventory: &ManagedInventory,
        selected: &[ManagedSymbol],
        budget: &mut Budget,
    ) -> Result<(), LoanError> {
        let point = self
            .named_point
            .as_deref()
            .or_else(|| self.interval.as_ref().map(|interval| interval.point()));
        let Some(point) = point else {
            return Ok(());
        };
        let visits = point
            .functions()
            .len()
            .checked_mul(3)
            .ok_or(LoanError::CountOverflow)?;
        budget.work(
            u64::try_from(visits).map_err(|_| LoanError::CountOverflow)?,
            AT,
        )?;
        if point.entries() != [(0, 0)]
            || point.outputs().len() != selected.len()
            || inventory.channels().len() != selected.len()
        {
            return Err(LoanError::LayoutMismatch);
        }
        for (index, ((expected, actual), channel)) in point
            .outputs()
            .iter()
            .zip(selected)
            .zip(inventory.channels())
            .enumerate()
        {
            let ManagedSymbol::Quantity(actual) = actual else {
                return Err(LoanError::TargetMismatch);
            };
            let target = actual
                .named_point_target()
                .ok_or(LoanError::TargetMismatch)?;
            let role = match index % 5 {
                0 => (NamedPointRole::Center, ManagedRole::Value),
                1 => (NamedPointRole::Total, ManagedRole::DeterministicBound),
                2 => (NamedPointRole::Error, ManagedRole::NumericalError),
                3 => (NamedPointRole::Lower, ManagedRole::Value),
                _ => (NamedPointRole::Upper, ManagedRole::Value),
            };
            if expected.node() != actual.node()
                || !expected.shares_graph(actual)
                || !self.interval.as_ref().map_or_else(
                    || target.same_origin(point),
                    |interval| target.same_interval_origin(interval),
                )
                || target.role() != role.0
                || target.function() != index / 5
                || target.entries() != [(0, 0)]
                || channel.role() != role.1
            {
                return Err(LoanError::TargetMismatch);
            }
        }
        Ok(())
    }

    /// Recheck the sealed use and original without constructing another expression.
    /// # Errors
    /// Refuses an exchanged funded use or original occurrence before allocation.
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
