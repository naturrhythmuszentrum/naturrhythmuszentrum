// SPDX-License-Identifier: AGPL-3.0-only
//! Complete immutable point identities and continuation slots precede every execution.

use super::{
    AT, CurrentRoute, LcDrivenContinuations, LcDrivenError, LcDrivenInventory, LcDrivenLimits,
    LcDrivenPoint, Row,
};
use crate::{
    AxisPhasePlan, AxisPhaseValueDeclaration, Heap, HeapError, LcImpedancePublication,
    LcSpectralBatch, PhasorSolvePublication, PhasorSolvePublicationDeclaration,
};
use nrz_bindings::{
    AxisPhaseImpedance, Budget,
    readings::algebra::{decision::RationalEnclosure, limits::BudgetKind},
};
use nrz_scalar::{ArithmeticContext, Scalar};

impl<P: Scalar + 'static> LcDrivenPoint<P> {
    /// Add one selected angle group to a checked fixed or declared phase case.
    /// # Errors
    /// Refuses a substituted original case before any numerical attempt.
    pub fn with_phase_value(
        mut self,
        value: AxisPhaseValueDeclaration<P>,
        budget: &mut Budget,
    ) -> Result<Self, LcDrivenError> {
        budget.work(1, AT)?;
        if self
            .phase
            .as_ref()
            .is_none_or(|phase| !phase.case().same_question(value.plan().case()))
        {
            return Err(LcDrivenError::Identity);
        }
        self.phase_value = Some(value);
        Ok(self)
    }
    /// Admit one original equation, sign question, certificate and complete current slot.
    /// # Errors
    /// Refuses mismatched exact impedance/phase targets or exhausted caller resources.
    pub fn new(
        point: u64,
        current: PhasorSolvePublication<P>,
        phase: AxisPhasePlan<P>,
        enclosure: RationalEnclosure,
        budget: &mut Budget,
    ) -> Result<Self, LcDrivenError> {
        let impedance = AxisPhaseImpedance::new(
            phase.case().clone(),
            current.solve().definition().clone(),
            budget,
        )
        .map_err(|cause| {
            LcDrivenError::Decision(Box::new(crate::LiveDecisionError::Admission(Box::new(
                cause,
            ))))
        })?;
        Ok(Self {
            point,
            current: Some(CurrentRoute::Attached(current)),
            phase: Some(phase),
            phase_value: None,
            impedance: Some(impedance),
            enclosure: Some(enclosure),
        })
    }

    /// Keep a point in the same finite table without a driven declaration.
    /// # Errors
    /// Refuses spent caller Work before retaining this point identity.
    pub fn autonomous(point: u64, budget: &mut Budget) -> Result<Self, LcDrivenError> {
        budget.work(1, AT)?;
        Ok(Self {
            point,
            current: None,
            phase: None,
            phase_value: None,
            impedance: None,
            enclosure: None,
        })
    }

    /// Complete predeclared current inventory remains inspectable even at zero or undecided.
    #[must_use]
    pub const fn current_publication(&self) -> Option<&PhasorSolvePublication<P>> {
        match &self.current {
            Some(CurrentRoute::Attached(current)) => Some(current),
            Some(CurrentRoute::Declared { .. }) | None => None,
        }
    }

    /// Admit a complete original impedance and current declaration before either output exists.
    /// # Errors
    /// Refuses a substituted producer or sign question and exhausted caller resources.
    pub fn declared(
        point: u64,
        impedance: LcImpedancePublication<P>,
        current: PhasorSolvePublicationDeclaration<P>,
        phase: AxisPhasePlan<P>,
        enclosure: RationalEnclosure,
        budget: &mut Budget,
    ) -> Result<Self, LcDrivenError> {
        Self::declared_with_phase(point, impedance, current, phase, None, enclosure, budget)
    }

    /// Admit a selected phase group alongside the current output before execution.
    /// # Errors
    /// Refuses a foreign phase case or exhausted caller resources.
    pub fn declared_with_phase(
        point: u64,
        impedance: LcImpedancePublication<P>,
        current: PhasorSolvePublicationDeclaration<P>,
        phase: AxisPhasePlan<P>,
        phase_value: Option<AxisPhaseValueDeclaration<P>>,
        enclosure: RationalEnclosure,
        budget: &mut Budget,
    ) -> Result<Self, LcDrivenError> {
        budget.work(1, AT)?;
        if !current.solve().impedance().shares_allocation(&impedance)
            || !phase
                .case()
                .shares_allocation(impedance.definition().impedance().case())
        {
            return Err(LcDrivenError::Identity);
        }
        if phase_value
            .as_ref()
            .is_some_and(|value| !value.plan().case().same_question(phase.case()))
        {
            return Err(LcDrivenError::Identity);
        }
        let association = impedance.definition().impedance().clone();
        Ok(Self {
            point,
            current: Some(CurrentRoute::Declared { impedance, current }),
            phase: Some(phase),
            phase_value,
            impedance: Some(association),
            enclosure: Some(enclosure),
        })
    }
}

impl<P: Scalar + 'static> LcDrivenContinuations<P> {
    /// Attach finite later strata to an unattempted autonomous owner in the same heap.
    ///
    /// Point order and identities must exactly match. Each point declares one sign attempt
    /// and the named unresolved continuation; there is no implicit retry capacity.
    /// The point and table-byte limits bound only this new table, not shared child owners.
    /// # Errors
    /// Refuses used/foreign invariant owners, mismatched rows, stale inputs and capacities.
    pub fn prepare(
        invariants: LcSpectralBatch<P>,
        points: Vec<LcDrivenPoint<P>>,
        heap: &Heap,
        context: &ArithmeticContext,
        limits: LcDrivenLimits,
        budget: &mut Budget,
    ) -> Result<Self, LcDrivenError> {
        invariants.check_owner(heap, context)?;
        if invariants.attempted
            || points.len() > limits.points
            || points.len() != invariants.rows.len()
        {
            return Err(LcDrivenError::Identity);
        }
        let logical = bytes::<P>(points.len())?;
        if logical > limits.table_bytes {
            return Err(HeapError::Capacity.into());
        }
        admit(logical, budget)?;
        let mut rows = Vec::new();
        rows.try_reserve_exact(points.len())
            .map_err(|_| HeapError::Capacity)?;
        let observed = bytes::<P>(rows.capacity())?;
        if observed > limits.table_bytes {
            return Err(HeapError::Capacity.into());
        }
        admit(observed, budget)?;
        for (index, (point, expected)) in
            points.into_iter().zip(invariants.point_keys()).enumerate()
        {
            budget.work(1, AT)?;
            if point.point != expected {
                return Err(LcDrivenError::Identity);
            }
            match &point.current {
                Some(CurrentRoute::Attached(current)) => {
                    for operand in current.solve().operands() {
                        for reading in std::iter::once(operand.whole()).chain(operand.copies()) {
                            heap.validate_reading(reading)
                                .map_err(crate::PhasorError::from)?;
                        }
                    }
                }
                Some(CurrentRoute::Declared { impedance, current }) => {
                    if !impedance.spectrum().shares_allocation(
                        invariants.spectrum(index).ok_or(LcDrivenError::Identity)?,
                    ) || !current.solve().impedance().shares_allocation(impedance)
                    {
                        return Err(LcDrivenError::Identity);
                    }
                    impedance.validate_assignment(heap, context, budget)?;
                    let voltage = current.solve().voltage();
                    for reading in std::iter::once(voltage.whole()).chain(voltage.copies()) {
                        heap.validate_reading(reading)
                            .map_err(crate::PhasorError::from)?;
                    }
                }
                None => {}
            }
            rows.push(Row {
                plan: point,
                status: [super::LcDrivenStatus::Pending; 4],
                impedance: None,
                attached_current: None,
                verdict: None,
                selection: None,
                phase_value: None,
                current: None,
                failure: [None, None, None, None],
            });
        }
        let inventory = LcDrivenInventory {
            logical_payload_bytes: logical,
            observed_capacity_bytes: observed,
            points: rows.len(),
        };
        Ok(Self {
            invariants,
            rows,
            next: 0,
            stopped: false,
            usage: [None; 5],
            inventory,
        })
    }
}

/// Count the new fixed wrapper and row storage, excluding the embedded original invariant owner.
fn bytes<P: Scalar>(points: usize) -> Result<u64, HeapError> {
    let bytes = points
        .checked_mul(size_of::<Row<P>>())
        .and_then(|bytes| {
            bytes.checked_add(
                size_of::<LcDrivenContinuations<P>>() - size_of::<LcSpectralBatch<P>>(),
            )
        })
        .ok_or(HeapError::ExtentOverflow)?;
    u64::try_from(bytes).map_err(|_| HeapError::ExtentOverflow)
}

/// Both staging and retained ceilings apply to this scoped table even after prior success.
pub(super) fn admit(bytes: u64, budget: &Budget) -> Result<(), LcDrivenError> {
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(())
}
