// SPDX-License-Identifier: AGPL-3.0-only
//! One finite shared-voltage statistical family follows the selected original current continuations.

use super::{
    AT, CurrentRoute, LcDrivenContinuations, LcDrivenError as Error, LcDrivenStatus as Status,
};
use crate::{
    CompanionExecution, Heap, PhasorSolvePublication, PhasorSolvePublicationDeclaration,
    PhasorStatistics, ReadingBinding,
};
use nrz_bindings::{
    Budget,
    readings::{
        ParameterErrorReading,
        algebra::limits::{BudgetKind, BudgetUsage},
    },
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;

/// A selected current never supplies numerical authority until its own publication succeeds.
#[derive(Clone, Debug)]
enum CurrentAuthority<P: Scalar> {
    /// Checked output inventory before the row's current is attached.
    Declared(PhasorSolvePublicationDeclaration<P>),
    /// Already attached output inventory for a fixed-block row.
    Attached(PhasorSolvePublication<P>),
}

impl<P: Scalar> CurrentAuthority<P> {
    /// Checked reading coverage of this row's current route.
    fn coverage(&self) -> &crate::ReadingCoverage<usize> {
        match self {
            Self::Declared(owner) => owner.coverage(),
            Self::Attached(owner) => owner.coverage(),
        }
    }

    /// Checked companions of this row's current route.
    fn companions(&self) -> &[crate::CompanionAdapter<usize>] {
        match self {
            Self::Declared(owner) => owner.companions(),
            Self::Attached(owner) => owner.companions(),
        }
    }

    /// Original current equation owned by this row.
    fn equation(&self) -> &nrz_bindings::readings::PhasorSolveDefinition {
        match self {
            Self::Declared(owner) => owner.solve().definition(),
            Self::Attached(owner) => owner.solve().definition(),
        }
    }

    /// Actual original voltage operand owned by this row.
    fn voltage(&self) -> &crate::PhasorOperand<P> {
        match self {
            Self::Declared(owner) => owner.solve().voltage(),
            Self::Attached(owner) => &owner.solve().operands()[1],
        }
    }

    /// Whether this authority is still the row's own producer allocation.
    fn matches(&self, route: &CurrentRoute<P>) -> bool {
        match (self, route) {
            (Self::Declared(left), CurrentRoute::Declared { current: right, .. }) => {
                left.shares_allocation(right)
            }
            (Self::Attached(left), CurrentRoute::Attached(right)) => left.shares_allocation(right),
            _ => false,
        }
    }
}

/// Exact laws and six target positions checked before either selected current executes.
#[derive(Debug)]
pub struct LcDrivenStatisticsDeclaration<P: Scalar> {
    /// Three original exact laws in variance, cross, variance order.
    exact: [Rc<ParameterErrorReading>; 3],
    /// Actual variance and parameter-error source bindings.
    sources: [ReadingBinding<P>; 2],
    /// Ordered driven row ordinals.
    rows: [usize; 2],
    /// Point keys captured from the driven rows.
    points: [u64; 2],
    /// The rows' own checked current producer authorities.
    producers: [CurrentAuthority<P>; 2],
    /// Six checked target positions in their respective current inventories.
    positions: [[usize; 2]; 3],
    /// Bounded literal import policy for the statistical suffix.
    literals: LiteralLimits,
}

impl<P: Scalar + 'static> LcDrivenStatisticsDeclaration<P> {
    /// Validate original current producers, all scalar targets and one shared voltage.
    /// # Errors
    /// Refuses a foreign row, source, equation, target or exhausted caller allowance.
    pub fn new(
        driven: &LcDrivenContinuations<P>,
        exact: [Rc<ParameterErrorReading>; 3],
        sources: [ReadingBinding<P>; 2],
        rows: [usize; 2],
        literals: LiteralLimits,
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        // One wrapper, two producer authorities and six ordered target occurrences.
        budget.work(9, AT)?;
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| crate::HeapError::ExtentOverflow)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        if driven.next != 0 || rows[0] == rows[1] {
            return Err(Error::Identity);
        }
        let points = rows.map(|row| {
            driven
                .rows
                .get(row)
                .map(|row| row.plan.point)
                .ok_or(Error::Identity)
        });
        let [left_point, right_point] = points;
        let points = [left_point?, right_point?];
        let producers = rows.map(|row| {
            match driven
                .rows
                .get(row)
                .and_then(|row| row.plan.current.as_ref())
            {
                Some(CurrentRoute::Declared { current, .. }) => {
                    Ok(CurrentAuthority::Declared(current.clone()))
                }
                Some(CurrentRoute::Attached(current)) => {
                    Ok(CurrentAuthority::Attached(current.clone()))
                }
                None => Err(Error::Identity),
            }
        });
        let [left, right] = producers;
        let producers = [left?, right?];
        let first = producers[0].voltage().whole();
        let second = producers[1].voltage().whole();
        if !Rc::ptr_eq(&first.group, &second.group) || first.index != second.index {
            return Err(Error::Identity);
        }
        let mut positions = [[0; 2]; 3];
        for (block, (definition, pair)) in exact.iter().zip([[0, 0], [0, 1], [1, 1]]).enumerate() {
            definition
                .check_sources(sources[0].reading(), sources[1].reading(), budget)
                .map_err(crate::CompanionExecutionError::from)?;
            let law = definition.target().phasor_law().ok_or(Error::Identity)?;
            if law.equations().len() != 2 || definition.target().targets().len() != 2 {
                return Err(Error::Identity);
            }
            for (side_index, ((equation, target), side)) in law
                .equations()
                .iter()
                .zip(definition.target().targets())
                .zip(pair)
                .enumerate()
            {
                let producer = &producers[side];
                if !equation.shares_allocation(producer.equation()) || target.entries().len() != 1 {
                    return Err(Error::Identity);
                }
                if !producer.companions().iter().any(|companion| {
                    companion
                        .targets()
                        .iter()
                        .any(|item| item.reading() == target)
                }) {
                    return Err(Error::Identity);
                }
                positions[block][side_index] = producer
                    .coverage()
                    .readings()
                    .iter()
                    .position(|item| item.reading() == target)
                    .ok_or(Error::Identity)?;
            }
        }
        Ok(Self {
            exact,
            sources,
            rows,
            points,
            producers,
            positions,
            literals,
        })
    }

    /// Directly held declaration shell, including two point keys and six target positions.
    #[must_use]
    pub const fn retained_payload_bytes(&self) -> usize {
        size_of::<Self>()
    }
}

/// A predeclared two-current statistical consumer inside one cumulative driven attempt.
///
/// The original variance, cross-covariance and variance laws precede execution. Missing
/// selected means block the whole family; no marginal or zero placeholder escapes.
#[derive(Debug)]
pub struct LcDrivenStatistics<P: Scalar> {
    /// Original finite row and continuation owner, retained without copying its outputs.
    driven: LcDrivenContinuations<P>,
    /// Original left variance, cross block and right variance error transports.
    exact: [Rc<ParameterErrorReading>; 3],
    /// One actual original variance and parameter-error binding pair.
    sources: [ReadingBinding<P>; 2],
    /// Two distinct original row ordinals in declared left/right order.
    rows: [usize; 2],
    /// Caller-selected bounded coefficient import policy.
    literals: LiteralLimits,
    /// Checked producer owners and target positions.
    forward: ([CurrentAuthority<P>; 2], [[usize; 2]; 3]),
    /// Typed domain absence is distinct from a numerical or resource failure.
    absence: Option<LcDrivenStatisticsAbsence>,
    /// Complete statistical result exists only after successful later execution.
    result: Option<PhasorStatistics<P>>,
    /// Historical single-attempt outcome, independently revalidated on numerical access.
    status: Status,
    /// Original failure remains inspectable without manufacturing numerical output.
    failure: Option<Error>,
    /// Caller snapshots around the complete driven and statistical attempt.
    usage: Option<[BudgetUsage; 2]>,
}

/// A predeclared statistical family has no numerical result when a required current is absent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcDrivenStatisticsAbsence {
    /// One required current did not publish.
    CurrentUnavailable {
        /// Original driven row ordinal.
        row: usize,
        /// Historical current outcome for that row.
        status: Status,
    },
    /// A cumulative refusal stopped the driven schedule before its statistical suffix.
    DrivenStopped,
}

impl<P: Scalar + 'static> LcDrivenStatistics<P> {
    /// Attach a checked family to the same unattempted driven table it declared.
    /// # Errors
    /// Refuses a substituted row producer or cumulative caller resource.
    pub fn prepare_declared(
        driven: LcDrivenContinuations<P>,
        declaration: LcDrivenStatisticsDeclaration<P>,
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        preparation_entry(budget)?;
        if driven.next != 0 || declaration.rows[0] == declaration.rows[1] {
            return Err(Error::Identity);
        }
        for (row, producer) in declaration.rows.iter().zip(&declaration.producers) {
            let route = driven
                .rows
                .get(*row)
                .and_then(|row| row.plan.current.as_ref())
                .ok_or(Error::Identity)?;
            if !producer.matches(route) {
                return Err(Error::Identity);
            }
        }
        for (&row, &point) in declaration.rows.iter().zip(&declaration.points) {
            if driven.rows[row].plan.point != point {
                return Err(Error::Identity);
            }
        }
        attachment_capacity::<P>(budget)?;
        Ok(Self {
            driven,
            exact: declaration.exact,
            sources: declaration.sources,
            rows: declaration.rows,
            literals: declaration.literals,
            forward: (declaration.producers, declaration.positions),
            absence: None,
            result: None,
            status: Status::Pending,
            failure: None,
            usage: None,
        })
    }

    /// Attach all three exact scalar covariance slots before the original driven attempt.
    /// # Errors
    /// Refuses used owners, wrong row order, substituted equations, sources or targets and resources.
    pub fn prepare(
        driven: LcDrivenContinuations<P>,
        exact: [Rc<ParameterErrorReading>; 3],
        sources: [ReadingBinding<P>; 2],
        rows: [usize; 2],
        literals: LiteralLimits,
        budget: &mut Budget,
    ) -> Result<Self, Error> {
        let declaration =
            LcDrivenStatisticsDeclaration::new(&driven, exact, sources, rows, literals, budget)?;
        Self::prepare_declared(driven, declaration, budget)
    }

    /// Execute the original strata and then all three statistical blocks on the same caller ledger.
    ///
    /// Refusals retain their typed cause and leave the statistical family absent. An unavailable
    /// selected current blocks statistics while preserving independent row and invariant results.
    /// # Errors
    /// Refuses any second attempt, including after a resource or domain refusal.
    pub fn execute(
        &mut self,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), Error> {
        if self.status != Status::Pending {
            return Err(Error::Identity);
        }
        self.status = Status::Blocked;
        let before = budget.usage();
        let result = self.run(heap, context, budget);
        self.usage = Some([before, budget.usage()]);
        match result {
            Ok(Some(result)) => {
                self.result = Some(result);
                self.status = Status::Successful;
            }
            Ok(None) => {}
            Err(cause) => {
                self.status = cause.status();
                self.failure = Some(cause);
            }
        }
        Ok(())
    }

    /// Original stable rows and their independent invariant remain accessible after a statistical refusal.
    #[must_use]
    pub const fn driven(&self) -> &LcDrivenContinuations<P> {
        &self.driven
    }
    /// Historical outcome; successful numerical access separately revalidates its entire closure.
    #[must_use]
    pub const fn status(&self) -> Status {
        self.status
    }
    /// Original typed statistical or earlier execution refusal, if any.
    #[must_use]
    pub const fn failure(&self) -> Option<&Error> {
        self.failure.as_ref()
    }
    /// Domain absence, separate from a statistical evaluation refusal.
    #[must_use]
    pub const fn absence(&self) -> Option<LcDrivenStatisticsAbsence> {
        self.absence
    }
    /// Complete attempted prefix on the common caller ledger, excluding prior declaration admission.
    #[must_use]
    pub const fn usage(&self) -> Option<[BudgetUsage; 2]> {
        self.usage
    }
    /// Fixed new wrapper ownership; shared exact definitions, driven owner and result payload are excluded.
    #[must_use]
    pub const fn wrapper_bytes(&self) -> usize {
        size_of::<Self>() - size_of::<LcDrivenContinuations<P>>()
    }
    /// Lend the complete shared-voltage family only while both selected decisions and all targets are live.
    /// # Errors
    /// Refuses unavailable families, stale sources or selected outputs, foreign owners and resources.
    pub fn statistics(
        &self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<&PhasorStatistics<P>, Error> {
        for row in self.rows {
            self.driven.current(row, heap, context, budget)?;
        }
        let result = self.result.as_ref().ok_or(Error::Identity)?;
        result.moments(heap, context)?;
        Ok(result)
    }

    /// Every exact target is resolved to the actual result of its predeclared current producer.
    fn run(
        &mut self,
        heap: &mut Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<Option<PhasorStatistics<P>>, Error> {
        attachment_capacity::<P>(budget)?;
        self.driven.execute(heap, context, budget)?;
        if self.driven.stopped {
            self.absence = Some(LcDrivenStatisticsAbsence::DrivenStopped);
            return Ok(None);
        }
        for &row in &self.rows {
            if self.driven.rows[row].current.is_none() {
                self.absence = Some(LcDrivenStatisticsAbsence::CurrentUnavailable {
                    row,
                    status: self.driven.rows[row].status[2],
                });
                return Ok(None);
            }
        }
        self.run_declared(heap, context, budget).map(Some)
    }

    /// Resolve six positions against precisely two current revalidations.
    fn run_declared(
        &self,
        heap: &Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<PhasorStatistics<P>, Error> {
        attachment_visits(budget)?;
        let (producers, positions) = &self.forward;
        for (side, &row) in self.rows.iter().enumerate() {
            let attached = self.driven.rows[row]
                .attached_current
                .as_ref()
                .ok_or(Error::Identity)?;
            let same = match &producers[side] {
                CurrentAuthority::Declared(owner) => attached.shares_inventory(owner),
                CurrentAuthority::Attached(owner) => attached.shares_allocation(owner),
            };
            if !same {
                return Err(Error::Identity);
            }
        }
        let currents = [
            self.driven.current(self.rows[0], heap, context, budget)?,
            self.driven.current(self.rows[1], heap, context, budget)?,
        ];
        let mut executions = Vec::new();
        executions
            .try_reserve_exact(3)
            .map_err(|_| crate::HeapError::Capacity)?;
        for (block, (definition, pair)) in
            self.exact.iter().zip([[0, 0], [0, 1], [1, 1]]).enumerate()
        {
            let mut targets = Vec::new();
            targets
                .try_reserve_exact(2)
                .map_err(|_| crate::HeapError::Capacity)?;
            for (occurrence, side) in pair.into_iter().enumerate() {
                let target = currents[side]
                    .readings()
                    .bindings()
                    .get(positions[block][occurrence])
                    .ok_or(Error::Identity)?;
                if target.reading() != &definition.target().targets()[occurrence] {
                    return Err(Error::Identity);
                }
                targets.push(target.clone());
            }
            executions.push(CompanionExecution::new(
                Rc::clone(definition),
                self.sources.clone(),
                targets,
                self.literals,
                budget,
            )?);
        }
        let executions = executions.try_into().map_err(|_| Error::Identity)?;
        Ok(heap.evaluate_phasor_statistics(&executions, context, budget)?)
    }
}

/// One declared statistical suffix visits its wrapper, two producers and six targets.
fn attachment_visits(budget: &mut Budget) -> Result<(), Error> {
    budget.work(9, AT)?;
    Ok(())
}

/// One fixed admission entry authenticates the declaration against its table.
fn preparation_entry(budget: &mut Budget) -> Result<(), Error> {
    budget.work(1, AT)?;
    Ok(())
}

/// The new fixed wrapper is scoped separately from all shared child and backend owners.
fn capacity<P: Scalar>(budget: &Budget) -> Result<(), Error> {
    let bytes = size_of::<LcDrivenStatistics<P>>() - size_of::<LcDrivenContinuations<P>>();
    let bytes = u64::try_from(bytes).map_err(|_| crate::HeapError::ExtentOverflow)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(())
}

/// Direct wrapper and all three temporary executions coexist during attachment.
fn attachment_capacity<P: Scalar>(budget: &Budget) -> Result<(), Error> {
    capacity::<P>(budget)?;
    let wrapper = size_of::<LcDrivenStatistics<P>>() - size_of::<LcDrivenContinuations<P>>();
    let scratch = 3usize
        .checked_mul(size_of::<CompanionExecution<P>>())
        .and_then(|bytes| bytes.checked_add(6usize.checked_mul(size_of::<ReadingBinding<P>>())?))
        .ok_or(crate::HeapError::ExtentOverflow)?;
    let bytes = wrapper
        .checked_add(scratch)
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(crate::HeapError::ExtentOverflow)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.check(BudgetKind::OutputBytes, bytes, AT)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{Error, attachment_capacity, attachment_visits, capacity, preparation_entry};

    /// The attachment entrance spends exactly one Work before identity checks.
    /// ´test:unit:lc-driven-statistics-preparation-entry´
    #[test]
    fn lc_driven_statistics_preparation_entry() -> Result<(), Box<dyn std::error::Error>> {
        let mut below = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        assert!(
            matches!(preparation_entry(&mut below), Err(Error::Resources(fault))
            if matches!(fault.kind, FaultKind::Exhausted { budget: BudgetKind::Work, needed: 1, .. }))
        );
        let mut exact = Budget::new(Limits {
            work: 1,
            ..Limits::default()
        })?;
        preparation_entry(&mut exact)?;
        assert_eq!(exact.usage().work, 1);
        Ok(())
    }
    use nrz_bindings::{
        Budget, Limits,
        readings::algebra::{FaultKind, limits::BudgetKind},
    };

    /// The wrapper's directly held fields fit exactly and refuse one byte below in both formats.
    /// ´test:matrix:lc-driven-statistics-wrapper-bytes´
    #[test]
    fn lc_driven_statistics_wrapper_bytes() -> Result<(), Box<dyn std::error::Error>> {
        for (binary32, bytes) in [(true, 4_232), (false, 4_240)] {
            if binary32 {
                check::<f32>(bytes)?;
            } else {
                check::<f64>(bytes)?;
            }
        }
        Ok(())
    }

    fn check<P: nrz_scalar::Scalar>(bytes: u64) -> Result<(), Box<dyn std::error::Error>> {
        let exact = Budget::new(Limits {
            output_bytes: bytes,
            ..Limits::default()
        })?;
        assert!(capacity::<P>(&exact).is_ok());
        let below = Budget::new(Limits {
            output_bytes: bytes - 1,
            ..Limits::default()
        })?;
        assert!(matches!(capacity::<P>(&below), Err(Error::Resources(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed, ..
            } if needed == bytes)));
        Ok(())
    }

    /// The wrapper and all nine scratch handles share one simultaneous byte allowance.
    /// ´test:unit:lc-driven-statistics-attachment-bytes´
    #[test]
    fn lc_driven_statistics_attachment_bytes() -> Result<(), Box<dyn std::error::Error>> {
        check_attachment::<f32>(4_352)?;
        check_attachment::<f64>(4_360)
    }

    fn check_attachment<P: nrz_scalar::Scalar>(
        bytes: u64,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let below = Budget::new(Limits {
            output_bytes: bytes - 1,
            ..Limits::default()
        })?;
        assert!(
            matches!(attachment_capacity::<P>(&below), Err(Error::Resources(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::OutputBytes, needed, ..
            } if needed == bytes))
        );
        let exact = Budget::new(Limits {
            output_bytes: bytes,
            ..Limits::default()
        })?;
        attachment_capacity::<P>(&exact)?;
        Ok(())
    }

    /// Nine prepaid attachment visits are reached before child current validation.
    /// ´test:unit:lc-driven-statistics-attachment-work´
    #[test]
    fn lc_driven_statistics_attachment_work() -> Result<(), Box<dyn std::error::Error>> {
        let mut below = Budget::new(Limits {
            work: 8,
            ..Limits::default()
        })?;
        assert!(
            matches!(attachment_visits(&mut below), Err(Error::Resources(fault))
            if matches!(fault.kind, FaultKind::Exhausted {
                budget: BudgetKind::Work, needed: 9, ..
            }))
        );
        assert_eq!(below.usage().work, 0);
        let mut exact = Budget::new(Limits {
            work: 9,
            ..Limits::default()
        })?;
        attachment_visits(&mut exact)?;
        assert_eq!(exact.usage().work, 9);
        Ok(())
    }
}
