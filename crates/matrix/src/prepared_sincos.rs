// SPDX-License-Identifier: AGPL-3.0-only
//! Retained original and native sine/cosine composition for represented coherent inputs.

use std::{cmp::Ordering, mem::size_of, rc::Rc};

use nrz_bindings::readings::algebra::{
    CriticalRows, Fault, Location, WaveformSupport, check_critical_rows, limits::BudgetKind,
    syntax::Operator,
};
use nrz_bindings::{
    Budget, CheckedDeclarations, CheckedExpression, CheckedSincosWidth, CheckedTrigLowering,
    Declaration, Descriptor, ExactConstant, LcContainmentError, Rational, SincosBinaryFormat,
    SincosWidthClaim, TrigBuiltin, TrigLoweringError, check_sincos_native_width, decode_binary64,
};
use nrz_scalar::{
    ArithmeticContext, Enclosure, Finite, PiUsage, Precision, Scalar, SincosCoefficients,
    SincosFailure, SincosOutput, SincosProgram,
};

/// Fixed preparation charge and capacity location for the original/native composition.
const AT: Location = Location::new("matrix sine cosine prepared allocation");

/// One requested source-domain interval in the already checked coherent radian coordinate.
///
/// The closed input construction is identity on represented binary points: the exact
/// original coherent value is the supplied native value, so its enclosure is a singleton.
#[derive(Clone, Copy, Debug)]
pub struct TrigNativeDomain<P: Scalar> {
    /// Inclusive lower coherent coordinate.
    pub lower: P,
    /// Inclusive upper coherent coordinate.
    pub upper: P,
}

/// A closed source-domain row and its numerical input construction.
#[derive(Clone, Debug)]
pub enum TrigSourceRow<P: Scalar> {
    /// Every represented coherent value in this interval imports exactly.
    Represented(TrigNativeDomain<P>),
    /// One exact coherent point is retained with a checked outward binary import.
    ImportedPoint {
        /// Exact original coherent coordinate of this named point.
        exact: Rc<Rational>,
        /// Native enclosure constructed for that exact point at preparation.
        enclosure: Enclosure<P>,
    },
}

/// Prepared original law, finite source-domain rows, frozen native program and exact replay.
///
/// Direct construction admits represented coherent values and a named exact point.
/// The mapped construction retains one checked composite numerical input map.
#[derive(Debug)]
pub struct PreparedTrigAllocation<P: Scalar> {
    /// Immutable physical and CAS declaration owner.
    owner: Rc<CheckedDeclarations>,
    /// Original checked source operand whose coherent coordinate is imported.
    original: Rc<CheckedExpression>,
    /// Closed sine law over the retained original.
    sine: Rc<CheckedTrigLowering>,
    /// Closed cosine law over the same original.
    cosine: Rc<CheckedTrigLowering>,
    /// Frozen finite source rows in caller order.
    domains: [Option<TrigSourceRow<P>>; 16],
    /// Number of occupied source rows.
    domain_count: usize,
    /// Frozen native schedule and component targets.
    program: SincosProgram<P>,
    /// Coefficient bits constructed once by the admitted native divisions.
    coefficients: SincosCoefficients<P>,
    /// Independently checked complete width transfer per source row.
    checked_widths: [Option<CheckedSincosWidth>; 16],
    /// Full scalar search attempt transferred once to this prepared authority.
    search_usage: PiUsage,
    /// One checked live composite construction, absent for direct source rows.
    input_map: Option<crate::PreparedNumericalInput<P>>,
    /// Published-source map retains incidence ordinals and uniform tile guards.
    published_map: Option<crate::PreparedPublishedNumericalInput<P>>,
}

/// Typed refusal of the composed original/native preparation or application.
#[derive(Debug, thiserror::Error)]
pub enum PreparedTrigFailure {
    /// The caller changed the original declaration owner or operand attachment.
    #[error("sine/cosine original attachment mismatch")]
    SourceMismatch,
    /// A finite source interval or its represented identity construction is unsupported.
    #[error("sine/cosine source-domain or input-map mismatch")]
    InputMapMismatch,
    /// The selected native schedule is absent, stale or does not carry the named rows.
    #[error("sine/cosine frozen schedule mismatch")]
    ScheduleMismatch,
    /// The conditional support names another argument or omits a native stratum.
    #[error("sine/cosine conditional support or stratum mismatch")]
    SupportMismatch,
    /// The queried represented coherent value is outside its retained source row.
    #[error("sine/cosine value outside prepared source domain")]
    OutsideDomain,
    /// Original trigonometric correspondence refused.
    #[error(transparent)]
    Lowering(#[from] TrigLoweringError),
    /// Native program refused at application.
    #[error(transparent)]
    Native(#[from] SincosFailure),
    /// Exact replay or caller Work/storage refused.
    #[error("sine and cosine exact resources: {0}")]
    Exact(#[from] Fault),
    /// Exact decoding of a selected finite binary field refused.
    #[error(transparent)]
    Decode(#[from] LcContainmentError),
    /// A retained composite source map refused or became stale.
    #[error(transparent)]
    Input(#[from] crate::NumericalInputFailure),
    /// The funded retained use or its account is no longer current.
    #[error(transparent)]
    Ownership(#[from] crate::LoanError),
}

impl<P: Scalar + 'static> PreparedTrigAllocation<P> {
    /// Pair an already selected native program with every represented source-domain row.
    ///
    /// The exact checker independently replays one complete native bound for each row.
    /// The original physical conversion has already been checked once by the lowerings.
    /// # Errors
    /// Refuses a changed original, unsupported identity map, missing schedule, exact
    /// replay failure or exhausted caller Work/storage. No partial authority escapes.
    pub fn new(
        sine: Rc<CheckedTrigLowering>,
        cosine: Rc<CheckedTrigLowering>,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        program: SincosProgram<P>,
        domains: &[TrigSourceRow<P>],
        budget: &mut Budget,
    ) -> Result<Self, PreparedTrigFailure> {
        Self::new_inner(
            sine, cosine, owner, original, program, domains, None, None, budget,
        )
    }

    /// Bind one checked composite point map to the same original native law.
    /// # Errors
    /// Refuses a foreign map, unmatched original, failed native guard or exhausted resources.
    pub(crate) fn new_mapped(
        sine: Rc<CheckedTrigLowering>,
        cosine: Rc<CheckedTrigLowering>,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        program: SincosProgram<P>,
        map: crate::PreparedNumericalInput<P>,
        budget: &mut Budget,
    ) -> Result<Self, PreparedTrigFailure> {
        let root = map.coherent_root();
        let domains = [TrigSourceRow::Represented(TrigNativeDomain {
            lower: root.lower().get(),
            upper: root.upper().get(),
        })];
        Self::new_inner(
            sine,
            cosine,
            owner,
            original,
            program,
            &domains,
            Some(map),
            None,
            budget,
        )
    }

    /// Bind one published-source tile envelope to the checked original and native law.
    /// # Errors
    /// Refuses a foreign map, unmatched original, failed width replay or resources.
    pub(crate) fn new_published(
        sine: Rc<CheckedTrigLowering>,
        cosine: Rc<CheckedTrigLowering>,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        program: SincosProgram<P>,
        map: crate::PreparedPublishedNumericalInput<P>,
        budget: &mut Budget,
    ) -> Result<Self, PreparedTrigFailure> {
        let root = map.coherent_envelope();
        let domains = [TrigSourceRow::Represented(TrigNativeDomain {
            lower: root.domain.lower().get(),
            upper: root.domain.upper().get(),
        })];
        Self::new_inner(
            sine,
            cosine,
            owner,
            original,
            program,
            &domains,
            None,
            Some(map),
            budget,
        )
    }

    /// Admit direct rows or one checked map under a common native width replay.
    #[expect(
        clippy::too_many_arguments,
        clippy::too_many_lines,
        reason = "the checked map and original ledgers stay explicit through one publication point"
    )]
    fn new_inner(
        sine: Rc<CheckedTrigLowering>,
        cosine: Rc<CheckedTrigLowering>,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        program: SincosProgram<P>,
        domains: &[TrigSourceRow<P>],
        input_map: Option<crate::PreparedNumericalInput<P>>,
        published_map: Option<crate::PreparedPublishedNumericalInput<P>>,
        budget: &mut Budget,
    ) -> Result<Self, PreparedTrigFailure> {
        budget.work(1, AT)?;
        if domains.is_empty() || domains.len() > 16 {
            return Err(PreparedTrigFailure::InputMapMismatch);
        }
        let count =
            u64::try_from(domains.len()).map_err(|_| PreparedTrigFailure::InputMapMismatch)?;
        let domain_bytes = count
            .checked_mul(u64::try_from(size_of::<TrigSourceRow<P>>()).unwrap_or(u64::MAX))
            .ok_or(PreparedTrigFailure::InputMapMismatch)?;
        // Five fixed records, one per domain, their copied bytes, and the
        // original, program and per-row retaining edges.
        let wrapper = 5_u64
            .checked_add(count)
            .and_then(|n| n.checked_add(domain_bytes))
            .and_then(|n| {
                count
                    .checked_add(3)
                    .and_then(|edges| edges.checked_mul(2))
                    .and_then(|edges| n.checked_add(edges))
            })
            .ok_or(PreparedTrigFailure::InputMapMismatch)?;
        budget.work(wrapper, AT)?;
        if domains.len() != program.stratum_count()
            || program.schedule_revision() != 2
            || program.arithmetic_revision() != 1
            || program.allocation_radii().is_none()
            || program.allocation_width().is_none()
        {
            return Err(PreparedTrigFailure::ScheduleMismatch);
        }
        let search_usage = program
            .search_usage()
            .ok_or(PreparedTrigFailure::ScheduleMismatch)?;
        budget.work(search_usage.work, AT)?;
        let output = u64::try_from(size_of::<Self>()).unwrap_or(u64::MAX);
        budget.check(BudgetKind::OutputBytes, output, AT)?;
        if !Rc::ptr_eq(sine.owner(), owner) || !Rc::ptr_eq(cosine.owner(), owner) {
            return Err(PreparedTrigFailure::SourceMismatch);
        }
        let arithmetic = ArithmeticContext::new().map_err(SincosFailure::from)?;
        let coefficients = program.prepared_coefficients(&arithmetic)?;
        sine.check_expected(
            owner,
            TrigBuiltin::Sine,
            original,
            &Descriptor::ratio(),
            budget,
        )?;
        cosine.check_expected(
            owner,
            TrigBuiltin::Cosine,
            original,
            &Descriptor::ratio(),
            budget,
        )?;
        // The direct route requires a free input and exact identity conversion.
        // The composite route already retains its checked coherent-root map.
        if input_map.is_some() && published_map.is_some() {
            return Err(PreparedTrigFailure::InputMapMismatch);
        }
        if let Some(map) = &published_map {
            if domains.len() != 1 || !std::ptr::eq(map.original(), original.as_ref()) {
                return Err(PreparedTrigFailure::InputMapMismatch);
            }
        } else if let Some(map) = &input_map {
            if domains.len() != 1 || !std::ptr::eq(map.original(), original.as_ref()) {
                return Err(PreparedTrigFailure::InputMapMismatch);
            }
        } else {
            let conversion = sine.source_conversion();
            if conversion.scale != ExactConstant::one() || !conversion.shift.is_zero() {
                return Err(PreparedTrigFailure::InputMapMismatch);
            }
            let cas = owner.cas().map_err(TrigLoweringError::from)?;
            let (operator, _) = cas.expression(sine.coordinate(), budget)?;
            let Operator::Free(key) = operator else {
                return Err(PreparedTrigFailure::InputMapMismatch);
            };
            if !matches!(
                original.declarations().get(key),
                Some(Declaration::Input { .. })
            ) {
                return Err(PreparedTrigFailure::InputMapMismatch);
            }
        }
        let (sine_target, cosine_target) = program
            .component_targets()
            .ok_or(PreparedTrigFailure::ScheduleMismatch)?;
        let target = match (sine_target, cosine_target) {
            (Some(sine), Some(cosine)) if sine < cosine => sine,
            (Some(_) | None, Some(cosine)) => cosine,
            (Some(sine), None) => sine,
            (None, None) => return Err(PreparedTrigFailure::ScheduleMismatch),
        };
        let mut retained_domains = std::array::from_fn(|_| None);
        let mut checked_widths = std::array::from_fn(|_| None);
        for (index, domain) in domains.iter().enumerate() {
            let bounds = program
                .stratum_bounds(index)
                .ok_or(PreparedTrigFailure::ScheduleMismatch)?;
            match domain {
                TrigSourceRow::Represented(interval) => {
                    if let Some(map) = &published_map {
                        let point = map.coherent_envelope();
                        if point.diameter > bounds.diameter
                            || point.domain.abs().upper().get() > bounds.magnitude
                        {
                            return Err(PreparedTrigFailure::InputMapMismatch);
                        }
                    } else if input_map.is_some() {
                        program
                            .admits_input(
                                index,
                                Enclosure::new(interval.lower, interval.upper)
                                    .map_err(SincosFailure::from)?,
                                &arithmetic,
                            )
                            .map_err(|_| PreparedTrigFailure::InputMapMismatch)?;
                    } else if !interval.lower.is_finite()
                        || !interval.upper.is_finite()
                        || interval.lower > interval.upper
                        || bounds.diameter != P::ZERO
                        || interval.lower.abs() > bounds.magnitude
                        || interval.upper.abs() > bounds.magnitude
                    {
                        return Err(PreparedTrigFailure::InputMapMismatch);
                    }
                }
                TrigSourceRow::ImportedPoint {
                    exact: source,
                    enclosure,
                } => {
                    program
                        .admits_input(
                            index,
                            *enclosure,
                            &ArithmeticContext::new().map_err(SincosFailure::from)?,
                        )
                        .map_err(|_| PreparedTrigFailure::InputMapMismatch)?;
                    let lower = exact(enclosure.lower().get(), budget)?;
                    let upper = exact(enclosure.upper().get(), budget)?;
                    let diameter = upper.sub(&lower, budget)?;
                    let diameter_bound = exact(bounds.diameter, budget)?;
                    let contains = lower.compare(source, budget)? != Ordering::Greater
                        && source.compare(&upper, budget)? != Ordering::Greater;
                    if !contains
                        || diameter.compare(&diameter_bound, budget)? == Ordering::Greater
                        || enclosure.abs().upper().get() > bounds.magnitude
                    {
                        return Err(PreparedTrigFailure::InputMapMismatch);
                    }
                }
            }
            retained_domains[index] = Some(domain.clone());
            checked_widths[index] = Some(check_sincos_native_width(
                claim(&program, bounds.magnitude, bounds.diameter, target, budget)?,
                budget,
            )?);
        }
        Ok(Self {
            owner: Rc::clone(owner),
            original: Rc::clone(original),
            sine,
            cosine,
            domains: retained_domains,
            domain_count: domains.len(),
            program,
            coefficients,
            checked_widths,
            search_usage,
            input_map,
            published_map,
        })
    }

    /// Revalidate the retained source map and evaluate its coherent root as one point.
    /// # Errors
    /// Refuses stale selected readings, a foreign source graph or a failed frozen guard.
    pub(crate) fn apply_mapped(
        &self,
        heap: &crate::Heap,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<SincosOutput<P>, PreparedTrigFailure> {
        let map = self
            .input_map
            .as_ref()
            .ok_or(PreparedTrigFailure::InputMapMismatch)?;
        let input = map.apply_coherent(heap, context, budget)?;
        self.program.admits_input(0, input, context)?;
        Ok(self
            .program
            .evaluate_stratum_prepared(0, input, &self.coefficients, context)?)
    }

    /// Direct map backing retained inside this law's inline map slot.
    pub(crate) fn retained_map_backing_bytes(&self) -> u64 {
        let live = self.input_map.as_ref().map_or(0, |map| {
            map.direct_bytes()
                .saturating_sub(size_of::<crate::PreparedNumericalInput<P>>() as u64)
        });
        let published = self.published_map.as_ref().map_or(0, |map| {
            map.direct_bytes()
                .saturating_sub(size_of::<crate::PreparedPublishedNumericalInput<P>>() as u64)
        });
        live.saturating_add(published)
    }

    /// Closed source form selected at preparation.
    pub(crate) const fn has_published_map(&self) -> bool {
        self.published_map.is_some()
    }

    /// Simultaneous published point scratch, fixed by the prepared source map.
    pub(crate) fn published_point_scratch_slots(&self) -> Result<usize, PreparedTrigFailure> {
        self.published_map
            .as_ref()
            .ok_or(PreparedTrigFailure::InputMapMismatch)?
            .point_scratch_slots()
            .map_err(Into::into)
    }

    /// Map arithmetic allowance for one published native point, excluding loads.
    pub(crate) fn published_point_work(&self) -> Result<u64, PreparedTrigFailure> {
        self.published_map
            .as_ref()
            .ok_or(PreparedTrigFailure::InputMapMismatch)?
            .point_work()
            .map_err(Into::into)
    }

    /// Apply one authenticated published point without a live snapshot or allocation.
    /// # Errors
    /// Refuses a changed source, point guard, stratum or native schedule.
    pub(crate) fn apply_published_point<F>(
        &self,
        context: &ArithmeticContext,
        scratch: &mut Vec<Enclosure<P>>,
        load: F,
    ) -> Result<(Enclosure<P>, SincosOutput<P>), PreparedTrigFailure>
    where
        F: FnMut(usize, usize) -> Result<(P, P), crate::NumericalInputFailure>,
    {
        let map = self
            .published_map
            .as_ref()
            .ok_or(PreparedTrigFailure::InputMapMismatch)?;
        let input = map.evaluate_point(context, scratch, load)?;
        self.program.admits_input(0, input, context)?;
        Ok((
            input,
            self.program
                .evaluate_stratum_prepared(0, input, &self.coefficients, context)?,
        ))
    }

    /// Apply one preparation-imported exact endpoint through the frozen first stratum.
    ///
    /// The caller retains the rational endpoint and its outward enclosure as one
    /// checked attachment. This method checks the numerical envelope again but
    /// does not infer a physical support claim from the endpoint value.
    /// # Errors
    /// Refuses a changed stratum, reduction guard, arithmetic environment or target.
    pub(crate) fn apply_endpoint(
        &self,
        endpoint: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, PreparedTrigFailure> {
        self.apply_entry_endpoint(0, endpoint, context)
    }

    /// Apply an authenticated endpoint through its selected prepared stratum.
    /// # Errors
    /// Refuses a foreign map, stratum, environment or native target.
    pub(crate) fn apply_entry_endpoint(
        &self,
        stratum: usize,
        endpoint: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, PreparedTrigFailure> {
        if self.published_map.is_none() || self.input_map.is_some() {
            return Err(PreparedTrigFailure::InputMapMismatch);
        }
        self.program.admits_input(stratum, endpoint, context)?;
        Ok(self.program.evaluate_stratum_prepared(
            stratum,
            endpoint,
            &self.coefficients,
            context,
        )?)
    }

    /// Authenticate a declared closed coherent interval against the frozen support.
    /// # Errors
    /// Refuses a foreign argument, an uncovered interval or exhausted exact Work.
    pub(crate) fn check_declared_interval(
        &self,
        support: &WaveformSupport,
        lower: &Rational,
        upper: &Rational,
        budget: &mut Budget,
    ) -> Result<(), PreparedTrigFailure> {
        budget.work(1, AT)?;
        if support.argument != *self.sine.coordinate()
            || self.sine.coordinate() != self.cosine.coordinate()
            || !inside_support_union(lower, upper, &support.intervals, budget)?
        {
            return Err(PreparedTrigFailure::SupportMismatch);
        }
        Ok(())
    }

    /// Authenticate one outward native import of an exact declared endpoint.
    /// # Errors
    /// Refuses an enclosure that omits its rational source or exceeds the frozen stratum.
    pub(crate) fn check_endpoint_import(
        &self,
        source: &Rational,
        enclosure: Enclosure<P>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), PreparedTrigFailure> {
        self.check_entry_endpoint_import(0, source, enclosure, context, budget)
    }

    /// Check an exact endpoint import against one selected frozen stratum.
    /// # Errors
    /// Refuses a missing source, foreign stratum or exhausted exact Work.
    pub(crate) fn check_entry_endpoint_import(
        &self,
        stratum: usize,
        source: &Rational,
        enclosure: Enclosure<P>,
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), PreparedTrigFailure> {
        budget.work(1, AT)?;
        let lower = exact(enclosure.lower().get(), budget)?;
        let upper = exact(enclosure.upper().get(), budget)?;
        if lower.compare(source, budget)? == Ordering::Greater
            || source.compare(&upper, budget)? == Ordering::Greater
        {
            return Err(PreparedTrigFailure::InputMapMismatch);
        }
        self.program.admits_input(stratum, enclosure, context)?;
        Ok(())
    }

    /// Match a named declaration to this immutable published source and original.
    pub(crate) fn matches_named_point(
        &self,
        point: &nrz_bindings::CheckedSincosNamedPoint,
    ) -> bool {
        self.published_map.as_ref().is_some_and(|map| {
            std::ptr::eq(map.source().as_ref(), point.source().as_ref())
                && Rc::ptr_eq(&self.original, point.original())
                && Rc::ptr_eq(&self.owner, point.owner())
        })
    }

    /// Accept another sealed row of the same original within a frozen stratum.
    #[allow(dead_code, reason = "the tile request constructor checks every row")]
    pub(crate) fn admits_entry_row(
        &self,
        row: &crate::PreparedPublishedEntryRow<P>,
        stratum: usize,
        context: &ArithmeticContext,
    ) -> bool {
        let Some(bounds) = self.program.stratum_bounds(stratum) else {
            return false;
        };
        let point = row.coherent_envelope();
        std::ptr::eq(self.original.as_ref(), row.original())
            && context.revision() == self.program.arithmetic_revision()
            && point.diameter <= bounds.diameter
            && point.domain.abs().upper().get() <= bounds.magnitude
    }

    /// Certify one sealed interval row and both exact endpoint imports together.
    /// # Errors
    /// Refuses a foreign row, uncovered support, endpoint or exact budget.
    #[expect(
        clippy::too_many_arguments,
        reason = "the checked row, support and two endpoints are separate evidence"
    )]
    pub(crate) fn certify_entry_interval(
        &self,
        row: &crate::PreparedPublishedEntryRow<P>,
        stratum: usize,
        support: &WaveformSupport,
        lower: &Rational,
        upper: &Rational,
        endpoints: [Enclosure<P>; 2],
        context: &ArithmeticContext,
        budget: &mut Budget,
    ) -> Result<(), PreparedTrigFailure> {
        if row.leaves().len() != 1 || !self.admits_entry_row(row, stratum, context) {
            return Err(PreparedTrigFailure::SupportMismatch);
        }
        self.check_declared_interval(support, lower, upper, budget)?;
        self.check_entry_endpoint_import(stratum, lower, endpoints[0], context, budget)?;
        self.check_entry_endpoint_import(stratum, upper, endpoints[1], context, budget)
    }

    /// Authenticate this prepared published map against the request-owned use array.
    /// # Errors
    /// Refuses a live or absent source form or a foreign incidence.
    #[expect(
        clippy::too_many_arguments,
        reason = "the native owner authenticates the common request without copying its pins"
    )]
    pub(crate) fn preflight_published(
        &self,
        inventory: &nrz_bindings::ManagedInventory,
        sources: &[crate::loan::ExternalSource],
        uses: &[crate::loan::GeneralInputUse],
        selections: &[crate::loan::ExternalPinSelection],
        mapped: &[crate::PublishedNumericalLeaf],
        admitting_account: u64,
        budget: &mut Budget,
    ) -> Result<(), crate::LoanError> {
        match (&self.published_map, &self.input_map) {
            (Some(map), None) => map.preflight(
                inventory,
                sources,
                uses,
                selections,
                mapped,
                admitting_account,
                budget,
            ),
            (None, None) => Ok(()),
            _ => Err(crate::LoanError::UnsupportedContract),
        }
    }

    /// Authenticate one named point's direct published dependencies.
    /// # Errors
    /// Refuses a live map or mismatched shape, source, pin or account.
    pub(crate) fn preflight_dependencies(
        &self,
        capacity: usize,
        components: usize,
        dependencies: &[crate::loan::SincosPublishedDependency],
        uses: &[crate::loan::GeneralInputUse],
        admitting_account: u64,
        budget: &mut Budget,
    ) -> Result<bool, crate::LoanError> {
        match (&self.published_map, &self.input_map) {
            (Some(map), None) => map.preflight_dependencies(
                capacity,
                components,
                dependencies,
                uses,
                admitting_account,
                budget,
            ),
            _ => Err(crate::LoanError::UnsupportedContract),
        }
    }

    /// Repeat the same published selection checks on retained historical uses.
    /// # Errors
    /// Refuses a foreign account, format, bundle or uncovered source.
    pub(crate) fn recheck_dependencies(
        &self,
        capacity: usize,
        components: usize,
        dependencies: &[crate::loan::SincosPublishedDependency],
        uses: &[crate::loan::GeneralExternalUse],
        admitting_account: u64,
        budget: &mut Budget,
    ) -> Result<bool, crate::LoanError> {
        match (&self.published_map, &self.input_map) {
            (Some(map), None) => map.preflight_dependencies(
                capacity,
                components,
                dependencies,
                uses,
                admitting_account,
                budget,
            ),
            _ => Err(crate::LoanError::UnsupportedContract),
        }
    }

    /// Apply the retained identity input map and frozen native schedule to one source row.
    /// # Errors
    /// Refuses changed source attachments, a foreign row or value, environment or target.
    pub fn apply(
        &self,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        row: usize,
        coherent_value: P,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, PreparedTrigFailure> {
        if !Rc::ptr_eq(owner, &self.owner) || !Rc::ptr_eq(original, &self.original) {
            return Err(PreparedTrigFailure::SourceMismatch);
        }
        if self.input_map.is_some() || self.published_map.is_some() {
            return Err(PreparedTrigFailure::InputMapMismatch);
        }
        let domain = self
            .domains
            .get(row)
            .and_then(Option::as_ref)
            .ok_or(PreparedTrigFailure::OutsideDomain)?;
        let TrigSourceRow::Represented(domain) = domain else {
            return Err(PreparedTrigFailure::InputMapMismatch);
        };
        if row >= self.domain_count
            || !coherent_value.is_finite()
            || coherent_value < domain.lower
            || coherent_value > domain.upper
        {
            return Err(PreparedTrigFailure::OutsideDomain);
        }
        let input = Enclosure::singleton(Finite::new(coherent_value).map_err(SincosFailure::from)?);
        Ok(self
            .program
            .evaluate_stratum_prepared(row, input, &self.coefficients, context)?)
    }

    /// Apply one retained exact-point input enclosure without per-application rational work.
    /// # Errors
    /// Refuses a foreign source attachment, row, environment, reduction or target.
    pub fn apply_imported_point(
        &self,
        owner: &Rc<CheckedDeclarations>,
        original: &Rc<CheckedExpression>,
        row: usize,
        context: &ArithmeticContext,
    ) -> Result<SincosOutput<P>, PreparedTrigFailure> {
        if !Rc::ptr_eq(owner, &self.owner) || !Rc::ptr_eq(original, &self.original) {
            return Err(PreparedTrigFailure::SourceMismatch);
        }
        let Some(TrigSourceRow::ImportedPoint { enclosure, .. }) =
            self.domains.get(row).and_then(Option::as_ref)
        else {
            return Err(PreparedTrigFailure::InputMapMismatch);
        };
        if row >= self.domain_count {
            return Err(PreparedTrigFailure::OutsideDomain);
        }
        Ok(self
            .program
            .evaluate_stratum_prepared(row, *enclosure, &self.coefficients, context)?)
    }

    /// Native program and its separately retained arithmetic and schedule revisions.
    #[must_use]
    pub const fn program(&self) -> &SincosProgram<P> {
        &self.program
    }

    /// Scalar search attempt transferred onto the authority's cumulative Work ledger.
    #[must_use]
    pub const fn search_usage(&self) -> PiUsage {
        self.search_usage
    }

    /// Exact native-width replay for one source-domain stratum.
    #[must_use]
    pub fn checked_width(&self, row: usize) -> Option<&CheckedSincosWidth> {
        self.checked_widths.get(row).and_then(Option::as_ref)
    }

    /// Direct checked-width heap allowance, excluding these inline result headers.
    pub(crate) fn retained_evidence_bytes(&self) -> u64 {
        self.checked_widths
            .iter()
            .flatten()
            .fold(0_u64, |sum, width| {
                sum.saturating_add(width.retained_heap_bytes())
            })
    }

    /// Borrow the exact frozen declarations graph that admitted both lowerings.
    pub(crate) const fn retained_graph(&self) -> &Rc<CheckedDeclarations> {
        &self.owner
    }

    /// Borrow the checked original without granting a construction route.
    pub(crate) const fn original_argument(&self) -> &Rc<CheckedExpression> {
        &self.original
    }

    /// Same-original closed sine and cosine laws.
    #[must_use]
    pub const fn originals(&self) -> (&Rc<CheckedTrigLowering>, &Rc<CheckedTrigLowering>) {
        (&self.sine, &self.cosine)
    }

    /// Check bounded critical rows against this allocation's producing declarations graph.
    ///
    /// This remains conditional support data: source feasibility and native import are
    /// separate obligations of the retaining owner.
    /// # Errors
    /// Refuses a foreign argument, a stratum outside the exact support union,
    /// malformed support or exhausted cumulative Work.
    pub fn certify_support(
        &self,
        support: &WaveformSupport,
        max_rows: usize,
        budget: &mut Budget,
    ) -> Result<CriticalRows, PreparedTrigFailure> {
        budget.work(1, AT)?;
        if support.argument != *self.sine.coordinate()
            || self.sine.coordinate() != self.cosine.coordinate()
        {
            return Err(PreparedTrigFailure::SupportMismatch);
        }
        let intervals = u64::try_from(support.intervals.len())
            .map_err(|_| Fault::capacity(BudgetKind::RegionCells, AT))?;
        budget.check(BudgetKind::RegionCells, intervals, AT)?;
        for domain in self.domains.iter().take(self.domain_count).flatten() {
            let (lower, upper) = match domain {
                TrigSourceRow::Represented(interval) => (interval.lower, interval.upper),
                TrigSourceRow::ImportedPoint { enclosure, .. } => {
                    (enclosure.lower().get(), enclosure.upper().get())
                }
            };
            let lower = exact(lower, budget)?;
            let upper = exact(upper, budget)?;
            if !inside_support_union(&lower, &upper, &support.intervals, budget)? {
                return Err(PreparedTrigFailure::SupportMismatch);
            }
        }
        let cas = self.owner.cas().map_err(TrigLoweringError::from)?;
        Ok(check_critical_rows(&cas, support, max_rows, budget)?)
    }
}

/// A closed native stratum must be covered pointwise by the supplied union.
/// Each pass extends a reachable exact frontier; at most one more pass than
/// support components is needed even when components arrive out of order.
fn inside_support_union(
    lower: &Rational,
    upper: &Rational,
    intervals: &[nrz_bindings::readings::algebra::SupportInterval],
    budget: &mut Budget,
) -> Result<bool, PreparedTrigFailure> {
    if lower.compare(upper, budget)? == Ordering::Greater {
        return Ok(false);
    }
    let mut frontier = lower;
    let mut frontier_closed = false;
    for _ in 0..=intervals.len() {
        let mut advanced = false;
        for interval in intervals {
            let start = interval.lower.compare(frontier, budget)?;
            let reaches_frontier = start == Ordering::Less
                || (start == Ordering::Equal && (interval.lower_closed || frontier_closed));
            if !reaches_frontier {
                continue;
            }
            match interval.upper.compare(frontier, budget)? {
                Ordering::Greater => {
                    frontier = &interval.upper;
                    frontier_closed = interval.upper_closed;
                    advanced = true;
                }
                Ordering::Equal if interval.upper_closed && !frontier_closed => {
                    frontier_closed = true;
                    advanced = true;
                }
                Ordering::Less | Ordering::Equal => {}
            }
        }
        let relation = frontier.compare(upper, budget)?;
        if relation == Ordering::Greater || (relation == Ordering::Equal && frontier_closed) {
            return Ok(true);
        }
        if !advanced {
            return Ok(false);
        }
    }
    Ok(false)
}

/// Decode one selected format field exactly, including binary32 through binary64.
fn exact<P: Scalar>(value: P, budget: &mut Budget) -> Result<Rational, PreparedTrigFailure> {
    Ok(decode_binary64(value.to_f64().to_bits(), budget)?)
}

/// Reconstruct the exact claim from the frozen scalar fields, never from a caller copy.
fn claim<P: Scalar>(
    program: &SincosProgram<P>,
    magnitude: P,
    diameter: P,
    target: P,
    budget: &mut Budget,
) -> Result<SincosWidthClaim, PreparedTrigFailure> {
    let context = ArithmeticContext::new().map_err(SincosFailure::from)?;
    let pi = program.pi_evidence().enclosure();
    let (rho, sine_tail, cosine_tail) = program
        .allocation_radii()
        .ok_or(PreparedTrigFailure::ScheduleMismatch)?;
    let width = program
        .allocation_width()
        .ok_or(PreparedTrigFailure::ScheduleMismatch)?;
    Ok(SincosWidthClaim {
        format: match P::PRECISION {
            Precision::F32 => SincosBinaryFormat::Binary32,
            Precision::F64 => SincosBinaryFormat::Binary64,
        },
        degree: u32::try_from(program.degree())
            .map_err(|_| PreparedTrigFailure::ScheduleMismatch)?,
        pi_lower: exact(pi.lower().get(), budget)?,
        pi_upper: exact(pi.upper().get(), budget)?,
        quarter_upper: exact(program.quarter_guard_upper(&context)?, budget)?,
        input_magnitude: exact(magnitude, budget)?,
        input_diameter: exact(diameter, budget)?,
        rho: exact(rho, budget)?,
        sine_tail: exact(sine_tail, budget)?,
        cosine_tail: exact(cosine_tail, budget)?,
        proposed_width: decode_binary64(width.to_bits(), budget)?,
        target: exact(target, budget)?,
    })
}
