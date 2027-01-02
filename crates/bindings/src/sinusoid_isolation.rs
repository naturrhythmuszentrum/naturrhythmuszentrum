// SPDX-License-Identifier: AGPL-3.0-only
//! Physical correspondence for finite event covers.
use crate::{AdmissionError, Budget, LcWaveformBinding, Rational, SinusoidOrder, SinusoidRequest};
use nrz_cas::enclosure::sinusoid_isolation::{
    Cell, Certificate, IsolationContinuation, IsolationPlan, IsolationProposal, Predicate,
    Quantifier, Question, Window,
};
use nrz_cas::enclosure::{CoordinateBound, Interval};

use nrz_cas::limits::BudgetKind;
use nrz_cas::{Cas, Handle, Location};
use std::rc::Rc;

mod snapshot;
pub use snapshot::{HistoricalQuestion, HistoricalSinusoidIsolation};
#[cfg(test)]
mod tests;

/// Ledger origin for physical reconstruction.
const AT: Location = Location::new("physical sinusoid isolation");
/// Refuse changed origins and ill-formed requests.
const BAD: AdmissionError = AdmissionError::ValueMismatch;

/// Independent physical inputs for an ordered covering question.
#[derive(Debug)]
pub struct SinusoidIsolationRequest<'a> {
    /// Original waveform and first derivative.
    pub first: &'a SinusoidRequest<'a>,
    /// Independent second derivative of that waveform.
    pub second: &'a SinusoidRequest<'a>,
    /// Original parameter boxes in publication order.
    pub cells: &'a [Cell],
    /// Exact time faces and ownership.
    pub window: Window,
    /// Requested event class.
    pub predicate: Predicate,
    /// Scope of positive conclusions.
    pub quantifier: Quantifier,
    /// Maximum bracket width.
    pub tau: Rational,
    /// Export precision target.
    pub epsilon: Rational,
    /// Immutable source revisions in caller order.
    pub versions: &'a [u64],
}

/// Local evidence for an independently reconstructed physical question.
#[derive(Debug)]
pub struct CheckedSinusoidIsolation<'a> {
    /// Physical authority and original time domain.
    request: &'a SinusoidIsolationRequest<'a>,
    /// Ordered sum and its two derivatives.
    expressions: [Handle; 3],
    /// Registered local judgment.
    evidence: Handle,
}

/// A live traversal tied to one immutable physical declaration and source inventory.
#[derive(Debug)]
pub struct PhysicalIsolationContinuation<'a> {
    /// Original borrowed authority, never reconstructed from a history frame.
    request: &'a SinusoidIsolationRequest<'a>,
    /// Pending ordered obligations.
    owner: IsolationContinuation,
}

impl<'a> PhysicalIsolationContinuation<'a> {
    /// Admit the original forest after checking physical correspondence.
    ///
    /// # Errors
    /// Refuses invalid declarations or insufficient backing.
    pub fn begin(
        request: &'a SinusoidIsolationRequest<'a>,
        plan: IsolationPlan,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        request.run("begin", size_of::<Self>(), budget, |_, q, b| {
            Ok(Self {
                request,
                owner: IsolationContinuation::begin(q, plan, b)?,
            })
        })
    }

    /// Rebuild both derivative endpoints before visiting further nodes.
    ///
    /// # Errors
    /// Refuses invalid origins or premises. A stop preserves the pending covering.
    pub fn advance(
        &mut self,
        visits: usize,
        budget: &mut Budget,
    ) -> Result<Option<AdmissionError>, AdmissionError> {
        self.request
            .run("advance", size_of::<Self>(), budget, |cas, q, b| {
                let stop = self.owner.advance(cas, q, visits, b)?;
                Ok(stop.map(AdmissionError::from))
            })
    }

    /// Cell count and ordered mode width authenticated at admission.
    #[must_use]
    pub fn reduction_shape(&self) -> (usize, usize) {
        let parameters = &self.owner.checkpoint().parameters;
        (
            parameters.len(),
            parameters
                .first()
                .map_or(0, |row| row.len().saturating_sub(3) / 3),
        )
    }

    /// Screen the current time region and consecutive derivative orders with
    /// borrowed coefficient enclosures. Only independently replayed recipes
    /// carry evidence into a checkpoint.
    ///
    /// # Errors
    /// Refuses changed physical declarations and forwards numerical exhaustion.
    pub fn advance_screened(
        &mut self,
        visits: usize,
        budget: &mut Budget,
        screen: impl Fn(
            &[Interval],
            &Interval,
            (usize, u8, usize),
            &mut Budget,
        ) -> Result<Option<[i8; 3]>, nrz_cas::Fault>,
    ) -> Result<Option<AdmissionError>, AdmissionError> {
        self.request.run(
            "advance screened",
            size_of::<Self>(),
            budget,
            |cas, q, b| {
                let stop = self
                    .owner
                    .advance_screened(cas, q, visits, b, Some(&screen))?;
                Ok(stop.map(AdmissionError::from))
            },
        )
    }

    /// Stage an independently replayed forest while retaining traversal authority.
    /// The caller supplies the live snapshot inventory. Each live prior publication
    /// must occur exactly once because the traversal has no historical registry.
    ///
    /// # Errors
    /// Refuses exhausted staging, changed origins and failed replay.
    pub fn checkpoint(
        &self,
        history: &[&OwnedSinusoidIsolation],
        budget: &mut Budget,
    ) -> Result<(Certificate, CheckedSinusoidIsolation<'a>), AdmissionError> {
        let request = self.request;
        budget.with_work_phase("bindings.sinusoid_isolation", "checkpoint entry", |b| {
            b.work(1, AT)
        })?;
        let mut peak = self.owner.retained_bytes();
        let mut prior = Vec::new();
        if !history.is_empty() {
            budget.with_work_phase("bindings.sinusoid_isolation", "checkpoint storage", |b| {
                b.work(2, AT)
            })?;
            peak = peak
                .checked_add(std::mem::size_of_val(history) as u64)
                .ok_or(BAD)?;
            budget.check(BudgetKind::StagedPayloadBytes, peak, AT)?;
            prior.try_reserve_exact(history.len()).map_err(|_| BAD)?;
        }
        for snapshot in history {
            budget.with_work_phase("bindings.sinusoid_isolation", "checkpoint history", |b| {
                b.work(1, AT)
            })?;
            peak = peak
                .checked_add(snapshot.retained_payload_bytes())
                .ok_or(BAD)?;
            prior.push(snapshot.certificate());
        }
        self.owner.stage(&prior, budget)?;
        budget.with_retained_payload(peak, AT, |b| {
            let frame = CheckedSinusoidIsolation::encode(request, self.owner.checkpoint(), b)?;
            b.with_retained_payload(frame.capacity() as u64, AT, |b| {
                request.run("checkpoint", size_of::<Certificate>(), b, |cas, q, b| {
                    let (forest, bytes) = cas.decode_sinusoid_isolation_measured(q, &frame, b)?;
                    b.with_retained_payload(bytes, AT, |b| {
                        let proof = cas.replay_sinusoid_isolation(q, &frame, b)?;
                        Ok((forest, CheckedSinusoidIsolation::checked(request, q, proof)))
                    })
                })
            })
        })
    }
}

impl<'a> CheckedSinusoidIsolation<'a> {
    /// Retain the whole proposal, including pending leaves on search exhaustion.
    /// # Errors
    /// Refuses invalid originals or failure to reserve the initial covering.
    /// Exhaustion in shared preparation yields the pending roots and stop reason.
    pub fn propose(
        request: &SinusoidIsolationRequest<'_>,
        plan: IsolationPlan,
        budget: &mut Budget,
    ) -> Result<IsolationProposal, AdmissionError> {
        request.run(
            "propose",
            size_of::<IsolationProposal>(),
            budget,
            |cas, q, b| Ok(cas.isolate_sinusoid(q, plan, b)?),
        )
    }

    /// Write portable evidence while the caller keeps the original forest.
    /// # Errors
    /// Refuses invalid requests, malformed frames or insufficient resources.
    pub fn encode(
        request: &SinusoidIsolationRequest<'_>,
        forest: &Certificate,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, AdmissionError> {
        request.run("encode", size_of::<Vec<u8>>(), budget, |cas, q, b| {
            Ok(cas.encode_sinusoid_isolation(q, forest, b)?)
        })
    }

    /// Independently check a portable forest in the receiving graph.
    /// # Errors
    /// Refuses changed questions, invalid evidence or insufficient resources.
    pub fn replay(
        request: &'a SinusoidIsolationRequest<'a>,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        request.run("replay", size_of::<Self>(), budget, |cas, q, b| {
            let evidence = cas.replay_sinusoid_isolation(q, bytes, b)?;
            Ok(Self::checked(request, q, evidence))
        })
    }

    /// Compare a local judgment to the original question and the entire forest.
    /// # Errors
    /// Refuses stale or foreign citations, mismatches and exhausted budgets.
    pub fn attach(
        request: &'a SinusoidIsolationRequest<'a>,
        evidence: &Handle,
        forest: &Certificate,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        request.run("attach", size_of::<Self>(), budget, |cas, q, b| {
            cas.sinusoid_isolation_claim(evidence, q, forest, b)?;
            Ok(Self::checked(request, q, evidence.clone()))
        })
    }

    /// All publication charges precede the evidence transaction.
    fn checked(
        request: &'a SinusoidIsolationRequest<'a>,
        q: &Question<'_>,
        evidence: Handle,
    ) -> Self {
        Self {
            request,
            expressions: [
                q.first.source.clone(),
                q.first.target.clone(),
                q.second.clone(),
            ],
            evidence,
        }
    }

    /// Authenticated physical request.
    #[must_use]
    pub const fn request(&self) -> &SinusoidIsolationRequest<'a> {
        self.request
    }

    /// Original ordered sum.
    #[must_use]
    pub const fn source_expression(&self) -> &Handle {
        &self.expressions[0]
    }

    /// Checked slope.
    #[must_use]
    pub const fn first_derivative_expression(&self) -> &Handle {
        &self.expressions[1]
    }

    /// Checked curvature.
    #[must_use]
    pub const fn second_derivative_expression(&self) -> &Handle {
        &self.expressions[2]
    }

    /// Graph-local covering judgment.
    #[must_use]
    pub const fn evidence(&self) -> &Handle {
        &self.evidence
    }
}

impl SinusoidIsolationRequest<'_> {
    /// Preflight both inventories before either endpoint is admitted.
    fn run<T>(
        &self,
        phase: &'static str,
        output: usize,
        budget: &mut Budget,
        action: impl FnOnce(&mut Cas, &Question<'_>, &mut Budget) -> Result<T, AdmissionError>,
    ) -> Result<T, AdmissionError> {
        budget.with_work_phase("bindings.sinusoid_isolation", phase, |b| {
            b.work(1, AT)?;
            b.check(BudgetKind::OutputBytes, output as u64, AT)?;
            self.origins(b)?;
            self.scope(b)?;
            let domain = self.first.owner.context();
            let mut cas = domain.engine()?;
            self.first.endpoints(&mut cas, b, |cas, first, b| {
                self.second.endpoints(cas, b, |cas, second, b| {
                    let question = Question {
                        first: nrz_cas::enclosure::sinusoid_derivative::Question { ..*first },
                        second: second.target,
                        cells: self.cells,
                        window: self.window.clone(),
                        predicate: self.predicate,
                        quantifier: self.quantifier,
                        tau: self.tau.clone(),
                        epsilon: self.epsilon.clone(),
                        versions: self.versions,
                    };
                    action(cas, &question, b)
                })
            })
        })
    }

    /// Preserve source identity across both independently declared targets.
    fn origins(&self, b: &mut Budget) -> Result<(), AdmissionError> {
        let (x, y) = (self.first, self.second);
        // Five origin fields plus twelve scope units cover nine fields and four handle pairs.
        b.work(5, AT)?;
        if x.order != SinusoidOrder::First
            || y.order != SinusoidOrder::Second
            || !Rc::ptr_eq(x.owner, y.owner)
            || !x.declaration.root().shares_allocation(y.declaration.root())
        {
            return Err(BAD);
        }
        x.check(b)?;
        y.check(b)?;
        let [.., left, _] = x.declaration.positions() else {
            return Err(BAD);
        };
        let [.., right, _] = y.declaration.positions() else {
            return Err(BAD);
        };
        if x.bindings.len() != y.bindings.len() {
            return Err(BAD);
        }
        // One visit per paired row plus original key bytes under the isolation decision.
        let rows = u64::try_from(x.bindings.len()).map_err(|_| AdmissionError::ResourceLimit)?;
        let work = rows
            .checked_add(LcWaveformBinding::key_bytes(x.bindings)?)
            .ok_or(AdmissionError::ResourceLimit)?;
        b.work(work, AT)?;
        for (j, (a, c)) in x.bindings.iter().zip(y.bindings).enumerate() {
            LcWaveformBinding::same_binding(a, c)?;
            if x.position(j)? != y.position(j)? {
                return Err(BAD);
            }
        }
        let inputs = x.declaration.requested();
        let other = y.declaration.requested();
        if left != right || inputs.len() != other.len() {
            return Err(BAD);
        }
        for (i, (a, c)) in inputs.iter().zip(other).enumerate() {
            b.work(1, AT)?;
            if i >= 4 && (i - 4) % 5 >= 3 {
                continue;
            }
            if a.coordinates != c.coordinates || x.schedules[i].len() != y.schedules[i].len() {
                return Err(BAD);
            }
            for (p, q) in x.schedules[i].iter().zip(y.schedules[i]) {
                b.work(1, AT)?;
                if p != q {
                    return Err(BAD);
                }
            }
        }
        Ok(())
    }

    /// Bind each box to free original inputs, preserving order and multiplicity across cells.
    fn scope(&self, b: &mut Budget) -> Result<(), AdmissionError> {
        // Complete the fixed 5 + 12 tariff of dec:nrz:descriptor-binding-sinusoid-isolation.
        b.work(12, AT)?;
        if self.cells.is_empty() || self.versions.is_empty() {
            return Err(BAD);
        }
        for n in [self.cells.len(), self.versions.len()] {
            b.check(BudgetKind::MatrixEntries, n as u64, AT)?;
        }
        for r in [
            &self.tau,
            &self.epsilon,
            &self.window.lower.a,
            &self.window.lower.b,
            &self.window.upper.a,
            &self.window.upper.b,
        ] {
            r.check(b, AT)?;
            let (n, d) = r.component_bits();
            b.work(n.div_ceil(8) + d.div_ceil(8), AT)?;
        }
        if self.tau.is_negative()
            || self.tau.is_zero()
            || self.epsilon.is_negative()
            || self.epsilon.is_zero()
        {
            return Err(BAD);
        }
        validate_window(&self.window, b)?;
        let cas = self.first.owner.cas()?;
        let time = &self.first.declaration.requested()[0].coordinates;
        let header = cas.expression_header(time, b)?;
        for cell in self.cells {
            b.work(1, AT)?;
            b.check(BudgetKind::MatrixEntries, cell.bounds.len() as u64, AT)?;
            validate_witness(cell, self.quantifier)?;
            for (i, bound) in cell.bounds.iter().enumerate() {
                b.work(1 + i as u64, AT)?;
                let h = &bound.coordinate;
                if h == time
                    || cell.bounds[..i].iter().any(|old| &old.coordinate == h)
                    || cas.expression_header(h, b)? != header
                {
                    return Err(BAD);
                }
                let (nrz_cas::syntax::Operator::Free(key), _) = cas.expression(h, b)? else {
                    return Err(BAD);
                };
                b.work(key.len() as u64, AT)?;
                if !matches!(
                    self.first.owner.declarations().get(key),
                    Some(crate::Declaration::Input { .. })
                ) {
                    return Err(BAD);
                }
                if let Some(point) = &cell.point {
                    validate_member(&bound.interval, &point[i], b)?;
                }
            }
        }
        Ok(())
    }
}

/// Authenticate the complete witness arity before indexing any coefficient.
fn validate_witness(cell: &Cell, quantifier: Quantifier) -> Result<(), AdmissionError> {
    if cell.point.is_some() != (quantifier == Quantifier::Existential)
        || cell
            .point
            .as_ref()
            .is_some_and(|p| p.len() != cell.bounds.len())
    {
        return Err(BAD);
    }
    Ok(())
}

/// Numerical reference points cannot stand in for original box membership.
fn validate_member(
    domain: &Interval,
    value: &Rational,
    b: &mut Budget,
) -> Result<(), AdmissionError> {
    if !domain.contains(&Interval::singleton(value, b)?, b)? {
        return Err(BAD);
    }
    Ok(())
}

/// Preflight orders exact faces before cas.admit builds endpoint syntax.
fn validate_window(w: &Window, b: &mut Budget) -> Result<(), AdmissionError> {
    if w.lower == w.upper {
        return if w.owned == [true, true] {
            Ok(())
        } else {
            Err(BAD)
        };
    }
    let a = w.upper.a.sub(&w.lower.a, b)?;
    let delta = w.upper.b.sub(&w.lower.b, b)?;
    if delta.is_zero() {
        return if a.is_negative() { Err(BAD) } else { Ok(()) };
    }
    let mut powers = [
        Rational::from_ratio(16, 5, b)?,
        Rational::from_ratio(-4, 239, b)?,
    ];
    let factors = [
        Rational::from_ratio(-1, 25, b)?,
        Rational::from_ratio(-1, 57_121, b)?,
    ];
    let mut sum = Rational::zero();
    for index in 0..=u32::MAX {
        b.work(1, AT)?;
        let odd = Rational::from_ratio(2 * i64::from(index) + 1, 1, b)?;
        let mut next = sum.clone();
        let mut error = Rational::zero();
        for (power, factor) in powers.iter_mut().zip(&factors) {
            let term = power.div(&odd, b)?;
            next = next.add(&term, b)?;
            error = error.add(
                &if term.is_negative() {
                    term.negated(b)?
                } else {
                    term
                },
                b,
            )?;
            *power = power.mul(factor, b)?;
        }
        let center = a.add(&delta.mul(&sum, b)?, b)?;
        let radius = error.mul(&delta, b)?;
        if center.sub(&radius, b)?.is_negative() == center.add(&radius, b)?.is_negative() {
            return if center.is_negative() {
                Err(BAD)
            } else {
                Ok(())
            };
        }
        sum = next;
    }
    Err(AdmissionError::ResourceLimit)
}

/// Ordered physical source and exact publication selected before authentication.
#[derive(Debug)]
pub struct SinusoidIsolationSource {
    /// Original funded input ordinal.
    pub use_ordinal: usize,
    /// Original channel ordinal.
    pub channel: usize,
    /// Original graph symbol including its companion role.
    pub symbol: crate::ManagedSymbol,
    /// Original selected coordinate.
    pub entry: usize,
    /// Publication nonce, descriptor slot and generation, mask slot and generation.
    pub publication: [u64; 5],
}

/// Sealed local forest retaining the physical authority independently of request borrows.
#[derive(Debug)]
pub struct OwnedSinusoidIsolation {
    /// Physical graph owner with immutable original declaration rows.
    _owner: Rc<crate::CheckedDeclarations>,
    /// Complete original correspondence.
    authority: crate::LcWaveformDeclarationToken,
    /// Ordered sum, slope, curvature and local receipt.
    handles: [Handle; 4],
    /// Original boxes in root order.
    cells: Vec<Cell>,
    /// Original question fields.
    window: Window,
    /// Event class and scope.
    selection: (Predicate, Quantifier),
    /// Maximum width and face error.
    limits: [Rational; 2],
    /// Authenticated terminal and split evidence.
    forest: Certificate,
    /// Ordered original versions carried by the claim.
    versions: Vec<u64>,
    /// Ordered original source expectations.
    sources: Vec<SinusoidIsolationSource>,
    /// Measured resident backing and inline storage for the moved evidence.
    retained: u64,
    /// Optional owned versioned frame captured before the two requests expire.
    frame: Option<Box<[u8]>>,
}

/// Refusal keeps all three transferred owners available for retry.
type AttachmentRefusal = (
    AdmissionError,
    Certificate,
    Vec<Cell>,
    Vec<SinusoidIsolationSource>,
);

/// Direct allocation including spare slots.
const fn backing<T>(items: &Vec<T>) -> u64 {
    (items.capacity() as u64).saturating_mul(size_of::<T>() as u64)
}

/// Return simultaneous input backing and the part that moves into the owner.
fn inventory(
    request: &SinusoidIsolationRequest<'_>,
    cells: &Vec<Cell>,
    forest: &Certificate,
    sources: &Vec<SinusoidIsolationSource>,
    budget: &mut Budget,
) -> Result<(u64, u64), AdmissionError> {
    let borrowed = forest.backing_bytes(budget)?;
    let fixed = question_backing(request, cells, budget)?
        .checked_add(size_of::<OwnedSinusoidIsolation>() as u64)
        .and_then(|n| n.checked_add(backing(sources)))
        .ok_or(AdmissionError::ResourceLimit)?;
    Ok((
        fixed
            .checked_add(borrowed)
            .ok_or(AdmissionError::ResourceLimit)?,
        fixed,
    ))
}

/// Shared question backing excluding the inline shell and separately held versions.
fn question_backing(
    request: &SinusoidIsolationRequest<'_>,
    cells: &Vec<Cell>,
    budget: &mut Budget,
) -> Result<u64, AdmissionError> {
    let mut fixed = 0_u64;
    let mut add = |bytes| -> Result<(), AdmissionError> {
        fixed = fixed
            .checked_add(bytes)
            .ok_or(AdmissionError::ResourceLimit)?;
        Ok(())
    };
    add(backing(cells))?;
    for value in [
        &request.window.lower.a,
        &request.window.lower.b,
        &request.window.upper.a,
        &request.window.upper.b,
        &request.tau,
        &request.epsilon,
    ] {
        add(value.limb_bytes())?;
    }
    for cell in cells {
        budget.work(1, AT)?;
        add(backing::<CoordinateBound>(&cell.bounds))?;
        budget.work(cell.bounds.len() as u64, AT)?;
        for bound in &cell.bounds {
            add(bound.interval.lower().limb_bytes())?;
            add(bound.interval.upper().limb_bytes())?;
        }
        if let Some(point) = &cell.point {
            budget.work(point.len() as u64, AT)?;
            add(backing(point))?;
            for value in point {
                add(value.limb_bytes())?;
            }
        }
    }
    Ok(fixed)
}

impl OwnedSinusoidIsolation {
    /// Authenticate a moved certificate against independently supplied physical originals.
    /// The moved cells are the original guards used during attachment.
    /// # Errors
    /// Returns the reason, original forest, cells and sources on any refusal.
    #[expect(
        clippy::result_large_err,
        reason = "refusal must work without allocation"
    )]
    pub fn attach(
        request: SinusoidIsolationRequest<'_>,
        cells: Vec<Cell>,
        evidence: &Handle,
        forest: Certificate,
        sources: Vec<SinusoidIsolationSource>,
        budget: &mut Budget,
    ) -> Result<Self, AttachmentRefusal> {
        Self::retain(request, cells, evidence, forest, sources, false, budget)
    }

    /// Authenticate and capture the physical declaration for detached replay.
    /// # Errors
    /// Returns the original allocations and reason on every refusal.
    #[expect(
        clippy::result_large_err,
        reason = "return the moved allocations intact"
    )]
    pub fn attach_portable(
        request: SinusoidIsolationRequest<'_>,
        cells: Vec<Cell>,
        evidence: &Handle,
        forest: Certificate,
        sources: Vec<SinusoidIsolationSource>,
        budget: &mut Budget,
    ) -> Result<Self, AttachmentRefusal> {
        Self::retain(request, cells, evidence, forest, sources, true, budget)
    }

    /// Transfer the three caller allocations together after the final check.
    #[expect(
        clippy::result_large_err,
        reason = "return the moved allocations intact"
    )]
    fn retain(
        request: SinusoidIsolationRequest<'_>,
        cells: Vec<Cell>,
        evidence: &Handle,
        forest: Certificate,
        sources: Vec<SinusoidIsolationSource>,
        portable: bool,
        budget: &mut Budget,
    ) -> Result<Self, AttachmentRefusal> {
        let prepared =
            inventory(&request, &cells, &forest, &sources, budget).and_then(|(original, fixed)| {
                budget.with_retained_payload(original, AT, |b| {
                    Self::prepare(
                        request,
                        &cells,
                        evidence,
                        &forest,
                        &sources,
                        (fixed, portable),
                        b,
                    )
                })
            });
        match prepared {
            Ok(prepared) => Ok(Self {
                cells,
                sources,
                ..prepared
            }),
            Err(error) => Err((error, forest, cells, sources)),
        }
    }

    /// Keep the caller's allocations borrowed through the last fallible debit.
    #[expect(
        clippy::too_many_lines,
        reason = "one transfer boundary holds every moved input through the last refusal"
    )]
    fn prepare(
        request: SinusoidIsolationRequest<'_>,
        cells: &[Cell],
        evidence: &Handle,
        forest: &Certificate,
        sources: &[SinusoidIsolationSource],
        (fixed, portable): (u64, bool),
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        budget.work(1, AT)?;
        if sources.len().checked_mul(5) != Some(request.versions.len()) || sources.is_empty() {
            return Err(BAD);
        }
        let physical = SinusoidIsolationRequest { cells, ..request };
        let checked = CheckedSinusoidIsolation::attach(&physical, evidence, forest, budget)?;
        let original = physical.first;
        let mut ordered = sources.iter().zip(physical.versions.as_chunks::<5>().0);
        for binding in original.bindings {
            budget.work(1, AT)?;
            for symbol in [
                Some(binding.symbols.value()),
                binding.symbols.bound(),
                binding.symbols.error(),
            ]
            .into_iter()
            .flatten()
            {
                budget.work(1, AT)?;
                let (source, version) = ordered.next().ok_or(BAD)?;
                if source.symbol.node() != symbol.node()
                    || source.entry != binding.selection
                    || &source.publication != version
                    || source.publication[0] == 0
                {
                    return Err(BAD);
                }
            }
        }
        if ordered.next().is_some() {
            return Err(BAD);
        }
        budget.work(5, AT)?;
        let handles = [
            checked.expressions[0].clone(),
            checked.expressions[1].clone(),
            checked.expressions[2].clone(),
            checked.evidence,
        ];
        let authority = original.token.share(budget)?;
        let owner = Rc::clone(original.owner);
        let wire = CheckedSinusoidIsolation::encode(&physical, forest, budget)?;
        // Canonical comparison already reserves the input length. Carry its slack
        // through that phase and check the whole wire during reconstruction.
        budget.check(BudgetKind::StagedPayloadBytes, backing(&wire), AT)?;
        let slack = backing(&wire).checked_sub(wire.len() as u64).ok_or(BAD)?;
        let forest = budget.with_retained_payload(slack, AT, |b| {
            physical.run("retain", size_of::<Self>(), b, |cas, q, b| {
                Ok(cas.decode_sinusoid_isolation(q, &wire, b)?)
            })
        })?;
        let frame =
            if portable {
                budget.work(1, AT)?;
                let overlap = backing(&wire)
                    .checked_add(forest.backing_bytes(budget)?)
                    .ok_or(AdmissionError::ResourceLimit)?;
                Some(budget.with_retained_payload(overlap, AT, |b| {
                    snapshot::capture(&physical, &wire, b)
                })?)
            } else {
                None
            };
        drop(wire);
        let captured = if let Some(bytes) = &frame {
            budget.work(1, AT)?;
            bytes.len() as u64
        } else {
            0
        };
        let measured = forest.backing_bytes(budget)?;
        let version_bytes = (physical.versions.len() as u64)
            .checked_mul(8)
            .ok_or(AdmissionError::ResourceLimit)?;
        let retained = fixed
            .checked_add(captured)
            .and_then(|n| n.checked_add(measured))
            .and_then(|n| n.checked_add(version_bytes))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.check(BudgetKind::OutputBytes, retained, AT)?;
        budget.check(
            BudgetKind::StagedPayloadBytes,
            measured
                .checked_add(captured)
                .and_then(|n| n.checked_add(version_bytes))
                .ok_or(AdmissionError::ResourceLimit)?,
            AT,
        )?;
        budget.work(physical.versions.len() as u64, AT)?;
        let mut versions = Vec::new();
        versions
            .try_reserve_exact(physical.versions.len())
            .map_err(|_| AdmissionError::ResourceLimit)?;
        versions.extend_from_slice(physical.versions);
        let SinusoidIsolationRequest {
            window,
            predicate,
            quantifier,
            tau,
            epsilon,
            ..
        } = physical;
        Ok(Self {
            _owner: owner,
            authority,
            handles,
            cells: Vec::new(),
            window,
            selection: (predicate, quantifier),
            limits: [tau, epsilon],
            forest,
            versions,
            sources: Vec::new(),
            retained,
            frame,
        })
    }

    /// Match the original waveform declaration, including its event level.
    ///
    /// # Errors
    /// Rejects different physical authority or insufficient comparison Work.
    pub fn check_same_waveform(
        &self,
        expected: &Self,
        budget: &mut Budget,
    ) -> Result<(), AdmissionError> {
        self.authority.check_same(&expected.authority, budget)
    }

    /// Whole checked covering forest.
    #[must_use]
    pub const fn certificate(&self) -> &Certificate {
        &self.forest
    }

    /// Original guards.
    #[must_use]
    pub fn cells(&self) -> &[Cell] {
        &self.cells
    }

    /// Exact time region.
    #[must_use]
    pub const fn window(&self) -> &Window {
        &self.window
    }

    /// Requested event class and scope.
    #[must_use]
    pub const fn selection(&self) -> (Predicate, Quantifier) {
        self.selection
    }

    /// Maximum width and export precision in order.
    #[must_use]
    pub const fn limits(&self) -> &[Rational; 2] {
        &self.limits
    }

    /// Original dependencies in evidence order.
    #[must_use]
    pub fn sources(&self) -> &[SinusoidIsolationSource] {
        &self.sources
    }

    /// Original revisions.
    #[must_use]
    pub fn versions(&self) -> &[u64] {
        &self.versions
    }

    /// Original ordered expressions and covering judgment.
    #[must_use]
    pub const fn handles(&self) -> &[Handle; 4] {
        &self.handles
    }

    /// Evidence residence allowance including the inline record.
    #[must_use]
    pub const fn retained_payload_bytes(&self) -> u64 {
        self.retained
    }
}
