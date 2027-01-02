// SPDX-License-Identifier: AGPL-3.0-only
//! Successful proposals retain checked shared premises in the graph.
//! Only independent replay publishes a sinusoid isolation theorem.
use super::checker::{at, before, constants, disposition, equality, hull, premises};
use super::range::{GRID, Scope, sign};
use super::{
    AT, Anchor, Budget, BudgetKind, Cas, Certificate, Disposition, Face, Fault, FiniteSumRecipe,
    Interval, Leaf, Node, PiBoundCertificate, Predicate, Question, Rational, Reduction,
    SincosTaylorClaim, Status, ValueEvidence, Window, invalid, size,
};
use std::cmp::Ordering;

/// Owned search result, independently encodable after a resource stop.
#[derive(Debug)]
pub struct IsolationProposal {
    /// Entire covering including pending obligations.
    pub certificate: Certificate,
    /// Caller limit reached during subdivision, distinct from a planned stop.
    pub exhausted: Option<Fault>,
}

/// Portable equality at one exact face of the original question.
#[derive(Debug)]
pub struct SuppliedAnchor {
    /// Candidate subdivision face.
    pub face: Face,
    /// Equality for the requested function (first derivative for extrema).
    pub equality: Vec<u8>,
    /// Additional first derivative equality for a quadratic contact.
    pub stationary: Option<Vec<u8>>,
    /// Optional wider hull for strict two-sided evidence.
    pub neighborhood: Option<Window>,
}

/// Finite search inputs. Proof frames are consumed once per forest.
#[derive(Debug)]
pub struct IsolationPlan {
    /// Total records, including every initial cell.
    pub nodes: usize,
    /// Deepest admitted child.
    pub depth: u32,
    /// Maximum numerical and cut refinements per node.
    pub attempts: u32,
    /// Maximum supplied face inventory.
    pub anchor_limit: usize,
    /// Maximum simultaneous retained terminal recipes.
    pub evidence: usize,
    /// Ordered exact substitutions.
    pub anchors: Vec<SuppliedAnchor>,
    /// Common checked phase reduction.
    pub pi: PiBoundCertificate,
    /// Ordered residual preparations, one per attempt.
    pub schedule: Vec<SincosTaylorClaim>,
    /// Original ordered derivative proof frames.
    pub derivatives: [Vec<u8>; 2],
    /// Original coefficient evidence in cell order.
    pub parameters: Vec<Vec<ValueEvidence>>,
}

/// Prepay acquisition and disposal, independent of physical vector widths.
fn reserve<T>(n: usize, b: &mut Budget) -> Result<Vec<T>, Fault> {
    b.work(2, AT)?;
    let mut items = Vec::new();
    items
        .try_reserve_exact(n)
        .map_err(|_| Fault::allocation(AT))?;
    Ok(items)
}

/// Exact rational midpoint or bounded inner dyadic approximation.
fn bisect(
    w: &Window,
    pi: &Interval,
    attempts: u32,
    cursor: &mut u32,
    b: &mut Budget,
) -> Result<Option<Face>, Fault> {
    let two = Rational::from_ratio(2, 1, b)?;
    if w.lower.b.is_zero() && w.upper.b.is_zero() {
        return Ok(Some(Face {
            a: w.lower.a.add(&w.upper.a, b)?.div(&two, b)?,
            b: Rational::zero(),
        }));
    }
    let left = at(&w.lower, pi, b)?;
    let right = at(&w.upper, pi, b)?;
    let middle = left.upper().add(right.lower(), b)?.div(&two, b)?;
    for step in *cursor..attempts {
        b.work(1, AT)?;
        let scale = two.pow(i64::from(step) + 16, b)?;
        let a = middle.mul(&scale, b)?.floor(b)?.div(&scale, b)?;
        let cut = Face {
            a,
            b: Rational::zero(),
        };
        if before(&w.lower, &cut, pi, b)? && before(&cut, &w.upper, pi, b)? {
            return Ok(Some(cut));
        }
        *cursor = step + 1;
    }
    Ok(None)
}

/// Select a quadrant only if the entire shifted argument fits its checked radius.
fn reduce(
    u: &Interval,
    pi: &Interval,
    claim: &SincosTaylorClaim,
    b: &mut Budget,
) -> Result<Reduction, Fault> {
    let center = u.lower().add(u.upper(), b)?;
    let midpoint = pi
        .lower()
        .add(pi.upper(), b)?
        .div(&Rational::from_ratio(2, 1, b)?, b)?;
    let nearest = center
        .div(&midpoint, b)?
        .add(&Rational::from_ratio(1, 2, b)?, b)?
        .floor(b)?;
    let Some(index) = nearest.integer_exponent(b)? else {
        return Ok(Reduction::Full);
    };
    let shift = Interval::singleton(&Rational::from_ratio(index, 2, b)?, b)?;
    let residual = u.sub(&shift.mul(pi, GRID, b)?, GRID, b)?;
    if residual.abs(GRID, b)?.upper().compare(&claim.radius, b)? == Ordering::Greater {
        return Ok(Reduction::Full);
    }
    b.work(2, AT)?;
    Ok(Reduction::Taylor(index, Box::new(claim.clone())))
}

/// A borrowed query expires before the active leaf can move. A reader can
/// decline a query or propose strict signs, but cannot supply proof edges.
type Screen<'a> = dyn Fn(&[Interval], &Interval, (usize, u8, usize), &mut Budget) -> Result<Option<[i8; 3]>, Fault>
    + 'a;

/// Local immutable premises for one visit.
struct Attempt<'a> {
    /// Cell ordinal within the reauthenticated question.
    root: usize,
    /// Original numerical scope.
    scope: Scope<'a>,
    /// Requested predicate and tolerance.
    question: &'a Question<'a>,
    /// Checked conditional Taylor theorem.
    claim: &'a SincosTaylorClaim,
    /// Optional synchronous sign proposals for the current premise only.
    screen: Option<&'a Screen<'a>>,
    /// First pass for the requested predicate.
    order: u8,
}

impl Attempt<'_> {
    /// Evaluate consecutive orders using a single joint circular evaluation per mode.
    fn ranges<const N: usize>(
        &self,
        time: &Interval,
        b: &mut Budget,
    ) -> Result<[FiniteSumRecipe; N], Fault> {
        let [epoch, _, _, modes @ ..] = self.scope.values else {
            return Err(invalid());
        };
        let delta = time.sub(epoch, GRID, b)?;
        let mut reductions = reserve(modes.len() / 3, b)?;
        for [frequency, _, _] in modes.as_chunks::<3>().0 {
            b.work(1, AT)?;
            reductions.push(reduce(
                &frequency.mul(&delta, GRID, b)?,
                self.scope.pi,
                self.claim,
                b,
            )?);
        }
        let zero = Interval::singleton(&Rational::zero(), b)?;
        let mut sums = std::array::from_fn::<_, N, _>(|_| zero.clone());
        self.scope
            .evaluate(time, self.order, &mut sums, &reductions, b)?;
        // Move the original backing once. Each additional recipe needs its
        // own vector, quadrant bytes and prepaid boxed theorem edges.
        let mut owners = std::array::from_fn::<_, N, _>(|_| Vec::new());
        let (first, rest) = owners.split_first_mut().ok_or_else(invalid)?;
        for copy in rest {
            *copy = reserve(reductions.len(), b)?;
            for reduction in &reductions {
                b.work(1, AT)?;
                if matches!(reduction, Reduction::Taylor(..)) {
                    b.work(10, AT)?;
                }
                copy.push(reduction.clone());
            }
        }
        *first = reductions;
        let mut rows = owners.into_iter();
        Ok(sums.map(|claimed| FiniteSumRecipe {
            claimed,
            reductions: rows.next().unwrap_or_default(),
        }))
    }

    /// Check the exact boundary and the closed remainder under the same theorem.
    fn endpoint(
        &self,
        w: &Window,
        supplied: &SuppliedAnchor,
        right: bool,
        b: &mut Budget,
    ) -> Result<Option<Leaf>, Fault> {
        let owned = w.owned[usize::from(right)];
        let quadratic = supplied.stationary.is_some();
        let mut region = w.clone();
        let pi = self.scope.pi;
        let both = owned && (quadratic || self.question.predicate != Predicate::Level);
        if both && let Some(extra) = &supplied.neighborhood {
            if before(&extra.lower, &w.lower, pi, b)? {
                region.lower = extra.lower.clone();
            }
            if before(&w.upper, &extra.upper, pi, b)? {
                region.upper = extra.upper.clone();
            }
        }
        let region = &region;
        if both
            && (!before(&region.lower, &supplied.face, pi, b)?
                || !before(&supplied.face, &region.upper, pi, b)?)
        {
            return Ok(None);
        }
        let time = hull(region, pi, b)?;
        let recipe = if quadratic {
            let [_, _, curvature] = self.ranges(&time, b)?;
            curvature
        } else {
            let [_, slope] = self.ranges(&time, b)?;
            slope
        };
        let direction = sign(&recipe.claimed, b)?;
        let count = if quadratic { 3 } else { 2 };
        if direction == 0
            || self
                .screen(&time, count, b)?
                .is_some_and(|row| row[count - 1] != direction)
        {
            return Ok(None);
        }
        let extra = supplied.stationary.as_ref().map_or(0, Vec::len);
        b.work(
            size(supplied.equality.len(), AT)?
                .saturating_add(size(extra, AT)?)
                .saturating_add(4),
            AT,
        )?;
        let law = supplied.stationary.as_ref().map_or_else(
            || Anchor::Simple(both.then(|| region.clone())),
            |proof| Anchor::Quadratic(region.clone(), proof.clone()),
        );
        Ok(Some(Leaf::Endpoint(
            right,
            supplied.equality.clone(),
            law,
            recipe,
            action(self.question, owned, direction, quadratic),
        )))
    }

    /// Preserve a valid whole-hull enclosure when a sign test is inconclusive.
    fn classify(
        &self,
        w: &Window,
        anchors: &[SuppliedAnchor],
        ordinal: u32,
        b: &mut Budget,
    ) -> Result<Leaf, Fault> {
        for proof in anchors {
            b.work(2, AT)?;
            if (proof.face == w.lower || proof.face == w.upper)
                && let Some(item) = self.endpoint(w, proof, proof.face == w.upper, b)?
            {
                return Ok(item);
            }
        }
        let region = hull(w, self.scope.pi, b)?;
        let signs = self.screen(&region, 2, b)?;
        if signs == Some([0; 3]) {
            return Ok(Leaf::Unresolved(ordinal, None));
        }
        let [value, trend] = self.ranges(&region, b)?;
        let level = sign(&value.claimed, b)?;
        if level != 0 && signs.is_none_or(|row| row[0] == level) {
            return Ok(Leaf::RootFree(value));
        }
        let direction = sign(&trend.claimed, b)?;
        if direction != 0
            && signs.is_none_or(|row| row[1] == direction)
            && region.width(b)?.compare(&self.question.tau, b)? != Ordering::Greater
        {
            let lower = at(&w.lower, self.scope.pi, b)?;
            let upper = at(&w.upper, self.scope.pi, b)?;
            let [left] = self.ranges(&lower, b)?;
            let [right] = self.ranges(&upper, b)?;
            if self
                .screen(&lower, 1, b)?
                .is_none_or(|row| row[0] == -direction)
                && self
                    .screen(&upper, 1, b)?
                    .is_none_or(|row| row[0] == direction)
                && sign(&left.claimed, b)? == -direction
                && sign(&right.claimed, b)? == direction
            {
                return Ok(Leaf::Isolated(
                    [left, right, trend],
                    action(self.question, true, direction, false),
                ));
            }
        }
        Ok(Leaf::Unresolved(ordinal, Some(value)))
    }

    /// The exact route accepts either strict direction after independent checking.
    fn screen(
        &self,
        time: &Interval,
        count: usize,
        b: &mut Budget,
    ) -> Result<Option<[i8; 3]>, Fault> {
        let Some(query) = self.screen else {
            return Ok(None);
        };
        b.work(1, AT)?;
        let row = query(self.scope.values, time, (self.root, self.order, count), b)?;
        Ok(Some(row.unwrap_or_default()))
    }
}

/// Derive the unique admitted disposition through the existing predicate table.
fn action(q: &Question<'_>, owned: bool, sign: i8, quadratic: bool) -> Disposition {
    if !owned {
        return Disposition::Excluded;
    }
    if disposition(q, true, sign, quadratic, Disposition::Emit).is_ok() {
        Disposition::Emit
    } else {
        Disposition::Opposite
    }
}

/// Count exact terminal owners independently of the native event disposition.
fn recipes(item: &Leaf) -> usize {
    match item {
        Leaf::Isolated(..) => 3,
        Leaf::Unresolved(_, last) => usize::from(last.is_some()),
        _ => 1,
    }
}

/// Durable cursor at the stack head. An interrupted attempt consumes its position.
#[derive(Debug, Default)]
struct Progress {
    /// Number of claims already entered for this obligation.
    started: usize,
    /// First anchor whose interior membership is still undecided.
    cursor: usize,
    /// Anchor visit already funded before an interrupted comparison.
    prepaid: Option<usize>,
    /// Next dyadic precision to inspect.
    step: u32,
    /// Latest completed enclosure during search or terminal awaiting acquisition.
    result: Option<Leaf>,
    /// Checked seam waiting for its child pair.
    seam: Option<Face>,
}

/// Ordered controller storage.
#[derive(Debug)]
struct Controller {
    /// Progress of the single active stack head.
    progress: Progress,
    /// A finalized pending obligation survives subsequent calls.
    incomplete: bool,
    /// Pending node and owning cell.
    stack: Vec<(usize, usize)>,
    /// Original roots.
    roots: Vec<usize>,
    /// Live recipe inventory.
    retained: usize,
}

/// Initialize a pending region before attempting any proof.
fn pending(parent: Option<usize>, depth: u32, window: Window) -> Node {
    Node {
        parent,
        depth,
        window,
        status: Status::Terminal(Box::new(Leaf::Unresolved(0, None))),
    }
}

/// Physical backing is independent of the logical tariff.
fn backing<T>(count: usize) -> Result<u64, Fault> {
    size(count, AT)?
        .checked_mul(size_of::<T>() as u64)
        .ok_or_else(invalid)
}

impl IsolationPlan {
    /// Bound simultaneous traversal, coefficient, candidate and evidence owners.
    pub(super) fn admission(&self, q: &Question<'_>, b: &mut Budget) -> Result<u64, Fault> {
        let p = q.cells.len();
        if p == 0
            || backing::<Node>(self.nodes)? > isize::MAX as u64
            || p > self.nodes
            || self.parameters.len() != p
            || self.anchors.len() > self.anchor_limit
            || self.schedule.len() > self.attempts as usize
        {
            return Err(invalid());
        }
        b.check(BudgetKind::OutputBytes, backing::<Node>(self.nodes)?, AT)?;
        b.check(BudgetKind::ProofNodes, size(self.anchor_limit, AT)?, AT)?;
        b.check(BudgetKind::ProofNodes, size(self.parameters.len(), AT)?, AT)?;
        b.check(BudgetKind::ProofNodes, size(self.nodes, AT)?, AT)?;
        b.check(BudgetKind::ProofNodes, size(self.evidence, AT)?, AT)?;
        b.check(BudgetKind::Edges, size(self.nodes - p, AT)?, AT)?;
        b.check(BudgetKind::Depth, u64::from(self.depth), AT)?;
        b.check(BudgetKind::MatchAttempts, u64::from(self.attempts), AT)?;
        let modes = q.first.modes.len();
        let width = modes
            .checked_mul(3)
            .and_then(|n| n.checked_add(3))
            .ok_or_else(invalid)?;
        let mut bytes = size_of::<IsolationContinuation>() as u64;
        if u32::try_from(self.schedule.len()).is_err() {
            return Err(invalid());
        }
        // A live parent may overlap the two staged children and one candidate.
        let candidate_boxes = 3;
        let pending_children = 2;
        // The schedule, premises and proof owners coexist during an attempt.
        let cuts = ((self.nodes - p) / 2)
            .checked_add(self.anchor_limit)
            .ok_or_else(invalid)?;
        for amount in [
            backing::<usize>(cuts)?,
            backing::<Leaf>(candidate_boxes)?,
            backing::<Node>(pending_children)?,
            backing::<usize>(p)?,
            backing::<u64>(q.versions.len())?,
            backing::<Vec<ValueEvidence>>(self.parameters.capacity())?,
            backing::<ValueEvidence>(p.checked_mul(width).ok_or_else(invalid)?)?,
            backing::<SuppliedAnchor>(self.anchors.capacity())?,
            backing::<SincosTaylorClaim>(self.schedule.capacity())?,
            backing::<Node>(self.nodes)?,
            backing::<Leaf>(self.nodes)?,
            backing::<(usize, usize)>(self.nodes)?,
            backing::<Vec<Interval>>(p)?,
            backing::<Interval>(p.checked_mul(width).ok_or_else(invalid)?)?,
            backing::<Reduction>(modes)?
                .saturating_add(backing::<SincosTaylorClaim>(modes)?)
                .saturating_mul(size(self.evidence, AT)?.saturating_add(9)),
        ] {
            bytes = bytes.checked_add(amount).ok_or_else(invalid)?;
        }
        for frame in &self.derivatives {
            bytes = bytes
                .checked_add(size(frame.capacity(), AT)?)
                .ok_or_else(invalid)?;
        }
        for row in &self.parameters {
            if row.len() != width {
                return Err(invalid());
            }
            b.work(size(row.len(), AT)?, AT)?;
            for input in row {
                if let ValueEvidence::OriginalEnclosure(_, proof) = input {
                    for count in [
                        proof.records.len(),
                        proof.derivatives.len(),
                        proof.powers.len(),
                        proof.exponentials.len(),
                        proof.logarithms.len(),
                    ] {
                        b.work(size(count, AT)?, AT)?;
                    }
                    let owner = size_of::<crate::enclosure::EnclosureCertificate>() as u64;
                    bytes = bytes
                        .checked_add(owner)
                        .and_then(|n| n.checked_add(crate::enclosure::certificate_bytes(proof)))
                        .ok_or_else(invalid)?;
                }
            }
        }
        let mut largest = 0;
        for anchor in &self.anchors {
            b.work(1, AT)?;
            let capacity = anchor.stationary.as_ref().map_or(0, Vec::capacity);
            bytes = bytes
                .checked_add(size(anchor.equality.capacity(), AT)?)
                .and_then(|n| n.checked_add(capacity as u64))
                .ok_or_else(invalid)?;
            let second = anchor.stationary.as_ref().map_or(0, Vec::len);
            let frames = size(anchor.equality.len(), AT)?.saturating_add(size(second, AT)?);
            largest = largest.max(frames);
        }
        bytes = bytes
            .checked_add(largest.saturating_mul(size(self.evidence, AT)?.saturating_add(1)))
            .ok_or_else(invalid)?;
        b.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        Ok(bytes)
    }
}

/// Search context shared by the ordered stack.
struct Search<'a> {
    /// Original source.
    q: &'a Question<'a>,
    /// Common verified bounds.
    pi: &'a Interval,
    /// Proposed cuts in priority order.
    anchors: &'a [SuppliedAnchor],
    /// Checked preparations.
    schedule: &'a [SincosTaylorClaim],
    /// Maximum attempts.
    attempts: u32,
    /// Optional synchronous sign proposals for the current premise only.
    screen: Option<&'a Screen<'a>>,
    /// Event pass.
    order: u8,
}

impl Search<'_> {
    /// Scan supplied faces once per attempt and once more for subdivision.
    fn visit(
        &self,
        (root, values): (usize, &[Interval]),
        w: &Window,
        split: bool,
        progress: &mut Progress,
        completed: &mut u32,
        b: &mut Budget,
    ) -> Result<(), Fault> {
        if progress.seam.is_some()
            || matches!(progress.result, Some(ref item) if !matches!(item, Leaf::Unresolved(..)))
        {
            return Ok(());
        }
        // Prepay the attempt visit before entering the numerical child.
        for (index, claim) in self.schedule.iter().enumerate().skip(progress.started) {
            b.work(2, AT)?;
            progress.started = index + 1;
            let attempt = Attempt {
                root,
                scope: Scope {
                    values,
                    pi: self.pi,
                },
                question: self.q,
                order: self.order,
                claim,
                screen: self.screen,
            };
            let ordinal = u32::try_from(progress.started).map_err(|_| invalid())?;
            let last = attempt.classify(w, self.anchors, ordinal, b)?;
            *completed = ordinal;
            let resolved = !matches!(last, Leaf::Unresolved(..));
            progress.result = Some(match (progress.result.take(), last) {
                (Some(Leaf::Unresolved(_, Some(kept))), Leaf::Unresolved(tried, None)) => {
                    Leaf::Unresolved(tried, Some(kept))
                }
                (_, last) => last,
            });
            if resolved {
                return Ok(());
            }
        }
        if split && progress.started > 0 && w.lower != w.upper {
            while let Some(anchor) = self.anchors.get(progress.cursor) {
                if progress.prepaid != Some(progress.cursor) {
                    b.work(2, AT)?;
                    progress.prepaid = Some(progress.cursor);
                }
                if before(&w.lower, &anchor.face, self.pi, b)?
                    && before(&anchor.face, &w.upper, self.pi, b)?
                {
                    progress.seam = Some(anchor.face.clone());
                    return Ok(());
                }
                progress.cursor += 1;
            }
            progress.seam = bisect(w, self.pi, self.attempts, &mut progress.step, b)?;
        }
        if progress.seam.is_none() && progress.result.is_none() {
            progress.result = Some(Leaf::Unresolved(*completed, None));
        }
        Ok(())
    }
}

impl Controller {
    /// Install a complete checked pair, inheriting just the two exterior owners.
    fn split(
        &mut self,
        nodes: &mut Vec<Node>,
        index: usize,
        cell: usize,
        b: &mut Budget,
    ) -> Result<(), Fault> {
        // Two edges at two each, two boxes at two each, four face
        // transfers and two stack visits. The parent takes the moved seam.
        b.work(14, AT)?;
        let cut = self.progress.seam.take().ok_or_else(invalid)?;
        let parent = &nodes[index];
        let depth = parent.depth.checked_add(1).ok_or_else(invalid)?;
        let w = &parent.window;
        let left = pending(
            Some(index),
            depth,
            Window {
                lower: w.lower.clone(),
                upper: cut.clone(),
                owned: [w.owned[0], false],
            },
        );
        let right = pending(
            Some(index),
            depth,
            Window {
                lower: cut.clone(),
                upper: w.upper.clone(),
                owned: [true, w.owned[1]],
            },
        );
        let l = nodes.len();
        let r = l + 1;
        nodes.extend([left, right]);
        nodes[index].status = Status::Split(cut, [l, r]);
        self.finish();
        self.stack.extend([(r, cell), (l, cell)]);
        Ok(())
    }

    /// Publish all shared premises before the first numerical visit.
    fn prepare(
        forest: &Certificate,
        plan: &IsolationPlan,
        q: &Question<'_>,
        cas: &mut Cas,
        b: &mut Budget,
    ) -> Result<(Interval, Vec<Vec<Interval>>, u8), Fault> {
        let pi = premises(cas, q, forest, b)?;
        let scopes = constants(cas, q, forest, b)?;
        let order = u8::from(matches!(
            q.predicate,
            Predicate::Minimum | Predicate::Maximum
        ));
        for anchor in &plan.anchors {
            b.work(1, AT)?;
            equality(cas, q, &anchor.face, order, &anchor.equality, b)?;
            if let Some(frame) = &anchor.stationary {
                if order != 0 {
                    return Err(invalid());
                }
                equality(cas, q, &anchor.face, 1, frame, b)?;
            }
            if let Some(region) = &anchor.neighborhood {
                super::checker::valid(region, &pi, b)?;
            }
        }
        for claim in &plan.schedule {
            b.work(1, AT)?;
            crate::trig::taylor::check_sincos_taylor(claim.clone(), b)?;
        }
        Ok((pi, scopes, order))
    }

    /// Commit a pop only once its replacement is ready.
    fn finish(&mut self) {
        if let Some((_, cell)) = self.stack.pop() {
            debug_assert!(cell < self.roots.len());
        }
        self.progress = Progress::default();
    }

    /// The stack and every live node already have backing before entry.
    fn search(
        &mut self,
        forest: &mut Certificate,
        plan: &IsolationPlan,
        search: &Search<'_>,
        scopes: &[Vec<Interval>],
        visits: usize,
        b: &mut Budget,
    ) -> Result<(), Fault> {
        forest.complete = false;
        for _ in 0..visits {
            let Some(&(index, cell)) = self.stack.last() else {
                break;
            };
            if self.retained == plan.evidence {
                // The stack still identifies every omitted region.
                break;
            }
            // Stack and node visits plus the owning cell association.
            b.work(3, AT)?;
            let available = plan.nodes - forest.nodes.len();
            let node = &mut forest.nodes[index];
            let room = node.depth < plan.depth && available >= 2;
            let Status::Terminal(slot) = &mut node.status else {
                return Err(invalid());
            };
            let Leaf::Unresolved(completed, _) = slot.as_mut() else {
                return Err(invalid());
            };
            search.visit(
                (cell, &scopes[cell]),
                &node.window,
                room,
                &mut self.progress,
                completed,
                b,
            )?;
            if self.progress.seam.is_some() {
                self.split(&mut forest.nodes, index, cell, b)?;
                continue;
            }
            let count = recipes(self.progress.result.as_ref().ok_or_else(invalid)?);
            let item = if count > plan.evidence - self.retained {
                Leaf::Unresolved(*completed, None)
            } else {
                // Visit and acquire each surviving recipe with its cleanup.
                b.work(size(count, AT)?.checked_mul(3).ok_or_else(invalid)?, AT)?;
                self.retained += count;
                self.progress.result.take().ok_or_else(invalid)?
            };
            self.incomplete |= matches!(item, Leaf::Unresolved(..));
            **slot = item;
            self.finish();
        }
        forest.complete = self.stack.is_empty() && !self.incomplete;
        Ok(())
    }
}

/// Unique traversal owner. A borrowed covering is a proposal until replay.
#[derive(Debug)]
pub struct IsolationContinuation {
    /// Fixed traversal records and active attempt.
    control: Controller,
    /// Original limits and ordered numerical inputs.
    plan: IsolationPlan,
    /// All original obligations including the untouched suffix.
    forest: Certificate,
    /// Retained backing during nested calls.
    bytes: u64,
    /// Original physical expressions with ordered derivative targets.
    endpoints: [crate::Handle; 3],
    /// Checked event class and scope.
    selection: (Predicate, super::Quantifier),
    /// Ordered revision words of the original request.
    versions: Vec<u64>,
    /// Original component and intermediate limits.
    bits: (u64, u64),
}

impl IsolationContinuation {
    /// Reserve the whole pending covering before preparing shared evidence.
    ///
    /// # Errors
    /// Refuses malformed inventories, overflow or insufficient reservation.
    pub fn begin(q: &Question<'_>, mut plan: IsolationPlan, b: &mut Budget) -> Result<Self, Fault> {
        // Entry plus the plan and question records, before variable inspection.
        b.with_work_phase("sinusoid isolation", "begin", |b| {
            b.work(3, AT)?;
            let bytes = plan.admission(q, b)?;
            let p = q.cells.len();
            let n = plan.nodes;
            b.with_retained_payload(bytes, AT, |b| {
                let mut control = Controller {
                    stack: reserve(n, b)?,
                    roots: reserve(p, b)?,
                    retained: 0,
                    progress: Progress::default(),
                    incomplete: false,
                };
                let mut nodes = reserve(n, b)?;
                let mut versions = reserve(q.versions.len(), b)?;
                b.work(backing::<u64>(q.versions.len())?, AT)?;
                versions.extend_from_slice(q.versions);
                for cell in 0..p {
                    // Root and stack visits, terminal allocation and retaining edge.
                    b.work(6, AT)?;
                    nodes.push(pending(None, 0, q.window.clone()));
                    control.roots.push(cell);
                }
                control
                    .stack
                    .extend(control.roots.iter().rev().map(|&i| (i, i)));
                // Acquire the source and both derivative edges before cloning the handles.
                b.work(6, AT)?;
                let forest = Certificate {
                    pi: plan.pi.clone(),
                    derivatives: std::mem::take(&mut plan.derivatives),
                    parameters: std::mem::take(&mut plan.parameters),
                    nodes,
                    complete: false,
                };
                Ok(Self {
                    control,
                    plan,
                    forest,
                    bytes,
                    endpoints: [
                        q.first.source.clone(),
                        q.first.target.clone(),
                        q.second.clone(),
                    ],
                    selection: (q.predicate, q.quantifier),
                    versions,
                    bits: (b.limits().component_bits, b.limits().intermediate_bits),
                })
            })
        })
    }

    /// Borrow the complete partition for independent encoding and replay.
    #[must_use]
    pub const fn checkpoint(&self) -> &Certificate {
        &self.forest
    }

    /// Bytes to keep reserved while staging an independent publication.
    #[must_use]
    pub const fn retained_bytes(&self) -> u64 {
        self.bytes
    }

    /// Reserve the original live recipes, a measured decode and its independent
    /// replay while the named earlier certificates are still pinned.
    ///
    /// # Errors
    /// Refuses overflow or a simultaneous peak above the caller's proof node allowance.
    pub fn stage(&self, history: &[&Certificate], b: &mut Budget) -> Result<(), Fault> {
        b.with_work_phase("sinusoid isolation", "stage", |b| {
            b.work(1, AT)?;
            // The pending result stays outside the frame and both replay copies.
            let held = self.control.progress.result.as_ref().map_or(0, recipes);
            let mut live = self
                .control
                .retained
                .checked_mul(3)
                .and_then(|copies| copies.checked_add(held))
                .ok_or_else(invalid)?;
            for prior in history {
                b.work(size(prior.nodes.len(), AT)?, AT)?;
                for node in &prior.nodes {
                    let Status::Terminal(slot) = &node.status else {
                        continue;
                    };
                    live = live.checked_add(recipes(slot)).ok_or_else(invalid)?;
                }
            }
            b.check(BudgetKind::ProofNodes, size(live, AT)?, AT)
        })
    }

    /// Visit at most the requested number of nodes under the original plan.
    /// Shared premises are authenticated anew before each nonempty pass.
    ///
    /// # Errors
    /// Refuses invalid premises or a different arithmetic profile. A numerical
    /// stop returns the exhaustion reason alongside the retained covering.
    pub fn advance(
        &mut self,
        cas: &mut Cas,
        q: &Question<'_>,
        visits: usize,
        budget: &mut Budget,
    ) -> Result<Option<Fault>, Fault> {
        self.advance_screened(cas, q, visits, budget, None)
    }

    /// Request consecutive signs synchronously against authenticated cell values
    /// and the closed time hull. A missing proposal leaves the question open.
    /// Each strict sign still requires the original finite sum recipe.
    ///
    /// # Errors
    /// Propagates premise, preparation and cumulative resource failures.
    pub fn advance_screened(
        &mut self,
        cas: &mut Cas,
        q: &Question<'_>,
        visits: usize,
        budget: &mut Budget,
        screen: Option<&Screen<'_>>,
    ) -> Result<Option<Fault>, Fault> {
        budget.with_work_phase("sinusoid isolation", "advance", |b| {
            b.with_retained_payload(self.bytes, AT, |b| {
                // Entry and three original expression comparisons.
                b.work(4, AT)?;
                if self.bits != (b.limits().component_bits, b.limits().intermediate_bits)
                    || self.versions.len() != q.versions.len()
                    || q.cells.len() != self.control.roots.len()
                    || self.selection != (q.predicate, q.quantifier)
                    || &self.endpoints[0] != q.first.source
                    || &self.endpoints[1] != q.first.target
                    || &self.endpoints[2] != q.second
                    || q.window != self.forest.nodes[0].window
                {
                    return Err(invalid());
                }
                b.work(backing::<u64>(q.versions.len())?, AT)?;
                if self.versions != q.versions {
                    return Err(invalid());
                }
                if visits == 0 || self.control.stack.is_empty() {
                    return Ok(None);
                }
                let plan = &self.plan;
                let prepared = cas.transaction(b, |engine, b| {
                    Controller::prepare(&self.forest, plan, q, engine, b)
                });
                let (pi, scopes, order) = match prepared {
                    Err(fault) if matches!(fault.kind, crate::FaultKind::Exhausted { .. }) => {
                        return Ok(Some(fault));
                    }
                    other => other?,
                };
                let search = Search {
                    q,
                    pi: &pi,
                    anchors: &plan.anchors,
                    schedule: &plan.schedule,
                    attempts: plan.attempts,
                    screen,
                    order,
                };
                // The retained recipes and newly prepared premises coexist here.
                let result = self.control.search(
                    &mut self.forest,
                    plan,
                    &search,
                    &scopes,
                    visits.min(plan.nodes),
                    b,
                );
                match result {
                    Ok(()) => Ok(None),
                    Err(fault) if matches!(fault.kind, crate::FaultKind::Exhausted { .. }) => {
                        Ok(Some(fault))
                    }
                    Err(fault) => Err(fault),
                }
            })
        })
    }
}

impl Cas {
    /// Propose a finite covering, including every pending region. Authenticate by replay.
    ///
    /// # Errors
    /// Refuses invalid requests and failed initial covering admission. Resource
    /// exhaustion during shared preparation returns the entire pending proposal.
    pub fn isolate_sinusoid(
        &mut self,
        q: &Question<'_>,
        plan: IsolationPlan,
        budget: &mut Budget,
    ) -> Result<IsolationProposal, Fault> {
        budget.with_work_phase("sinusoid isolation", "produce", |b| {
            let mut owner = IsolationContinuation::begin(q, plan, b)?;
            let visits = owner.plan.nodes;
            let exhausted = owner.advance(self, q, visits, b)?;
            Ok(IsolationProposal {
                certificate: owner.forest,
                exhausted,
            })
        })
    }
}
