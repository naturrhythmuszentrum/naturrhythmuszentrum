// SPDX-License-Identifier: AGPL-3.0-only
//! Bounded inverse of the version-one ordered proof frames.
use super::{
    AT, Anchor, Budget, BudgetKind, Cas, Certificate, Disposition, Encoder, Face, Fault,
    FiniteSumRecipe, Interval, Leaf, Node, PiBoundCertificate, Question, Reduction,
    RefinementPolicy, SincosTaylorClaim, Status, ValueEvidence, Window, invalid, size, wire,
};
use crate::wire_read::Reader;

/// Fixed admission widths include the inline owners only. Children pay separately.
const REDUCTION: u64 = 32;
/// One ordered input row.
const ROW: u64 = 32;
/// One literal or delegated coefficient.
const VALUE: u64 = 64;
/// One flat partition entry.
const NODE: u64 = 512;
/// One conditional circular theorem.
const TAYLOR: u64 = 256;
/// One terminal theorem.
const LEAF: u64 = 1024;
/// Original enclosure proof header with owned vector descriptors.
const ENCLOSURE: u64 = 1024;

const _: () = {
    assert!(size_of::<Reduction>() as u64 <= REDUCTION);
    assert!(size_of::<Vec<ValueEvidence>>() as u64 <= ROW);
    assert!(size_of::<ValueEvidence>() as u64 <= VALUE);
    assert!(size_of::<Node>() as u64 <= NODE);
    assert!(size_of::<SincosTaylorClaim>() as u64 <= TAYLOR);
    assert!(size_of::<Leaf>() as u64 <= LEAF);
    assert!(size_of::<super::EnclosureCertificate>() as u64 <= ENCLOSURE);
};

/// Keep the owned storage measure after the temporary native reader expires.
struct Input<'a, 'b> {
    /// Canonical bounded primitive reader.
    reader: Reader<'a, 'b>,
    /// Cumulative list, box and proof backing.
    retained: u64,
}

impl<'a, 'b> std::ops::Deref for Input<'a, 'b> {
    type Target = Reader<'a, 'b>;

    fn deref(&self) -> &Self::Target {
        &self.reader
    }
}

impl std::ops::DerefMut for Input<'_, '_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.reader
    }
}

impl Input<'_, '_> {
    /// Carry reduced components through comparison and checking.
    fn component(&mut self) -> Result<crate::Rational, Fault> {
        let value = self.reader.rational()?;
        self.keep(1, value.limb_bytes())?;
        Ok(value)
    }

    /// The reader has already charged this backing. Carry only the live byte obligation.
    fn keep(&mut self, count: u64, width: u64) -> Result<(), Fault> {
        self.retained = count
            .checked_mul(width)
            .and_then(|n| self.retained.checked_add(n))
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        self.budget
            .check(BudgetKind::StagedPayloadBytes, self.retained, AT)
    }

    /// Check the count and payload independently before the first reservation.
    fn records(&mut self, kind: BudgetKind, minimum: u64, width: u64) -> Result<usize, Fault> {
        let n = self.reader.count(kind, minimum, width)?;
        self.keep(size(n, AT)?, width)?;
        Ok(n)
    }

    /// Preflight each boxed child before reading its body.
    fn boxed(&mut self, width: u64) -> Result<(), Fault> {
        self.keep(1, width)?;
        self.reader.allocation(width)
    }
}

/// Check both semantic count and physical backing before growth.
fn list<T>(
    r: &mut Input<'_, '_>,
    minimum: u64,
    width: u64,
    mut item: impl FnMut(&mut Input<'_, '_>) -> Result<T, Fault>,
) -> Result<Vec<T>, Fault> {
    let count = r.records(BudgetKind::ProofNodes, minimum, width)?;
    r.budget.work(2, AT)?;
    let mut records = Vec::new();
    records
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        r.budget.work(1, AT)?;
        records.push(item(r)?);
    }
    Ok(records)
}

/// Exact owned witness copy.
fn blob(r: &mut Input<'_, '_>) -> Result<Vec<u8>, Fault> {
    let count = r.records(BudgetKind::WitnessBytes, 1, 1)?;
    r.budget.work(size(count, AT)?.saturating_add(2), AT)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    bytes.extend_from_slice(r.take(count)?);
    Ok(bytes)
}

/// Exact affine expression in pi.
fn face(r: &mut Input<'_, '_>) -> Result<Face, Fault> {
    Ok(Face {
        a: r.component()?,
        b: r.component()?,
    })
}

/// Decode ownership separately from the numerical closure.
fn window(r: &mut Input<'_, '_>) -> Result<Window, Fault> {
    Ok(Window {
        lower: face(r)?,
        upper: face(r)?,
        owned: [r.boolean()?, r.boolean()?],
    })
}

/// The index uses signed big-endian transport.
fn reduction(r: &mut Input<'_, '_>) -> Result<Reduction, Fault> {
    match r.byte()? {
        0 => Ok(Reduction::Full),
        1 => {
            let k = i64::from_be_bytes(r.take(8)?.try_into().map_err(|_| invalid())?);
            let degree = r.small()?;
            r.budget
                .check(BudgetKind::PolynomialDegree, u64::from(degree), AT)?;
            r.boxed(TAYLOR)?;
            r.budget.work(2, AT)?;
            Ok(Reduction::Taylor(
                k,
                Box::new(SincosTaylorClaim {
                    degree,
                    radius: r.component()?,
                    sine_tail: r.component()?,
                    cosine_tail: r.component()?,
                }),
            ))
        }
        _ => Err(invalid()),
    }
}

/// Preserve mode order and outward target.
fn recipe(r: &mut Input<'_, '_>) -> Result<FiniteSumRecipe, Fault> {
    let claimed = Interval::new(r.component()?, r.component()?, r.budget)?;
    Ok(FiniteSumRecipe {
        claimed,
        reductions: list(r, 1, REDUCTION, reduction)?,
    })
}

/// Strict closed classification.
fn disposition(r: &mut Input<'_, '_>) -> Result<Disposition, Fault> {
    match r.byte()? {
        0 => Ok(Disposition::Emit),
        1 => Ok(Disposition::Opposite),
        2 => Ok(Disposition::Excluded),
        _ => Err(invalid()),
    }
}

/// No implicit conversion of a failed terminal into an unresolved one.
fn leaf(tag: u8, r: &mut Input<'_, '_>) -> Result<Leaf, Fault> {
    match tag {
        1 => Ok(Leaf::RootFree(recipe(r)?)),
        2 => {
            let action = disposition(r)?;
            Ok(Leaf::Isolated([recipe(r)?, recipe(r)?, recipe(r)?], action))
        }
        3 => {
            let right = r.boolean()?;
            let action = disposition(r)?;
            let equality = blob(r)?;
            let anchor = match r.byte()? {
                0 => Anchor::Simple(None),
                1 => Anchor::Simple(Some(window(r)?)),
                2 => Anchor::Quadratic(window(r)?, blob(r)?),
                _ => return Err(invalid()),
            };
            Ok(Leaf::Endpoint(right, equality, anchor, recipe(r)?, action))
        }
        4 => {
            let attempt = r.small()?;
            let last = r.boolean()?.then(|| recipe(r)).transpose()?;
            Ok(Leaf::Unresolved(attempt, last))
        }
        _ => Err(invalid()),
    }
}

/// Node indices are fixed-width local ordinals.
fn index(r: &mut Input<'_, '_>) -> Result<usize, Fault> {
    usize::try_from(r.index()?).map_err(|_| invalid())
}

/// Flat records avoid a recursion budget controlled by child references.
fn node(r: &mut Input<'_, '_>) -> Result<Node, Fault> {
    let parent = r.boolean()?.then(|| index(r)).transpose()?;
    let depth = r.small()?;
    r.budget.check(BudgetKind::Depth, u64::from(depth), AT)?;
    let window = window(r)?;
    let status = match r.byte()? {
        0 => Status::Split(face(r)?, [index(r)?, index(r)?]),
        tag @ 1..=4 => {
            r.boxed(LEAF)?;
            r.budget.work(2, AT)?;
            Status::Terminal(Box::new(leaf(tag, r)?))
        }
        _ => return Err(invalid()),
    };
    Ok(Node {
        parent,
        depth,
        window,
        status,
    })
}

/// Delegate original evidence to its versioned proof reader.
fn parameter(r: &mut Input<'_, '_>) -> Result<ValueEvidence, Fault> {
    match r.byte()? {
        0 => Ok(ValueEvidence::Literal),
        1 => {
            let policy = RefinementPolicy {
                version: r.small()?,
                precision: r.small()?,
                grid_ceiling: r.small()?,
                rounds: r.small()?,
                reduction_ceiling: r.small()?,
                term_ceiling: r.small()?,
                checking_work: r.unsigned()?,
            };
            if policy.version != 1 {
                return Err(invalid());
            }
            let length = r.count(BudgetKind::WitnessBytes, 1, 1)?;
            let bytes = r.take(length)?;
            r.boxed(ENCLOSURE)?;
            r.budget.work(2, AT)?;
            let retained = r.retained;
            let proof = r.budget.with_retained_payload(retained, AT, |b| {
                super::EnclosureCertificate::from_bytes(bytes, b)
            })?;
            let mut storage = Storage {
                bytes: 0,
                budget: r.budget,
            };
            storage.enclosure(&proof)?;
            let children = storage
                .bytes
                .checked_sub(size_of_val(&proof) as u64)
                .ok_or_else(invalid)?;
            r.keep(1, children)?;
            Ok(ValueEvidence::OriginalEnclosure(policy, Box::new(proof)))
        }
        _ => Err(invalid()),
    }
}

/// Reconstruct the expected request before accepting any proof allocation.
pub(super) fn read(
    cas: &Cas,
    q: &Question<'_>,
    bytes: &[u8],
    b: &mut Budget,
) -> Result<(Certificate, u64), Fault> {
    let length = size(bytes.len(), AT)?;
    b.check(BudgetKind::WitnessBytes, length, AT)?;
    b.check(BudgetKind::OutputBytes, length, AT)?;
    b.work(1, AT)?;
    // Comparison carries the borrowed frame through its own canonical encoding.
    // End the reader reservation at that boundary so the input pays once.
    let (forest, retained) =
        b.with_retained_payload(length, AT, |b| reconstruct(cas, q, bytes, b))?;
    b.with_retained_payload(retained, AT, |b| wire::compare(cas, q, &forest, bytes, b))?;
    Ok((forest, retained))
}

/// Preserve the live prefix and child storage inside the input reservation.
fn reconstruct(
    cas: &Cas,
    q: &Question<'_>,
    bytes: &[u8],
    b: &mut Budget,
) -> Result<(Certificate, u64), Fault> {
    let mut r = Input {
        reader: Reader::new(bytes, b)?,
        retained: 0,
    };
    if r.take(8)? != b"NRZISO01" {
        return Err(invalid());
    }
    let mut expected = Encoder::witness(r.budget, AT);
    wire::request(cas, q, &mut expected)?;
    let prefix = expected.finish();
    r.budget.work(size(prefix.len(), AT)?, AT)?;
    if r.take(prefix.len())? != prefix {
        return Err(invalid());
    }
    drop(prefix);
    let version = r.small()?;
    if version != 1 {
        return Err(invalid());
    }
    let pi = PiBoundCertificate {
        version,
        terms: [r.small()?, r.small()?],
        sums: [r.component()?, r.component()?],
        lower: r.component()?,
        upper: r.component()?,
    };
    let derivatives = [blob(&mut r)?, blob(&mut r)?];
    let parameters = list(&mut r, 4, ROW, |row| list(row, 1, VALUE, parameter))?;
    let complete = r.boolean()?;
    let nodes = list(&mut r, 12, NODE, node)?;
    r.finished()?;
    let retained = r.retained;
    let forest = Certificate {
        pi,
        derivatives,
        parameters,
        nodes,
        complete,
    };
    Ok((forest, retained))
}

/// Live backing excluding the inline certificate. Charge each variable sequence
/// by occupied records before traversal. Spare capacity affects storage alone.
struct Storage<'a> {
    /// Checked cumulative bytes.
    bytes: u64,
    /// Caller account for inspection, including malformed proposals.
    budget: &'a mut Budget,
}

impl Storage<'_> {
    /// Reject overflow before returning a size.
    fn add(&mut self, n: u64) -> Result<(), Fault> {
        self.bytes = self
            .bytes
            .checked_add(n)
            .ok_or_else(|| Fault::capacity(BudgetKind::StagedPayloadBytes, AT))?;
        Ok(())
    }

    /// One header visit covers a byte array irrespective of its contents.
    fn blob(&mut self, bytes: &Vec<u8>) -> Result<(), Fault> {
        self.budget.work(1, AT)?;
        self.add(size(bytes.capacity(), AT)?)
    }

    /// Count spare slots without inspecting them.
    fn vector<T>(&mut self, v: &Vec<T>) -> Result<(), Fault> {
        self.budget.work(size(v.len(), AT)?, AT)?;
        self.add(
            size(v.capacity(), AT)?
                .checked_mul(size_of::<T>() as u64)
                .ok_or_else(invalid)?,
        )
    }

    /// Two reduced endpoints.
    fn interval(&mut self, i: &Interval) -> Result<(), Fault> {
        self.add(i.lower().limb_bytes())?;
        self.add(i.upper().limb_bytes())
    }

    /// Two exact coefficients.
    fn face(&mut self, f: &Face) -> Result<(), Fault> {
        self.add(f.a.limb_bytes())?;
        self.add(f.b.limb_bytes())
    }

    /// Both time faces.
    fn window(&mut self, w: &Window) -> Result<(), Fault> {
        self.face(&w.lower)?;
        self.face(&w.upper)
    }

    /// A finite sum owns one ordered reduction array.
    fn recipe(&mut self, recipe: &FiniteSumRecipe) -> Result<(), Fault> {
        self.interval(&recipe.claimed)?;
        self.vector(&recipe.reductions)?;
        for reduction in &recipe.reductions {
            if let Reduction::Taylor(_, claim) = reduction {
                self.add(size_of_val(claim.as_ref()) as u64)?;
                self.add(claim.radius.limb_bytes())?;
                self.add(claim.sine_tail.limb_bytes())?;
                self.add(claim.cosine_tail.limb_bytes())?;
            }
        }
        Ok(())
    }

    /// Count endpoint blobs and wider neighborhoods only when present.
    fn leaf(&mut self, leaf: &Leaf) -> Result<(), Fault> {
        self.add(size_of::<Leaf>() as u64)?;
        match leaf {
            Leaf::RootFree(recipe) | Leaf::Unresolved(_, Some(recipe)) => self.recipe(recipe)?,
            Leaf::Unresolved(_, None) => {}
            Leaf::Isolated(recipes, _) => {
                for recipe in recipes {
                    self.recipe(recipe)?;
                }
            }
            Leaf::Endpoint(_, proof, anchor, recipe, _) => {
                self.blob(proof)?;
                match anchor {
                    Anchor::Simple(None) => {}
                    Anchor::Simple(Some(w)) => self.window(w)?,
                    Anchor::Quadratic(w, bytes) => {
                        self.window(w)?;
                        self.blob(bytes)?;
                    }
                }
                self.recipe(recipe)?;
            }
        }
        Ok(())
    }

    /// Delegated original evidence owns its complete analytic transcript.
    fn enclosure(&mut self, proof: &super::EnclosureCertificate) -> Result<(), Fault> {
        self.add(size_of_val(proof) as u64)?;
        self.blob(&proof.scope)?;
        self.vector(&proof.records)?;
        for interval in &proof.records {
            self.interval(interval)?;
        }
        self.vector(&proof.logarithms)?;
        for log in &proof.logarithms {
            for endpoint in [&log.lower, &log.upper] {
                self.add(endpoint.mantissa.limb_bytes())?;
                self.add(endpoint.argument.limb_bytes())?;
                for series in [&endpoint.reduced, &endpoint.two] {
                    self.interval(&series.sum)?;
                    self.interval(&series.power)?;
                    self.interval(&series.tail)?;
                }
            }
        }
        self.vector(&proof.exponentials)?;
        for exp in &proof.exponentials {
            for endpoint in [&exp.lower, &exp.upper] {
                self.add(endpoint.argument.limb_bytes())?;
                self.interval(&endpoint.series.sum)?;
                self.interval(&endpoint.series.omitted)?;
                self.interval(&endpoint.series.tail)?;
            }
        }
        self.vector(&proof.powers)?;
        for power in &proof.powers {
            self.vector(&power.roots)?;
            for root in &power.roots {
                self.interval(root)?;
            }
            if let Some(log) = &power.logarithm {
                self.interval(log)?;
            }
        }
        self.vector(&proof.derivatives)?;
        for derivative in &proof.derivatives {
            self.add(size(derivative.coordinate.capacity(), AT)?)?;
            self.vector(&derivative.steps)?;
            for step in &derivative.steps {
                self.interval(&step.bound)?;
            }
        }
        Ok(())
    }
}

impl Certificate {
    /// Measure owned backing, including vector slack and canonical exact limbs.
    /// # Errors
    /// Refuses size overflow or exhausted traversal Work.
    pub fn backing_bytes(&self, budget: &mut Budget) -> Result<u64, Fault> {
        budget.work(1, AT)?;
        let mut storage = Storage { bytes: 0, budget };
        for r in [
            &self.pi.lower,
            &self.pi.upper,
            &self.pi.sums[0],
            &self.pi.sums[1],
        ] {
            storage.add(r.limb_bytes())?;
        }
        for proof in &self.derivatives {
            storage.blob(proof)?;
        }
        storage.vector(&self.parameters)?;
        for row in &self.parameters {
            storage.vector(row)?;
            for item in row {
                if let ValueEvidence::OriginalEnclosure(_, proof) = item {
                    storage.enclosure(proof)?;
                }
            }
        }
        storage.vector(&self.nodes)?;
        for node in &self.nodes {
            storage.window(&node.window)?;
            match &node.status {
                Status::Split(face, _) => storage.face(face)?,
                Status::Terminal(leaf) => storage.leaf(leaf)?,
            }
        }
        Ok(storage.bytes)
    }
}
