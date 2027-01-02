// SPDX-License-Identifier: AGPL-3.0-only
//! Replay of finite sinusoid event coverings over original parameter boxes.
#[cfg(test)]
mod anchors;
mod checker;
mod decode;
mod producer;
mod range;

pub use producer::{IsolationContinuation, IsolationPlan, IsolationProposal, SuppliedAnchor};
#[cfg(test)]
mod tests;
mod wire;

use super::sinusoid_derivative::{Order, Question as Derivative};
use super::{CoordinateBound, EnclosureCertificate, Interval, RefinementPolicy};
use crate::budget::{Budget, BudgetKind};
use crate::encoding::Encoder;
use crate::graph::{Cas, Handle, size};
use crate::model::{Constant, Operator};
use crate::pi_bounds::PiBoundCertificate;
use crate::trig::taylor::SincosTaylorClaim;
use crate::{Fault, InvalidCode, Location, Rational};

/// Certificate scope and controller.
const AT: Location = Location::new("sinusoid isolation");
/// Versioned finite covering theorem.
pub(super) const SCHEMA: crate::emptiness::LemmaSchema = crate::emptiness::LemmaSchema {
    name: "enclosure.sinusoid-isolation",
    label: "thm:cas:sinusoid-isolation",
    version: 1,
    standing: crate::proof::Standing::Lemma(crate::proof::LemmaProvenance::CasChecked),
    statement: "Every resolved leaf accounts for the requested events of the original ordered sum on its owned region, conditionally on the retained fibre.",
    premises: "Original question, checked ordered derivatives, exact covering forest, replayed value and anchor proofs, ownership and predicate dispositions, admissible point for existential queries.",
};

/// Evidence missing or outside its expected scope.
const fn invalid() -> Fault {
    Fault::invalid(InvalidCode::EndpointMismatch, AT)
}

/// Closed event requests.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Predicate {
    /// Any level equality.
    Level,
    /// Negative to positive.
    Rising,
    /// Positive to negative.
    Falling,
    /// Ordinary quadratic contact.
    Touch,
    /// Strict local minimum.
    Minimum,
    /// Strict local maximum.
    Maximum,
}

/// Scope of a positive conclusion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Quantifier {
    /// Conditional on membership in the original cell.
    PerFibre,
    /// Requires a checked member of each reported cell.
    Existential,
}

/// Exact time coordinate a + b times pi.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Face {
    /// Rational part.
    pub a: Rational,
    /// Coefficient of pi.
    pub b: Rational,
}

/// Exact ordered window.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Window {
    /// First face.
    pub lower: Face,
    /// Last face.
    pub upper: Face,
    /// Included lower and upper faces respectively.
    pub owned: [bool; 2],
}

/// Original conditional box or a reconstructed point of that box.
#[derive(Debug)]
pub struct Cell {
    /// Parameter coordinates, excluding time.
    pub bounds: Vec<CoordinateBound>,
    /// Point in the same order, required for existential publication.
    pub point: Option<Vec<Rational>>,
}

/// Expected physical source and exact mathematical request.
#[derive(Debug)]
pub struct Question<'a> {
    /// Original sum and first derivative.
    pub first: Derivative<'a>,
    /// Second derivative of the same original source.
    pub second: &'a Handle,
    /// Ordered original guards.
    pub cells: &'a [Cell],
    /// Original time scope.
    pub window: Window,
    /// Requested event class.
    pub predicate: Predicate,
    /// Original binder.
    pub quantifier: Quantifier,
    /// Maximum bracket width.
    pub tau: Rational,
    /// Positive export target. Native conversion checks the delivered precision.
    pub epsilon: Rational,
    /// Ordered immutable numerical source revisions.
    pub versions: &'a [u64],
}

/// Checked value source for each original scalar input.
#[derive(Debug)]
pub enum ValueEvidence {
    /// Read an original exact rational directly.
    Literal,
    /// Replay against the independently reconstructed expression and cell.
    OriginalEnclosure(RefinementPolicy, Box<EnclosureCertificate>),
}

/// Untrusted circular bounds in source order.
#[derive(Clone, Debug)]
pub enum Reduction {
    /// Entire circular range.
    Full,
    /// Signed half-turn quadrant index and checked residual theorem.
    Taylor(i64, Box<SincosTaylorClaim>),
}

/// Ordered finite-sum range claim.
#[derive(Debug)]
pub struct FiniteSumRecipe {
    /// One reduction per mode.
    pub reductions: Vec<Reduction>,
    /// Proposed outer range.
    pub claimed: Interval,
}

/// Checked event classification.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Disposition {
    /// Matches the request and belongs to this leaf.
    Emit,
    /// Another event class.
    Opposite,
    /// Unowned boundary.
    Excluded,
}

/// Exact boundary recipe.
#[derive(Debug)]
pub enum Anchor {
    /// Strict slope, optionally over a wider crossing neighborhood.
    Simple(Option<Window>),
    /// Exact stationary equality and strict curvature on the extended hull.
    Quadratic(Window, Vec<u8>),
}

/// Untrusted terminal evidence.
#[derive(Debug)]
pub enum Leaf {
    /// Whole-hull separation.
    RootFree(FiniteSumRecipe),
    /// Ordered face bounds and whole-bracket slope.
    Isolated([FiniteSumRecipe; 3], Disposition),
    /// Upper face selector, exact zero proof, uniqueness law, sign and emission.
    Endpoint(bool, Vec<u8>, Anchor, FiniteSumRecipe, Disposition),
    /// Pending obligation with attempt ordinal and last checked range.
    Unresolved(u32, Option<FiniteSumRecipe>),
}

/// Ordered binary covering node.
#[derive(Debug)]
pub enum Status {
    /// Exact cut and child indices.
    Split(Face, [usize; 2]),
    /// Original terminal region.
    Terminal(Box<Leaf>),
}

/// One node of a supplied forest.
#[derive(Debug)]
pub struct Node {
    /// Declared unique parent or root.
    pub parent: Option<usize>,
    /// Depth from the root.
    pub depth: u32,
    /// Owned time region.
    pub window: Window,
    /// Split or terminal evidence.
    pub status: Status,
}

/// Closed replay input. The ordered roots occupy the initial cell slots.
#[derive(Debug)]
pub struct Certificate {
    /// Checked common pi reduction.
    pub pi: PiBoundCertificate,
    /// First and second derivative closures.
    pub derivatives: [Vec<u8>; 2],
    /// Epoch, offset, level and ordered rate, cosine and sine evidence per cell.
    pub parameters: Vec<Vec<ValueEvidence>>,
    /// Topologically ordered records.
    pub nodes: Vec<Node>,
    /// Assert full settlement.
    pub complete: bool,
}

/// Authenticated, independently supplied forest.
#[derive(Debug)]
pub struct CheckedClaim<'a> {
    /// Checked original question.
    question: &'a Question<'a>,
    /// Complete checked forest including unresolved regions.
    forest: &'a Certificate,
}

impl<'a> CheckedClaim<'a> {
    /// Original authenticated request.
    #[must_use]
    pub const fn question(&self) -> &'a Question<'a> {
        self.question
    }

    /// Entire authenticated covering result.
    #[must_use]
    pub const fn forest(&self) -> &'a Certificate {
        self.forest
    }
}

impl Cas {
    /// Decode canonical evidence under the independently supplied original syntax.
    /// Semantic admission requires replay.
    /// # Errors
    /// Refuses unknown tags, noncanonical data and exhausted resources.
    pub fn decode_sinusoid_isolation(
        &self,
        q: &Question<'_>,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<Certificate, Fault> {
        budget.with_work_phase("sinusoid isolation", "decode", |b| {
            decode::read(self, q, bytes, b).map(|(forest, _)| forest)
        })
    }

    /// Decode with the live forest storage counted by the canonical reader.
    /// # Errors
    /// Refuses malformed frames, substituted questions and exhausted limits.
    pub fn decode_sinusoid_isolation_measured(
        &self,
        q: &Question<'_>,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<(Certificate, u64), Fault> {
        budget.with_work_phase("sinusoid isolation", "decode", |b| {
            decode::read(self, q, bytes, b)
        })
    }

    /// Encode a supplied proposal for independent expected replay.
    /// # Errors
    /// Refuses foreign syntax and resource exhaustion.
    pub fn encode_sinusoid_isolation(
        &self,
        q: &Question<'_>,
        forest: &Certificate,
        budget: &mut Budget,
    ) -> Result<Vec<u8>, Fault> {
        budget.with_work_phase("sinusoid isolation", "encode", |b| {
            wire::encode(self, q, forest, b)
        })
    }

    /// Check the exact proposed forest and publish its evidence atomically.
    /// # Errors
    /// Refuses invalid coverage, false premises, wire differences or spent resources.
    pub fn replay_sinusoid_isolation(
        &mut self,
        q: &Question<'_>,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<Handle, Fault> {
        budget.with_work_phase("sinusoid isolation", "replay", |b| {
            b.work(1, AT)?;
            let length = size(bytes.len(), AT)?;
            b.check(BudgetKind::WitnessBytes, length, AT)?;
            self.transaction(b, |cas, b| {
                let (forest, decoded) = b.with_work_phase("sinusoid isolation", "decode", |b| {
                    decode::read(cas, q, bytes, b)
                })?;
                b.with_retained_payload(length.saturating_add(decoded), AT, |b| {
                    checker::run(cas, q, &forest, b)?;
                    cas.retain_sinusoid_isolation(q.first.context, bytes, b)
                })
            })
        })
    }

    /// Check a local citation against the complete independent result.
    /// # Errors
    /// Refuses foreign or stale evidence, mismatches and exhausted budgets.
    pub fn sinusoid_isolation_claim<'a>(
        &self,
        handle: &Handle,
        question: &'a Question<'a>,
        forest: &'a Certificate,
        budget: &mut Budget,
    ) -> Result<CheckedClaim<'a>, Fault> {
        budget.with_work_phase("sinusoid isolation", "claim", |b| {
            b.work(1, AT)?;
            let wire = self.sinusoid_isolation_wire(handle, question.first.context, b)?;
            wire::compare(self, question, forest, wire, b)?;
            Ok(CheckedClaim { question, forest })
        })
    }
}
