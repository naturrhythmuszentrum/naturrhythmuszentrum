// SPDX-License-Identifier: AGPL-3.0-only
//! Rebuild closed bridge steps from typed graph references in a receiving store.

#![cfg_attr(
    not(test),
    expect(dead_code, reason = "the union receipt calls bridge path replay")
)]

use super::{AT, ExpectedAttachment, direction, domain, invalid, linear_order, steps, wire};
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_future_fibre_map::service::Receipt;
use crate::pi_bounds::PiBoundCertificate;
use crate::proof_model::VerifiedWitness;
use crate::{Cas, Fault, Handle, Rational};
use std::mem::size_of;

/// Cursor through references checked against canonical transcript keys.
struct Cursor<'a> {
    /// Ordered graph objects and proof roots.
    references: &'a [Handle],
    /// Next unconsumed reference.
    position: usize,
}

impl Cursor<'_> {
    /// Take one checked positional reference.
    fn next(&mut self) -> Result<Handle, Fault> {
        let value = self.references.get(self.position).ok_or_else(invalid)?;
        self.position = self.position.checked_add(1).ok_or_else(invalid)?;
        Ok(value.clone())
    }

    /// Reopen a checked application as a scoped witness for a closed step.
    fn witness(&mut self, cas: &Cas, budget: &mut Budget) -> Result<VerifiedWitness, Fault> {
        crate::wire_decode::checked_proof_witness(cas, self.next()?, budget)
    }
}

/// Scalar turn authority held until the complete path is checked.
struct OwnedTurn {
    /// Original Integer coordinate.
    coordinate: Handle,
    /// Exact selected value.
    literal: Rational,
    /// True-face equality occurrence.
    equality: Handle,
    /// Equality guard ordinal.
    ordinal: u32,
}

/// One closed-order premise with optional checked rate scaling.
struct OwnedPremise {
    /// Exact guard predicate occurrence.
    predicate: Handle,
    /// Guard ordinal on the implication domain.
    ordinal: u32,
    /// Nonnegative exact coefficient.
    multiplier: Rational,
    /// Rate expression and its positivity proof when scaled.
    scaled: Option<(Handle, VerifiedWitness)>,
}

/// Bounded ownership form of one local bridge step.
enum OwnedStep {
    /// Identical source and target predicates.
    SameOccurrence,
    /// Checked region inclusion.
    RegionMeet(VerifiedWitness),
    /// Checked equality transport.
    EqualityTransport(VerifiedWitness),
    /// Strict comparison weakened to inclusive comparison.
    StrictWeakening,
    /// Positive multiplication.
    PositiveScale(Handle, VerifiedWitness),
    /// Positive division.
    PositiveDivide(Handle, VerifiedWitness),
    /// Equal translation.
    CommonTranslation(VerifiedWitness),
    /// Integer value authenticated by a fact.
    FixedFact(Handle, Rational, VerifiedWitness),
    /// Integer value authenticated by a guard path.
    FixedGuard(Handle, Rational, Handle, domain::GuardInclusion),
    /// Closed linear-order combination.
    LinearOrder(Box<OwnedLinearOrder>),
}

/// Scratch ownership of a checked linear-order step.
struct OwnedLinearOrder {
    /// Physical rate coordinate.
    rate: Handle,
    /// Complete original frame.
    coordinates: Vec<Handle>,
    /// Optional true-face turn.
    turn: Option<OwnedTurn>,
    /// Exact ordered guard combinations.
    premises: Vec<OwnedPremise>,
    /// Optional checked pi bounds.
    pi: Option<PiBoundCertificate>,
}

/// One exact implication and its owned step data.
struct OwnedLink {
    /// Source, target and domain in the receiving graph.
    implication: steps::Implication,
    /// Closed local rule and proof authorities.
    step: OwnedStep,
}

/// One source occurrence and its owned local path.
struct OwnedPath {
    /// Source occurrence position.
    source: u32,
    /// Ordered implications.
    links: Vec<OwnedLink>,
}

/// Consume the exact typed references associated with one encoded step.
fn owned_step(
    cas: &Cas,
    shape: wire::ParsedStep,
    implication: &steps::Implication,
    cursor: &mut Cursor<'_>,
    budget: &mut Budget,
) -> Result<OwnedStep, Fault> {
    Ok(match shape {
        wire::ParsedStep::SameOccurrence => OwnedStep::SameOccurrence,
        wire::ParsedStep::RegionMeet => OwnedStep::RegionMeet(cursor.witness(cas, budget)?),
        wire::ParsedStep::EqualityTransport => {
            OwnedStep::EqualityTransport(cursor.witness(cas, budget)?)
        }
        wire::ParsedStep::StrictWeakening => OwnedStep::StrictWeakening,
        wire::ParsedStep::PositiveScale => {
            OwnedStep::PositiveScale(cursor.next()?, cursor.witness(cas, budget)?)
        }
        wire::ParsedStep::PositiveDivide => {
            OwnedStep::PositiveDivide(cursor.next()?, cursor.witness(cas, budget)?)
        }
        wire::ParsedStep::CommonTranslation => {
            OwnedStep::CommonTranslation(cursor.witness(cas, budget)?)
        }
        wire::ParsedStep::FixedFact(value) => {
            OwnedStep::FixedFact(cursor.next()?, value, cursor.witness(cas, budget)?)
        }
        wire::ParsedStep::FixedGuard(value, count) => {
            let coordinate = cursor.next()?;
            let equality = cursor.next()?;
            budget.check(BudgetKind::ProofNodes, count as u64, AT)?;
            budget.check(
                BudgetKind::StagedPayloadBytes,
                (count as u64)
                    .checked_mul(size_of::<VerifiedWitness>() as u64)
                    .ok_or_else(invalid)?,
                AT,
            )?;
            let mut edges = Vec::new();
            edges
                .try_reserve_exact(count)
                .map_err(|_| Fault::allocation(AT))?;
            for _ in 0..count {
                edges.push(cursor.witness(cas, budget)?);
            }
            OwnedStep::FixedGuard(
                coordinate,
                value,
                equality,
                domain::GuardInclusion {
                    domain: implication.domain.clone(),
                    edges,
                },
            )
        }
        wire::ParsedStep::LinearOrder(shape) => {
            let wire::ParsedLinearOrder {
                coordinates,
                turn,
                premises,
                pi,
            } = *shape;
            let rate = cursor.next()?;
            budget.check(BudgetKind::MatrixEntries, coordinates as u64, AT)?;
            let mut frame = Vec::new();
            frame
                .try_reserve_exact(coordinates)
                .map_err(|_| Fault::allocation(AT))?;
            for _ in 0..coordinates {
                frame.push(cursor.next()?);
            }
            let turn = turn
                .map(|(ordinal, literal)| {
                    Ok::<_, Fault>(OwnedTurn {
                        coordinate: cursor.next()?,
                        literal,
                        equality: cursor.next()?,
                        ordinal,
                    })
                })
                .transpose()?;
            budget.check(BudgetKind::ProofNodes, premises.len() as u64, AT)?;
            let mut owned_premises = Vec::new();
            owned_premises
                .try_reserve_exact(premises.len())
                .map_err(|_| Fault::allocation(AT))?;
            for (ordinal, multiplier, scaled) in premises {
                owned_premises.push(OwnedPremise {
                    predicate: cursor.next()?,
                    ordinal,
                    multiplier,
                    scaled: if scaled {
                        Some((cursor.next()?, cursor.witness(cas, budget)?))
                    } else {
                        None
                    },
                });
            }
            OwnedStep::LinearOrder(Box::new(OwnedLinearOrder {
                rate,
                coordinates: frame,
                turn,
                premises: owned_premises,
                pi,
            }))
        }
    })
}

/// Materialize complete paths while retaining exact occurrence positions.
fn own_paths(
    cas: &Cas,
    paths: Vec<wire::ParsedPath>,
    cursor: &mut Cursor<'_>,
    budget: &mut Budget,
) -> Result<Vec<OwnedPath>, Fault> {
    budget.check(BudgetKind::ProofNodes, paths.len() as u64, AT)?;
    let mut owned = Vec::new();
    owned
        .try_reserve_exact(paths.len())
        .map_err(|_| Fault::allocation(AT))?;
    for path in paths {
        let mut links = Vec::new();
        links
            .try_reserve_exact(path.links.len())
            .map_err(|_| Fault::allocation(AT))?;
        for shape in path.links {
            let implication = steps::Implication {
                source: cursor.next()?,
                target: cursor.next()?,
                domain: cursor.next()?,
            };
            links.push(OwnedLink {
                step: owned_step(cas, shape, &implication, cursor, budget)?,
                implication,
            });
        }
        owned.push(OwnedPath {
            source: path.source,
            links,
        });
    }
    Ok(owned)
}

/// Borrowed turn and premise values required by the closed step vocabulary.
struct Scratch<'a> {
    /// Selected turn, when present.
    turn: Option<linear_order::Turn<'a>>,
    /// Ordered guard premises.
    premises: Vec<linear_order::Premise<'a>>,
}

/// Prepare stable borrowed scalar records before constructing the path slices.
fn scratch(paths: &[OwnedPath]) -> Vec<Vec<Scratch<'_>>> {
    paths
        .iter()
        .map(|path| {
            path.links
                .iter()
                .map(|link| {
                    if let OwnedStep::LinearOrder(value) = &link.step {
                        let OwnedLinearOrder { turn, premises, .. } = value.as_ref();
                        Scratch {
                            turn: turn.as_ref().map(|value| linear_order::Turn {
                                coordinate: &value.coordinate,
                                literal: &value.literal,
                                equality: &value.equality,
                                ordinal: value.ordinal,
                            }),
                            premises: premises
                                .iter()
                                .map(|value| linear_order::Premise {
                                    predicate: &value.predicate,
                                    ordinal: value.ordinal,
                                    multiplier: &value.multiplier,
                                    scaled: value
                                        .scaled
                                        .as_ref()
                                        .map(|(rate, proof)| (rate, proof)),
                                })
                                .collect(),
                        }
                    } else {
                        Scratch {
                            turn: None,
                            premises: Vec::new(),
                        }
                    }
                })
                .collect()
        })
        .collect()
}

/// Recover a borrowed closed step without trusting serialized success flags.
fn borrowed_step<'a>(step: &'a OwnedStep, scratch: &'a Scratch<'a>) -> steps::Step<'a> {
    match step {
        OwnedStep::SameOccurrence => steps::Step::SameOccurrence,
        OwnedStep::RegionMeet(subset) => steps::Step::RegionMeet { subset },
        OwnedStep::EqualityTransport(equality) => steps::Step::EqualityTransport { equality },
        OwnedStep::StrictWeakening => steps::Step::StrictWeakening,
        OwnedStep::PositiveScale(rate, positive) => steps::Step::PositiveScale { rate, positive },
        OwnedStep::PositiveDivide(rate, positive) => steps::Step::PositiveDivide { rate, positive },
        OwnedStep::CommonTranslation(equality) => steps::Step::CommonTranslation { equality },
        OwnedStep::FixedFact(coordinate, value, fact) => steps::Step::FixedInteger {
            coordinate,
            value,
            authority: steps::FixedIntegerAuthority::Fact(fact),
        },
        OwnedStep::FixedGuard(coordinate, value, equality, inclusion) => {
            steps::Step::FixedInteger {
                coordinate,
                value,
                authority: steps::FixedIntegerAuthority::GuardPath {
                    equality,
                    inclusion,
                },
            }
        }
        OwnedStep::LinearOrder(value) => steps::Step::LinearOrder {
            rate: &value.rate,
            coordinates: &value.coordinates,
            turn: scratch.turn.as_ref(),
            premises: &scratch.premises,
            pi: value.pi.as_ref(),
        },
    }
}

/// Construct the exact borrowed path language consumed by the bridge checker.
fn borrow_paths<'a>(
    owned: &'a [OwnedPath],
    scratch: &'a [Vec<Scratch<'a>>],
) -> Vec<direction::OccurrencePath<'a>> {
    owned
        .iter()
        .zip(scratch)
        .map(|(path, slots)| direction::OccurrencePath {
            source: path.source,
            links: path
                .links
                .iter()
                .zip(slots)
                .map(|(link, slot)| steps::Link {
                    implication: link.implication.clone(),
                    step: borrowed_step(&link.step, slot),
                })
                .collect(),
        })
        .collect()
}

/// Recheck every decoded step and its complete expected claim before publication.
pub(crate) fn replay(
    cas: &mut Cas,
    expected: &ExpectedAttachment<'_>,
    direction: direction::Direction,
    certificate: &[u8],
    references: &[Handle],
    budget: &mut Budget,
) -> Result<Receipt, Fault> {
    let parsed = wire::check_typed_references(cas, expected, certificate, references, budget)?;
    if references.len() < 2
        || references[0] != *expected.cell
        || references[1] != *expected.future_time
    {
        return Err(invalid());
    }
    let mut cursor = Cursor {
        references,
        position: 2,
    };
    let local = own_paths(cas, parsed.local, &mut cursor, budget)?;
    let root = own_paths(cas, parsed.root, &mut cursor, budget)?;
    if cursor.position != references.len() {
        return Err(invalid());
    }
    let local_scratch = scratch(&local);
    let root_scratch = scratch(&root);
    let local_borrowed = borrow_paths(&local, &local_scratch);
    let root_borrowed = borrow_paths(&root, &root_scratch);
    cas.check_lc_future_fibre_map_certificate(
        expected,
        direction,
        &local_borrowed,
        &root_borrowed,
        certificate,
        budget,
    )
}
