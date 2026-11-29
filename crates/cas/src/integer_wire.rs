// SPDX-License-Identifier: AGPL-3.0-only
//! Portable encoding of typed Integer family propositions.

use crate::budget::BudgetKind;
use crate::encoding::Encoder;
use crate::error::Fault;
use crate::graph::Handle;
use crate::integer::{AffineMode, Claim, Frame, LeSource, ResidueEdge, Statement};
use crate::wire_decode::{Decoded, object, objects};
use crate::wire_read::{Reader, invalid};

/// Encode one complete Integer frame shared by the Integer and symbolic trig records.
pub(crate) fn write_frame(
    frame: &Frame,
    out: &mut Encoder<'_>,
    write: &mut impl FnMut(&Handle, &mut Encoder<'_>) -> Result<(), Fault>,
) -> Result<(), Fault> {
    write(&frame.context, out)?;
    out.count(frame.binders.len())?;
    for binder in &frame.binders {
        write(binder, out)?;
    }
    write(&frame.domain, out)
}

/// Decode one untrusted complete Integer frame.
pub(crate) fn read_frame(reader: &mut Reader<'_, '_>, records: &[Decoded]) -> Result<Frame, Fault> {
    Ok(Frame {
        context: object(reader, records)?,
        binders: objects(reader, records, BudgetKind::Vertices)?,
        domain: object(reader, records)?,
    })
}

/// Encode the complete frame, proposition, and guarded association inventory.
pub(crate) fn encode(
    value: &Statement,
    out: &mut Encoder<'_>,
    write: &mut impl FnMut(&Handle, &mut Encoder<'_>) -> Result<(), Fault>,
) -> Result<(), Fault> {
    out.byte(34)?;
    write_frame(&value.frame, out, write)?;
    match &value.claim {
        Claim::Defined(term) => {
            out.byte(0)?;
            write(term, out)
        }
        Claim::Equality { left, right } | Claim::Le { left, right } => {
            out.byte(if matches!(&value.claim, Claim::Equality { .. }) {
                1
            } else {
                2
            })?;
            write(left, out)?;
            write(right, out)
        }
        Claim::EuclideanDivision {
            k,
            modulus,
            quotient,
            remainder,
        }
        | Claim::ResidueWitness {
            k,
            modulus,
            quotient,
            remainder,
        } => {
            out.byte(if matches!(&value.claim, Claim::EuclideanDivision { .. }) {
                3
            } else {
                4
            })?;
            write(k, out)?;
            out.number(modulus)?;
            write(quotient, out)?;
            write(remainder, out)
        }
        Claim::ResidueCover { k, modulus, edges } => {
            out.byte(5)?;
            write(k, out)?;
            out.number(modulus)?;
            out.count(edges.len())?;
            for edge in edges {
                write(&edge.guard, out)?;
                out.number(&edge.residue)?;
                write(&edge.quotient, out)?;
            }
            Ok(())
        }
    }
}

/// Decode untrusted syntax; statement roles and rule checkers supply authority later.
pub(crate) fn decode(reader: &mut Reader<'_, '_>, records: &[Decoded]) -> Result<Statement, Fault> {
    let frame = read_frame(reader, records)?;
    let claim = match reader.byte()? {
        0 => Claim::Defined(object(reader, records)?),
        1 => Claim::Equality {
            left: object(reader, records)?,
            right: object(reader, records)?,
        },
        2 => Claim::Le {
            left: object(reader, records)?,
            right: object(reader, records)?,
        },
        kind @ (3 | 4) => {
            let k = object(reader, records)?;
            let modulus = reader.rational()?;
            let quotient = object(reader, records)?;
            let remainder = object(reader, records)?;
            if kind == 3 {
                Claim::EuclideanDivision {
                    k,
                    modulus,
                    quotient,
                    remainder,
                }
            } else {
                Claim::ResidueWitness {
                    k,
                    modulus,
                    quotient,
                    remainder,
                }
            }
        }
        5 => {
            let k = object(reader, records)?;
            let modulus = reader.rational()?;
            let count = reader.count(BudgetKind::ProofNodes, 16, 96)?;
            let mut edges = Vec::new();
            edges
                .try_reserve_exact(count)
                .map_err(|_| Fault::allocation(crate::error::Location::new("integer wire")))?;
            for _ in 0..count {
                edges.push(ResidueEdge {
                    guard: object(reader, records)?,
                    residue: reader.rational()?,
                    quotient: object(reader, records)?,
                });
            }
            Claim::ResidueCover { k, modulus, edges }
        }
        _ => return Err(invalid()),
    };
    Ok(Statement { frame, claim })
}

/// Encode one closed affine certificate mode without granting authority.
pub(crate) fn encode_affine(value: &AffineMode, out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.byte(21)?;
    match value {
        AffineMode::DefinedLeaf => out.byte(0),
        AffineMode::DefinedSum => out.byte(1),
        AffineMode::DefinedMultiple => out.byte(2),
        AffineMode::Equality => out.byte(3),
        AffineMode::Le {
            views,
            weights,
            constant,
        } => {
            out.byte(4)?;
            if views.len() != weights.len() {
                return Err(invalid());
            }
            out.count(weights.len())?;
            for (view, weight) in views.iter().zip(weights) {
                out.byte(match view {
                    LeSource::Direct => 0,
                    LeSource::DivisionLower => 1,
                    LeSource::DivisionUpper => 2,
                })?;
                out.number(weight)?;
            }
            out.number(constant)
        }
        AffineMode::EqualityTransport { paths } => {
            out.byte(5)?;
            out.count(paths.len())?;
            for path in paths {
                out.count(path.len())?;
                for position in path {
                    out.unsigned(u64::from(*position))?;
                }
            }
            Ok(())
        }
        AffineMode::Substitute => out.byte(6),
        AffineMode::Restrict => out.byte(7),
    }
}

/// Read only bounded affine mode data; the registered checker validates meaning.
pub(crate) fn decode_affine(reader: &mut Reader<'_, '_>) -> Result<AffineMode, Fault> {
    Ok(match reader.byte()? {
        0 => AffineMode::DefinedLeaf,
        1 => AffineMode::DefinedSum,
        2 => AffineMode::DefinedMultiple,
        3 => AffineMode::Equality,
        4 => {
            let count = reader.count(BudgetKind::ProofNodes, 8, 64)?;
            let mut views = Vec::new();
            let mut weights = Vec::new();
            views.try_reserve_exact(count).map_err(|_| invalid())?;
            weights.try_reserve_exact(count).map_err(|_| invalid())?;
            for _ in 0..count {
                views.push(match reader.byte()? {
                    0 => LeSource::Direct,
                    1 => LeSource::DivisionLower,
                    2 => LeSource::DivisionUpper,
                    _ => return Err(invalid()),
                });
                weights.push(reader.rational()?);
            }
            AffineMode::Le {
                views,
                weights,
                constant: reader.rational()?,
            }
        }
        5 => {
            let count = reader.count(BudgetKind::ProofNodes, 8, 64)?;
            let mut paths = Vec::new();
            paths.try_reserve_exact(count).map_err(|_| invalid())?;
            for _ in 0..count {
                let length = reader.count(BudgetKind::Depth, 4, 32)?;
                let mut path = Vec::new();
                path.try_reserve_exact(length).map_err(|_| invalid())?;
                for _ in 0..length {
                    path.push(reader.small()?);
                }
                paths.push(path);
            }
            AffineMode::EqualityTransport { paths }
        }
        6 => AffineMode::Substitute,
        7 => AffineMode::Restrict,
        _ => return Err(invalid()),
    })
}
