// SPDX-License-Identifier: AGPL-3.0-only
//! Portable exact timing claim and untrusted topology fields.

use super::claim::invalid;
use super::{
    AT, Dimension, Edge, PiAffine, TimingObservation, TimingRequest, TimingSourceKind,
    TimingSourceSlot, Topology, Vertex,
};
use crate::budget::{Budget, BudgetKind};
use crate::encoding::Encoder;
use crate::pi_bounds::PiBoundCertificate;
use crate::wire_read::Reader;
use crate::{Fault, Rational};

/// Encode one exact affine pi expression.
fn affine(value: &PiAffine, out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.number(&value.base)?;
    out.number(&value.pi)
}

/// Decode one bounded exact affine pi expression.
fn read_affine(reader: &mut Reader<'_, '_>) -> Result<PiAffine, Fault> {
    Ok(PiAffine {
        base: reader.rational()?,
        pi: reader.rational()?,
    })
}

/// Encode a signed turn without losing its bit pattern.
fn signed(value: i64, out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.raw(&value.to_le_bytes())
}

/// Encode both endpoints of one original rational support.
fn pair(range: &[Rational; 2], out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.number(&range[0])?;
    out.number(&range[1])
}

/// Decode one original closed support without normalizing its endpoints.
pub(super) fn read_pair(reader: &mut Reader<'_, '_>) -> Result<[Rational; 2], Fault> {
    Ok([reader.rational()?, reader.rational()?])
}

/// Decode a bounded ordered list of original supports.
pub(super) fn read_ranges(reader: &mut Reader<'_, '_>) -> Result<Vec<[Rational; 2]>, Fault> {
    let count = reader.count(
        BudgetKind::MatrixEntries,
        2,
        size_of::<[Rational; 2]>() as u64,
    )?;
    let mut ranges = Vec::new();
    ranges
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        ranges.push(read_pair(reader)?);
    }
    Ok(ranges)
}

/// Decode a signed turn exactly as encoded by each affine scope.
pub(super) fn read_signed(reader: &mut Reader<'_, '_>) -> Result<i64, Fault> {
    let bytes: [u8; 8] = reader.take(8)?.try_into().map_err(|_| invalid())?;
    Ok(i64::from_le_bytes(bytes))
}

/// Decode the complete exact pi authority shared by affine request scopes.
pub(super) fn read_pi(reader: &mut Reader<'_, '_>) -> Result<PiBoundCertificate, Fault> {
    Ok(PiBoundCertificate {
        version: reader.small()?,
        terms: [reader.small()?, reader.small()?],
        sums: [reader.rational()?, reader.rational()?],
        lower: reader.rational()?,
        upper: reader.rational()?,
    })
}

/// Reconstruct a complete timing request from its canonical bounded scope.
pub(super) fn decode_scope(bytes: &[u8], b: &mut Budget) -> Result<TimingRequest, Fault> {
    let mut reader = Reader::new(bytes, b)?;
    if reader.take(8)? != b"NRZLAF01" {
        return Err(invalid());
    }
    let revision = reader.small()?;
    let rate = read_pair(&mut reader)?;
    let initial = read_pair(&mut reader)?;
    let rate_declarations = read_ranges(&mut reader)?;
    let initial_declarations = read_ranges(&mut reader)?;
    let count = reader.count(
        BudgetKind::MatrixEntries,
        2,
        size_of::<TimingObservation>() as u64,
    )?;
    let mut observations = Vec::new();
    observations
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        observations.push(TimingObservation {
            time: read_pair(&mut reader)?,
            phase: read_pair(&mut reader)?,
            time_declarations: read_ranges(&mut reader)?,
            phase_declarations: read_ranges(&mut reader)?,
            lift: read_signed(&mut reader)?,
            lift_domain: [read_signed(&mut reader)?, read_signed(&mut reader)?],
        });
    }
    let epoch = reader.name()?;
    let count = reader.count(BudgetKind::MatrixEntries, 1, size_of::<Rational>() as u64)?;
    let mut nominal = Vec::new();
    nominal
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        nominal.push(reader.rational()?);
    }
    let count = reader.count(
        BudgetKind::MatrixEntries,
        1,
        (size_of::<TimingSourceSlot>() + size_of::<u64>()) as u64,
    )?;
    let mut source_order = Vec::new();
    let mut source_versions = Vec::new();
    source_order
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    source_versions
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let tag = reader.byte()?;
        let index = reader.index()? as usize;
        let kind = match (tag, index) {
            (0, 0) => TimingSourceKind::Rate,
            (1, 0) => TimingSourceKind::Initial,
            (2, index) => TimingSourceKind::Time(index),
            (3, index) => TimingSourceKind::Phase(index),
            _ => return Err(invalid()),
        };
        source_order.push(TimingSourceSlot {
            kind,
            declaration: reader.index()? as usize,
        });
        source_versions.push(reader.unsigned()?);
    }
    let pi = read_pi(&mut reader)?;
    reader.finished()?;
    Ok(TimingRequest {
        rate,
        initial,
        rate_declarations,
        initial_declarations,
        observations,
        epoch,
        nominal,
        source_order,
        source_versions,
        pi,
        revision,
    })
}

/// Canonical complete original inventory, including all versions and pi theorem data.
pub(super) fn scope(request: &TimingRequest, b: &mut Budget) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(b, AT);
    out.raw(b"NRZLAF01")?;
    out.unsigned(u64::from(request.revision))?;
    pair(&request.rate, &mut out)?;
    pair(&request.initial, &mut out)?;
    out.count(request.rate_declarations.len())?;
    for range in &request.rate_declarations {
        pair(range, &mut out)?;
    }
    out.count(request.initial_declarations.len())?;
    for range in &request.initial_declarations {
        pair(range, &mut out)?;
    }
    out.count(request.observations.len())?;
    for item in &request.observations {
        pair(&item.time, &mut out)?;
        pair(&item.phase, &mut out)?;
        out.count(item.time_declarations.len())?;
        for range in &item.time_declarations {
            pair(range, &mut out)?;
        }
        out.count(item.phase_declarations.len())?;
        for range in &item.phase_declarations {
            pair(range, &mut out)?;
        }
        signed(item.lift, &mut out)?;
        signed(item.lift_domain[0], &mut out)?;
        signed(item.lift_domain[1], &mut out)?;
    }
    out.name(&request.epoch)?;
    out.count(request.nominal.len())?;
    for nominal in &request.nominal {
        out.number(nominal)?;
    }
    out.count(request.source_versions.len())?;
    for (slot, version) in request.source_order.iter().zip(&request.source_versions) {
        let (tag, observation) = match slot.kind {
            TimingSourceKind::Rate => (0, 0),
            TimingSourceKind::Initial => (1, 0),
            TimingSourceKind::Time(index) => (2, index),
            TimingSourceKind::Phase(index) => (3, index),
        };
        out.byte(tag)?;
        out.count(observation)?;
        out.count(slot.declaration)?;
        out.unsigned(*version)?;
    }
    out.unsigned(u64::from(request.pi.version))?;
    for term in request.pi.terms {
        out.unsigned(u64::from(term))?;
    }
    for sum in &request.pi.sums {
        out.number(sum)?;
    }
    out.number(&request.pi.lower)?;
    out.number(&request.pi.upper)?;
    Ok(out.finish())
}

/// Encode the proposal separately from original scope; neither is a receipt identity.
pub(super) fn encode(scope: &[u8], topology: &Topology, b: &mut Budget) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(b, AT);
    out.raw(b"NRZLAT01")?;
    out.count(scope.len())?;
    out.raw(scope)?;
    out.byte(match topology.dimension {
        Dimension::Empty => 0,
        Dimension::Point => 1,
        Dimension::Segment => 2,
        Dimension::Polygon => 3,
    })?;
    out.count(topology.vertices.len())?;
    for vertex in &topology.vertices {
        affine(&vertex.point[0], &mut out)?;
        affine(&vertex.point[1], &mut out)?;
        out.count(vertex.active.len())?;
        for id in &vertex.active {
            out.count(*id as usize)?;
        }
    }
    out.count(topology.edges.len())?;
    for edge in &topology.edges {
        for id in edge.ends {
            out.count(id as usize)?;
        }
        out.count(edge.supports.len())?;
        for id in &edge.supports {
            out.count(*id as usize)?;
        }
    }
    Ok(out.finish())
}

/// Decode bounded proposal fields against a freshly reconstructed expected scope.
pub(super) fn decode(bytes: &[u8], scope: &[u8], b: &mut Budget) -> Result<Topology, Fault> {
    let mut reader = Reader::new(bytes, b)?;
    if reader.take(8)? != b"NRZLAT01" {
        return Err(invalid());
    }
    let length = reader.index()? as usize;
    if reader.take(length)? != scope {
        return Err(invalid());
    }
    let dimension = match reader.byte()? {
        0 => Dimension::Empty,
        1 => Dimension::Point,
        2 => Dimension::Segment,
        3 => Dimension::Polygon,
        _ => return Err(invalid()),
    };
    let count = reader.count(BudgetKind::MatrixEntries, 1, size_of::<Vertex>() as u64)?;
    let mut vertices = Vec::new();
    vertices
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let point = [read_affine(&mut reader)?, read_affine(&mut reader)?];
        let active_count = reader.count(BudgetKind::MatrixEntries, 1, 4)?;
        let mut active = Vec::new();
        active
            .try_reserve_exact(active_count)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..active_count {
            active.push(reader.index()?);
        }
        vertices.push(Vertex { point, active });
    }
    let count = reader.count(BudgetKind::MatrixEntries, 1, size_of::<Edge>() as u64)?;
    let mut edges = Vec::new();
    edges
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let ends = [reader.index()?, reader.index()?];
        let length = reader.count(BudgetKind::MatrixEntries, 1, 4)?;
        let mut supports = Vec::new();
        supports
            .try_reserve_exact(length)
            .map_err(|_| Fault::allocation(AT))?;
        for _ in 0..length {
            supports.push(reader.index()?);
        }
        edges.push(Edge { ends, supports });
    }
    reader.finished()?;
    Ok(Topology {
        dimension,
        vertices,
        edges,
    })
}
