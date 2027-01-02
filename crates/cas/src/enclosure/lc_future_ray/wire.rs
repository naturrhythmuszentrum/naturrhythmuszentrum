// SPDX-License-Identifier: AGPL-3.0-only
//! Canonical complete-source scope and portable projected-ray proposal.

#![expect(
    clippy::redundant_pub_crate,
    reason = "the union dependency closure consumes the decoded original scope"
)]

use super::{
    AT, FutureRayBranch, FutureRayForm, FutureRayProposal, FutureRayRequest, FutureRaySource,
    FutureRayVertex, claim,
};
use crate::Cas;
use crate::Fault;
use crate::budget::{Budget, BudgetKind};
use crate::enclosure::lc_affine_fibre;
use crate::enclosure::lc_affine_fibre::PiAffine;
use crate::encoding::Encoder;
use crate::graph::Handle;
use crate::wire_read::Reader;

/// Decode a signed branch shift in its original bit pattern.
fn read_signed(reader: &mut Reader<'_, '_>) -> Result<i64, Fault> {
    let bytes: [u8; 8] = reader.take(8)?.try_into().map_err(|_| claim::invalid())?;
    Ok(i64::from_le_bytes(bytes))
}

/// Read the common original request fields in either ray scope representation.
fn read_header(
    reader: &mut Reader<'_, '_>,
    magic: [u8; 8],
) -> Result<(FutureRayForm, crate::Rational, PiAffine, bool, String), Fault> {
    if reader.take(8)? != magic {
        return Err(claim::invalid());
    }
    let form = match reader.byte()? {
        0 => FutureRayForm::Plain,
        1 => FutureRayForm::Narrow,
        _ => return Err(claim::invalid()),
    };
    Ok((
        form,
        reader.rational()?,
        read_affine(reader)?,
        reader.boolean()?,
        reader.name()?,
    ))
}

/// Reconstruct the complete request from paired original and certificate scopes.
/// Both streams are bounded and their common fields must agree exactly.
pub(super) fn decode_request(
    original: &[u8],
    certificates: &[u8],
    budget: &mut Budget,
) -> Result<FutureRayRequest, Fault> {
    let OriginalRayScope {
        form,
        reference,
        safe_reference,
        narrowed,
        epoch,
        branches: originals,
    } = decode_original_scope(original, budget)?;
    let count = originals.len();
    let mut certificate_reader = Reader::new(certificates, budget)?;
    let (cert_form, cert_reference, cert_safe_reference, cert_narrowed, cert_epoch) =
        read_header(&mut certificate_reader, *b"NRZLFRS1")?;
    if (
        cert_form,
        cert_reference,
        cert_safe_reference,
        cert_narrowed,
        cert_epoch,
    ) != (
        form,
        reference.clone(),
        safe_reference.clone(),
        narrowed,
        epoch.clone(),
    ) {
        return Err(claim::invalid());
    }
    let cert_count = certificate_reader.records::<FutureRayBranch>(BudgetKind::MatrixEntries, 1)?;
    if cert_count != originals.len() {
        return Err(claim::invalid());
    }
    let mut branches = Vec::new();
    branches
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for (id, shift, source) in originals {
        if certificate_reader.unsigned()? != id || read_signed(&mut certificate_reader)? != shift {
            return Err(claim::invalid());
        }
        let tag = certificate_reader.byte()?;
        let length = certificate_reader.count(BudgetKind::WitnessBytes, 1, 1)?;
        let bytes = certificate_reader.take(length)?;
        let source = source.with_certificate(tag, bytes, certificate_reader.budget)?;
        branches.push(FutureRayBranch { id, shift, source });
    }
    certificate_reader.finished()?;
    Ok(FutureRayRequest {
        form,
        reference,
        safe_reference,
        narrowed,
        epoch,
        branches,
    })
}

/// Original branch fields reconstructed before choosing a certificate authority.
pub(crate) struct OriginalRayScope {
    /// Future coordinate and reference fields shared by all branches.
    pub(crate) form: FutureRayForm,
    /// Rational start of the requested future ray.
    pub(crate) reference: crate::Rational,
    /// Exact safe start, possibly containing pi.
    pub(crate) safe_reference: PiAffine,
    /// Whether the rational request narrows the safe ray.
    pub(crate) narrowed: bool,
    /// Original epoch identity shared by every branch.
    pub(crate) epoch: String,
    /// Complete ordered original branches without certificates.
    pub(crate) branches: Vec<(u64, i64, OriginalSource)>,
}

/// Decode the shared root source once, without granting fibre authority.
pub(crate) fn decode_original_scope(
    original: &[u8],
    budget: &mut Budget,
) -> Result<OriginalRayScope, Fault> {
    let mut original_reader = Reader::new(original, budget)?;
    let (form, reference, safe_reference, narrowed, epoch) =
        read_header(&mut original_reader, *b"NRZLFRQ1")?;
    let count = original_reader.records::<FutureRayBranch>(BudgetKind::MatrixEntries, 1)?;
    let mut originals = Vec::new();
    originals
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..count {
        let id = original_reader.unsigned()?;
        let shift = read_signed(&mut original_reader)?;
        let tag = original_reader.byte()?;
        let length = original_reader.count(BudgetKind::WitnessBytes, 1, 1)?;
        let source = original_reader.take(length)?;
        let source = match tag {
            0 => OriginalSource::Timing(lc_affine_fibre::decode_timing_scope(
                source,
                original_reader.budget,
            )?),
            1 => OriginalSource::Clock(lc_affine_fibre::decode_clock_scope(
                source,
                original_reader.budget,
            )?),
            2 => OriginalSource::TimingClock(lc_affine_fibre::decode_timing_clock_scope(
                source,
                original_reader.budget,
            )?),
            _ => return Err(claim::invalid()),
        };
        originals.push((id, shift, source));
    }
    original_reader.finished()?;
    Ok(OriginalRayScope {
        form,
        reference,
        safe_reference,
        narrowed,
        epoch,
        branches: originals,
    })
}

/// A decoded original scope awaiting its matching checked fibre certificate.
pub(crate) enum OriginalSource {
    /// Independent timing original.
    Timing(super::TimingRequest),
    /// Common-clock original.
    Clock(super::ClockPhaseRequest),
    /// Timing and common-clock original.
    TimingClock(super::TimingClockPhaseRequest),
}

impl OriginalSource {
    /// Source variant tag in the canonical future-ray scope.
    pub(crate) const fn tag(&self) -> u8 {
        match self {
            Self::Timing(_) => 0,
            Self::Clock(_) => 1,
            Self::TimingClock(_) => 2,
        }
    }

    /// Compare only complete original source requests, not certificate bytes.
    pub(crate) fn same_request(&self, source: &FutureRaySource) -> bool {
        match (self, source) {
            (Self::Timing(left), FutureRaySource::Timing(right, _)) => left == right,
            (Self::Clock(left), FutureRaySource::ClockPhase(right, _)) => left == right,
            (Self::TimingClock(left), FutureRaySource::TimingClockPhase(right, _)) => left == right,
            _ => false,
        }
    }

    /// Authenticate a certificate type against this decoded original variant.
    pub(crate) fn with_certificate(
        self,
        tag: u8,
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<FutureRaySource, Fault> {
        match (tag, self) {
            (0, Self::Timing(request)) => Ok(FutureRaySource::Timing(
                request,
                super::TimingCertificate::from_bytes(bytes, budget)?,
            )),
            (1, Self::Clock(request)) => Ok(FutureRaySource::ClockPhase(
                request,
                super::ClockPhaseCertificate::from_bytes(bytes, budget)?,
            )),
            (2, Self::TimingClock(request)) => Ok(FutureRaySource::TimingClockPhase(
                request,
                super::TimingClockPhaseCertificate::from_bytes(bytes, budget)?,
            )),
            _ => Err(claim::invalid()),
        }
    }
}

/// Encode one exact rational-plus-pi coordinate.
fn affine(value: &PiAffine, out: &mut Encoder<'_>) -> Result<(), Fault> {
    out.number(&value.base)?;
    out.number(&value.pi)
}
/// Decode one exact rational-plus-pi coordinate.
fn read_affine(reader: &mut Reader<'_, '_>) -> Result<PiAffine, Fault> {
    Ok(PiAffine {
        base: reader.rational()?,
        pi: reader.rational()?,
    })
}

/// Canonical graph claim identity without certificate bytes or store-local IDs.
pub(super) fn claim_key(
    cas: &Cas,
    context: &Handle,
    request: &FutureRayRequest,
    proposal: &FutureRayProposal,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let context_key = crate::wire_build::syntax_key(cas, cas.checked(context, budget)?, budget)?;
    let request_key = request_scope(request, budget)?;
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLFRK1")?;
    out.count(context_key.len())?;
    out.raw(&context_key)?;
    out.count(request_key.len())?;
    out.raw(&request_key)?;
    out.count(proposal.vertices.len())?;
    for vertex in &proposal.vertices {
        out.count(vertex.branch as usize)?;
        out.count(vertex.source_vertex as usize)?;
        for value in &vertex.point {
            affine(value, &mut out)?;
        }
    }
    out.count(proposal.hull.len())?;
    for id in &proposal.hull {
        out.count(*id as usize)?;
    }
    out.count(proposal.low as usize)?;
    out.count(proposal.high as usize)?;
    out.count(proposal.comparisons.len())?;
    for row in &proposal.comparisons {
        for value in row {
            affine(value, &mut out)?;
        }
    }
    Ok(out.finish())
}

/// Canonical source request without proof certificates.
pub(super) fn request_scope(
    request: &FutureRayRequest,
    budget: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let mut scopes = Vec::new();
    scopes
        .try_reserve_exact(request.branches.len())
        .map_err(|_| Fault::allocation(AT))?;
    for branch in &request.branches {
        scopes.push(match &branch.source {
            FutureRaySource::Timing(source, _) => {
                (0, lc_affine_fibre::timing_scope_key(source, budget)?)
            }
            FutureRaySource::ClockPhase(source, _) => {
                (1, lc_affine_fibre::clock_scope_key(source, budget)?)
            }
            FutureRaySource::TimingClockPhase(source, _) => {
                (2, lc_affine_fibre::timing_clock_scope_key(source, budget)?)
            }
        });
    }
    let mut out = Encoder::witness(budget, AT);
    out.raw(b"NRZLFRQ1")?;
    out.byte(match request.form {
        FutureRayForm::Plain => 0,
        FutureRayForm::Narrow => 1,
    })?;
    out.number(&request.reference)?;
    affine(&request.safe_reference, &mut out)?;
    out.byte(u8::from(request.narrowed))?;
    out.name(&request.epoch)?;
    out.count(request.branches.len())?;
    for (branch, (tag, scope)) in request.branches.iter().zip(scopes) {
        out.unsigned(branch.id)?;
        out.raw(&branch.shift.to_le_bytes())?;
        out.byte(tag)?;
        out.count(scope.len())?;
        out.raw(&scope)?;
    }
    Ok(out.finish())
}
/// Bind the exact reference, coordinate, epoch, inventory and original fibre certificates.
pub(super) fn scope(request: &FutureRayRequest, b: &mut Budget) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(b, AT);
    out.raw(b"NRZLFRS1")?;
    out.byte(match request.form {
        FutureRayForm::Plain => 0,
        FutureRayForm::Narrow => 1,
    })?;
    out.number(&request.reference)?;
    affine(&request.safe_reference, &mut out)?;
    out.byte(u8::from(request.narrowed))?;
    out.name(&request.epoch)?;
    out.count(request.branches.len())?;
    for branch in &request.branches {
        let (tag, certificate) = match &branch.source {
            FutureRaySource::Timing(_, c) => (0, c.retained_wire()),
            FutureRaySource::ClockPhase(_, c) => (1, c.retained_wire()),
            FutureRaySource::TimingClockPhase(_, c) => (2, c.retained_wire()),
        };
        out.unsigned(branch.id)?;
        out.raw(&branch.shift.to_le_bytes())?;
        out.byte(tag)?;
        out.count(certificate.len())?;
        out.raw(certificate)?;
    }
    Ok(out.finish())
}

/// Encode a finite exact proposal after its complete-source scope.
pub(super) fn encode(
    scope: &[u8],
    proposal: &FutureRayProposal,
    b: &mut Budget,
) -> Result<Vec<u8>, Fault> {
    let mut out = Encoder::witness(b, AT);
    out.raw(b"NRZLFRP1")?;
    out.count(scope.len())?;
    out.raw(scope)?;
    out.count(proposal.vertices.len())?;
    for vertex in &proposal.vertices {
        out.count(vertex.branch as usize)?;
        out.count(vertex.source_vertex as usize)?;
        for value in &vertex.point {
            affine(value, &mut out)?;
        }
    }
    out.count(proposal.hull.len())?;
    for id in &proposal.hull {
        out.count(*id as usize)?;
    }
    out.count(proposal.low as usize)?;
    out.count(proposal.high as usize)?;
    out.count(proposal.comparisons.len())?;
    for row in &proposal.comparisons {
        for value in row {
            affine(value, &mut out)?;
        }
    }
    Ok(out.finish())
}
/// Decode bounded untrusted bytes; the checker reconstructs every field.
pub(super) fn decode(
    bytes: &[u8],
    scope: &[u8],
    b: &mut Budget,
) -> Result<FutureRayProposal, Fault> {
    let mut reader = Reader::new(bytes, b)?;
    if reader.take(8)? != b"NRZLFRP1" {
        return Err(claim::invalid());
    }
    let length = reader.index()? as usize;
    if reader.take(length)? != scope {
        return Err(claim::invalid());
    }
    let vertex_count = reader.index()? as usize;
    reader.admit_records::<FutureRayVertex>(vertex_count)?;
    let mut vertices = Vec::new();
    vertices
        .try_reserve_exact(vertex_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..vertex_count {
        vertices.push(FutureRayVertex {
            branch: reader.index()?,
            source_vertex: reader.index()?,
            point: [read_affine(&mut reader)?, read_affine(&mut reader)?],
        });
    }
    let hull_count = reader.index()? as usize;
    reader.allocation(hull_count.saturating_mul(std::mem::size_of::<u32>()) as u64)?;
    let mut hull = Vec::new();
    hull.try_reserve_exact(hull_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..hull_count {
        hull.push(reader.index()?);
    }
    let low = reader.index()?;
    let high = reader.index()?;
    let comparison_count = reader.index()? as usize;
    reader.admit_records::<[PiAffine; 4]>(comparison_count)?;
    let mut comparisons = Vec::new();
    comparisons
        .try_reserve_exact(comparison_count)
        .map_err(|_| Fault::allocation(AT))?;
    for _ in 0..comparison_count {
        comparisons.push([
            read_affine(&mut reader)?,
            read_affine(&mut reader)?,
            read_affine(&mut reader)?,
            read_affine(&mut reader)?,
        ]);
    }
    reader.finished()?;
    Ok(FutureRayProposal {
        vertices,
        hull,
        low,
        high,
        comparisons,
    })
}

#[cfg(test)]
mod request_decode_tests {
    use super::*;
    use crate::budget::Limits;
    use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
    use crate::graph::{Draft, Reference};
    use crate::model::Environment;

    /// Replace the plain timing branch with a checked clock source.
    fn clock_request(
        mut request: FutureRayRequest,
        cas: &Cas,
        budget: &mut Budget,
    ) -> Result<FutureRayRequest, Fault> {
        let original = crate::enclosure::lc_future_ray::tests::clock_phase()?;
        let certificate = cas
            .construct_lc_affine_clock_phase(&original, budget)?
            .certificate(cas, budget)?;
        request.epoch = original.epoch.clone();
        request.reference = crate::Rational::from_ratio(3, 1, budget)?;
        request.safe_reference = PiAffine::rational(request.reference.clone());
        request.branches[0].source = FutureRaySource::ClockPhase(original, certificate);
        Ok(request)
    }

    fn joint_request(
        mut request: FutureRayRequest,
        cas: &Cas,
        budget: &mut Budget,
    ) -> Result<FutureRayRequest, Fault> {
        let original = crate::enclosure::lc_affine_fibre::timing_clock_phase_test_request()?;
        let certificate = cas
            .construct_lc_affine_timing_clock_phase(&original, budget)?
            .certificate(cas, budget)?;
        request.epoch = original.epoch.clone();
        request.reference = crate::Rational::from_ratio(3, 1, budget)?;
        request.safe_reference = PiAffine::rational(request.reference.clone());
        request.branches[0].source = FutureRaySource::TimingClockPhase(original, certificate);
        Ok(request)
    }

    #[test]
    fn canonical_request_scopes_round_trip_and_refuse_changed_pairs()
    -> Result<(), Box<dyn std::error::Error>> {
        let cas = Cas::new(Limits::blind_cubic())?;
        let request = crate::enclosure::lc_future_ray::tests::request(&cas)?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let original = request_scope(&request, &mut budget)?;
        let certificates = scope(&request, &mut budget)?;
        let mut paired = Budget::new(Limits::blind_cubic())?;
        let decoded = super::super::decode_request_scopes(&original, &certificates, &mut paired)?;
        assert_eq!(paired.usage().work, 8_446);
        assert_eq!(decoded, request);
        let clock = clock_request(
            request.clone(),
            &Cas::new(Limits::blind_cubic())?,
            &mut budget,
        )?;
        let clock_scope = request_scope(&clock, &mut budget)?;
        let clock_certificates = scope(&clock, &mut budget)?;
        let mut read = Budget::new(Limits::blind_cubic())?;
        assert_eq!(
            super::super::decode_request_scopes(&clock_scope, &clock_certificates, &mut read)?,
            clock
        );
        assert_eq!(read.usage().work, 16_662);
        let joint = joint_request(request.clone(), &cas, &mut budget)?;
        let joint_scope = request_scope(&joint, &mut budget)?;
        let joint_certificates = scope(&joint, &mut budget)?;
        let mut joint_read = Budget::new(Limits::blind_cubic())?;
        assert_eq!(
            super::super::decode_request_scopes(
                &joint_scope,
                &joint_certificates,
                &mut joint_read
            )?,
            joint
        );
        assert_eq!(joint_read.usage().work, 30_066);
        let mut header = request.clone();
        header.branches.clear();
        let offset = scope(&header, &mut budget)?.len() - 4;
        let mut mismatch = certificates.clone();
        mismatch[offset] = 2;
        assert!(decode_request(&original, &mismatch, &mut budget).is_err());
        let mut malformed = original.clone();
        malformed[offset + 4 + 16] = u8::MAX;
        assert_eq!(
            decode_request(&original, &certificates, &mut budget)?,
            request
        );
        assert!(decode_request(&malformed, &certificates, &mut budget).is_err());
        let mut trailing = original.clone();
        trailing.push(0);
        assert!(
            super::super::decode_request_scopes(&trailing, &certificates, &mut budget).is_err()
        );
        let mut changed = certificates.clone();
        changed[8] ^= 1;
        assert!(super::super::decode_request_scopes(&original, &changed, &mut budget).is_err());
        Ok(())
    }

    #[test]
    fn checked_ray_record_replays_from_portable_roots() -> Result<(), Box<dyn std::error::Error>> {
        let mut producer = Cas::new(Limits::blind_cubic())?;
        let original = crate::enclosure::lc_future_ray::tests::request(&producer)?;
        let mut budget = Budget::new(Limits::blind_cubic())?;
        let handles = producer.admit(
            &[
                Draft::Header(HeaderDraft::Core(Environment::default())),
                Draft::Region(RegionDraft {
                    header: Reference::Local(0),
                    scope: Vec::new(),
                    ambient: AmbientDomain::Assignments,
                    expression: RegionExpr::Ambient,
                }),
                Draft::Context(ContextDraft::Root {
                    header: Reference::Local(0),
                    admissible: Reference::Local(1),
                    assumptions: Vec::new(),
                }),
            ],
            &mut budget,
        )?;
        let clock = clock_request(original.clone(), &producer, &mut budget)?;
        let joint = joint_request(original.clone(), &producer, &mut budget)?;
        for (original, expected) in [
            (original, 1_541_089),
            (clock, 318_554_807),
            (joint, 751_601_296),
        ] {
            let receipt = producer.construct_lc_future_ray(&original, &mut budget)?;
            let child = producer.retain_checked_future_ray(receipt, &handles[2], &mut budget)?;
            let (records, indices, rules, _) = crate::wire_build::indexed_roots(
                &producer,
                vec![crate::wire_build::Entity::Object(
                    child.handle().logical_id(),
                )],
                &mut budget,
            )?;
            let bytes = crate::wire_build::envelope_roots(records, &indices, &rules, &mut budget)?;
            let mut receiver = Cas::new(Limits::blind_cubic())?;
            let mut ordinary = Budget::new(Limits::blind_cubic())?;
            let roots = crate::wire_decode::inspect_roots(&mut receiver, &bytes, &mut ordinary)?;

            assert_eq!(ordinary.usage().work, expected);
            assert_eq!(roots.len(), 1);
            let (_, replayed_request, _, _) =
                receiver.checked_future_ray_handle(&roots[0], &mut budget)?;
            assert_eq!(replayed_request, &original);
            let mut typed_receiver = Cas::new(Limits::blind_cubic())?;
            let mut typed_input = Budget::new(Limits::blind_cubic())?;
            let typed = crate::wire_decode::inspect_checked_future_ray_roots(
                &mut typed_receiver,
                &bytes,
                &mut typed_input,
            )?;
            assert_eq!(typed_input.usage().work, expected + 2);
            assert_eq!(typed.len(), 1);
            let (_, replayed_request, _, _) =
                typed_receiver.checked_future_ray(&typed[0], &mut budget)?;
            assert_eq!(replayed_request, &original);
        }
        Ok(())
    }
}
