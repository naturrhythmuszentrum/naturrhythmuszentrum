// SPDX-License-Identifier: AGPL-3.0-only
//! Original waveform positions remain attached to one immutable LC root.

use super::{LcInput, LcInterval, LcQuantity, LcRelation};
use crate::{
    AdmissionError, BindingSymbols, CheckedExpression, Conversion, Descriptor, Kind, Measure, Role,
    SnapshotId,
};
use nrz_cas::{
    Location,
    limits::{Budget, BudgetKind},
};
use std::rc::Rc;

mod token;
pub use token::LcWaveformDeclarationToken;
mod ratio;
pub use ratio::LcWaveformRatioCheck;

/// Exact request-local resource accounting site.
const AT: Location = Location::new("LC waveform declaration");

/// A physical position, distinct from a supplied occurrence or a numerical symbol.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LcWaveformRole {
    /// The original positive inductance.
    Inductance,
    /// The original positive capacitance.
    Capacitance,
    /// The positive coherent derivative rate.
    Rate,
    /// The angular frequency with its one-radian relation.
    AngularFrequency,
    /// Signed initial voltage difference.
    InitialVoltage,
    /// Signed initial current difference.
    InitialCurrent,
    /// Positive element ratio sqrt(L/C), including at rest.
    ElementRatio,
    /// Nonnegative voltage amplitude.
    VoltageAmplitude,
    /// Nonnegative current amplitude.
    CurrentAmplitude,
    /// Initial physical oscillation angle, undefined at rest.
    InitialAngle,
    /// Actual duration from the root epoch.
    Time,
    /// Observed physical phase.
    Phase,
    /// Signed voltage sample.
    VoltageSample,
    /// Signed current sample.
    CurrentSample,
    /// Signed electric charge sample.
    ChargeSample,
    /// Signed magnetic flux linkage sample.
    FluxSample,
    /// A queried voltage level.
    VoltageLevel,
    /// A queried current level.
    CurrentLevel,
    /// A queried charge level.
    ChargeLevel,
    /// A queried flux-linkage level.
    FluxLevel,
}

impl LcWaveformRole {
    /// Coherent descriptor for this physical tag.
    pub(crate) fn descriptor(self) -> Result<Descriptor, AdmissionError> {
        let descriptor = match self {
            Self::Inductance => LcQuantity::Inductance.descriptor()?,
            Self::Capacitance => LcQuantity::Capacitance.descriptor()?,
            Self::Rate => LcQuantity::Rate.descriptor()?,
            Self::AngularFrequency => LcQuantity::AngularFrequency.descriptor()?,
            Self::InitialVoltage
            | Self::VoltageAmplitude
            | Self::VoltageSample
            | Self::VoltageLevel => LcQuantity::VoltageAmplitude.descriptor()?,
            Self::InitialCurrent
            | Self::CurrentAmplitude
            | Self::CurrentSample
            | Self::CurrentLevel => LcQuantity::CurrentAmplitude.descriptor()?,
            Self::ElementRatio => LcQuantity::AmplitudeRatio.descriptor()?,
            Self::InitialAngle | Self::Phase => LcQuantity::InitialPhase.descriptor()?,
            Self::Time => LcQuantity::Time(0).descriptor()?,
            Self::ChargeSample | Self::ChargeLevel => Descriptor::new(
                Kind::electric_charge()?,
                Measure::coherent(),
                Role::Difference,
            )?,
            Self::FluxSample | Self::FluxLevel => Descriptor::new(
                Kind::magnetic_flux_linkage()?,
                Measure::coherent(),
                Role::Difference,
            )?,
        };
        Ok(descriptor)
    }

    /// Matching root coordinate, if this tag is embedded in the old relation.
    const fn root_quantity(self) -> Option<LcQuantity> {
        match self {
            Self::Inductance => Some(LcQuantity::Inductance),
            Self::Capacitance => Some(LcQuantity::Capacitance),
            Self::Rate => Some(LcQuantity::Rate),
            Self::AngularFrequency => Some(LcQuantity::AngularFrequency),
            Self::VoltageAmplitude => Some(LcQuantity::VoltageAmplitude),
            Self::CurrentAmplitude => Some(LcQuantity::CurrentAmplitude),
            Self::InitialAngle => Some(LcQuantity::InitialPhase),
            Self::InitialVoltage
            | Self::InitialCurrent
            | Self::ElementRatio
            | Self::VoltageSample
            | Self::CurrentSample
            | Self::ChargeSample
            | Self::FluxSample
            | Self::VoltageLevel
            | Self::CurrentLevel
            | Self::ChargeLevel
            | Self::FluxLevel
            | Self::Time
            | Self::Phase => None,
        }
    }
}

/// One original coordinate; repeated constraints refer to its index.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LcWaveformPosition {
    /// Physical tag, distinct from equal-dimensional tags.
    role: LcWaveformRole,
    /// Original LC instance index.
    instance: usize,
    /// Original sample index, if this is a sampled coordinate.
    sample: Option<usize>,
    /// Original query index, if this is a requested coordinate.
    query: Option<usize>,
    /// Selected source index, if directly supplied.
    source: Option<usize>,
    /// Original physical descriptor and input measure.
    descriptor: Descriptor,
}

impl LcWaveformPosition {
    /// Check the position's physical kind and difference role, allowing an input measure.
    /// # Errors
    /// Refuses a different kind, point role, or invalid descriptor construction.
    pub fn new(
        role: LcWaveformRole,
        instance: usize,
        sample: Option<usize>,
        query: Option<usize>,
        source: Option<usize>,
        descriptor: Descriptor,
    ) -> Result<Self, AdmissionError> {
        let expected = role.descriptor()?;
        if descriptor.kind() != expected.kind() || descriptor.role() != Role::Difference {
            return Err(AdmissionError::ValueMismatch);
        }
        Ok(Self {
            role,
            instance,
            sample,
            query,
            source,
            descriptor,
        })
    }

    /// Original physical role, independent of its descriptor's equal dimensions.
    #[must_use]
    pub const fn role(&self) -> LcWaveformRole {
        self.role
    }
    /// Original descriptor, including the declared input measure.
    #[must_use]
    pub const fn descriptor(&self) -> &Descriptor {
        &self.descriptor
    }
    /// Source occurrence identity, if this coordinate is directly supplied.
    #[must_use]
    pub const fn source(&self) -> Option<usize> {
        self.source
    }
}

/// One supplied constraint on a declared position, retaining repetitions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LcWaveformOccurrence {
    /// Position index within the declaration.
    pub position: usize,
    /// Original source/measurement occurrence index.
    pub source: usize,
    /// Original support, not a value selected from it.
    pub support: LcInterval,
}

/// A conditional source binding retained by the original waveform question.
///
/// The numerical owner still checks the live reading and version. An absent row
/// leaves the physical occurrence readable but unavailable as a numerical leaf.
#[derive(Clone, Debug)]
pub struct LcWaveformBinding {
    /// Ordered supplied occurrence in the original question.
    pub occurrence: usize,
    /// Exact selected original coordinate within that occurrence.
    pub selection: usize,
    /// Complete bound value, deterministic bound and numerical error symbols.
    pub symbols: BindingSymbols,
    /// Original input declaration revision, when it has a checked expression owner.
    pub snapshot: Option<SnapshotId>,
    /// Original checked declaration key; absent means the numerical map must refuse.
    pub original_key: Option<String>,
    /// Exact input-coordinate to coherent-coordinate conversion.
    pub conversion: Conversion,
}

/// An explicit root-coordinate connection; a supplied root input remains a separate conjunct.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LcWaveformEmbedding {
    /// Waveform position index.
    pub position: usize,
    /// Root coordinate, including any observation index.
    pub quantity: LcQuantity,
    /// Matching root input occurrence, if one is supplied.
    pub root_input: Option<usize>,
}

/// Immutable original question; construction supplies no waveform-law or numerical proof.
#[derive(Debug)]
pub struct LcWaveformDeclaration(Rc<WaveformData>);

/// Owned immutable root and ordered waveform inventory.
#[derive(Debug)]
struct WaveformData {
    /// The exact original relation owner.
    root: LcRelation,
    /// Each distinct physical coordinate exactly once.
    positions: Vec<LcWaveformPosition>,
    /// Supplied constraints, including repetitions on one coordinate.
    occurrences: Vec<LcWaveformOccurrence>,
    /// Explicit connections to root coordinates and supplied inputs.
    embeddings: Vec<LcWaveformEmbedding>,
    /// Conditional source associations admitted with the original question.
    bindings: Vec<LcWaveformBinding>,
    /// Ordered requested original expressions, retained before input-map admission.
    requested: Vec<Rc<CheckedExpression>>,
}

impl LcWaveformDeclaration {
    /// Retain the root and checked ordered waveform inventory on the caller ledger.
    ///
    /// This does not choose unresolved values or certify any candidate equation.
    /// # Errors
    /// Refuses a missing or mismatched root embedding, repeated position, invalid index,
    /// or exhausted request-derived Work and retained bytes.
    pub fn new(
        root: &LcRelation,
        positions: &[LcWaveformPosition],
        occurrences: &[LcWaveformOccurrence],
        embeddings: &[LcWaveformEmbedding],
        bindings: &[LcWaveformBinding],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        Self::new_with_requested(
            root,
            positions,
            occurrences,
            embeddings,
            bindings,
            &[],
            budget,
        )
    }

    /// Retain the requested original expressions as part of this question allocation.
    ///
    /// The numerical input map must answer one of these independently retained roots.
    /// # Errors
    /// Refuses invalid inventory or exhausted request-derived Work and retained bytes.
    pub fn new_with_requested(
        root: &LcRelation,
        positions: &[LcWaveformPosition],
        occurrences: &[LcWaveformOccurrence],
        embeddings: &[LcWaveformEmbedding],
        bindings: &[LcWaveformBinding],
        requested: &[Rc<CheckedExpression>],
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        budget.work(1, AT)?;
        let counts = [
            positions.len(),
            occurrences.len(),
            embeddings.len(),
            bindings.len(),
        ];
        for count in counts {
            budget.check(BudgetKind::MatrixEntries, count as u64, AT)?;
        }
        budget.check(BudgetKind::MatrixEntries, requested.len() as u64, AT)?;
        // P + Q + M + J + 2H + 2T. M includes embeddings and bound rows;
        // J is the copied original declaration key bytes.
        // H reserves the root and four possible source edges per bound row;
        // T reserves the owner and four vector allocations. Expression nodes,
        // edges are zero in this owner.
        let retention = bindings
            .len()
            .checked_mul(4)
            .and_then(|n| n.checked_add(1))
            .ok_or(AdmissionError::ResourceLimit)?;
        let copied_key_bytes = key_bytes(bindings)?;
        let requested_work = u64::try_from(requested.len())
            .map_err(|_| AdmissionError::ResourceLimit)?
            .checked_mul(3)
            .and_then(|n| n.checked_add(u64::from(!requested.is_empty()) * 2))
            .ok_or(AdmissionError::ResourceLimit)?;
        let work = counts
            .into_iter()
            .try_fold(10_u64, |sum, n| sum.checked_add(u64::try_from(n).ok()?))
            .and_then(|n| n.checked_add(u64::try_from(retention).ok()?.checked_mul(2)?))
            .and_then(|n| n.checked_add(copied_key_bytes))
            .and_then(|n| n.checked_add(requested_work))
            .ok_or(AdmissionError::ResourceLimit)?;
        budget.work(work, AT)?;
        let bytes = inventory_bytes(counts, requested.len(), copied_key_bytes)?;
        budget.with_retained_payload(bytes, AT, |budget| {
            validate_inventory(root, positions, occurrences, embeddings, bindings)?;
            let mut owned_positions = Vec::new();
            let mut owned_occurrences = Vec::new();
            let mut owned_embeddings = Vec::new();
            let mut owned_bindings = Vec::new();
            let mut owned_requested = Vec::new();
            owned_positions
                .try_reserve_exact(positions.len())
                .map_err(|_| AdmissionError::ResourceLimit)?;
            owned_occurrences
                .try_reserve_exact(occurrences.len())
                .map_err(|_| AdmissionError::ResourceLimit)?;
            owned_embeddings
                .try_reserve_exact(embeddings.len())
                .map_err(|_| AdmissionError::ResourceLimit)?;
            owned_bindings
                .try_reserve_exact(bindings.len())
                .map_err(|_| AdmissionError::ResourceLimit)?;
            owned_requested
                .try_reserve_exact(requested.len())
                .map_err(|_| AdmissionError::ResourceLimit)?;
            owned_positions.extend_from_slice(positions);
            owned_occurrences.extend_from_slice(occurrences);
            owned_embeddings.extend_from_slice(embeddings);
            owned_bindings.extend_from_slice(bindings);
            owned_requested.extend_from_slice(requested);
            let actual_key_bytes = owned_bindings
                .iter()
                .try_fold(0_u64, |sum, row| {
                    sum.checked_add(row.original_key.as_ref().map_or(0, String::capacity) as u64)
                })
                .ok_or(AdmissionError::ResourceLimit)?;
            let actual_bytes = inventory_bytes(
                [
                    owned_positions.capacity(),
                    owned_occurrences.capacity(),
                    owned_embeddings.capacity(),
                    owned_bindings.capacity(),
                ],
                owned_requested.capacity(),
                actual_key_bytes,
            )?;
            budget.check(BudgetKind::OutputBytes, actual_bytes, AT)?;
            Ok(Self(Rc::new(WaveformData {
                root: root.clone(),
                positions: owned_positions,
                occurrences: owned_occurrences,
                embeddings: owned_embeddings,
                bindings: owned_bindings,
                requested: owned_requested,
            })))
        })
    }

    /// Exact root owner, retained rather than reconstructed from marginal bounds.
    #[must_use]
    pub fn root(&self) -> &LcRelation {
        &self.0.root
    }
    /// Ordered original positions.
    #[must_use]
    pub fn positions(&self) -> &[LcWaveformPosition] {
        &self.0.positions
    }
    /// All supplied constraints, including repetitions.
    #[must_use]
    pub fn occurrences(&self) -> &[LcWaveformOccurrence] {
        &self.0.occurrences
    }
    /// Checked coordinate connections to the root.
    #[must_use]
    pub fn embeddings(&self) -> &[LcWaveformEmbedding] {
        &self.0.embeddings
    }
    /// Ordered original expressions requested by this question allocation.
    #[must_use]
    pub fn requested(&self) -> &[Rc<CheckedExpression>] {
        &self.0.requested
    }
    /// Compare exact question allocation identity.
    #[must_use]
    pub fn shares_allocation(&self, other: &Self) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }
}

/// Direct owner and actual vector backing bytes for four ordered inventories.
fn inventory_bytes(
    counts: [usize; 4],
    requested: usize,
    copied_key_bytes: u64,
) -> Result<u64, AdmissionError> {
    let fixed = size_of::<WaveformData>()
        .checked_add(size_of::<LcWaveformDeclaration>())
        .and_then(|n| n.checked_add(2 * size_of::<usize>()))
        .ok_or(AdmissionError::ResourceLimit)?;
    let sizes = [
        size_of::<LcWaveformPosition>(),
        size_of::<LcWaveformOccurrence>(),
        size_of::<LcWaveformEmbedding>(),
        size_of::<LcWaveformBinding>(),
    ];
    let bytes = counts
        .into_iter()
        .zip(sizes)
        .try_fold(fixed, |sum, (count, size)| {
            sum.checked_add(count.checked_mul(size)?)
        })
        .ok_or(AdmissionError::ResourceLimit)?;
    let bytes = bytes
        .checked_add(
            requested
                .checked_mul(size_of::<Rc<CheckedExpression>>())
                .ok_or(AdmissionError::ResourceLimit)?,
        )
        .ok_or(AdmissionError::ResourceLimit)?;
    u64::try_from(bytes)
        .map_err(|_| AdmissionError::ResourceLimit)?
        .checked_add(copied_key_bytes)
        .ok_or(AdmissionError::ResourceLimit)
}

/// Copied original declaration key bytes, retained separately from inline rows.
fn key_bytes(bindings: &[LcWaveformBinding]) -> Result<u64, AdmissionError> {
    bindings
        .iter()
        .try_fold(0_u64, |sum, row| {
            let bytes = row.original_key.as_ref().map_or(0, String::len);
            sum.checked_add(u64::try_from(bytes).ok()?)
        })
        .ok_or(AdmissionError::ResourceLimit)
}

/// Validate explicit coordinate and root occurrence maps before owner publication.
fn validate_inventory(
    root: &LcRelation,
    positions: &[LcWaveformPosition],
    occurrences: &[LcWaveformOccurrence],
    embeddings: &[LcWaveformEmbedding],
    bindings: &[LcWaveformBinding],
) -> Result<(), AdmissionError> {
    let mut have_l = false;
    let mut have_c = false;
    for (index, position) in positions.iter().enumerate() {
        let repeated = positions[..index].iter().any(|earlier| {
            earlier.role == position.role
                && earlier.instance == position.instance
                && earlier.sample == position.sample
                && earlier.query == position.query
        });
        if repeated {
            return Err(AdmissionError::ValueMismatch);
        }
        have_l |= position.role == LcWaveformRole::Inductance;
        have_c |= position.role == LcWaveformRole::Capacitance;
        if matches!(position.role, LcWaveformRole::Time | LcWaveformRole::Phase)
            && position.sample.is_none()
            && position.query.is_none()
        {
            return Err(AdmissionError::ValueMismatch);
        }
    }
    if !have_l || !have_c {
        return Err(AdmissionError::ValueMismatch);
    }
    for occurrence in occurrences {
        positions
            .get(occurrence.position)
            .ok_or(AdmissionError::ValueMismatch)?;
    }
    for embedding in embeddings {
        let position = positions
            .get(embedding.position)
            .ok_or(AdmissionError::ValueMismatch)?;
        let matches_root = match (position.role, embedding.quantity) {
            (LcWaveformRole::Time, LcQuantity::Time(index))
            | (LcWaveformRole::Phase, LcQuantity::Phase(index)) => index < root.observations(),
            _ => position.role.root_quantity() == Some(embedding.quantity),
        };
        if !matches_root {
            return Err(AdmissionError::ValueMismatch);
        }
        if let Some(input) = embedding.root_input
            && root.inputs().get(input).map(LcInput::quantity) != Some(embedding.quantity)
        {
            return Err(AdmissionError::ValueMismatch);
        }
    }
    for (index, position) in positions.iter().enumerate() {
        if position.role.root_quantity().is_some()
            && !embeddings.iter().any(|edge| edge.position == index)
        {
            return Err(AdmissionError::ValueMismatch);
        }
    }
    for (index, binding) in bindings.iter().enumerate() {
        let occurrence = occurrences
            .get(binding.occurrence)
            .ok_or(AdmissionError::ValueMismatch)?;
        let position = positions
            .get(occurrence.position)
            .ok_or(AdmissionError::ValueMismatch)?;
        if index > 0 && bindings[index - 1].occurrence >= binding.occurrence {
            return Err(AdmissionError::ValueMismatch);
        }
        if binding.snapshot.is_some() != binding.original_key.is_some()
            || binding.original_key.as_ref().is_some_and(String::is_empty)
        {
            return Err(AdmissionError::ValueMismatch);
        }
        binding
            .symbols
            .value()
            .check_descriptor(position.descriptor())?;
        if binding.symbols.value().reading().is_none() {
            binding.symbols.check_import()?;
        }
        let expected = position
            .descriptor()
            .conversion_to(&position.role.descriptor()?)?;
        if binding.conversion != expected {
            return Err(AdmissionError::ValueMismatch);
        }
    }
    Ok(())
}
