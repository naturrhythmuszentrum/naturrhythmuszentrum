// SPDX-License-Identifier: AGPL-3.0-only
//! Ordered semantic channels and their checked original target incidences.

use super::{AdmissionError, ParameterEntry, ParameterSymbol, QuantitySymbol, SymbolKind};
use nrz_cas::{Handle, Location, limits::Budget};

/// A graph-backed mathematical channel, independent of its numerical occupation.
#[derive(Clone, Debug)]
pub enum ManagedSymbol {
    /// An ordinary value or one of its declared companions.
    Quantity(QuantitySymbol),
    /// A parameter with checked per-entry physical targets.
    Parameter(ParameterSymbol),
}

impl ManagedSymbol {
    /// Original graph identity retained by this channel.
    #[must_use]
    pub fn node(&self) -> &Handle {
        match self {
            Self::Quantity(symbol) => symbol.node(),
            Self::Parameter(symbol) => symbol.node(),
        }
    }

    /// Original logical rectangle; numerical storage may use another checked map.
    #[must_use]
    pub fn shape(&self) -> [u32; 2] {
        match self {
            Self::Quantity(symbol) => symbol.shape(),
            Self::Parameter(symbol) => symbol.shape(),
        }
    }
}

/// One original target of a channel entry, before a native version is attached.
#[derive(Clone, Debug)]
pub enum ManagedTarget {
    /// Another channel in the same ordered bundle.
    Local {
        /// Original bundle-local channel position.
        channel: usize,
        /// Original column-ordered target entry.
        entry: usize,
    },
    /// An original symbol whose separately retained numerical occupation is required.
    External {
        /// Exact graph-backed target; no ticket or numerical access is carried here.
        symbol: ManagedSymbol,
        /// Original column-ordered target entry.
        entry: usize,
    },
}

/// Original role of one complete channel, including parameter-targeted error.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ManagedRole {
    /// Ordinary value or value-like parameter.
    Value,
    /// Deterministic total bound on the selected target.
    DeterministicBound,
    /// Numerical error on a quantity value.
    NumericalError,
    /// A paired or otherwise value-like parameter.
    Parameter,
    /// Deterministic whole-family radius on a paired parameter reading.
    ParameterBound,
    /// Numerical error whose exact target is a parameter entry.
    ParameterError,
}

/// One immutable semantic channel and its target list per original entry.
#[derive(Clone, Debug)]
pub struct ManagedChannel {
    /// Original graph-backed declaration.
    symbol: ManagedSymbol,
    /// Checked semantic role.
    role: ManagedRole,
    /// Original ordered target list for every entry.
    targets: Vec<Vec<ManagedTarget>>,
}

impl ManagedChannel {
    /// Preserve the original declaration, role and target order without numerical ownership.
    #[must_use]
    pub const fn new(
        symbol: ManagedSymbol,
        role: ManagedRole,
        targets: Vec<Vec<ManagedTarget>>,
    ) -> Self {
        Self {
            symbol,
            role,
            targets,
        }
    }

    /// Original symbol whose values the numerical channel represents.
    #[must_use]
    pub const fn symbol(&self) -> &ManagedSymbol {
        &self.symbol
    }

    /// Declared numerical reading role.
    #[must_use]
    pub const fn role(&self) -> ManagedRole {
        self.role
    }

    /// Ordered original targets for each original channel entry.
    #[must_use]
    pub fn targets(&self) -> &[Vec<ManagedTarget>] {
        &self.targets
    }
}

/// Complete immutable semantic inventory; positions are local indices, not symbol authority.
#[derive(Clone, Debug)]
pub struct ManagedInventory {
    /// Complete original channel sequence.
    channels: Vec<ManagedChannel>,
    /// Actual capacities of the owned channel and target-list backings.
    backing_bytes: usize,
}

impl ManagedInventory {
    /// Check every original target against the sealed binding declarations.
    ///
    /// # Errors
    /// Refuses missing, extra, reordered or substituted targets and invalid entry ranges.
    pub fn check(
        channels: Vec<ManagedChannel>,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        budget.work(1, Location::new("managed companion inventory entry"))?;
        let mut visits = 0_u64;
        visits = visits
            .checked_add(u64::try_from(channels.len()).map_err(|_| AdmissionError::ResourceLimit)?)
            .ok_or(AdmissionError::ResourceLimit)?;
        for channel in &channels {
            visits = visits
                .checked_add(
                    u64::try_from(channel.targets.len())
                        .map_err(|_| AdmissionError::ResourceLimit)?,
                )
                .ok_or(AdmissionError::ResourceLimit)?;
            for targets in &channel.targets {
                visits = visits
                    .checked_add(
                        u64::try_from(targets.len()).map_err(|_| AdmissionError::ResourceLimit)?,
                    )
                    .ok_or(AdmissionError::ResourceLimit)?;
            }
        }
        budget.work(visits, Location::new("managed companion inventory"))?;
        for channel in &channels {
            let [rows, columns] = channel.symbol.shape();
            let entries = usize::try_from(u64::from(rows) * u64::from(columns))
                .map_err(|_| AdmissionError::ResourceLimit)?;
            if channel.targets.len() != entries {
                return Err(AdmissionError::RegionInventory);
            }
            for (entry, targets) in channel.targets.iter().enumerate() {
                let expected = expected_targets(&channel.symbol, channel.role, entry)?;
                if targets.len() != expected.iter().flatten().count() {
                    return Err(AdmissionError::CompanionMismatch);
                }
                for (actual, (node, target_entry)) in
                    targets.iter().zip(expected.into_iter().flatten())
                {
                    let (actual_symbol, actual_entry) = match actual {
                        ManagedTarget::Local { channel, entry } => {
                            let selected = channels
                                .get(*channel)
                                .ok_or(AdmissionError::RegionInventory)?;
                            (&selected.symbol, *entry)
                        }
                        ManagedTarget::External { symbol, entry } => (symbol, *entry),
                    };
                    let [target_rows, target_columns] = actual_symbol.shape();
                    let target_count = u64::from(target_rows) * u64::from(target_columns);
                    if u64::try_from(actual_entry).map_err(|_| AdmissionError::ResourceLimit)?
                        >= target_count
                        || actual_symbol.node() != node
                        || actual_entry != target_entry
                    {
                        return Err(AdmissionError::CompanionMismatch);
                    }
                }
            }
        }
        let mut backing_bytes = channels
            .capacity()
            .checked_mul(size_of::<ManagedChannel>())
            .ok_or(AdmissionError::ResourceLimit)?;
        for channel in &channels {
            backing_bytes = backing_bytes
                .checked_add(
                    channel
                        .targets
                        .capacity()
                        .checked_mul(size_of::<Vec<ManagedTarget>>())
                        .ok_or(AdmissionError::ResourceLimit)?,
                )
                .ok_or(AdmissionError::ResourceLimit)?;
            for targets in &channel.targets {
                backing_bytes = backing_bytes
                    .checked_add(
                        targets
                            .capacity()
                            .checked_mul(size_of::<ManagedTarget>())
                            .ok_or(AdmissionError::ResourceLimit)?,
                    )
                    .ok_or(AdmissionError::ResourceLimit)?;
            }
        }
        Ok(Self {
            channels,
            backing_bytes,
        })
    }

    /// Ordered original channel records, before any native occupation is attached.
    #[must_use]
    pub fn channels(&self) -> &[ManagedChannel] {
        &self.channels
    }

    /// Actual retained vector backing bytes, excluding graph owners and this inline header.
    #[must_use]
    pub const fn backing_bytes(&self) -> usize {
        self.backing_bytes
    }
}

/// Interpret one entry's original graph-backed target relation.
fn expected_targets(
    symbol: &ManagedSymbol,
    role: ManagedRole,
    entry: usize,
) -> Result<[Option<(&Handle, usize)>; 2], AdmissionError> {
    match (symbol, role) {
        (ManagedSymbol::Quantity(symbol), ManagedRole::Value)
            if symbol.kind() == SymbolKind::Value =>
        {
            Ok([None, None])
        }
        (ManagedSymbol::Quantity(symbol), ManagedRole::DeterministicBound)
            if symbol.kind() == SymbolKind::Companion(super::CompanionKind::DeterministicBound) =>
        {
            Ok([
                Some((
                    symbol.target().ok_or(AdmissionError::CompanionMismatch)?,
                    entry,
                )),
                None,
            ])
        }
        (ManagedSymbol::Quantity(symbol), ManagedRole::NumericalError)
            if symbol.kind() == SymbolKind::Companion(super::CompanionKind::NumericalError) =>
        {
            Ok([
                Some((
                    symbol.target().ok_or(AdmissionError::CompanionMismatch)?,
                    entry,
                )),
                None,
            ])
        }
        (ManagedSymbol::Parameter(symbol), ManagedRole::Parameter) => {
            let selected = symbol
                .entries()
                .get(entry)
                .ok_or(AdmissionError::RegionInventory)?;
            if selected.evaluation_target().is_some() {
                return Err(AdmissionError::CompanionMismatch);
            }
            parameter_targets(selected)
        }
        (ManagedSymbol::Parameter(symbol), ManagedRole::ParameterError) => {
            let selected = symbol
                .entries()
                .get(entry)
                .ok_or(AdmissionError::RegionInventory)?;
            let (target, index) = selected
                .evaluation_target()
                .ok_or(AdmissionError::CompanionMismatch)?;
            Ok([Some((target.node(), index)), None])
        }
        (ManagedSymbol::Parameter(symbol), ManagedRole::ParameterBound) => {
            let selected = symbol
                .entries()
                .get(entry)
                .ok_or(AdmissionError::RegionInventory)?;
            let (target, index) = selected
                .bound_target()
                .ok_or(AdmissionError::CompanionMismatch)?;
            Ok([Some((target.node(), index)), None])
        }
        _ => Err(AdmissionError::CompanionMismatch),
    }
}

/// Preserve both ordered paired targets or one value-like parameter target.
fn parameter_targets(
    entry: &ParameterEntry,
) -> Result<[Option<(&Handle, usize)>; 2], AdmissionError> {
    if let Some((first, source, index)) = entry.continued_target() {
        return Ok([
            Some((
                first.symbol().node(),
                usize::try_from(first.index()).map_err(|_| AdmissionError::ResourceLimit)?,
            )),
            Some((source.node(), index)),
        ]);
    }
    let (first, other) = entry.targets().ok_or(AdmissionError::CompanionMismatch)?;
    let first_index = usize::try_from(first.index()).map_err(|_| AdmissionError::ResourceLimit)?;
    let other = other
        .map(|other| {
            Ok::<_, AdmissionError>((
                other.symbol().node(),
                usize::try_from(other.index()).map_err(|_| AdmissionError::ResourceLimit)?,
            ))
        })
        .transpose()?;
    Ok([Some((first.symbol().node(), first_index)), other])
}
