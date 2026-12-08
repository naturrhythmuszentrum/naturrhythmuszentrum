// SPDX-License-Identifier: AGPL-3.0-only
//! Original Square seed identity and six distinct paired numerical targets.

use super::{
    AdmissionError, BindingSymbols, ManagedChannel, ManagedInventory, ManagedRole, ManagedSymbol,
    ManagedTarget, ParameterEntry, ParameterSymbol, ParameterTarget, QuantitySymbol,
};
use crate::PairingWitness;
use nrz_cas::limits::Budget;

/// A checked original host association; numerical values and native storage are absent.
#[derive(Debug)]
pub struct SquarePairSymbols {
    /// Checked original source and seed retained by the numerical owner.
    header: SquarePairHeader,
    /// Ordered six targets passed to native membership preparation.
    selected: Vec<ManagedSymbol>,
    /// Checked roles and edges for every paired channel.
    inventory: ManagedInventory,
}

/// Small checked Square association retained after the inventory moves to membership.
#[derive(Debug)]
pub struct SquarePairHeader {
    /// Original Square operand.
    source: QuantitySymbol,
    /// Original host differentiation coordinate.
    coordinate: QuantitySymbol,
    /// Seed one iff both original declarations are the same symbol.
    identity_seed: bool,
}

impl SquarePairSymbols {
    /// Associate the checked Square source and original coordinate with six output readings.
    ///
    /// A shared original symbol gives seed one; a distinct independently imported symbol
    /// is a fixed parameter with seed zero. Equal numerical payloads do not change this test.
    /// # Errors
    /// Refuses derived host leaves, missing companions, unequal scalar axes or invalid targets.
    pub fn check(
        source: &BindingSymbols,
        coordinate: &BindingSymbols,
        output: &BindingSymbols,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        source.check_import()?;
        coordinate.check_import()?;
        output.check_import()?;
        let shape = source.value().shape();
        if shape[1] != 1
            || coordinate.value().shape() != shape
            || output.value().shape() != shape
            || output.value() == source.value()
            || output.value() == coordinate.value()
        {
            return Err(AdmissionError::RegionInventory);
        }
        let (Some(value_bound), Some(value_error)) = (output.bound(), output.error()) else {
            return Err(AdmissionError::CompanionMismatch);
        };
        let pairing = PairingWitness::sensitivity(
            output.value().descriptor(),
            coordinate.value().descriptor(),
        )
        .map_err(|_| AdmissionError::CompanionMismatch)?;
        let count = usize::try_from(shape[0]).map_err(|_| AdmissionError::ResourceLimit)?;
        let derivative = ParameterSymbol::declare(
            shape,
            (0..count)
                .map(|index| {
                    let index = u64::try_from(index).map_err(|_| AdmissionError::ResourceLimit)?;
                    ParameterEntry::paired(
                        pairing.clone(),
                        ParameterTarget::new(output.value().clone(), index)?,
                        Some(ParameterTarget::new(coordinate.value().clone(), index)?),
                    )
                })
                .collect::<Result<_, _>>()?,
            budget,
        )?;
        let derivative_bound = ParameterSymbol::declare(
            shape,
            (0..count)
                .map(|index| ParameterEntry::bound(derivative.clone(), index))
                .collect::<Result<_, _>>()?,
            budget,
        )?;
        let derivative_error = ParameterSymbol::declare(
            shape,
            (0..count)
                .map(|index| ParameterEntry::evaluation(derivative.clone(), index))
                .collect::<Result<_, _>>()?,
            budget,
        )?;
        let selected = vec![
            ManagedSymbol::Quantity(output.value().clone()),
            ManagedSymbol::Quantity(value_bound.clone()),
            ManagedSymbol::Quantity(value_error.clone()),
            ManagedSymbol::Parameter(derivative),
            ManagedSymbol::Parameter(derivative_bound),
            ManagedSymbol::Parameter(derivative_error),
        ];
        let roles = [
            ManagedRole::Value,
            ManagedRole::DeterministicBound,
            ManagedRole::NumericalError,
            ManagedRole::Parameter,
            ManagedRole::ParameterBound,
            ManagedRole::ParameterError,
        ];
        let mut channels = Vec::with_capacity(selected.len());
        for (ordinal, (symbol, role)) in selected.iter().zip(roles).enumerate() {
            let mut targets = Vec::with_capacity(count);
            for entry in 0..count {
                let local = |channel| ManagedTarget::Local { channel, entry };
                let expected = match ordinal {
                    0 => vec![],
                    1 | 2 => vec![local(0)],
                    3 => vec![
                        local(0),
                        ManagedTarget::External {
                            symbol: ManagedSymbol::Quantity(coordinate.value().clone()),
                            entry,
                        },
                    ],
                    4 | 5 => vec![local(3)],
                    _ => return Err(AdmissionError::RegionInventory),
                };
                targets.push(expected);
            }
            channels.push(ManagedChannel::new(symbol.clone(), role, targets));
        }
        let inventory = ManagedInventory::check(channels, budget)?;
        Ok(Self {
            header: SquarePairHeader {
                source: source.value().clone(),
                coordinate: coordinate.value().clone(),
                identity_seed: source.value() == coordinate.value(),
            },
            selected,
            inventory,
        })
    }

    /// Original source whose checked Square is evaluated.
    #[must_use]
    pub const fn source(&self) -> &QuantitySymbol {
        self.header.source()
    }

    /// Original differentiated coordinate, distinct from a fixed parameter if seed zero.
    #[must_use]
    pub const fn coordinate(&self) -> &QuantitySymbol {
        self.header.coordinate()
    }

    /// Whether the original source itself is the differentiated coordinate.
    #[must_use]
    pub const fn identity_seed(&self) -> bool {
        self.header.identity_seed()
    }

    /// Ordered requested output channels and checked target edges.
    #[must_use]
    pub const fn inventory(&self) -> &ManagedInventory {
        &self.inventory
    }

    /// Move the checked ordered output meaning into native membership preparation.
    #[must_use]
    pub fn into_parts(self) -> (SquarePairHeader, Vec<ManagedSymbol>, ManagedInventory) {
        (self.header, self.selected, self.inventory)
    }
}

impl SquarePairHeader {
    /// Original Square operand.
    #[must_use]
    pub const fn source(&self) -> &QuantitySymbol {
        &self.source
    }

    /// Original differentiated coordinate.
    #[must_use]
    pub const fn coordinate(&self) -> &QuantitySymbol {
        &self.coordinate
    }

    /// Whether the original source is the differentiated coordinate.
    #[must_use]
    pub const fn identity_seed(&self) -> bool {
        self.identity_seed
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Descriptor, Limits};

    /// Ordered derivative targets cannot be substituted while the six payloads stay the same.
    /// ´test:unit:square-derivative-ordered-target-refusal´
    #[test]
    fn square_derivative_ordered_target_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits::default())?;
        let source =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let output =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let symbols = SquarePairSymbols::check(&source, &source, &output, &mut budget)?;
        let mut channels = symbols.inventory().channels().to_vec();
        let derivative = &channels[3];
        let mut targets = derivative.targets().to_vec();
        targets[0].swap(0, 1);
        channels[3] = ManagedChannel::new(derivative.symbol().clone(), derivative.role(), targets);
        assert!(matches!(
            ManagedInventory::check(channels, &mut budget),
            Err(AdmissionError::CompanionMismatch)
        ));
        Ok(())
    }

    /// An evaluation error can target a derivative, but cannot target its bound.
    /// ´test:unit:square-derivative-bound-is-not-evaluation-target´
    #[test]
    fn square_derivative_bound_is_not_evaluation_target() -> Result<(), Box<dyn std::error::Error>>
    {
        let mut budget = Budget::new(Limits::default())?;
        let source =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let output =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let symbols = SquarePairSymbols::check(&source, &source, &output, &mut budget)?;
        let channels = symbols.inventory().channels();
        let ManagedSymbol::Parameter(derivative) = channels[3].symbol() else {
            return Err("derivative channel is not a parameter".into());
        };
        let ManagedSymbol::Parameter(bound) = channels[4].symbol() else {
            return Err("bound channel is not a parameter".into());
        };
        assert!(ParameterEntry::evaluation(derivative.clone(), 0).is_ok());
        assert!(matches!(
            ParameterEntry::evaluation(bound.clone(), 0),
            Err(AdmissionError::CompanionMismatch)
        ));
        Ok(())
    }
}
