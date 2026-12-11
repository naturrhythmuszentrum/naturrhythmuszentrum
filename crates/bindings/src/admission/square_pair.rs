// SPDX-License-Identifier: AGPL-3.0-only
//! Original unary seed identity and six distinct paired numerical targets.

use super::{
    AdmissionError, BindingSymbols, ManagedChannel, ManagedInventory, ManagedRole, ManagedSymbol,
    ManagedTarget, ParameterEntry, ParameterSymbol, ParameterTarget, QuantitySymbol,
};
use crate::{LocalUnaryMember, PairingWitness};
use nrz_cas::limits::Budget;

/// A checked original host association; numerical values and native storage are absent.
#[derive(Debug)]
pub struct UnaryPairSymbols {
    /// Checked original source and seed retained by the numerical owner.
    header: UnaryPairHeader,
    /// Ordered six targets passed to native membership preparation.
    selected: Vec<ManagedSymbol>,
    /// Checked roles and edges for every paired channel.
    inventory: ManagedInventory,
}

/// Small checked unary association retained after the inventory moves to membership.
#[derive(Debug)]
pub struct UnaryPairHeader {
    /// Member law whose original operand is retained here.
    member: LocalUnaryMember,
    /// Original member operand.
    source: QuantitySymbol,
    /// Original host differentiation coordinate.
    coordinate: BindingSymbols,
    /// Seed one iff both original declarations are the same symbol.
    identity_seed: bool,
    /// A published paired result, rather than a host leaf, supplies the next local Square.
    continued: bool,
}

impl UnaryPairSymbols {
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
        Self::check_member(LocalUnaryMember::Square, source, coordinate, output, budget)
    }

    /// Associate one closed unary law with its six checked output targets.
    /// # Errors
    /// Refuses invalid source, coordinate, output or target relationships.
    pub fn check_member(
        member: LocalUnaryMember,
        source: &BindingSymbols,
        coordinate: &BindingSymbols,
        output: &BindingSymbols,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        if member != LocalUnaryMember::Square {
            return Err(AdmissionError::UnsupportedRecipe);
        }
        Self::check_with(member, source, coordinate, output, None, budget)
    }

    /// Share the host and published-source target construction without conflating their seeds.
    #[expect(
        clippy::too_many_lines,
        reason = "the ordered six-channel inventory is checked as one unit"
    )]
    fn check_with(
        member: LocalUnaryMember,
        source: &BindingSymbols,
        coordinate: &BindingSymbols,
        output: &BindingSymbols,
        previous: Option<&ParameterSymbol>,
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
                    let first = ParameterTarget::new(output.value().clone(), index)?;
                    if let Some(previous) = previous {
                        ParameterEntry::continued(
                            pairing.clone(),
                            first,
                            coordinate.value(),
                            previous.clone(),
                            usize::try_from(index).map_err(|_| AdmissionError::ResourceLimit)?,
                        )
                    } else {
                        ParameterEntry::paired(
                            pairing.clone(),
                            first,
                            Some(ParameterTarget::new(coordinate.value().clone(), index)?),
                        )
                    }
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
                            symbol: previous.map_or_else(
                                || ManagedSymbol::Quantity(coordinate.value().clone()),
                                |prior| ManagedSymbol::Parameter(prior.clone()),
                            ),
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
            header: UnaryPairHeader {
                member,
                source: source.value().clone(),
                coordinate: coordinate.clone(),
                identity_seed: source.value() == coordinate.value(),
                continued: previous.is_some(),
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

    /// Whether this header's immediate source is the differentiated coordinate.
    /// Continued headers are false even when the first Square had an identity seed.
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
    pub fn into_parts(self) -> (UnaryPairHeader, Vec<ManagedSymbol>, ManagedInventory) {
        (self.header, self.selected, self.inventory)
    }

    /// Check the next Square's targets against a retained paired source and its original seed.
    /// The numerical owner must authenticate the published source and its current lineage.
    /// # Errors
    /// Refuses a substituted source, coordinate, target or incomplete companion inventory.
    pub fn check_continuation(
        prior: &UnaryPairHeader,
        source: &BindingSymbols,
        previous: &ParameterSymbol,
        output: &BindingSymbols,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        Self::check_member_continuation(
            LocalUnaryMember::Square,
            prior,
            source,
            previous,
            output,
            budget,
        )
    }

    /// Associate a new unary law with the retained original coordinate.
    /// # Errors
    /// Refuses substituted source or incomplete target relationships.
    pub fn check_member_continuation(
        member: LocalUnaryMember,
        prior: &UnaryPairHeader,
        source: &BindingSymbols,
        previous: &ParameterSymbol,
        output: &BindingSymbols,
        budget: &mut Budget,
    ) -> Result<Self, AdmissionError> {
        if member != LocalUnaryMember::Square {
            return Err(AdmissionError::UnsupportedRecipe);
        }
        if source.value() == prior.source() {
            return Err(AdmissionError::ResultMismatch);
        }
        Self::check_with(
            member,
            source,
            prior.coordinate_symbols(),
            output,
            Some(previous),
            budget,
        )
    }
}

impl UnaryPairHeader {
    /// Closed law of this result, independent of the original seed.
    #[must_use]
    pub const fn member(&self) -> LocalUnaryMember {
        self.member
    }

    /// Original Square operand.
    #[must_use]
    pub const fn source(&self) -> &QuantitySymbol {
        &self.source
    }

    /// Original differentiated coordinate.
    #[must_use]
    pub const fn coordinate(&self) -> &QuantitySymbol {
        self.coordinate.value()
    }

    /// Original coordinate and its complete checked host companion relation.
    #[must_use]
    pub const fn coordinate_symbols(&self) -> &BindingSymbols {
        &self.coordinate
    }

    /// Whether this header's immediate source is the differentiated coordinate.
    /// Continued headers are false even when the first Square had an identity seed.
    #[must_use]
    pub const fn identity_seed(&self) -> bool {
        self.identity_seed
    }

    /// Whether this header describes a Square applied to a published pair.
    #[must_use]
    pub const fn continued(&self) -> bool {
        self.continued
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Descriptor, Limits};

    /// A native association cannot claim the later Reciprocal arm before its law exists.
    /// ´test:unit:unary-pair-unimplemented-member-refusal´
    #[test]
    fn unary_pair_unimplemented_member_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits::default())?;
        let source =
            BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], &mut budget)?;
        let output =
            BindingSymbols::declare(&Descriptor::ratio(), [1, 1], [true, true], &mut budget)?;
        assert!(matches!(
            UnaryPairSymbols::check_member(
                LocalUnaryMember::Reciprocal,
                &source,
                &source,
                &output,
                &mut budget,
            ),
            Err(AdmissionError::UnsupportedRecipe)
        ));
        Ok(())
    }

    /// Equal descriptors cannot replace the original differentiation coordinate.
    /// ´test:unit:square-derivative-continued-coordinate-identity-refusal´
    #[test]
    fn square_derivative_continued_coordinate_identity_refusal()
    -> Result<(), Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits::default())?;
        let source =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let other_coordinate =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let first_output =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let next_output =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let original = UnaryPairSymbols::check(&source, &source, &first_output, &mut budget)?;
        assert_eq!(original.header.member(), LocalUnaryMember::Square);
        let (header, _, _) = original.into_parts();
        let substituted =
            UnaryPairSymbols::check(&source, &other_coordinate, &first_output, &mut budget)?;
        let (_, selected, _) = substituted.into_parts();
        let ManagedSymbol::Parameter(derivative) = &selected[3] else {
            return Err("derivative channel is not a parameter".into());
        };
        assert!(matches!(
            UnaryPairSymbols::check_continuation(
                &header,
                &first_output,
                derivative,
                &next_output,
                &mut budget,
            ),
            Err(AdmissionError::CompanionMismatch)
        ));
        Ok(())
    }

    /// Ordered derivative targets cannot be substituted while the six payloads stay the same.
    /// ´test:unit:square-derivative-ordered-target-refusal´
    #[test]
    fn square_derivative_ordered_target_refusal() -> Result<(), Box<dyn std::error::Error>> {
        let mut budget = Budget::new(Limits::default())?;
        let source =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let output =
            BindingSymbols::declare(&Descriptor::ratio(), [2, 1], [true, true], &mut budget)?;
        let symbols = UnaryPairSymbols::check(&source, &source, &output, &mut budget)?;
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
        let symbols = UnaryPairSymbols::check(&source, &source, &output, &mut budget)?;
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
