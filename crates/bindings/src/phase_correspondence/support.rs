// SPDX-License-Identifier: AGPL-3.0-only
//! Conditional original-coordinate support for guarded phase rows.

use std::{cmp::Ordering, mem::size_of, ptr, rc::Rc};

use nrz_cas::{
    Handle, Location, Rational,
    limits::{Budget, BudgetKind},
    proof::{DomainContract, Statement, VerifiedWitness},
    syntax::Operator,
};

use crate::{CheckedNumericalInputSources, LcWaveformBinding, readings::PhysicalReading};

use super::{
    CheckedPhasePreparationAuthority, PhaseCorrespondenceError, PhaseCorrespondenceInner,
    PhaseOriginalMap,
};

/// Caller-ledger location of the conditional original support.
const AT: Location = Location::new("bindings phase conditional support");

/// Original direct source rows and asserted numerical closure bounds.
///
/// Bounds become usable only after matrix checks each live published value,
/// error, qualified mask and version against this exact retained row.
#[derive(Debug)]
pub struct PhaseSupportRequest<'a> {
    /// Checked direct source row for each original coordinate.
    pub sources: [Rc<CheckedNumericalInputSources>; 2],
    /// Original retained leaf identities expected by the receiving request.
    pub bindings: [&'a LcWaveformBinding; 2],
    /// Expected selected source graph roots in coordinate order.
    pub selected_roots: [&'a Handle; 2],
    /// Declared closed coherent bounds in original coordinate order.
    pub bounds: [[Rational; 2]; 2],
    /// One member of the checked original cover.
    pub chart: usize,
}

/// Owned original support without cloning an arbitrary-precision point.
#[derive(Debug)]
enum PhaseSupportBounds {
    /// Proven exact original coordinates.
    Point([Rational; 2]),
    /// Conditional original rectangle.
    Rectangle([[Rational; 2]; 2]),
}

/// A checked original row association with conditional point or rectangle bounds.
#[derive(Debug)]
pub struct CheckedPhaseSupport {
    /// The original physical meaning and complete checked chart cover.
    authority: Rc<CheckedPhasePreparationAuthority>,
    /// Both selected direct source maps, retained for live matrix checking.
    sources: Option<[Rc<CheckedNumericalInputSources>; 2]>,
    /// Conditional exact constant proofs when no publication is needed.
    constant_proofs: Option<[VerifiedWitness; 2]>,
    /// Equality bridges from phase coordinates to distinct direct source leaves.
    coordinate_equalities: [Option<VerifiedWitness>; 2],
    /// Original checked Complex reading when source projections share one target.
    complex_reading: Option<Rc<PhysicalReading>>,
    /// Declared conditional closure in original coherent coordinates.
    bounds: PhaseSupportBounds,
    /// Original chart ordinal; no native sign may select another chart.
    chart: usize,
}

impl CheckedPhaseSupport {
    /// Seal original Real-pair identities and a conditional closed rectangle.
    ///
    /// Wrapper Work is one entry plus two source and two bound visits.
    /// Existing numerical-input and rational checks charge their child Work.
    /// A Complex projection needs its own checked direct component map.
    ///
    /// # Errors
    /// Refuses a composite-only row, changed selected root or leaf, altered
    /// conversion/snapshot, foreign original, reversed bounds or resources.
    pub fn new(
        authority: Rc<CheckedPhasePreparationAuthority>,
        request: PhaseSupportRequest<'_>,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(5, AT)?;
        if authority.check_chart_join(request.chart).is_err() {
            return Err(PhaseCorrespondenceError::Source);
        }
        let PhaseCorrespondenceInner::RealPair { owner, a, b, .. } =
            &authority.input().meaning().correspondence().0
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        let PhaseOriginalMap::RealPair {
            conversions,
            snapshots,
        } = authority.input().original_map()
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        for (index, original) in [a, b].into_iter().enumerate() {
            let source = &request.sources[index];
            let expected = request.bindings[index];
            let Some((root, retained)) = source.direct_leaf() else {
                return Err(PhaseCorrespondenceError::Source);
            };
            source.input().check_leaf(0, expected, budget)?;
            if !ptr::eq(source.input().owner(), owner.as_ref())
                || !source.input().has_original(original)
                || retained.conversion != conversions[index]
                || retained.snapshot.as_ref() != Some(&snapshots[index])
                || root != request.selected_roots[index]
                || request.bounds[index][0].compare(&request.bounds[index][1], budget)?
                    == Ordering::Greater
            {
                return Err(PhaseCorrespondenceError::Source);
            }
        }
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            authority,
            sources: Some(request.sources),
            constant_proofs: None,
            coordinate_equalities: [None, None],
            complex_reading: None,
            bounds: PhaseSupportBounds::Rectangle(request.bounds),
            chart: request.chart,
        })
    }

    /// Seal direct receiving sources with optional proved coordinate equalities.
    ///
    /// The wrapper pays one entry, two source visits and one visit per supplied
    /// bridge. Source and CAS children retain their cumulative Work charges.
    /// Each bridge proves `original == source`, in that order, on the original
    /// phase domain. The source keeps its own conversion and snapshot.
    ///
    /// # Errors
    /// Refuses a foreign source, an unproved coordinate bridge or resources.
    pub fn with_coordinate_equalities(
        authority: Rc<CheckedPhasePreparationAuthority>,
        request: PhaseSupportRequest<'_>,
        equalities: [Option<VerifiedWitness>; 2],
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let proof_count = u64::try_from(equalities.iter().flatten().count())
            .map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.work(3 + proof_count, AT)?;
        authority.check_chart_join(request.chart)?;
        let PhaseCorrespondenceInner::RealPair { owner, a, b, .. } =
            &authority.input().meaning().correspondence().0
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        let PhaseOriginalMap::RealPair {
            conversions,
            snapshots,
        } = authority.input().original_map()
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        for (index, original) in [a, b].into_iter().enumerate() {
            let source = &request.sources[index];
            source.authenticate_receiving_direct_leaf(
                owner,
                request.bindings[index],
                request.selected_roots[index],
                budget,
            )?;
            if request.bounds[index][0].compare(&request.bounds[index][1], budget)?
                == Ordering::Greater
            {
                return Err(PhaseCorrespondenceError::Source);
            }
            if let Some(proof) = &equalities[index] {
                let source_coordinate = source
                    .direct_leaf_coordinate()
                    .ok_or(PhaseCorrespondenceError::Source)?;
                authority.with_cas(|cas| {
                    drop(cas.export_witness(proof, budget)?);
                    let Statement::Equality {
                        left,
                        right,
                        domain,
                        domain_contract,
                    } = &proof.judgment().statement
                    else {
                        return Err(PhaseCorrespondenceError::Source);
                    };
                    if !proof.is_unconditional()
                        || proof.judgment().context != *authority.nonzero().domain().context()
                        || domain != authority.cover().domain()
                        || *domain_contract != DomainContract::DefinedAndEqual
                        || left != &original.coordinates
                        || right != source_coordinate
                    {
                        return Err(PhaseCorrespondenceError::Source);
                    }
                    Ok(())
                })?;
            } else {
                let Some((_, retained)) = source.direct_leaf() else {
                    return Err(PhaseCorrespondenceError::Source);
                };
                if !source.input().has_original(original)
                    || retained.conversion != conversions[index]
                    || retained.snapshot.as_ref() != Some(&snapshots[index])
                {
                    return Err(PhaseCorrespondenceError::Source);
                }
            }
        }
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            authority,
            sources: Some(request.sources),
            constant_proofs: None,
            coordinate_equalities: equalities,
            complex_reading: None,
            bounds: PhaseSupportBounds::Rectangle(request.bounds),
            chart: request.chart,
        })
    }

    /// Seal original exact constants under the full original domain.
    ///
    /// Wrapper Work is one entry plus two ordered equality proof visits.
    /// The resulting point needs no published numerical source but retains
    /// both original-domain proof roots.
    ///
    /// # Errors
    /// Refuses a foreign source, changed domain, nonconstant equality or Work.
    pub fn exact_constants(
        authority: Rc<CheckedPhasePreparationAuthority>,
        chart: usize,
        values: [Rational; 2],
        proofs: [VerifiedWitness; 2],
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(3, AT)?;
        if authority.check_chart_join(chart).is_err() {
            return Err(PhaseCorrespondenceError::Source);
        }
        authority.with_cas(|cas| {
            let source = authority
                .input()
                .meaning()
                .correspondence()
                .source()
                .source();
            let (a, b) = match source {
                nrz_cas::PhaseSource::RealPair { a, b }
                | nrz_cas::PhaseSource::ComplexTarget { a, b, .. } => (a, b),
            };
            let coordinates: [&Handle; 2] = (a, b).into();
            for ((original, value), proof) in coordinates.into_iter().zip(&values).zip(&proofs) {
                drop(cas.export_witness(proof, budget)?);
                let Statement::Equality {
                    left,
                    right,
                    domain,
                    domain_contract,
                } = &proof.judgment().statement
                else {
                    return Err(PhaseCorrespondenceError::Source);
                };
                if !proof.is_unconditional()
                    || proof.judgment().context != *authority.nonzero().domain().context()
                    || domain != authority.cover().domain()
                    || *domain_contract != DomainContract::DefinedAndEqual
                    || left != original
                    || !matches!(cas.expression(right, budget)?.0,
                        Operator::Rational(exact) if exact == value)
                {
                    return Err(PhaseCorrespondenceError::Source);
                }
            }
            Ok(())
        })?;
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            authority,
            sources: None,
            constant_proofs: Some(proofs),
            coordinate_equalities: [None, None],
            complex_reading: None,
            bounds: PhaseSupportBounds::Point(values),
            chart,
        })
    }

    /// Seal one checked Complex target and conditional projected bounds.
    ///
    /// Wrapper Work is one entry plus two ordered coordinate bound visits.
    /// The original reading and its conversion remain attached to the checked
    /// phase meaning; matrix must still authenticate its live publication.
    ///
    /// # Errors
    /// Refuses another target, conversion, chart or reversed rectangle.
    pub fn complex_reading(
        authority: Rc<CheckedPhasePreparationAuthority>,
        chart: usize,
        reading: &Rc<PhysicalReading>,
        bounds: [[Rational; 2]; 2],
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        budget.work(3, AT)?;
        if authority.check_chart_join(chart).is_err() {
            return Err(PhaseCorrespondenceError::Source);
        }
        let PhaseCorrespondenceInner::ComplexReading {
            reading: original, ..
        } = &authority.input().meaning().correspondence().0
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        let PhaseOriginalMap::ComplexReading {
            target,
            selected,
            map,
        } = authority.input().original_map()
        else {
            return Err(PhaseCorrespondenceError::Source);
        };
        if !Rc::ptr_eq(original, reading)
            || reading.node() != target
            || reading.selected() != selected
            || reading.map() != map
        {
            return Err(PhaseCorrespondenceError::Source);
        }
        for coordinate in &bounds {
            if coordinate[0].compare(&coordinate[1], budget)? == Ordering::Greater {
                return Err(PhaseCorrespondenceError::Source);
            }
        }
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            authority,
            sources: None,
            constant_proofs: None,
            coordinate_equalities: [None, None],
            complex_reading: Some(Rc::clone(reading)),
            bounds: PhaseSupportBounds::Rectangle(bounds),
            chart,
        })
    }

    /// Check this exact authority and retained source or constant inventory.
    ///
    /// Wrapper Work is one entry plus two ordered coordinate visits.
    ///
    /// # Errors
    /// Refuses a changed owner or malformed retained source inventory.
    pub fn check_expected(
        &self,
        authority: &Rc<CheckedPhasePreparationAuthority>,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        budget.work(3, AT)?;
        if !Rc::ptr_eq(&self.authority, authority) {
            return Err(PhaseCorrespondenceError::Source);
        }
        match (&self.sources, &self.constant_proofs, &self.complex_reading) {
            (Some(sources), None, None)
                if sources.iter().all(|source| source.direct_leaf().is_some()) =>
            {
                Ok(())
            }
            (None, Some(proofs), None) if proofs.len() == 2 => Ok(()),
            (None, None, Some(reading))
                if matches!(
                    &self.authority.input().meaning().correspondence().0,
                    PhaseCorrespondenceInner::ComplexReading { reading: original, .. }
                        if Rc::ptr_eq(original, reading)
                ) =>
            {
                Ok(())
            }
            _ => Err(PhaseCorrespondenceError::Source),
        }
    }

    /// The original checked physical meaning and chart cover.
    #[must_use]
    pub const fn authority(&self) -> &Rc<CheckedPhasePreparationAuthority> {
        &self.authority
    }

    /// Whether a live numerical source or Complex reading remains required.
    #[must_use]
    pub const fn is_conditional(&self) -> bool {
        self.sources.is_some() || self.complex_reading.is_some()
    }

    /// Ordered published source maps for matrix's live source check.
    #[must_use]
    pub const fn sources(&self) -> Option<&[Rc<CheckedNumericalInputSources>; 2]> {
        self.sources.as_ref()
    }

    /// Proofs retained for coordinates joined to distinct direct source leaves.
    #[must_use]
    pub const fn coordinate_equalities(&self) -> &[Option<VerifiedWitness>; 2] {
        &self.coordinate_equalities
    }

    /// Original Complex target selected source for later live authentication.
    #[must_use]
    pub const fn complex_source(&self) -> Option<&Rc<PhysicalReading>> {
        self.complex_reading.as_ref()
    }

    /// Declared bounds, still conditional on live source-map authentication.
    #[must_use]
    pub const fn bounds(&self) -> [[&Rational; 2]; 2] {
        match &self.bounds {
            PhaseSupportBounds::Point([a, b]) => [[a, a], [b, b]],
            PhaseSupportBounds::Rectangle([[a_low, a_high], [b_low, b_high]]) => {
                [[a_low, a_high], [b_low, b_high]]
            }
        }
    }

    /// Original checked chart ordinal.
    #[must_use]
    pub const fn chart(&self) -> usize {
        self.chart
    }
}
