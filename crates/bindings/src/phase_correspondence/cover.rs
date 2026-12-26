// SPDX-License-Identifier: AGPL-3.0-only
//! Checked original phase and chart cover joined to one physical meaning.

use std::{mem::size_of, rc::Rc};

use nrz_cas::{
    Cas, CheckedPhaseCover, CheckedPhaseNonzero, Location, PhaseCoverEvidence,
    PhaseNormalizationEvidence, PhaseSourceGuards, check_phase_chart_cover, check_phase_nonzero,
    check_phase_normalization, check_phase_source_domain,
    limits::{Budget, BudgetKind},
    proof::Statement,
};

use crate::CheckedDeclarations;

use super::{
    CheckedPhaseInputCorrespondence, CheckedPhaseMeaning, PhaseConsumer, PhaseCorrespondenceError,
    PhaseCorrespondenceInner,
};

/// Caller-ledger location of the closed cover wrapper.
const AT: Location = Location::new("bindings phase preparation authority");

/// Original store owner retained without an unchecked mathematical-store copy.
#[derive(Clone, Debug)]
pub enum PhaseAuthorityStore {
    /// Real components belong to the same checked physical declaration owner.
    RealPair(Rc<CheckedDeclarations>),
    /// A Complex reading is attached to this producing mathematical store.
    Complex(Rc<Cas>),
}

impl PhaseAuthorityStore {
    /// Borrow the original mathematical store only for this checked operation.
    pub(super) fn with_cas<T>(
        &self,
        operation: impl FnOnce(&Cas) -> Result<T, PhaseCorrespondenceError>,
    ) -> Result<T, PhaseCorrespondenceError> {
        match self {
            Self::RealPair(owner) => operation(&*owner.cas()?),
            Self::Complex(cas) => operation(cas),
        }
    }
}

/// Borrowed original proofs for one complete phase chart partition.
#[derive(Clone, Copy, Debug)]
pub struct PhaseAuthorityRequest<'a> {
    /// Original Defined proofs in source-component order.
    pub source_guards: PhaseSourceGuards<'a>,
    /// Positive normalization and square-equation proofs.
    pub normalization: PhaseNormalizationEvidence<'a>,
    /// Complete chart, subset, cover and disjoint proofs.
    pub cover: PhaseCoverEvidence<'a>,
}

/// Physical meaning, original nonzero premise and complete checked chart cover.
///
/// The numerical endpoint map remains conditional on live source authentication.
#[derive(Clone, Debug)]
pub struct CheckedPhasePreparationAuthority {
    /// Producing physical or Complex store owner.
    store: PhaseAuthorityStore,
    /// Original physical consumer and coordinate map.
    input: CheckedPhaseInputCorrespondence,
    /// Checked original nonzero premise.
    nonzero: CheckedPhaseNonzero,
    /// Complete original chart partition.
    cover: CheckedPhaseCover,
}

impl CheckedPhasePreparationAuthority {
    /// Check and retain one original phase theorem and its complete chart cover.
    ///
    /// Wrapper Work is one entry plus one visit per declared chart, subset and
    /// disjoint proof. Existing CAS and input-correspondence child charges remain
    /// cumulative on the same ledger, including any failed child prefix.
    ///
    /// # Errors
    /// Refuses a foreign source, incomplete cover, changed principal statement
    /// or insufficient cumulative Work and output storage.
    pub fn new(
        store: PhaseAuthorityStore,
        meaning: &CheckedPhaseMeaning,
        request: PhaseAuthorityRequest<'_>,
        budget: &mut Budget,
    ) -> Result<Self, PhaseCorrespondenceError> {
        let charts = u64::try_from(request.cover.charts.len())
            .map_err(|_| PhaseCorrespondenceError::Source)?;
        let subsets = u64::try_from(request.cover.subsets.len())
            .map_err(|_| PhaseCorrespondenceError::Source)?;
        let disjoint = u64::try_from(request.cover.disjoint.len())
            .map_err(|_| PhaseCorrespondenceError::Source)?;
        let visits = 1_u64
            .checked_add(charts)
            .and_then(|n| n.checked_add(subsets))
            .and_then(|n| n.checked_add(disjoint))
            .ok_or(PhaseCorrespondenceError::Source)?;
        budget.work(visits, AT)?;
        if !matches!(
            meaning.consumer(),
            PhaseConsumer::Oscillation | PhaseConsumer::Impedance
        ) {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        let matching = matches!(
            (&store, &meaning.correspondence().0),
            (PhaseAuthorityStore::RealPair(expected),
             PhaseCorrespondenceInner::RealPair { owner, .. }) if Rc::ptr_eq(expected, owner)
        ) || matches!(
            (&store, &meaning.correspondence().0),
            (
                PhaseAuthorityStore::Complex(_),
                PhaseCorrespondenceInner::ComplexReading { .. }
            )
        );
        if !matching {
            return Err(PhaseCorrespondenceError::Source);
        }
        let (input, nonzero, cover) = store.with_cas(|cas| {
            let input = CheckedPhaseInputCorrespondence::new(cas, meaning, budget)?;
            let source = meaning.correspondence().source();
            let context = request.normalization.context;
            let domain = request.normalization.domain;
            let checked_domain = check_phase_source_domain(
                cas,
                source,
                context,
                domain,
                request.source_guards,
                budget,
            )?;
            let normalization =
                check_phase_normalization(cas, source, request.normalization, budget)?;
            let nonzero = check_phase_nonzero(&checked_domain, &normalization, budget)?;
            let cover =
                check_phase_chart_cover(cas, source, context, domain, request.cover, budget)?;
            cover.check_nonzero(&nonzero, budget)?;
            let Statement::PhaseArgument(argument) = &meaning.argument().judgment().statement
            else {
                return Err(PhaseCorrespondenceError::Source);
            };
            if argument.charts.len() != cover.charts().len()
                || (0..cover.charts().len())
                    .any(|index| !chart_join(&input, &nonzero, &cover, index))
            {
                return Err(PhaseCorrespondenceError::Source);
            }
            Ok((input, nonzero, cover))
        })?;
        let bytes =
            u64::try_from(size_of::<Self>()).map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.check(BudgetKind::OutputBytes, bytes, AT)?;
        Ok(Self {
            store,
            input,
            nonzero,
            cover,
        })
    }

    /// Borrow the producing mathematical store for one checked preparation.
    pub(super) fn with_cas<T>(
        &self,
        operation: impl FnOnce(&Cas) -> Result<T, PhaseCorrespondenceError>,
    ) -> Result<T, PhaseCorrespondenceError> {
        self.store.with_cas(operation)
    }

    /// Match one original chart, region and principal statement position.
    pub(super) fn check_chart_join(&self, ordinal: usize) -> Result<(), PhaseCorrespondenceError> {
        if chart_join(&self.input, &self.nonzero, &self.cover, ordinal) {
            Ok(())
        } else {
            Err(PhaseCorrespondenceError::Source)
        }
    }

    /// Reauthenticate the retained physical meaning against an expected member.
    ///
    /// Wrapper Work is one entry plus one visit per retained chart. Existing
    /// bindings and CAS checks retain their cumulative child charges.
    ///
    /// # Errors
    /// Refuses a substituted source, component, consumer, original theorem or
    /// exhausted cumulative resources.
    pub fn check_expected(
        &self,
        expected: &CheckedPhaseMeaning,
        budget: &mut Budget,
    ) -> Result<(), PhaseCorrespondenceError> {
        let charts = u64::try_from(self.cover.charts().len())
            .map_err(|_| PhaseCorrespondenceError::Source)?;
        budget.work(
            1_u64
                .checked_add(charts)
                .ok_or(PhaseCorrespondenceError::Source)?,
            AT,
        )?;
        let retained = self.input.meaning();
        if !matches!(
            expected.consumer(),
            PhaseConsumer::Oscillation | PhaseConsumer::Impedance
        ) || !matches!(
            retained.consumer(),
            PhaseConsumer::Oscillation | PhaseConsumer::Impedance
        ) {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        if retained.consumer != expected.consumer
            || retained.angle != expected.angle
            || retained.argument.proof() != expected.argument.proof()
            || !option_owner_equal(retained.scale.as_ref(), expected.scale.as_ref())
            || !option_owner_equal(retained.current.as_ref(), expected.current.as_ref())
        {
            return Err(PhaseCorrespondenceError::Consumer);
        }
        let same_original = match (&retained.correspondence.0, &expected.correspondence.0) {
            (
                PhaseCorrespondenceInner::RealPair {
                    owner: first_owner,
                    a: first_a,
                    b: first_b,
                    ..
                },
                PhaseCorrespondenceInner::RealPair {
                    owner: second_owner,
                    a: second_a,
                    b: second_b,
                    ..
                },
            ) => {
                Rc::ptr_eq(first_owner, second_owner)
                    && Rc::ptr_eq(first_a, second_a)
                    && Rc::ptr_eq(first_b, second_b)
            }
            (
                PhaseCorrespondenceInner::ComplexReading { reading: first, .. },
                PhaseCorrespondenceInner::ComplexReading {
                    reading: second, ..
                },
            ) => Rc::ptr_eq(first, second),
            _ => false,
        };
        if !same_original {
            return Err(PhaseCorrespondenceError::Source);
        }
        self.store.with_cas(|cas| {
            let checked = CheckedPhaseInputCorrespondence::new(cas, expected, budget)?;
            if checked.original_map() != self.input.original_map()
                || expected.correspondence().source().source() != self.cover.source()
            {
                return Err(PhaseCorrespondenceError::Source);
            }
            Ok(())
        })
    }

    /// Original physical source, consumer and principal statement.
    #[must_use]
    pub const fn input(&self) -> &CheckedPhaseInputCorrespondence {
        &self.input
    }

    /// Complete checked original chart partition.
    #[must_use]
    pub const fn cover(&self) -> &CheckedPhaseCover {
        &self.cover
    }

    /// Positive original normalization and Defined premises.
    #[must_use]
    pub const fn nonzero(&self) -> &CheckedPhaseNonzero {
        &self.nonzero
    }
}

/// Compare optional original physical expressions by owner identity.
fn option_owner_equal<T>(first: Option<&Rc<T>>, second: Option<&Rc<T>>) -> bool {
    match (first, second) {
        (Some(first), Some(second)) => Rc::ptr_eq(first, second),
        (None, None) => true,
        _ => false,
    }
}

/// One shared original-chart join used by cover, endpoints and candidates.
fn chart_join(
    input: &CheckedPhaseInputCorrespondence,
    nonzero: &CheckedPhaseNonzero,
    cover: &CheckedPhaseCover,
    ordinal: usize,
) -> bool {
    let Statement::PhaseArgument(argument) = &input.meaning().argument().judgment().statement
    else {
        return false;
    };
    let Some(original) = argument.charts.get(ordinal) else {
        return false;
    };
    let Some(chart) = cover.charts().get(ordinal) else {
        return false;
    };
    let Some(region) = cover.regions().get(ordinal) else {
        return false;
    };
    argument.source == *input.meaning().correspondence().source().source()
        && argument.context == *nonzero.domain().context()
        && argument.domain == *cover.domain()
        && argument.rho == *nonzero.normalization().rho()
        && original.chart == chart.chart()
        && original.context == *chart.context()
        && original.region == *region
}
