// SPDX-License-Identifier: AGPL-3.0-only
//! Complete selected angle declarations shared by driven-plan acceptance tests.

use super::reading_testing::{self, TestResult};
use nrz_bindings::{
    Budget, CompanionKind, Descriptor, Kind, Limits, Measure, ReferenceDefinition, Role,
    readings::{
        CompanionParameters, CompanionReading, CompanionReadingKind, CoordinateFamily,
        EntryMeaning, Representation, RepresentationDefinition,
        algebra::readings::{AffineMap, EntryIndex, SelectionSpec},
    },
};
use nrz_matrix::{AxisPhasePlan, CompanionAdapter, EntryTicket, ReadingAdapter, ReadingCoverage};
use nrz_physics::LcPhaseValueSlot;
use nrz_scalar::Scalar;
use std::rc::Rc;

/// Declare the selected angle and its total and numerical companions before execution.
pub(super) fn phase_output<P: Scalar + 'static>(
    plan: &AxisPhasePlan<P>,
    malformed: bool,
) -> TestResult<LcPhaseValueSlot> {
    let mut budget = Budget::new(Limits::default())?;
    let mut source = reading_testing::Fixture::new(&[
        ("z", reading_testing::matrix(1, 1)),
        ("phase", reading_testing::real()),
        ("selected", reading_testing::real()),
        ("p", reading_testing::matrix(1, 1)),
        ("r", reading_testing::matrix(1, 1)),
        ("e", reading_testing::matrix(1, 1)),
        ("q", reading_testing::matrix(1, 1)),
    ])?;
    let angle = Descriptor::new(Kind::Angle, Measure::coherent(), Role::Difference)?;
    let meaning = EntryMeaning::new(
        angle.clone(),
        ReferenceDefinition::unit("phase", &angle)?,
        None,
        &mut budget,
    )?;
    let root = source.symbol("z")?;
    let family = CoordinateFamily::new(
        &source.cas,
        &source.context,
        &root,
        vec![meaning.clone()],
        &mut budget,
    )?;
    let reading = source.define(
        &family,
        "phase",
        SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        AffineMap::identity(1, &mut budget)?,
        vec![meaning],
    )?;
    let selected = source.symbol("selected")?;
    let representation = Representation::prove(
        &mut source.cas,
        &reading,
        RepresentationDefinition::Defined {
            symbol: selected,
            expansion: AffineMap::identity(1, &mut budget)?,
        },
        &mut budget,
    )?;
    let ticket = EntryTicket {
        region: 0,
        index: 0,
    };
    let adapter = ReadingAdapter::new(representation, vec![ticket.clone()], &mut budget)?;
    let mut companions = Vec::new();
    for (region, parameter, output, kind) in [
        (1, "p", "r", CompanionKind::DeterministicBound),
        (2, "e", "q", CompanionKind::NumericalError),
    ] {
        let parameters = CompanionParameters::new(
            &source.cas,
            &source.context,
            &source.symbol(parameter)?,
            CompanionReadingKind::Radius(kind),
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        let symbol = source.symbol(output)?;
        let companion = CompanionReading::define(
            &mut source.cas,
            &symbol,
            &parameters,
            std::slice::from_ref(&reading),
            &mut budget,
        )?;
        companions.push(CompanionAdapter::new(
            companion,
            vec![EntryTicket { region, index: 0 }],
            vec![adapter.clone()],
            &mut budget,
        )?);
    }
    let coverage = ReadingCoverage::new(vec![ticket], vec![adapter], vec![], &mut budget)?;
    let mut branches = plan.case().phases().clone();
    if malformed {
        branches.swap(0, 1);
    }
    Ok(LcPhaseValueSlot::new(
        branches,
        Rc::new(source.cas),
        coverage,
        companions.try_into().map_err(|_| "phase radii")?,
    ))
}
