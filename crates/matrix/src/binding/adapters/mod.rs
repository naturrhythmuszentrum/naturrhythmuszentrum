// SPDX-License-Identifier: AGPL-3.0-only
//! Read-only descriptor evidence over opaque numerical tickets; no ticket grants live access.
//!
//! The region-bindings integration must resolve scope, generations, versions, layouts,
//! precision and companion targets under its execution lease. These records check the
//! exact inventory and overlap obligations without allocating, leasing or publishing storage.

mod coverage;
mod entry;
mod operation;
mod reading;

pub use coverage::ReadingCoverage;
pub use entry::EntryTicket;
pub use operation::{AffineAdapter, OperatorAdapter};
pub use reading::{CompanionAdapter, ReadingAdapter};

use nrz_bindings::{
    Budget,
    readings::algebra::{Fault, Location, limits::BudgetKind},
};

/// Read-only descriptor inventory refusal; none of these checks establishes live heap authority.
#[derive(Clone, Debug, thiserror::Error)]
pub enum ReadingAdapterError {
    /// Selected entries do not match the exact reading or representation extent.
    #[error("reading adapter extent mismatch")]
    Extent,
    /// One proposed ordered selection repeats a numerical entry.
    #[error("reading adapter duplicate entry")]
    Duplicate,
    /// A required numerical entry lacks any declared reading.
    #[error("reading adapter missing coverage")]
    Coverage,
    /// Intersecting readings lack the exact ordered selected-coordinate equality.
    #[error("reading adapter missing checked overlap")]
    Overlap,
    /// Evidence names a substituted value, companion or operation target.
    #[error("reading adapter target mismatch")]
    Target,
    /// An exact resource ceiling or bounded metadata allocation refused.
    #[error("reading adapter resources: {0}")]
    Resources(#[from] Fault),
}

/// Location shared by read-only metadata construction and comparison charges.
const AT: Location = Location::new("reading adapter");

/// Bound retained metadata and charge the complete caller-owned ledger before traversal.
fn capacity<T>(count: usize, budget: &mut Budget) -> Result<(), ReadingAdapterError> {
    let count = u64::try_from(count).map_err(|_| ReadingAdapterError::Extent)?;
    let bytes = count
        .checked_mul(
            u64::try_from(std::mem::size_of::<T>()).map_err(|_| ReadingAdapterError::Extent)?,
        )
        .ok_or(ReadingAdapterError::Extent)?;
    budget.check(BudgetKind::MatrixEntries, count, AT)?;
    budget.check(BudgetKind::StagedPayloadBytes, bytes, AT)?;
    budget.work(count, AT)?;
    Ok(())
}

/// Fallibly allocate bounded metadata without touching numerical storage.
fn reserve<T>(count: usize, budget: &mut Budget) -> Result<Vec<T>, ReadingAdapterError> {
    capacity::<T>(count, budget)?;
    let mut values = Vec::new();
    values
        .try_reserve_exact(count)
        .map_err(|_| Fault::allocation(AT))?;
    Ok(values)
}

/// Checked request-derived length of one retained physical reading.
fn reading_extent(
    reading: &nrz_bindings::readings::PhysicalReading,
) -> Result<u64, ReadingAdapterError> {
    [
        reading.entries().len(),
        reading.family().entries().len(),
        reading.family().original_entries().len(),
        reading.selection().indices().len(),
        reading.map().coefficients().len(),
        reading.map().offsets().len(),
    ]
    .into_iter()
    .try_fold(0_u64, |total, length| {
        total
            .checked_add(u64::try_from(length).map_err(|_| ReadingAdapterError::Extent)?)
            .ok_or(ReadingAdapterError::Extent)
    })
}

/// Charge complete original physical metadata before an exact reading identity comparison.
pub(crate) fn reading_work(
    reading: &nrz_bindings::readings::PhysicalReading,
    budget: &mut Budget,
) -> Result<(), ReadingAdapterError> {
    for count in [
        reading.entries().len(),
        reading.family().entries().len(),
        reading.family().original_entries().len(),
        reading.selection().indices().len(),
        reading.map().coefficients().len(),
        reading.map().offsets().len(),
    ] {
        budget.work(
            u64::try_from(count).map_err(|_| ReadingAdapterError::Extent)?,
            AT,
        )?;
    }
    Ok(())
}

#[cfg(test)]
pub(crate) mod fixtures;

#[cfg(test)]
mod tests {
    use super::fixtures::{
        Case, Fixture, TestResult, boundaries, complex_case, ledger, map, matrix, meaning,
        state_case,
    };
    use super::*;
    use nrz_bindings::{
        CompanionKind,
        readings::{
            AffineOperation, CompanionParameters, CompanionReading, CompanionReadingKind,
            CoordinateFamily, LinearOperator, OperatorApplication, ReadingAxis, ReadingRelation,
            ReadingShape, Representation, RepresentationDefinition,
            algebra::{
                readings::{AffineMap, SelectionSpec},
                syntax::{AtomicSort, Sort},
            },
        },
    };

    /// Exact base-region positions; changing the opaque identity changes the numerical version.
    fn tickets(region: u64, indices: &[u64]) -> Vec<EntryTicket<u64>> {
        indices
            .iter()
            .map(|index| EntryTicket {
                region,
                index: *index,
            })
            .collect()
    }

    /// Read-only bindings and the sole exact selected-coordinate intersection proof.
    type Pair = (
        Case,
        ReadingAdapter<u64>,
        ReadingAdapter<u64>,
        ReadingRelation,
    );

    /// A state and a scalar component overlap at exactly their common selected entry.
    fn pair() -> TestResult<Pair> {
        let mut case = state_case()?;
        let symbol = case.fixture.symbol("z")?;
        let whole = Representation::prove(
            &mut case.fixture.cas,
            &case.whole,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(2, &mut ledger()?)?,
            },
            &mut ledger()?,
        )?;
        let symbol = case.fixture.symbol("v")?;
        let component = Representation::prove(
            &mut case.fixture.cas,
            &case.component,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(1, &mut ledger()?)?,
            },
            &mut ledger()?,
        )?;
        let left = case
            .whole
            .project_selected(&mut case.fixture.cas, &[0], &mut ledger()?)?;
        let right = case
            .component
            .project_selected(&mut case.fixture.cas, &[0], &mut ledger()?)?;
        let relation = ReadingRelation::prove(&mut case.fixture.cas, left, right, &mut ledger()?)?;
        let whole = ReadingAdapter::new(whole, tickets(1, &[0, 1]), &mut ledger()?)?;
        let component = ReadingAdapter::new(component, tickets(1, &[0]), &mut ledger()?)?;
        Ok((case, whole, component, relation))
    }

    /// Total coverage stores all checked views and rejects absent or surplus overlap claims.
    /// ´test:unit:reading-coverage-requires-every-intersection´
    #[test]
    fn reading_coverage_requires_every_intersection() -> TestResult {
        let (_, whole, component, relation) = pair()?;
        let inventory = vec![whole.clone(), component.clone()];
        let checked = ReadingCoverage::new(
            tickets(1, &[0, 1]),
            inventory.clone(),
            vec![relation.clone()],
            &mut ledger()?,
        )?;
        assert_eq!(checked.readings().len(), 2);
        assert_eq!(checked.overlaps().len(), 1);
        assert!(matches!(
            ReadingCoverage::new(
                tickets(1, &[0, 1]),
                inventory.clone(),
                vec![],
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Overlap)
        ));
        assert!(matches!(
            ReadingCoverage::new(
                tickets(1, &[0, 1, 2]),
                inventory.clone(),
                vec![relation.clone()],
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Coverage)
        ));
        assert!(matches!(
            ReadingCoverage::new(
                tickets(1, &[0]),
                inventory.clone(),
                vec![relation.clone()],
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Coverage)
        ));
        assert!(
            ReadingCoverage::new(
                tickets(2, &[0, 1]),
                inventory,
                vec![relation.clone()],
                &mut ledger()?
            )
            .is_err()
        );
        assert!(
            ReadingCoverage::new(
                tickets(1, &[0, 1]),
                vec![whole, component.clone(), component],
                vec![relation],
                &mut ledger()?
            )
            .is_err()
        );
        Ok(())
    }

    /// An early duplicate pays the whole ticket inventory tariff before comparison.
    /// ´test:unit:reading-adapter-early-duplicate-tariff´
    #[test]
    fn reading_adapter_early_duplicate_tariff() -> TestResult {
        let entries = tickets(1, &[0, 0, 1]);
        let mut exact = ledger()?;
        assert!(matches!(
            entry::check(&entries, 3, &mut exact),
            Err(ReadingAdapterError::Duplicate)
        ));
        assert_eq!(exact.usage().work, 7);
        let mut below = Budget::new(nrz_bindings::Limits {
            work: 6,
            ..nrz_bindings::Limits::default()
        })?;
        assert!(matches!(
            entry::check(&entries, 3, &mut below),
            Err(ReadingAdapterError::Resources(_))
        ));
        assert_eq!(below.usage().work, 3);
        Ok(())
    }

    /// Reordering supplied relations leaves complete search Work unchanged.
    /// ´test:unit:reading-coverage-relation-order-work´
    #[test]
    fn reading_coverage_relation_order_work() -> TestResult {
        let (mut case, whole, component, relation) = pair()?;
        let selected = case
            .whole
            .project_selected(&mut case.fixture.cas, &[1], &mut ledger()?)?;
        let wrong = ReadingRelation::prove(
            &mut case.fixture.cas,
            selected.clone(),
            selected,
            &mut ledger()?,
        )?;
        let run = |relations| -> TestResult<u64> {
            let mut budget = ledger()?;
            assert!(matches!(
                ReadingCoverage::new(
                    tickets(1, &[0, 1]),
                    vec![whole.clone(), component.clone()],
                    relations,
                    &mut budget,
                ),
                Err(ReadingAdapterError::Overlap)
            ));
            Ok(budget.usage().work)
        };
        let early = run(vec![relation.clone(), wrong.clone()])?;
        let late = run(vec![wrong, relation])?;
        assert_eq!(early, late);
        Ok(())
    }

    /// Disjoint selected tickets skip relation search even with an unused claim.
    /// ´test:unit:reading-coverage-empty-overlap-skips-search´
    #[test]
    fn reading_coverage_empty_overlap_skips_search() -> TestResult {
        let (_, whole, component, relation) = pair()?;
        let disjoint = ReadingAdapter::new(
            component.representation().clone(),
            tickets(2, &[0]),
            &mut ledger()?,
        )?;
        let run = |relations| -> TestResult<u64> {
            let mut budget = ledger()?;
            let result = ReadingCoverage::new(
                [tickets(1, &[0, 1]), tickets(2, &[0])].concat(),
                vec![whole.clone(), disjoint.clone()],
                relations,
                &mut budget,
            );
            assert!(result.is_ok() || matches!(result, Err(ReadingAdapterError::Overlap)));
            Ok(budget.usage().work)
        };
        let empty = run(vec![])?;
        let unused = run(vec![relation])?;
        assert_eq!(unused, empty + 2);
        Ok(())
    }

    /// Exact, one-below and prefixed limits include the prepaid relation search.
    /// ´test:unit:reading-coverage-relation-tariff-boundaries´
    #[test]
    fn reading_coverage_relation_tariff_boundaries() -> TestResult {
        let (_, whole, component, relation) = pair()?;
        let run = |limit: u64, prefix: u64| -> TestResult<(bool, u64)> {
            let mut limits = ledger()?.limits().clone();
            limits.work = limit;
            let mut budget = Budget::new(limits)?;
            budget.work(prefix, AT)?;
            let result = ReadingCoverage::new(
                tickets(1, &[0, 1]),
                vec![whole.clone(), component.clone()],
                vec![relation.clone()],
                &mut budget,
            );
            Ok((result.is_ok(), budget.usage().work))
        };
        let (success, exact) = run(u64::MAX, 0)?;
        assert!(success);
        assert_eq!(run(exact, 0)?, (true, exact));
        let (success, spent) = run(exact - 1, 0)?;
        assert!(!success);
        assert!(spent < exact);
        assert_eq!(run(exact + 7, 7)?, (true, exact + 7));
        let (success, spent) = run(exact + 6, 7)?;
        assert!(!success);
        assert!(spent <= exact + 6);
        Ok(())
    }

    #[derive(Clone)]
    struct AdapterObserver(std::sync::Arc<std::sync::atomic::AtomicU8>);

    struct AdapterOperation(u8);

    impl tracing::field::Visit for AdapterOperation {
        fn record_debug(&mut self, field: &tracing::field::Field, value: &dyn std::fmt::Debug) {
            if field.name() == "operation" {
                match format!("{value:?}").as_str() {
                    "\"reading adapter duplicate validation\"" => self.0 |= 1,
                    "\"reading adapter relation search\"" => self.0 |= 2,
                    _ => {}
                }
            }
        }
    }

    impl tracing::Subscriber for AdapterObserver {
        fn enabled(&self, _: &tracing::Metadata<'_>) -> bool {
            true
        }
        fn new_span(&self, _: &tracing::span::Attributes<'_>) -> tracing::span::Id {
            tracing::span::Id::from_u64(1)
        }
        fn record(&self, _: &tracing::span::Id, _: &tracing::span::Record<'_>) {}
        fn record_follows_from(&self, _: &tracing::span::Id, _: &tracing::span::Id) {}
        fn event(&self, event: &tracing::Event<'_>) {
            if event.metadata().name() == "nrz.layout" {
                let mut operation = AdapterOperation(0);
                event.record(&mut operation);
                self.0
                    .fetch_or(operation.0, std::sync::atomic::Ordering::Relaxed);
            }
        }
        fn enter(&self, _: &tracing::span::Id) {}
        fn exit(&self, _: &tracing::span::Id) {}
    }

    /// Diagnostic lookup events leave the caller's Work unchanged.
    /// ´test:unit:reading-adapter-observation-equivalence´
    #[test]
    fn reading_adapter_observation_equivalence() -> TestResult {
        let (_, whole, component, relation) = pair()?;
        let run = || -> TestResult<u64> {
            let mut budget = ledger()?;
            drop(ReadingCoverage::new(
                tickets(1, &[0, 1]),
                vec![whole.clone(), component.clone()],
                vec![relation.clone()],
                &mut budget,
            )?);
            Ok(budget.usage().work)
        };
        let seen = std::sync::Arc::new(std::sync::atomic::AtomicU8::new(0));
        let enabled =
            crate::observer_dispatch::with_observer(AdapterObserver(seen.clone()), || {
                tracing::callsite::rebuild_interest_cache();
                run()
            })?;
        let disabled =
            crate::observer_dispatch::with_observer(tracing::subscriber::NoSubscriber::new(), run)?;
        assert_eq!(enabled, disabled);
        assert_eq!(seen.load(std::sync::atomic::Ordering::Relaxed), 3);
        Ok(())
    }

    /// Equal exact copies still require the proof for the actually intersecting stored position.
    /// ´test:unit:reading-coverage-refuses-wrong-stored-copy´
    #[test]
    fn reading_coverage_refuses_wrong_stored_copy() -> TestResult {
        let mut case = complex_case()?;
        let symbol = case.fixture.symbol("block")?;
        let whole = Representation::prove(
            &mut case.fixture.cas,
            &case.whole,
            RepresentationDefinition::ComplexBlock(symbol),
            &mut ledger()?,
        )?;
        let symbol = case.fixture.symbol("r")?;
        let component = Representation::prove(
            &mut case.fixture.cas,
            &case.component,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(1, &mut ledger()?)?,
            },
            &mut ledger()?,
        )?;
        let whole = ReadingAdapter::new(whole, tickets(1, &[0, 1, 2, 3]), &mut ledger()?)?;
        let component = ReadingAdapter::new(component, tickets(1, &[3]), &mut ledger()?)?;
        let mut proofs = Vec::new();
        for selected in [0, 3] {
            let left =
                case.whole
                    .project_selected(&mut case.fixture.cas, &[selected], &mut ledger()?)?;
            let right =
                case.component
                    .project_selected(&mut case.fixture.cas, &[0], &mut ledger()?)?;
            proofs.push(ReadingRelation::prove(
                &mut case.fixture.cas,
                left,
                right,
                &mut ledger()?,
            )?);
        }
        assert!(matches!(
            ReadingCoverage::new(
                tickets(1, &[0, 1, 2, 3]),
                vec![whole.clone(), component.clone()],
                vec![proofs[0].clone()],
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Overlap)
        ));
        let checked = ReadingCoverage::new(
            tickets(1, &[0, 1, 2, 3]),
            vec![whole, component],
            vec![proofs[1].clone()],
            &mut ledger()?,
        )?;
        assert_eq!(checked.overlaps()[0].left().coordinates(), &[3]);
        Ok(())
    }

    /// Representation None covers no numerical entries and cannot hide missing varying storage.
    /// ´test:unit:reading-adapter-keeps-exact-no-storage-contract´
    #[test]
    fn reading_adapter_keeps_exact_no_storage_contract() -> TestResult {
        let mut case = state_case()?;
        let fixed = case.fixture.define(
            case.whole.family(),
            "v",
            SelectionSpec::Column(0),
            map(2, 1, &[0, 0], &[7])?,
            case.component.entries().to_vec(),
        )?;
        let representation = Representation::prove(
            &mut case.fixture.cas,
            &fixed,
            RepresentationDefinition::Exact,
            &mut ledger()?,
        )?;
        assert!(
            ReadingAdapter::new(representation.clone(), tickets(1, &[0]), &mut ledger()?).is_err()
        );
        let exact = ReadingAdapter::<u64>::new(representation, Vec::new(), &mut ledger()?)?;
        let checked = ReadingCoverage::new(Vec::new(), vec![exact], Vec::new(), &mut ledger()?)?;
        assert_eq!(checked.entries(), [] as [EntryTicket<u64>; 0]);
        let (_, whole, _, _) = pair()?;
        assert!(
            ReadingAdapter::new(
                whole.representation().clone(),
                tickets(1, &[0, 0]),
                &mut ledger()?
            )
            .is_err()
        );
        Ok(())
    }

    /// Exact affine operands and results remain bound to their checked map equation.
    /// ´test:unit:affine-adapter-refuses-result-substitution´
    #[test]
    fn affine_adapter_refuses_result_substitution() -> TestResult {
        let (mut case, whole, component, _) = pair()?;
        let operation = AffineOperation::prove(
            &mut case.fixture.cas,
            &case.whole,
            &case.component,
            map(2, 1, &[1, 0], &[0])?,
            &mut ledger()?,
        )?;
        let checked = AffineAdapter::new(
            operation.clone(),
            whole.clone(),
            component.clone(),
            &mut ledger()?,
        )?;
        assert_eq!(checked.output().reading(), &case.component);
        assert!(matches!(
            AffineAdapter::new(operation, component, whole, &mut ledger()?),
            Err(ReadingAdapterError::Target)
        ));
        Ok(())
    }

    /// An actual distinct radius parameter symbol and its target reading share no numerical payload.
    fn companion() -> TestResult<(CompanionReading, ReadingAdapter<u64>)> {
        let mut fixture = Fixture::new(&[
            ("z", matrix(2, 1)),
            ("x", matrix(2, 1)),
            ("parameters", matrix(2, 1)),
            ("radii", matrix(2, 1)),
        ])?;
        let entry = meaning("voltage", [2, 1, -3, -1, 0, 0, 0])?;
        let family = CoordinateFamily::new(
            &fixture.cas,
            &fixture.context,
            &fixture.symbol("z")?,
            vec![entry.clone(); 2],
            &mut ledger()?,
        )?;
        let reading = fixture.define(
            &family,
            "x",
            SelectionSpec::Column(0),
            AffineMap::identity(2, &mut ledger()?)?,
            vec![entry; 2],
        )?;
        let parameter = CompanionParameters::new(
            &fixture.cas,
            &fixture.context,
            &fixture.symbol("parameters")?,
            CompanionReadingKind::Radius(CompanionKind::NumericalError),
            std::slice::from_ref(&reading),
            &mut ledger()?,
        )?;
        let symbol = fixture.symbol("radii")?;
        let companion = CompanionReading::define(
            &mut fixture.cas,
            &symbol,
            &parameter,
            std::slice::from_ref(&reading),
            &mut ledger()?,
        )?;
        let symbol = fixture.symbol("z")?;
        let representation = Representation::prove(
            &mut fixture.cas,
            &reading,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(2, &mut ledger()?)?,
            },
            &mut ledger()?,
        )?;
        Ok((
            companion,
            ReadingAdapter::new(representation, tickets(1, &[0, 1]), &mut ledger()?)?,
        ))
    }

    /// Companion adapters retain exact parameter targets and reject equal-extent substitutions.
    /// ´test:unit:companion-adapter-refuses-target-substitution´
    #[test]
    fn companion_adapter_refuses_target_substitution() -> TestResult {
        let (reading, target) = companion()?;
        let checked = CompanionAdapter::new(
            reading.clone(),
            tickets(2, &[0, 1]),
            vec![target],
            &mut ledger()?,
        )?;
        assert_eq!(
            checked.companion().kind(),
            CompanionReadingKind::Radius(CompanionKind::NumericalError)
        );
        let (_, wrong, _, _) = pair()?;
        assert!(matches!(
            CompanionAdapter::new(reading, tickets(2, &[0, 1]), vec![wrong], &mut ledger()?),
            Err(ReadingAdapterError::Target)
        ));
        Ok(())
    }

    /// Exact ordered product fixture supplies each coefficient and result contract independently.
    fn product_parts() -> TestResult<(OperatorApplication, ReadingAdapter<u64>)> {
        let integer = Sort::Value(AtomicSort::Integer);
        let mut fixture = Fixture::new(&[
            ("z", matrix(2, 1)),
            ("x", matrix(2, 1)),
            ("A", matrix(2, 2)),
            ("input", integer.clone()),
            ("output", integer.clone()),
            ("batch", integer),
        ])?;
        let entries = vec![
            meaning("voltage", [2, 1, -3, -1, 0, 0, 0])?,
            meaning("current", [0, 0, 0, 1, 0, 0, 0])?,
        ];
        let family = CoordinateFamily::new(
            &fixture.cas,
            &fixture.context,
            &fixture.symbol("z")?,
            entries.clone(),
            &mut ledger()?,
        )?;
        let reading = fixture.define(
            &family,
            "x",
            SelectionSpec::Column(0),
            AffineMap::identity(2, &mut ledger()?)?,
            entries.clone(),
        )?;
        let mut axes = Vec::new();
        for (key, count) in [("input", 2), ("output", 2), ("batch", 1)] {
            axes.push(ReadingAxis::new(
                &fixture.cas,
                &fixture.context,
                &fixture.symbol(key)?,
                (0..count).collect(),
                vec![count],
                &mut ledger()?,
            )?);
        }
        let input = ReadingShape::new(
            &reading,
            [axes[0].clone(), axes[2].clone()],
            &[SelectionSpec::Block {
                row: 0,
                column: 0,
                rows: 2,
                columns: 1,
            }],
            &mut ledger()?,
        )?;
        let operator = LinearOperator::declare(
            &fixture.cas,
            &fixture.context,
            &fixture.symbol("A")?,
            [axes[1].clone(), axes[0].clone()],
            entries.clone(),
            entries,
            &mut ledger()?,
        )?;
        let operation =
            OperatorApplication::define(&mut fixture.cas, &operator, &input, &mut ledger()?)?;
        let symbol = fixture.symbol("z")?;
        let representation = Representation::prove(
            &mut fixture.cas,
            &reading,
            RepresentationDefinition::Defined {
                symbol,
                expansion: AffineMap::identity(2, &mut ledger()?)?,
            },
            &mut ledger()?,
        )?;
        Ok((
            operation,
            ReadingAdapter::new(representation, tickets(1, &[0, 1]), &mut ledger()?)?,
        ))
    }

    /// Native operation tickets retain every coefficient, input and result without live access.
    /// ´test:unit:operator-adapter-refuses-incomplete-inventory´
    #[test]
    fn operator_adapter_refuses_incomplete_inventory() -> TestResult {
        let (operation, input) = product_parts()?;
        let checked = OperatorAdapter::new(
            operation.clone(),
            tickets(2, &[0, 1, 2, 3]),
            input.clone(),
            tickets(3, &[0, 1]),
            &mut ledger()?,
        )?;
        assert_eq!(checked.operation().node(), operation.node());
        assert_eq!(checked.coefficients().len(), 4);
        assert!(matches!(
            OperatorAdapter::new(
                operation.clone(),
                tickets(2, &[0, 1, 2]),
                input.clone(),
                tickets(3, &[0, 1]),
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Extent)
        ));
        assert!(matches!(
            OperatorAdapter::new(
                operation.clone(),
                tickets(2, &[0, 1, 2, 3]),
                input,
                tickets(3, &[0, 0]),
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Duplicate)
        ));
        let (_, wrong, _, _) = pair()?;
        assert!(matches!(
            OperatorAdapter::new(
                operation,
                tickets(2, &[0, 1, 2, 3]),
                wrong,
                tickets(3, &[0, 1]),
                &mut ledger()?
            ),
            Err(ReadingAdapterError::Target)
        ));
        Ok(())
    }

    /// Read-only constructors retain exact Work and payload limits without granting live authority.
    /// ´test:unit:reading-adapter-resource-boundaries´
    #[test]
    fn reading_adapter_resource_boundaries() -> TestResult {
        for operation in 0..5 {
            boundaries(|limits, precharge| {
                let mut budget = Budget::new(limits)?;
                budget.work(precharge, AT)?;
                adapter_attempt(operation, &mut budget)?;
                Ok(budget.usage().work)
            })?;
        }
        Ok(())
    }

    /// Independent complete exact fixtures precede each measured metadata constructor.
    fn adapter_attempt(operation: u32, budget: &mut Budget) -> TestResult {
        if operation == 4 {
            let (operation, input) = product_parts()?;
            OperatorAdapter::new(
                operation,
                tickets(2, &[0, 1, 2, 3]),
                input,
                tickets(3, &[0, 1]),
                budget,
            )?;
        } else if operation == 3 {
            let (reading, target) = companion()?;
            CompanionAdapter::new(reading, tickets(2, &[0, 1]), vec![target], budget)?;
        } else {
            let (mut case, whole, component, relation) = pair()?;
            if operation == 0 {
                ReadingAdapter::new(whole.representation().clone(), tickets(1, &[0, 1]), budget)?;
            } else if operation == 1 {
                ReadingCoverage::new(
                    tickets(1, &[0, 1]),
                    vec![whole, component],
                    vec![relation],
                    budget,
                )?;
            } else {
                let law = AffineOperation::prove(
                    &mut case.fixture.cas,
                    &case.whole,
                    &case.component,
                    map(2, 1, &[1, 0], &[0])?,
                    &mut ledger()?,
                )?;
                AffineAdapter::new(law, whole, component, budget)?;
            }
        }
        Ok(())
    }
}
