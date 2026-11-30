// SPDX-License-Identifier: AGPL-3.0-only
//! Finite logical entry sizes for declaration registry copies and scans.
//! Rule and measure entry sizes are checked before policy and conflict refusals; new names are sized after the policy check and before the conflict check.

use std::collections::BTreeMap;
use std::mem::size_of;

use nrz_cas::{ExactConstant, Rational};

use crate::{Descriptor, Dimension, Kind, Measure, UnitError};

/// The two independent declaration registry capacity limits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RegistryLimit {
    /// Number of retained names, rules, measures and optional cycle definition.
    Entries,
    /// Logical bytes of one retained entry.
    EntryBytes,
}

/// Finite policy for declaration registry scans and copies.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RegistryLimits {
    /// Maximum number of retained entries.
    pub entries: usize,
    /// Maximum logical bytes of each retained entry.
    pub entry_bytes: u64,
}

impl RegistryLimits {
    /// Standard finite inventory ceiling.
    pub const DEFAULT: Self = Self {
        entries: 50_000,
        entry_bytes: 16_777_216,
    };

    /// Whether both configured ceilings are positive.
    pub(super) const fn valid(self) -> bool {
        self.entries > 0 && self.entry_bytes > 0
    }
}

impl Default for RegistryLimits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// A checked, conservative logical payload count for one retained entry.
pub(super) struct Size {
    /// Maximum allowed logical bytes.
    limit: u64,
    /// Logical bytes counted so far.
    bytes: u64,
}

impl Size {
    /// Create an empty size walker with one entry ceiling.
    pub(super) const fn new(limit: u64) -> Self {
        Self { limit, bytes: 0 }
    }

    /// Current logical payload size.
    pub(super) const fn bytes(&self) -> u64 {
        self.bytes
    }

    /// Add a bounded payload component.
    fn add(&mut self, bytes: u64) -> Result<(), UnitError> {
        self.bytes = self
            .bytes
            .checked_add(bytes)
            .ok_or(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))?;
        if self.bytes > self.limit {
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        } else {
            Ok(())
        }
    }

    /// Include fixed representation metadata.
    fn fixed<T>(&mut self) -> Result<(), UnitError> {
        self.add(size_of::<T>() as u64)
    }

    /// Include owned UTF-8 bytes and string metadata.
    fn text(&mut self, value: &str) -> Result<(), UnitError> {
        self.fixed::<String>()?;
        self.add(u64::try_from(value.len()).unwrap_or(u64::MAX))
    }

    /// Include both exact rational limbs and metadata.
    fn rational(&mut self, value: &Rational) -> Result<(), UnitError> {
        self.fixed::<Rational>()?;
        let (top, bottom) = value.component_bits();
        self.add(top.div_ceil(8).max(1))?;
        self.add(bottom.div_ceil(8).max(1))
    }

    /// Include all seven exact dimension components.
    fn dimension(&mut self, value: &Dimension) -> Result<(), UnitError> {
        self.fixed::<Dimension>()?;
        for component in value.exponents() {
            self.rational(component)?;
        }
        Ok(())
    }

    /// Include every recursive kind node and its payload.
    fn kind(&mut self, value: &Kind) -> Result<(), UnitError> {
        self.fixed::<Kind>()?;
        match value {
            Kind::Ratio | Kind::Angle => Ok(()),
            Kind::Count(name, _) => self.text(name),
            Kind::Named(name, dimension) => {
                self.text(name)?;
                self.dimension(dimension)
            }
            Kind::Uncertainty(_, value, other) => {
                self.kind(value)?;
                if let Some(other) = other {
                    self.kind(other)?;
                }
                Ok(())
            }
        }
    }

    /// Include an exact rational or complete compact graph and key.
    fn exact(&mut self, value: &ExactConstant) -> Result<(), UnitError> {
        self.fixed::<ExactConstant>()?;
        if let Some(rational) = value.as_rational() {
            return self.rational(rational);
        }
        let Some((graph, _)) = value.graph() else {
            return Ok(());
        };
        let counts = graph.counts();
        self.add(u64::try_from(counts.vertices).unwrap_or(u64::MAX))?;
        self.add(u64::try_from(counts.edges).unwrap_or(u64::MAX))?;
        self.add(counts.source_bytes)?;
        self.add(counts.original_occurrences)?;
        self.add(counts.payload_bytes)?;
        self.add(value.structural_key_bytes())
    }

    /// Include name, exact scale and rational offset.
    fn measure(&mut self, value: &Measure) -> Result<(), UnitError> {
        self.fixed::<Measure>()?;
        self.text(value.name())?;
        self.exact(value.scale())?;
        self.rational(value.offset())
    }

    /// Include kind, measure, dimension and role metadata.
    fn descriptor(&mut self, value: &Descriptor) -> Result<(), UnitError> {
        self.fixed::<Descriptor>()?;
        self.dimension(value.dimension())?;
        self.kind(value.kind())?;
        self.measure(value.measure())
    }

    /// Size one retained named-kind entry.
    pub(super) fn name(name: &str, dimension: &Dimension, limit: u64) -> Result<u64, UnitError> {
        let mut size = Self::new(limit);
        size.fixed::<(String, Dimension)>()?;
        size.text(name)?;
        size.dimension(dimension)?;
        Ok(size.bytes())
    }

    /// Size one retained binary rule.
    pub(super) fn binary(
        left: &Kind,
        right: &Kind,
        result: &Kind,
        limit: u64,
    ) -> Result<u64, UnitError> {
        let mut size = Self::new(limit);
        size.fixed::<super::BinaryOp>()?;
        for kind in [left, right, result] {
            size.kind(kind)?;
        }
        Ok(size.bytes())
    }

    /// Size one retained power rule.
    pub(super) fn power(
        base: &Kind,
        exponent: &Rational,
        result: &Kind,
        limit: u64,
    ) -> Result<u64, UnitError> {
        let mut size = Self::new(limit);
        size.kind(base)?;
        size.rational(exponent)?;
        size.kind(result)?;
        Ok(size.bytes())
    }

    /// Size one retained reporting measure.
    pub(super) fn measure_entry(
        key: &str,
        descriptor: &Descriptor,
        limit: u64,
    ) -> Result<u64, UnitError> {
        let mut size = Self::new(limit);
        size.text(key)?;
        size.descriptor(descriptor)?;
        Ok(size.bytes())
    }

    /// Size the retained full-cycle descriptor.
    pub(super) fn cycle(descriptor: &Descriptor, limit: u64) -> Result<u64, UnitError> {
        let mut size = Self::new(limit);
        size.descriptor(descriptor)?;
        Ok(size.bytes())
    }
}

/// Distinct names contributed by one proposed operation, before any inventory clone.
pub(super) fn collect_names<'a>(
    existing: &BTreeMap<String, Dimension>,
    kinds: &[&'a Kind],
    limit: u64,
) -> Result<BTreeMap<&'a str, &'a Dimension>, UnitError> {
    let mut pending = BTreeMap::new();
    for kind in kinds {
        collect_kind(existing, &mut pending, kind, limit)?;
    }
    Ok(pending)
}

/// Collect the named leaves of one kind before cloning inventory.
fn collect_kind<'a>(
    existing: &BTreeMap<String, Dimension>,
    pending: &mut BTreeMap<&'a str, &'a Dimension>,
    kind: &'a Kind,
    limit: u64,
) -> Result<(), UnitError> {
    match kind {
        Kind::Named(name, dimension) => {
            Size::name(name, dimension, limit)?;
            if existing
                .get(name)
                .is_some_and(|old| old != dimension.as_ref())
                || pending
                    .get(name.as_str())
                    .is_some_and(|old| *old != dimension.as_ref())
            {
                return Err(UnitError::ConflictingKind(name.clone()));
            }
            if !existing.contains_key(name) {
                pending.insert(name, dimension);
            }
        }
        Kind::Uncertainty(_, value, other) => {
            collect_kind(existing, pending, value, limit)?;
            if let Some(other) = other {
                collect_kind(existing, pending, other, limit)?;
            }
        }
        Kind::Ratio | Kind::Angle | Kind::Count(_, _) => {}
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{RegistryLimits, Size};
    use crate::{
        BinaryOp, Descriptor, Dimension, ExponentPolicy, Kind, Measure, Registry, RegistryLimit,
        Role, Scale, UncertaintyMode, UnitError,
    };

    /// Name and binary entries refuse one more entry and one byte less than their footprint.
    #[test]
    fn name_and_binary_capacity_boundaries() -> Result<(), UnitError> {
        let policy = ExponentPolicy::Rational;
        let byte_limit = RegistryLimits::DEFAULT.entry_bytes;
        let first = Kind::Named("first".into(), Box::new(Dimension::zero()));
        let second = Kind::Named("other".into(), Box::new(Dimension::zero()));
        let first_descriptor = Descriptor::new(first, Measure::coherent(), Role::Difference)?;
        let second_descriptor = Descriptor::new(second, Measure::coherent(), Role::Difference)?;
        let name_size = Size::name("first", &Dimension::zero(), byte_limit)?;
        let mut names = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: name_size,
            },
        )?;
        names.admit(&first_descriptor)?;
        assert_eq!(names.count()?, 1);
        assert_eq!(
            names.admit(&second_descriptor),
            Err(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(names.count()?, 1);
        assert!(!names.names.contains_key("other"));
        let mut too_short = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: name_size - 1,
            },
        )?;
        assert_eq!(
            too_short.admit(&first_descriptor),
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        assert_eq!(too_short.count()?, 0);

        let binary_size = Size::binary(&Kind::Angle, &Kind::Ratio, &Kind::Angle, byte_limit)?;
        let mut binary = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: binary_size,
            },
        )?;
        binary.register_binary(BinaryOp::Multiply, Kind::Angle, Kind::Ratio, Kind::Angle)?;
        assert_eq!(
            binary.register_binary(BinaryOp::Divide, Kind::Angle, Kind::Ratio, Kind::Angle),
            Err(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(binary.binary.len(), 1);
        let mut binary_short = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: binary_size - 1,
            },
        )?;
        assert_eq!(
            binary_short.register_binary(BinaryOp::Multiply, Kind::Angle, Kind::Ratio, Kind::Angle),
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        assert_eq!(binary_short.binary.len(), 0);
        Ok(())
    }

    /// Power entries use the combined count of names and rules.
    #[test]
    fn power_capacity_boundaries() -> Result<(), UnitError> {
        let policy = ExponentPolicy::Rational;
        let byte_limit = RegistryLimits::DEFAULT.entry_bytes;
        let base = Kind::Named(
            "distance".into(),
            Box::new(Dimension::integers([1, 0, 0, 0, 0, 0, 0])?),
        );
        let square = Kind::Named(
            "area".into(),
            Box::new(Dimension::integers([2, 0, 0, 0, 0, 0, 0])?),
        );
        let exponent = crate::exact::ratio(2, 1)?;
        let power_size = Size::power(&base, &exponent, &square, byte_limit)?;
        let mut power = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 3,
                entry_bytes: power_size,
            },
        )?;
        power.register_power(base.clone(), exponent.clone(), square.clone())?;
        assert_eq!(power.count()?, 3);
        assert_eq!(
            power.register_power(square.clone(), exponent.clone(), base.clone()),
            Err(UnitError::DimensionMismatch)
        );
        let mut power_count_short = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 2,
                entry_bytes: power_size,
            },
        )?;
        assert_eq!(
            power_count_short.register_power(base.clone(), exponent.clone(), square.clone()),
            Err(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(power_count_short.count()?, 0);
        let mut power_byte_short = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 3,
                entry_bytes: power_size - 1,
            },
        )?;
        assert_eq!(
            power_byte_short.register_power(base, exponent, square),
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        assert_eq!(power_byte_short.count()?, 0);
        Ok(())
    }

    /// Measure and catalog installation refuse count and byte exhaustion.
    #[test]
    fn measure_and_catalog_capacity_boundaries() -> Result<(), UnitError> {
        let policy = ExponentPolicy::Rational;
        let byte_limit = RegistryLimits::DEFAULT.entry_bytes;
        let ratio = Descriptor::ratio();
        let measure_size = Size::measure_entry("one", &ratio, byte_limit)?;
        let mut measures = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: measure_size,
            },
        )?;
        measures.register_measure("one", &ratio)?;
        assert_eq!(
            measures.register_measure("two", &ratio),
            Err(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(measures.measures.len(), 1);
        let mut measure_short = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: measure_size - 1,
            },
        )?;
        assert_eq!(
            measure_short.register_measure("one", &ratio),
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        assert!(measure_short.measures.is_empty());

        let catalog = Registry::with_angle_frequency_limits(
            policy,
            RegistryLimits {
                entries: 14,
                entry_bytes: 5_346,
            },
        )?;
        assert_eq!(catalog.count()?, 14);
        assert_eq!(
            Registry::with_angle_frequency_limits(
                policy,
                RegistryLimits {
                    entries: 13,
                    entry_bytes: 5_346
                }
            )
            .err(),
            Some(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(
            Registry::with_angle_frequency_limits(
                policy,
                RegistryLimits {
                    entries: 14,
                    entry_bytes: 5_345
                }
            )
            .err(),
            Some(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        Ok(())
    }

    /// Combined measure and name additions refuse without publishing either inventory.
    #[test]
    fn combined_admission_clone_and_lowering() -> Result<(), UnitError> {
        let policy = ExponentPolicy::Rational;
        let kind = Kind::Named("named".into(), Box::new(Dimension::zero()));
        let descriptor = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
        let mut registry = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: RegistryLimits::DEFAULT.entry_bytes,
            },
        )?;
        assert_eq!(
            registry.register_measure("named", &descriptor),
            Err(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(registry.count()?, 0);
        assert!(registry.names.is_empty());
        assert!(registry.measures.is_empty());
        registry.admit(&descriptor)?;
        let cloned = registry.clone();
        assert_eq!(cloned.limits(), registry.limits());
        assert_eq!(cloned.count()?, 1);
        let old_limits = registry.limits();
        assert_eq!(
            registry.set_limits(RegistryLimits {
                entries: 1,
                entry_bytes: 1
            }),
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        assert_eq!(registry.limits(), old_limits);
        assert_eq!(
            registry.set_limits(RegistryLimits {
                entries: 0,
                entry_bytes: 1
            }),
            Err(UnitError::InvalidRegistryLimits)
        );
        assert_eq!(registry.limits(), old_limits);
        let mut two = Registry::new(policy);
        two.register_measure("named", &descriptor)?;
        assert_eq!(two.count()?, 2);
        assert_eq!(
            two.set_limits(RegistryLimits {
                entries: 1,
                entry_bytes: old_limits.entry_bytes
            }),
            Err(UnitError::RegistryCapacity(RegistryLimit::Entries))
        );
        assert_eq!(two.count()?, 2);
        Ok(())
    }

    /// Recursive duplicate names and oversized exact descriptors refuse before publication.
    #[test]
    fn recursive_names_and_oversized_descriptor() -> Result<(), UnitError> {
        let policy = ExponentPolicy::Rational;
        let named = |dimension| Kind::Named("same".into(), Box::new(dimension));
        let paired = Kind::Uncertainty(
            UncertaintyMode::Covariance,
            Box::new(named(Dimension::zero())),
            Some(Box::new(named(Dimension::zero()))),
        );
        let descriptor = Descriptor::new(paired, Measure::coherent(), Role::Difference)?;
        let mut registry = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: RegistryLimits::DEFAULT.entry_bytes,
            },
        )?;
        registry.admit(&descriptor)?;
        assert_eq!(registry.names.len(), 1);
        let conflicting = Kind::Uncertainty(
            UncertaintyMode::Covariance,
            Box::new(named(Dimension::zero())),
            Some(Box::new(named(Dimension::base(
                crate::BaseDimension::Length,
            )))),
        );
        let conflicting = Descriptor::new(conflicting, Measure::coherent(), Role::Difference)?;
        assert_eq!(
            registry.admit(&conflicting),
            Err(UnitError::ConflictingKind("same".into()))
        );
        assert_eq!(registry.names.len(), 1);

        let long = Measure::new(
            "x".repeat(1_000),
            Scale::Exact(nrz_cas::Rational::one()),
            nrz_cas::Rational::zero(),
        )?;
        let oversized = Descriptor::new(Kind::Ratio, long, Role::Difference)?;
        let mut small = Registry::with_limits(
            policy,
            RegistryLimits {
                entries: 1,
                entry_bytes: 512,
            },
        )?;
        assert_eq!(
            small.register_measure("long", &oversized),
            Err(UnitError::RegistryCapacity(RegistryLimit::EntryBytes))
        );
        assert_eq!(small.count()?, 0);
        Ok(())
    }

    /// Unrelated admitted names do not change a selected coordinate operation's Work.
    #[test]
    fn selected_work_ignores_registry_population() -> Result<(), UnitError> {
        let policy = ExponentPolicy::Rational;
        let small = Registry::new(policy);
        let mut large = Registry::new(policy);
        for index in 0..32 {
            let kind = Kind::Named(format!("unrelated{index}"), Box::new(Dimension::zero()));
            large.admit(&Descriptor::new(
                kind,
                Measure::coherent(),
                Role::Difference,
            )?)?;
        }
        let ratio = Descriptor::ratio();
        let mut small_budget = crate::exact::budget()?;
        let mut large_budget = crate::exact::budget()?;
        let small_result =
            small.coordinate_binary(BinaryOp::Multiply, &ratio, &ratio, &mut small_budget)?;
        let large_result =
            large.coordinate_binary(BinaryOp::Multiply, &ratio, &ratio, &mut large_budget)?;
        assert_eq!(small_result, large_result);
        assert_eq!(small_budget.usage().work, large_budget.usage().work);
        Ok(())
    }

    /// Declaration builders preserve registry ceilings and publish only completed additions.
    #[test]
    fn context_builders_preserve_capacity() -> Result<(), Box<dyn std::error::Error>> {
        use nrz_cas::limits::Limits;

        use crate::{Context, Declaration, Evidence, FunctionSignature};

        let registry = Registry::with_limits(
            ExponentPolicy::Rational,
            RegistryLimits {
                entries: 1,
                entry_bytes: RegistryLimits::DEFAULT.entry_bytes,
            },
        )?;
        let first = Descriptor::new(
            Kind::Named("first".into(), Box::new(Dimension::zero())),
            Measure::coherent(),
            Role::Difference,
        )?;
        let second = Descriptor::new(
            Kind::Named("second".into(), Box::new(Dimension::zero())),
            Measure::coherent(),
            Role::Difference,
        )?;
        let evidence = Evidence {
            source: "source".into(),
            assurance: "declared".into(),
        };
        let mut declarations =
            Context::with_real_symbols(registry.clone(), Limits::default(), &["x"])?;
        assert!(
            declarations
                .declare(
                    "x".into(),
                    Declaration::Input {
                        descriptor: second.clone(),
                        nonzero: false,
                        evidence: evidence.clone(),
                    },
                )
                .is_ok()
        );
        assert!(
            declarations
                .declare(
                    "y".into(),
                    Declaration::Input {
                        descriptor: first.clone(),
                        nonzero: false,
                        evidence,
                    },
                )
                .is_err()
        );
        assert_eq!(declarations.registry.count()?, 1);
        assert!(!declarations.declarations.contains_key("y"));

        let mut functions = Context::with_real_symbols(registry, Limits::default(), &[])?;
        assert!(
            functions
                .declare_function(
                    "f".into(),
                    FunctionSignature {
                        parameters: vec![first],
                        result: second,
                    },
                )
                .is_err()
        );
        assert_eq!(functions.registry.count()?, 0);
        assert!(!functions.functions.contains_key("f"));
        functions.declare_function(
            "f".into(),
            FunctionSignature {
                parameters: vec![Descriptor::ratio()],
                result: Descriptor::ratio(),
            },
        )?;
        assert!(functions.functions.contains_key("f"));
        Ok(())
    }

    #[test]
    fn catalog_and_lc_footprint() -> Result<(), UnitError> {
        fn largest(registry: &Registry) -> Result<u64, UnitError> {
            let limit = RegistryLimits::DEFAULT.entry_bytes;
            let mut largest = 0;
            for (name, dimension) in &registry.names {
                largest = largest.max(Size::name(name, dimension, limit)?);
            }
            for ((_, left, right), result) in &registry.binary {
                largest = largest.max(Size::binary(left, right, result, limit)?);
            }
            for ((base, exponent), result) in &registry.powers {
                largest = largest.max(Size::power(base, exponent, result, limit)?);
            }
            for (key, descriptor) in &registry.measures {
                largest = largest.max(Size::measure_entry(key, descriptor, limit)?);
            }
            if let Some(descriptor) = &registry.full_cycle {
                largest = largest.max(Size::cycle(descriptor, limit)?);
            }
            Ok(largest)
        }

        let mut registry = Registry::with_angle_frequency(ExponentPolicy::Rational)?;
        let catalog_largest = largest(&registry)?;
        assert_eq!(registry.count()?, 14);
        let named = |name: &str, values| {
            Ok::<_, UnitError>(Kind::Named(
                name.into(),
                Box::new(Dimension::integers(values)?),
            ))
        };
        let time = named("duration", [0, 0, 1, 0, 0, 0, 0])?;
        let squared = named("squared_time", [0, 0, 2, 0, 0, 0, 0])?;
        let inductance = named("inductance", [2, 1, -2, -2, 0, 0, 0])?;
        let capacitance = named("capacitance", [-2, -1, 4, 2, 0, 0, 0])?;
        registry.register_binary(BinaryOp::Multiply, inductance, capacitance, squared.clone())?;
        registry.register_binary(BinaryOp::Multiply, time.clone(), time, squared)?;
        let lc_largest = largest(&registry)?;
        assert_eq!(registry.count()?, 20);
        assert!(lc_largest < RegistryLimits::DEFAULT.entry_bytes);
        assert_eq!(catalog_largest, 5_346);
        assert_eq!(lc_largest, 5_346);
        Ok(())
    }
}
