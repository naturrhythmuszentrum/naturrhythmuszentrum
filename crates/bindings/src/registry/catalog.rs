// SPDX-License-Identifier: AGPL-3.0-only
//! Explicit waveform, angle and rate vocabulary, separate from ordinary same-kind conversion.
//!
//! # Catalog vocabulary
//!
//! `Registry::register_waveform_measures` installs coherent C and Wb differences into an existing registry without declaring an LC relation. `Registry::with_angle_frequency` explicitly installs `rad`, `degree`, `turn`, `Hz`, `rad/s` and `s^-1`. Degrees have exact scale `pi/180` and turns `2*pi`; all six are differences with zero offset. `Kind::frequency`, `Kind::angular_frequency` and `Kind::rate` declare three distinct meanings at the same inverse-time dimension. The empty registry remains empty, and `register_measure` only registers a checked descriptor: a reporting key such as `turn` cannot create a physical relation.

use nrz_cas::{ExactConstant, Rational};

use super::{BinaryOp, Registry, RegistryLimits, limits};
use crate::exact::{budget, ratio};
use crate::{Descriptor, ExponentPolicy, Kind, Measure, Role, Scale, UnitError};

impl Registry {
    /// Register coherent electric charge and magnetic flux linkage measures.
    ///
    /// Keys are `C` and `Wb`. This catalog adds no constitutive or derivative rule.
    /// # Errors
    /// Refuses descriptor or registry admission failures.
    pub fn with_waveform(policy: ExponentPolicy) -> Result<Self, UnitError> {
        let mut registry = Self::new(policy);
        registry.register_waveform_measures()?;
        Ok(registry)
    }

    /// Add coherent electric charge and magnetic flux linkage to this registry.
    ///
    /// Keys are `C` and `Wb`. This adds no constitutive or derivative rule.
    /// On error the registry is unchanged.
    /// # Errors
    /// Refuses descriptor or registry admission failures.
    pub fn register_waveform_measures(&mut self) -> Result<(), UnitError> {
        let charge = Descriptor::new(
            Kind::electric_charge()?,
            Measure::coulomb(),
            Role::Difference,
        )?;
        let linkage = Descriptor::new(
            Kind::magnetic_flux_linkage()?,
            Measure::weber(),
            Role::Difference,
        )?;
        if self.measures.contains_key("C") || self.measures.contains_key("Wb") {
            return Err(UnitError::DuplicateRule);
        }
        limits::Size::measure_entry("C", &charge, self.limits.entry_bytes)?;
        limits::Size::measure_entry("Wb", &linkage, self.limits.entry_bytes)?;
        self.preflight(&[charge.kind(), linkage.kind()], 2)?;
        let mut names = self.names.clone();
        Self::bind(&mut names, charge.kind(), self.policy)?;
        Self::bind(&mut names, linkage.kind(), self.policy)?;
        self.names = names;
        self.measures.insert("C".into(), charge);
        self.measures.insert("Wb".into(), linkage);
        Ok(())
    }

    /// Register radians, degrees, turns, hertz, angular frequency and derivative rate.
    ///
    /// Keys are `rad`, `degree`, `turn`, `Hz`, `rad/s` and `s^-1`. The three rate
    /// kinds remain distinct. Their full-cycle relation is selected explicitly by
    /// `Self::frequency_relation`, never by ordinary descriptor conversion.
    /// # Errors
    /// Refuses exact graph, descriptor or rule admission failures.
    pub fn with_angle_frequency(policy: ExponentPolicy) -> Result<Self, UnitError> {
        Self::with_angle_frequency_limits(policy, RegistryLimits::DEFAULT)
    }

    /// Build the standard catalog under explicit finite registry limits.
    ///
    /// # Errors
    /// Refuses invalid limits or a catalog entry that exceeds either capacity.
    pub fn with_angle_frequency_limits(
        policy: ExponentPolicy,
        limits: RegistryLimits,
    ) -> Result<Self, UnitError> {
        let mut registry = Self::with_limits(policy, limits)?;
        let pi = Scale::pi()?.value()?;
        let degree = pi.div(&ratio(180, 1)?.into(), &mut budget()?)?;
        let turn = pi.mul(&ratio(2, 1)?.into(), &mut budget()?)?;
        for (key, kind, scale) in [
            ("rad", Kind::Angle, ExactConstant::one()),
            ("degree", Kind::Angle, degree),
            ("turn", Kind::Angle, turn),
            ("Hz", Kind::frequency()?, ExactConstant::one()),
            ("rad/s", Kind::angular_frequency()?, ExactConstant::one()),
            ("s^-1", Kind::rate()?, ExactConstant::one()),
        ] {
            let descriptor = Descriptor::new(
                kind,
                Measure::new(key, Scale::Expression(scale), Rational::zero())?,
                Role::Difference,
            )?;
            registry.register_measure(key, &descriptor)?;
        }
        registry.register_cycle_rules()?;
        Ok(registry)
    }

    /// Register a reporting key only after checking the complete descriptor.
    /// # Errors
    /// Refuses empty or duplicate keys, conflicting kinds and inadmissible dimensions.
    pub fn register_measure(
        &mut self,
        key: impl Into<String>,
        descriptor: &Descriptor,
    ) -> Result<(), UnitError> {
        let key = key.into();
        if key.trim().is_empty() {
            return Err(UnitError::InvalidMeasureName);
        }
        if self.measures.contains_key(&key) {
            return Err(UnitError::DuplicateRule);
        }
        limits::Size::measure_entry(&key, descriptor, self.limits.entry_bytes)?;
        self.preflight(&[descriptor.kind()], 1)?;
        let mut names = self.names.clone();
        Self::bind(&mut names, descriptor.kind(), self.policy)?;
        self.names = names;
        self.measures.insert(key, descriptor.clone());
        Ok(())
    }

    /// Look up a previously checked measure descriptor without interpreting its spelling.
    #[must_use]
    pub fn measure(&self, key: &str) -> Option<&Descriptor> {
        self.measures.get(key)
    }

    /// Forward products keep their original angle operand; the inverse cycle reading is explicit.
    fn register_cycle_rules(&mut self) -> Result<(), UnitError> {
        let frequency = Kind::frequency()?;
        let angular = Kind::angular_frequency()?;
        self.register_binary(
            BinaryOp::Multiply,
            frequency.clone(),
            Kind::Angle,
            angular.clone(),
        )?;
        self.register_binary(BinaryOp::Multiply, Kind::Angle, frequency, angular.clone())?;
        self.register_binary(
            BinaryOp::Multiply,
            Kind::rate()?,
            Kind::Angle,
            angular.clone(),
        )?;
        self.register_binary(BinaryOp::Divide, angular, Kind::Angle, Kind::rate()?)?;
        if let Some(turn) = self.measures.get("turn") {
            self.check_count_at(self.limits, 1)?;
            self.full_cycle = Some(turn.clone());
        }
        Ok(())
    }
}
