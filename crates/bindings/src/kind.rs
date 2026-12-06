// SPDX-License-Identifier: AGPL-3.0-only
//! Semantic identity and discrete count-domain declarations.
//!
//! # Count domains
//!
//! A count has a declared thing and an integer domain, remains distinct from a continuous ratio and from amount of substance, and uses scale one with zero offset. Imports must be integers in the domain. Signed and nonnegative domains have conservative closure rules; bounded domains refuse unproved arithmetic. Known whole-number scaling checks domain closure. Dividing counts requires `count_ratio` and preserves divisor definedness as an original operation. No count is silently rounded or promoted to a continuous value.

use crate::exact::{budget, ratio};
use nrz_cas::Rational;

use crate::{Dimension, ExponentPolicy, UnitError};

/// A mathematical integer domain, separate from its eventual numerical storage type.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CountDomain {
    /// Optional inclusive mathematical lower bound.
    minimum: Option<i64>,
    /// Optional inclusive mathematical upper bound.
    maximum: Option<i64>,
}

impl CountDomain {
    /// All mathematical integers; finite imports still require exact representation.
    pub const SIGNED: Self = Self {
        minimum: None,
        maximum: None,
    };
    /// Nonnegative mathematical integers.
    pub const NONNEGATIVE: Self = Self {
        minimum: Some(0),
        maximum: None,
    };

    /// Declare an optional inclusive range.
    ///
    /// # Errors
    /// Refuses an inverted range.
    pub fn new(minimum: Option<i64>, maximum: Option<i64>) -> Result<Self, UnitError> {
        if minimum.zip(maximum).is_some_and(|(a, b)| a > b) {
            Err(UnitError::CountDomain)
        } else {
            Ok(Self { minimum, maximum })
        }
    }

    /// Whether the declared mathematical domain excludes every negative Integer.
    #[must_use]
    pub const fn is_nonnegative(self) -> bool {
        matches!(self.minimum, Some(value) if value >= 0)
    }

    /// Check a literal without rounding a fractional count into an integer.
    ///
    /// # Errors
    /// Refuses a fractional value or one outside the declared range.
    pub fn check(self, value: &Rational) -> Result<(), UnitError> {
        if !value.is_integer() {
            return Err(UnitError::CountValue);
        }
        let mut ledger = budget()?;
        for (bound, forbidden) in [
            (self.minimum, std::cmp::Ordering::Less),
            (self.maximum, std::cmp::Ordering::Greater),
        ] {
            if let Some(bound) = bound
                && value.compare(&ratio(bound, 1)?, &mut ledger)? == forbidden
            {
                return Err(UnitError::CountValue);
            }
        }
        Ok(())
    }

    /// Check an exact count on the caller's cumulative ledger.
    ///
    /// This is the explicit accounting route for decision admission; existing
    /// descriptor-only checks retain their independent fixed-operation budgets.
    /// # Errors
    /// Refuses fractional or out-of-domain values and exhausted exact resources.
    pub fn check_with_budget(
        self,
        value: &Rational,
        ledger: &mut nrz_cas::limits::Budget,
    ) -> Result<(), UnitError> {
        let at = nrz_cas::Location::new("count domain admission");
        ledger.work(1, at)?;
        value.check(ledger, at)?;
        if !value.is_integer() {
            return Err(UnitError::CountValue);
        }
        let minimum = if self.minimum == Some(0) {
            if value.is_negative() {
                return Err(UnitError::CountValue);
            }
            None
        } else {
            self.minimum
        };
        for (bound, forbidden) in [
            (minimum, std::cmp::Ordering::Less),
            (self.maximum, std::cmp::Ordering::Greater),
        ] {
            if let Some(bound) = bound {
                let bound = Rational::from_ratio(bound, 1, ledger)?;
                if value.compare(&bound, ledger)? == forbidden {
                    return Err(UnitError::CountValue);
                }
            }
        }
        Ok(())
    }

    /// Whether unconstrained addition is closed in this supported domain.
    #[must_use]
    pub fn admits_addition(self) -> bool {
        self == Self::SIGNED || self == Self::NONNEGATIVE
    }

    /// Whether unconstrained subtraction is closed in this supported domain.
    #[must_use]
    pub fn admits_subtraction(self) -> bool {
        self == Self::SIGNED
    }

    /// Verify whole-number scaling under a conservative closure rule.
    ///
    /// # Errors
    /// Refuses a fractional multiplier or an unproved domain condition.
    pub fn admits_scale(self, scale: &Rational) -> Result<(), UnitError> {
        if !scale.is_integer() {
            return Err(UnitError::CountValue);
        }
        if scale == &Rational::one()
            || self == Self::SIGNED
            || (self == Self::NONNEGATIVE && !scale.is_negative())
            || (scale.is_zero() && self.check(&Rational::zero()).is_ok())
        {
            Ok(())
        } else {
            Err(UnitError::CountDomain)
        }
    }
}

/// The relationship of an uncertainty expression to its values, not an assurance proof.
///
/// TODO ´todo:code:declare-correlation-and-expanded-modes-with´: declare correlation and expanded modes with their separate reference and coverage contracts under rule:nrz:correlation-and-relative-shapes and rule:nrz:expanded-uncertainty-shapes.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum UncertaintyMode {
    /// An absolute deterministic difference bound.
    Radius,
    /// A continuous standard uncertainty.
    Standard,
    /// A deterministic bound divided by a compatible nonzero reference.
    RelativeRadius,
    /// A standard uncertainty divided by a compatible nonzero reference.
    RelativeStandard,
    /// A variance with twice its value's dimension.
    Variance,
    /// A cross-covariance with the product of the two difference dimensions.
    Covariance,
}

/// Semantic meaning, kept even when dimension vectors cancel.
///
/// TODO ´todo:code:retain-paired-target-kinds-during-covariance´: retain paired target kinds during covariance contractions without equating dual roles to automatic scalar reciprocals under def:nrz:covariance-shape and rule:nrz:shape-transpose-and-duality.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Kind {
    /// A continuous dimensionless ratio.
    Ratio,
    /// An angle, with coherent measure radians.
    Angle,
    /// A discrete tally of a declared thing in a declared integer domain.
    Count(String, CountDomain),
    /// A declared physical kind with its invariant dimension.
    Named(String, Box<Dimension>),
    /// A distinct uncertainty kind with its referenced value kinds.
    Uncertainty(UncertaintyMode, Box<Self>, Option<Box<Self>>),
}

impl Kind {
    /// Electric charge, a signed continuous difference with SI dimension A*s.
    /// # Errors
    /// Refuses exhausted exact dimension arithmetic.
    pub fn electric_charge() -> Result<Self, UnitError> {
        Ok(Self::Named(
            "electric_charge".into(),
            Box::new(Dimension::integers([0, 0, 1, 1, 0, 0, 0])?),
        ))
    }

    /// Magnetic flux linkage, a signed continuous difference with SI dimension V*s.
    /// # Errors
    /// Refuses exhausted exact dimension arithmetic.
    pub fn magnetic_flux_linkage() -> Result<Self, UnitError> {
        Ok(Self::Named(
            "magnetic_flux_linkage".into(),
            Box::new(Dimension::integers([2, 1, -2, -1, 0, 0, 0])?),
        ))
    }

    /// Whether this name is reserved for a model-independent waveform difference kind.
    ///
    /// Once bound in a registry, a conflicting dimension declaration returns `ConflictingKind`.
    #[must_use]
    pub fn is_waveform_kind(&self) -> bool {
        matches!(self, Self::Named(name, _) if name == "electric_charge" || name == "magnetic_flux_linkage")
    }

    /// Angular frequency, distinct from cyclic frequency and derivative rate at equal dimension.
    /// # Errors
    /// Refuses exhausted exact dimension arithmetic.
    pub fn angular_frequency() -> Result<Self, UnitError> {
        Self::time_inverse("angular_frequency")
    }

    /// Cyclic frequency, with coherent measure hertz and an explicit full-cycle relation.
    /// # Errors
    /// Refuses exhausted exact dimension arithmetic.
    pub fn frequency() -> Result<Self, UnitError> {
        Self::time_inverse("frequency")
    }

    /// A derivative or eigenvalue rate, with coherent measure inverse seconds.
    /// # Errors
    /// Refuses exhausted exact dimension arithmetic.
    pub fn rate() -> Result<Self, UnitError> {
        Self::time_inverse("rate")
    }

    /// Equal dimensions do not identify the three explicitly named rate meanings.
    fn time_inverse(name: &str) -> Result<Self, UnitError> {
        Ok(Self::Named(
            name.into(),
            Box::new(Dimension::integers([0, 0, -1, 0, 0, 0, 0])?),
        ))
    }

    /// Whether this kind requires an explicit compatible nonzero reference.
    #[must_use]
    pub const fn is_relative(&self) -> bool {
        matches!(
            self,
            Self::Uncertainty(
                UncertaintyMode::RelativeRadius | UncertaintyMode::RelativeStandard,
                _,
                _
            )
        )
    }

    /// Derive this kind's dimension without inferring a kind from any dimension vector.
    ///
    /// # Errors
    /// Refuses a malformed relationship, nested relative kind or exponent overflow.
    pub fn dimension(&self) -> Result<Dimension, UnitError> {
        self.dimension_at(0)
    }

    /// Bound recursive relationship traversal before deriving any nested dimension.
    fn dimension_at(&self, depth: usize) -> Result<Dimension, UnitError> {
        if depth >= 128 {
            return Err(UnitError::KindDepth);
        }
        if depth != 0 && self.is_relative() {
            return Err(UnitError::RelativeReference);
        }
        match self {
            Self::Ratio | Self::Angle | Self::Count(_, _) => Ok(Dimension::zero()),
            Self::Named(_, dimension) => Ok(dimension.as_ref().clone()),
            Self::Uncertainty(mode, value, other) => {
                let dimension = value.dimension_at(depth + 1)?;
                if (*mode == UncertaintyMode::Covariance) != other.is_some() {
                    return Err(UnitError::UncertaintyRelationship);
                }
                match mode {
                    UncertaintyMode::Radius | UncertaintyMode::Standard => Ok(dimension),
                    UncertaintyMode::RelativeRadius | UncertaintyMode::RelativeStandard => {
                        Ok(Dimension::zero())
                    }
                    UncertaintyMode::Variance => {
                        dimension.power(&ratio(2, 1)?, ExponentPolicy::Rational)
                    }
                    UncertaintyMode::Covariance => dimension.product(
                        &other
                            .as_ref()
                            .ok_or(UnitError::UncertaintyRelationship)?
                            .dimension_at(depth + 1)?,
                    ),
                }
            }
        }
    }

    /// A count's declared integer domain, if this is a discrete count.
    #[must_use]
    pub const fn count_domain(&self) -> Option<CountDomain> {
        if let Self::Count(_, domain) = self {
            Some(*domain)
        } else {
            None
        }
    }

    /// Whether this kind permits an affine point interpretation.
    #[must_use]
    pub fn admits_points(&self) -> bool {
        !self.is_waveform_kind() && matches!(self, Self::Named(_, _) | Self::Angle)
    }
}
