// SPDX-License-Identifier: AGPL-3.0-only
//! Shared immutable lowering keeps large exact maps off consumer stacks.

use super::{ConversionError, PiConstant, PiConstantEvidence, pi::CertifiedMap};
use crate::coordinate_numeric::LoweredMap;
use nrz_bindings::CheckedMap;
use nrz_scalar::{ArithmeticContext, LiteralLimits, Precision, Scalar};
use std::{any::Any, rc::Rc};

/// A format-specific shared numerical owner; certified entries also retain pi.
#[derive(Clone, Debug)]
enum Lowered {
    /// Ordinary rational coefficients in binary32.
    Single(Rc<LoweredMap<f32>>),
    /// Ordinary rational coefficients in binary64.
    Double(Rc<LoweredMap<f64>>),
    /// Certified pi coefficients in binary32.
    CertifiedSingle(Rc<CertifiedMap<f32>>),
    /// Certified pi coefficients in binary64.
    CertifiedDouble(Rc<CertifiedMap<f64>>),
}

impl Lowered {
    /// Borrow the concrete shared coefficient owner through sealed format erasure.
    fn erased_map(&self) -> &dyn Any {
        match self {
            Self::Single(value) => value,
            Self::Double(value) => value,
            Self::CertifiedSingle(value) => &value.map,
            Self::CertifiedDouble(value) => &value.map,
        }
    }
    /// Borrow a certified owner when pi admission supplied its evidence.
    fn erased_pi(&self) -> Option<&dyn Any> {
        match self {
            Self::CertifiedSingle(value) => Some(value),
            Self::CertifiedDouble(value) => Some(value),
            Self::Single(_) | Self::Double(_) => None,
        }
    }
}

/// At most two immutable numerical owners, one per sealed format.
#[derive(Debug, Default)]
pub(crate) struct ConstantCache {
    /// Direct sealed-format slots are part of this cache's fixed allocation.
    single: Option<Lowered>,
    /// Binary64 numerical owner, independent of the binary32 slot.
    double: Option<Lowered>,
}

/// A fully allocated and type-checked entry awaiting the one ledger commit.
#[derive(Debug)]
pub(crate) struct PreparedPi {
    /// Prepared immutable entry.
    entry: Lowered,
}

impl ConstantCache {
    /// Select only the requested format's retained owner.
    const fn slot(&self, precision: Precision) -> Option<&Lowered> {
        match precision {
            Precision::F32 => self.single.as_ref(),
            Precision::F64 => self.double.as_ref(),
        }
    }

    /// Select the requested format for atomic publication.
    const fn slot_mut(&mut self, precision: Precision) -> &mut Option<Lowered> {
        match precision {
            Precision::F32 => &mut self.single,
            Precision::F64 => &mut self.double,
        }
    }

    /// Reuse matching coefficients or lower rational coefficients into an empty format slot.
    pub(crate) fn get<P: Scalar + 'static>(
        &mut self,
        map: &Rc<CheckedMap>,
        limits: LiteralLimits,
        context: &ArithmeticContext,
    ) -> Result<Rc<LoweredMap<P>>, ConversionError> {
        if let Some(entry) = self.slot(P::PRECISION) {
            let value = entry
                .erased_map()
                .downcast_ref::<Rc<LoweredMap<P>>>()
                .ok_or(ConversionError::Contract)?;
            if value.revision == context.revision() && value.exact == *map {
                return Ok(Rc::clone(value));
            }
            // A different retained owner cannot be overwritten by rational lowering.
            return Err(ConversionError::Contract);
        }
        let lowered = Rc::new(LoweredMap::<P>::new(map, limits, context)?);
        let erased = &lowered as &dyn Any;
        let entry = match P::PRECISION {
            Precision::F32 => Lowered::Single(Rc::clone(
                erased
                    .downcast_ref::<Rc<LoweredMap<f32>>>()
                    .ok_or(ConversionError::Contract)?,
            )),
            Precision::F64 => Lowered::Double(Rc::clone(
                erased
                    .downcast_ref::<Rc<LoweredMap<f64>>>()
                    .ok_or(ConversionError::Contract)?,
            )),
        };
        *self.slot_mut(P::PRECISION) = Some(entry);
        Ok(lowered)
    }

    /// Find a compatible map retaining the identical original pi allocation.
    pub(crate) fn find_pi<P: Scalar + 'static>(
        &self,
        map: &Rc<CheckedMap>,
        pi: &PiConstant<P>,
        context: &ArithmeticContext,
    ) -> Option<Rc<CertifiedMap<P>>> {
        self.slot(P::PRECISION).and_then(|entry| {
            let value = entry.erased_pi()?.downcast_ref::<Rc<CertifiedMap<P>>>()?;
            let same_map = value.map.exact == *map;
            let same_region = value.pi.same_region(pi);
            let same_revision = value.map.revision == context.revision();
            (same_map && same_region && same_revision).then(|| Rc::clone(value))
        })
    }

    /// Retain pi evidence only for this cache's exact coefficient allocation.
    pub(crate) fn evidence<P: Scalar + 'static>(
        &self,
        map: &Rc<LoweredMap<P>>,
    ) -> Option<PiConstantEvidence> {
        self.slot(P::PRECISION).and_then(|entry| {
            let value = entry.erased_pi()?.downcast_ref::<Rc<CertifiedMap<P>>>()?;
            Rc::ptr_eq(map, &value.map).then(|| value.pi.evidence())
        })
    }

    /// Permit local sharing only when rational or backed by this cache's pi owner.
    pub(crate) fn compatible<P: Scalar + 'static>(&self, map: &Rc<LoweredMap<P>>) -> bool {
        let rational = map.exact.scale().exact().as_rational().is_some()
            && map.exact.shift().exact().as_rational().is_some();
        rational || self.evidence(map).is_some()
    }

    /// A selected format probe has a fixed one-unit tariff.
    pub(crate) const fn lookup_work() -> u64 {
        1
    }

    /// Cold lowering retains one shared coefficient owner; slots are already inline.
    /// Existing rational or certified owners remain borrowed, outside the new call's bytes.
    pub(super) fn physical_growth<P: Scalar>(&self) -> Result<[usize; 2], ConversionError> {
        if self.contains::<P>() {
            return Ok([0; 2]);
        }
        let owner = size_of::<LoweredMap<P>>()
            .checked_add(2 * size_of::<usize>())
            .ok_or(ConversionError::ResourceLimit)?;
        Ok([owner, 0])
    }

    /// Whether this cache already owns the one slot for the sealed format.
    pub(crate) const fn contains<P: Scalar>(&self) -> bool {
        match P::PRECISION {
            Precision::F32 => self.single.is_some(),
            Precision::F64 => self.double.is_some(),
        }
    }

    /// Complete sealed format erasure before publication.
    pub(crate) fn stage_pi<P: Scalar + 'static>(
        value: &Rc<CertifiedMap<P>>,
    ) -> Result<PreparedPi, ConversionError> {
        let erased = value as &dyn Any;
        let entry = match P::PRECISION {
            Precision::F32 => Lowered::CertifiedSingle(Rc::clone(
                erased
                    .downcast_ref::<Rc<CertifiedMap<f32>>>()
                    .ok_or(ConversionError::Contract)?,
            )),
            Precision::F64 => Lowered::CertifiedDouble(Rc::clone(
                erased
                    .downcast_ref::<Rc<CertifiedMap<f64>>>()
                    .ok_or(ConversionError::Contract)?,
            )),
        };
        Ok(PreparedPi { entry })
    }

    /// Publish a previously prepared entry without further fallible work.
    pub(crate) fn commit_pi(&mut self, prepared: PreparedPi) {
        let precision = match &prepared.entry {
            Lowered::Single(_) | Lowered::CertifiedSingle(_) => Precision::F32,
            Lowered::Double(_) | Lowered::CertifiedDouble(_) => Precision::F64,
        };
        *self.slot_mut(precision) = Some(prepared.entry);
    }
}

#[cfg(test)]
mod tests {
    use super::{CertifiedMap, ConstantCache, ConversionError, PiConstant};
    use crate::conversion_testing::{TestResult, owner};
    use nrz_bindings::{Budget, Descriptor, Limits};
    use nrz_scalar::{ArithmeticContext, Finite, LiteralLimits, PiLimits, Scalar};
    use std::rc::Rc;

    /// Selected rational and certified owners retain exact map, revision, region and pointer identity.
    /// ´test:unit:conversion-format-selected-identities´
    #[test]
    fn conversion_format_selected_identities() -> TestResult {
        let context = ArithmeticContext::new()?;
        let declarations = owner()?;
        let map = Rc::new(declarations.conversion_map(&Descriptor::ratio(), &Descriptor::ratio())?);
        let other_owner = owner()?;
        let other_map =
            Rc::new(other_owner.conversion_map(&Descriptor::ratio(), &Descriptor::ratio())?);
        assert_ne!(map, other_map);
        let mut rational = ConstantCache::default();
        let first = rational.get::<f32>(&map, LiteralLimits::default(), &context)?;
        let repeated = rational.get::<f32>(&map, LiteralLimits::default(), &context)?;
        assert!(Rc::ptr_eq(&first, &repeated));
        assert!(matches!(
            rational.get::<f32>(&other_map, LiteralLimits::default(), &context),
            Err(ConversionError::Contract)
        ));
        drop(rational.get::<f64>(&map, LiteralLimits::default(), &context)?);
        assert!(rational.contains::<f32>() && rational.contains::<f64>());
        assert!(rational.evidence(&first).is_none());

        let tolerance =
            Finite::new(<f32 as Scalar>::parse_nearest("0.0000003").ok_or("tolerance")?)?;
        let limits = PiLimits {
            work: 668,
            steps: 5,
            staged_bytes: 240,
            output_bytes: 64,
        };
        let mut budget = Budget::new(Limits::default())?;
        let pi = PiConstant::<f32>::new(tolerance, limits, &context, &mut budget)?;
        let other_pi = PiConstant::<f32>::new(tolerance, limits, &context, &mut budget)?;
        assert!(!pi.same_region(&other_pi));
        let certified = Rc::new(CertifiedMap {
            map: Rc::clone(&first),
            pi: pi.clone(),
        });
        let mut cache = ConstantCache::default();
        cache.commit_pi(ConstantCache::stage_pi(&certified)?);
        let found = cache
            .find_pi(&map, &pi, &context)
            .ok_or("selected certified owner")?;
        assert!(Rc::ptr_eq(&found, &certified));
        assert!(cache.find_pi(&other_map, &pi, &context).is_none());
        assert!(cache.find_pi(&map, &other_pi, &context).is_none());
        assert!(cache.evidence(&first).is_some());
        assert!(cache.evidence(&Rc::new((*first).clone())).is_none());

        let mut stale = (*first).clone();
        stale.revision = 0;
        let stale_certified = Rc::new(CertifiedMap {
            map: Rc::new(stale),
            pi,
        });
        let mut stale_cache = ConstantCache::default();
        stale_cache.commit_pi(ConstantCache::stage_pi(&stale_certified)?);
        assert!(
            stale_cache
                .find_pi(&map, &stale_certified.pi, &context)
                .is_none()
        );
        Ok(())
    }
}
