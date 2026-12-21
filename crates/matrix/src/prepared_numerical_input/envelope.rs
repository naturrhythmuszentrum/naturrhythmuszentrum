// SPDX-License-Identifier: AGPL-3.0-only
//! Uniform pointwise bounds for one immutable numerical input schedule.

use std::mem::size_of;

use nrz_bindings::readings::algebra::{Location, limits::BudgetKind};
use nrz_bindings::{Budget, Conversion, NumericalInputNode};
use nrz_scalar::{ArithmeticContext, Enclosure, Precision, Scalar};

use super::{NativeConversion, NumericalInputFailure, import_conversion, import_rational};

/// Caller-ledger location of uniform native-bound preparation.
const AT: Location = Location::new("matrix numerical input envelopes");

/// A physical source range and the maximum width of one point's numerical enclosure.
///
/// The range may include many points. `diameter` bounds each individual reading,
/// rather than the width of the physical range.
#[derive(Clone, Copy, Debug)]
pub struct NumericalInputEnvelope<P: Scalar> {
    /// Outer image of every admitted exact point in this source stratum.
    pub domain: Enclosure<P>,
    /// Uniform pointwise enclosure diameter, including source import error.
    pub diameter: P,
}

#[derive(Clone, Copy, Debug)]
/// Physical image and maximum one-point outward diameter of a schedule node.
pub(super) struct NodeEnvelope<P: Scalar> {
    /// Outer image across the declared source tile.
    pub(super) domain: Enclosure<P>,
    /// Maximum pointwise numerical width within that image.
    pub(super) diameter: P,
}

/// Every intermediate is retained so native cells can guard the same schedule.
#[derive(Debug)]
pub(super) struct FrozenInputEnvelope<P: Scalar> {
    /// Ordered node guards in the checked schedule.
    nodes: Vec<NodeEnvelope<P>>,
    /// Coherent expression root before the consuming original conversion.
    coherent: NodeEnvelope<P>,
    /// Final original-coordinate guard.
    root: NodeEnvelope<P>,
    /// Imported root conversion applied once at native use.
    conversion: Option<NativeConversion<P>>,
}

/// One outward f64 addition used only to price a nonnegative bound.
fn up_add(a: f64, b: f64) -> f64 {
    (a + b).next_up()
}

/// One outward f64 multiplication used only to price a nonnegative bound.
fn up_mul(a: f64, b: f64) -> f64 {
    (a * b).next_up()
}

/// Convert an outward f64 bound to the selected native format.
fn upper<P: Scalar>(value: f64) -> Result<P, NumericalInputFailure> {
    if !value.is_finite() || value < 0.0 {
        return Err(NumericalInputFailure::Original);
    }
    let nearest = P::from_f64_nearest(value);
    let outward = if nearest.to_f64() < value {
        nearest.next_up()
    } else {
        nearest
    };
    if !outward.is_finite() {
        return Err(NumericalInputFailure::Original);
    }
    Ok(outward)
}

/// Conservative absolute native rounding allowance for one outward operation.
fn eta<P: Scalar>(magnitude: P) -> f64 {
    let (unit, least) = match P::PRECISION {
        Precision::F32 => (2.0_f64.powi(-24), f64::from(f32::from_bits(1))),
        Precision::F64 => (2.0_f64.powi(-53), f64::from_bits(1)),
    };
    up_add(
        up_mul(up_mul(4.0, unit), magnitude.to_f64()),
        up_mul(2.0, least),
    )
}

/// Outward diameter of one finite enclosure.
fn width<P: Scalar>(box_: Enclosure<P>) -> Result<P, NumericalInputFailure> {
    let diameter = box_.upper().get().to_f64() - box_.lower().get().to_f64();
    upper(if diameter == 0.0 {
        0.0
    } else {
        diameter.next_up()
    })
}

/// Check a finite physical image and freeze its pointwise diameter.
fn node<P: Scalar>(
    domain: Enclosure<P>,
    diameter: f64,
) -> Result<NodeEnvelope<P>, NumericalInputFailure> {
    let magnitude = domain.abs().upper().get();
    if !magnitude.is_finite() {
        return Err(NumericalInputFailure::Original);
    }
    Ok(NodeEnvelope {
        domain,
        diameter: upper(diameter)?,
    })
}

impl<P: Scalar + 'static> FrozenInputEnvelope<P> {
    /// Guard one native value against a frozen tile image and pointwise width.
    pub(super) fn admits(
        value: Enclosure<P>,
        bound: NumericalInputEnvelope<P>,
    ) -> Result<(), NumericalInputFailure> {
        if value.lower() < bound.domain.lower()
            || value.upper() > bound.domain.upper()
            || width(value)? > bound.diameter
        {
            return Err(NumericalInputFailure::Original);
        }
        Ok(())
    }

    /// Guard one checked schedule node after its native operation.
    pub(super) fn admits_node(
        &self,
        index: usize,
        value: Enclosure<P>,
    ) -> Result<(), NumericalInputFailure> {
        let bound = self
            .nodes
            .get(index)
            .ok_or(NumericalInputFailure::Original)?;
        Self::admits(
            value,
            NumericalInputEnvelope {
                domain: bound.domain,
                diameter: bound.diameter,
            },
        )
    }

    /// Rational nodes use their already imported outward constant enclosure.
    pub(super) fn constant(&self, index: usize) -> Result<Enclosure<P>, NumericalInputFailure> {
        self.nodes
            .get(index)
            .map(|bound| bound.domain)
            .ok_or(NumericalInputFailure::Original)
    }

    /// Apply the retained coherent-to-original conversion and guard its result.
    pub(super) fn finish_point(
        &self,
        coherent: Enclosure<P>,
        context: &ArithmeticContext,
    ) -> Result<Enclosure<P>, NumericalInputFailure> {
        Self::admits(coherent, self.coherent())?;
        let result = match self.conversion {
            Some(conversion) => conversion.apply(coherent, context)?,
            None => coherent,
        };
        Self::admits(result, self.root())?;
        Ok(coherent)
    }

    /// Propagate one declared source envelope through its imported affine conversion.
    pub(super) fn convert_leaf(
        leaf: NumericalInputEnvelope<P>,
        conversion: Option<NativeConversion<P>>,
        context: &ArithmeticContext,
    ) -> Result<NumericalInputEnvelope<P>, NumericalInputFailure> {
        let Some(conversion) = conversion else {
            return Ok(leaf);
        };
        let product = leaf.domain.mul(conversion.scale, context)?;
        let scaled = up_add(
            up_add(
                up_mul(
                    leaf.domain.abs().upper().get().to_f64(),
                    width(conversion.scale)?.to_f64(),
                ),
                up_mul(
                    conversion.scale.abs().upper().get().to_f64(),
                    leaf.diameter.to_f64(),
                ),
            ),
            up_mul(2.0, eta(product.abs().upper().get())),
        );
        let (domain, diameter) = match conversion.shift {
            Some(shift) => {
                let domain = product.add(shift, context)?;
                let diameter = up_add(
                    up_add(scaled, width(shift)?.to_f64()),
                    up_mul(2.0, eta(domain.abs().upper().get())),
                );
                (domain, diameter)
            }
            None => (product, scaled),
        };
        Ok(NumericalInputEnvelope {
            domain,
            diameter: upper(diameter)?,
        })
    }

    /// Derive every pointwise guard from supplied leaf envelopes and the checked schedule.
    /// # Errors
    /// Refuses invalid indices, nonfinite bounds, unsupported conversion or resources.
    #[expect(
        clippy::too_many_lines,
        reason = "each checked schedule stage is priced and frozen in one ordered pass"
    )]
    pub(crate) fn prepare(
        nodes: &[NumericalInputNode],
        leaves: &[NumericalInputEnvelope<P>],
        root_conversion: &Conversion,
        context: &ArithmeticContext,
        preparation_peak: u64,
        budget: &mut Budget,
    ) -> Result<Self, NumericalInputFailure> {
        let node_count = u64::try_from(nodes.len()).map_err(|_| NumericalInputFailure::Original)?;
        let leaf_count =
            u64::try_from(leaves.len()).map_err(|_| NumericalInputFailure::Original)?;
        let edge_count = nodes
            .iter()
            .try_fold(0_u64, |sum, item| sum.checked_add(super::edges(item)))
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(BudgetKind::MatrixEntries, node_count, AT)?;
        budget.check(BudgetKind::MatrixEntries, leaf_count, AT)?;
        budget.work(
            1_u64
                .checked_add(node_count)
                .and_then(|v| v.checked_add(leaf_count))
                .and_then(|v| v.checked_add(edge_count))
                .ok_or(NumericalInputFailure::Original)?,
            AT,
        )?;
        let bytes = nodes
            .len()
            .checked_mul(size_of::<NodeEnvelope<P>>())
            .ok_or(NumericalInputFailure::Original)?;
        budget.check(
            BudgetKind::OutputBytes,
            u64::try_from(bytes).map_err(|_| NumericalInputFailure::Original)?,
            AT,
        )?;
        let mut prepared: Vec<NodeEnvelope<P>> = Vec::new();
        prepared
            .try_reserve_exact(nodes.len())
            .map_err(|_| nrz_bindings::readings::algebra::Fault::allocation(AT))?;
        for item in nodes {
            let prior = |index: &usize| {
                prepared
                    .get(*index)
                    .copied()
                    .ok_or(NumericalInputFailure::Original)
            };
            let bound = match item {
                NumericalInputNode::Leaf(index) => {
                    let leaf = *leaves.get(*index).ok_or(NumericalInputFailure::Original)?;
                    if !leaf.diameter.is_finite() || leaf.diameter < P::ZERO {
                        return Err(NumericalInputFailure::Original);
                    }
                    node(leaf.domain, leaf.diameter.to_f64())?
                }
                NumericalInputNode::Rational(value) => {
                    let imported: Enclosure<P> =
                        import_rational(value, context, preparation_peak, budget)?;
                    node(imported, width(imported)?.to_f64())?
                }
                NumericalInputNode::Neg(index) => {
                    let child: NodeEnvelope<P> = prior(index)?;
                    node(child.domain.negated(), child.diameter.to_f64())?
                }
                NumericalInputNode::Add(left, right) => {
                    let left_bound: NodeEnvelope<P> = prior(left)?;
                    let right_bound: NodeEnvelope<P> = prior(right)?;
                    let domain = left_bound.domain.add(right_bound.domain, context)?;
                    let diameter = up_add(
                        up_add(left_bound.diameter.to_f64(), right_bound.diameter.to_f64()),
                        up_mul(2.0, eta(domain.abs().upper().get())),
                    );
                    node(domain, diameter)?
                }
                NumericalInputNode::Mul(left, right) => {
                    let left_bound: NodeEnvelope<P> = prior(left)?;
                    let right_bound: NodeEnvelope<P> = prior(right)?;
                    let domain = left_bound.domain.mul(right_bound.domain, context)?;
                    let magnitude_left = left_bound.domain.abs().upper().get().to_f64();
                    let magnitude_right = right_bound.domain.abs().upper().get().to_f64();
                    let diameter = up_add(
                        up_add(
                            up_mul(magnitude_left, right_bound.diameter.to_f64()),
                            up_mul(magnitude_right, left_bound.diameter.to_f64()),
                        ),
                        up_mul(2.0, eta(domain.abs().upper().get())),
                    );
                    node(domain, diameter)?
                }
            };
            prepared.push(bound);
        }
        let coherent = *prepared.last().ok_or(NumericalInputFailure::Original)?;
        let conversion = import_conversion(root_conversion, context, preparation_peak, budget)?;
        let converted = match conversion {
            Some(conversion) => {
                let product = coherent.domain.mul(conversion.scale, context)?;
                let domain = match conversion.shift {
                    Some(shift) => product.add(shift, context)?,
                    None => product,
                };
                // The affine conversion is evaluated as one outward multiplication and
                // optional addition; its imported coefficients have actual widths.
                let scale = conversion.scale;
                let scale_m = scale.abs().upper().get().to_f64();
                let scale_d = width(scale)?.to_f64();
                let product_d = up_add(
                    up_add(
                        up_mul(coherent.domain.abs().upper().get().to_f64(), scale_d),
                        up_mul(scale_m, coherent.diameter.to_f64()),
                    ),
                    up_mul(2.0, eta(product.abs().upper().get())),
                );
                let diameter = match conversion.shift {
                    Some(shift) => up_add(
                        product_d,
                        up_add(
                            width(shift)?.to_f64(),
                            up_mul(2.0, eta(domain.abs().upper().get())),
                        ),
                    ),
                    None => product_d,
                };
                node(domain, diameter)?
            }
            None => coherent,
        };
        Ok(Self {
            nodes: prepared,
            coherent,
            root: converted,
            conversion,
        })
    }

    /// Final original-coordinate envelope retained for native domain checking.
    pub(crate) const fn root(&self) -> NumericalInputEnvelope<P> {
        NumericalInputEnvelope {
            domain: self.root.domain,
            diameter: self.root.diameter,
        }
    }

    /// Coherent-coordinate envelope supplied to a consuming kernel.
    pub(crate) const fn coherent(&self) -> NumericalInputEnvelope<P> {
        NumericalInputEnvelope {
            domain: self.coherent.domain,
            diameter: self.coherent.diameter,
        }
    }

    /// Direct vector backing reserved with the map shell.
    pub(crate) fn backing_bytes(&self) -> Result<u64, NumericalInputFailure> {
        self.nodes
            .capacity()
            .checked_mul(size_of::<NodeEnvelope<P>>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(NumericalInputFailure::Original)
    }
}
