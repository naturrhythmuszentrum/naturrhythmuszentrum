// SPDX-License-Identifier: AGPL-3.0-only
//! Borrowed interval publications propose signs for independent exact replay.
use super::{ExecutionAccount, GeneralBundlePin, LoanError, charge, export};
use nrz_bindings::readings::algebra::{Fault, InvalidCode, Location, enclosure::Interval};
use nrz_bindings::{
    AdmissionError, Budget, ManagedSymbol, NamedPointRole, NamedPointSupport,
    PhysicalIsolationContinuation, TrigBuiltin,
};
use nrz_scalar::{ArithmeticContext, Enclosure, Scalar};
use std::cell::{Cell, OnceCell};
use std::cmp::Ordering;

/// Three consecutive coefficient pairs share one phase.
type Pair<P> = [Enclosure<P>; 2];

/// Outward import of both authenticated faces.
fn bounds<P: Scalar>(
    value: &Interval,
    ctx: &ArithmeticContext,
    b: &mut Budget,
) -> Result<Option<Enclosure<P>>, LoanError> {
    let Some(lo) = export::import::<P>(value.lower(), ctx, b)? else {
        return Ok(None);
    };
    let Some(hi) = export::import::<P>(value.upper(), ctx, b)? else {
        return Ok(None);
    };
    Ok(Enclosure::new(lo.lower().get(), hi.upper().get()).ok())
}

/// Rotate the original ordered cosine and sine coefficients twice.
fn derivatives<P: Scalar>(
    frequency: Enclosure<P>,
    [c, s]: Pair<P>,
    ctx: &ArithmeticContext,
) -> Option<[Pair<P>; 3]> {
    let dc = frequency.mul(s, ctx).ok()?;
    let ds = frequency.mul(c, ctx).ok()?.negated();
    let ddc = frequency.mul(ds, ctx).ok()?;
    let dds = frequency.mul(dc, ctx).ok()?.negated();
    Some([[c, s], [dc, ds], [ddc, dds]])
}

/// Add the cosine product before the sine product, even at a tile boundary.
fn include<P: Scalar>(
    sum: Enclosure<P>,
    [c, s]: Pair<P>,
    [cosine, sine]: Pair<P>,
    ctx: &ArithmeticContext,
) -> Option<Enclosure<P>> {
    sum.add(c.mul(cosine, ctx).ok()?, ctx)
        .ok()?
        .add(s.mul(sine, ctx).ok()?, ctx)
        .ok()
}

/// Check the actual directed binary images against the retained closed support.
fn covers<P: Scalar>(
    support: &NamedPointSupport,
    argument: Enclosure<P>,
    b: &mut Budget,
) -> Result<bool, LoanError> {
    let NamedPointSupport::DeclaredInterval {
        lower,
        upper,
        lower_closed: true,
        upper_closed: true,
    } = support
    else {
        return Err(LoanError::TargetMismatch);
    };
    let left = export::exact(argument.lower(), b)?;
    let right = export::exact(argument.upper(), b)?;
    Ok(
        lower.compare(&left, b)? != Ordering::Greater
            && upper.compare(&right, b)? != Ordering::Less,
    )
}

/// Borrow the qualified pair in a single cell. The published member seals all
/// roles to one table and the joint operation orders sine before cosine.
fn pair<P: Scalar + 'static>(
    pin: &GeneralBundlePin,
    row: usize,
    phase: Enclosure<P>,
    b: &mut Budget,
) -> Result<Option<Pair<P>>, LoanError> {
    charge(b, 3)?;
    let owner = &pin.record.bundle;
    let bundle = owner.payload.get().ok_or(LoanError::WrongLoan)?;
    if owner.sincos.get().is_none() || bundle.channels.len() != 10 {
        return Err(LoanError::TargetMismatch);
    }
    let cell = u32::try_from(row).map_err(|_| LoanError::CountOverflow)?;
    let read = |ordinal, role, function, b: &mut Budget| {
        charge(b, 3)?;
        let ManagedSymbol::Quantity(symbol) = bundle
            .declaration
            .original()
            .get(ordinal)
            .ok_or(LoanError::TargetMismatch)?
        else {
            return Err(LoanError::TargetMismatch);
        };
        let target = symbol
            .named_point_target()
            .ok_or(LoanError::TargetMismatch)?;
        if target.role() != role
            || target.endpoint_literal(cell, 0).map(|(_, builtin)| builtin) != Some(function)
        {
            return Err(LoanError::TargetMismatch);
        }
        let support = target
            .support_at(cell, 0)
            .ok_or(LoanError::TargetMismatch)?;
        if !covers(support, phase, b)? {
            return Err(LoanError::TargetMismatch);
        }
        match bundle.read_component::<P>(ordinal, row, 0) {
            Ok(value) => Ok(Some(value)),
            Err(LoanError::CoverageMismatch) => Ok(None),
            Err(error) => Err(error),
        }
    };
    let range = |base: usize, function, b: &mut Budget| {
        let lower = read(base + 3, NamedPointRole::Lower, function, b)?;
        let upper = read(base + 4, NamedPointRole::Upper, function, b)?;
        Ok::<_, LoanError>(
            lower
                .zip(upper)
                .and_then(|(l, u)| Enclosure::new(l, u).ok()),
        )
    };
    let sine = range(0, TrigBuiltin::Sine, b)?;
    let cosine = range(5, TrigBuiltin::Cosine, b)?;
    Ok(cosine.zip(sine).map(Into::into))
}

/// Seven interval readings per original mode in its sealed order.
#[derive(Debug)]
struct Mode<P: Scalar> {
    /// Frequency used by the phase and both rotations.
    frequency: Enclosure<P>,
    /// Original and first two derivative rows.
    rows: [Pair<P>; 3],
}

/// One scoped import of an authenticated root. The exact input inventory
/// remains borrowed throughout this traversal.
struct Prelude<P: Scalar> {
    /// Time origin and the two independent constant readings.
    fixed: [Enclosure<P>; 3],
    /// In original order, with no frequency grouping.
    modes: Vec<Mode<P>>,
}

impl<P: Scalar> Prelude<P> {
    /// Include acquisition and disposal before reserving the mode vector.
    fn prepare(
        values: &[Interval],
        ctx: &ArithmeticContext,
        b: &mut Budget,
    ) -> Result<Option<Self>, LoanError> {
        let [epoch, offset, level, tail @ ..] = values else {
            return Err(LoanError::LayoutMismatch);
        };
        let (modes, remainder) = tail.as_chunks::<3>();
        if !remainder.is_empty() {
            return Err(LoanError::LayoutMismatch);
        }
        charge(b, 5)?;
        let Some(t0) = bounds(epoch, ctx, b)? else {
            return Ok(None);
        };
        let Some(c0) = bounds(offset, ctx, b)? else {
            return Ok(None);
        };
        let Some(h) = bounds(level, ctx, b)? else {
            return Ok(None);
        };
        let mut prepared = crate::loan::vector(modes.len())?;
        for [frequency, cosine, sine] in modes {
            charge(b, 7)?;
            let Some(a) = bounds::<P>(frequency, ctx, b)? else {
                return Ok(None);
            };
            let Some(rows) = bounds::<P>(cosine, ctx, b)?
                .zip(bounds(sine, ctx, b)?)
                .and_then(|pair| derivatives(a, pair.into(), ctx))
            else {
                return Ok(None);
            };
            prepared.push(Mode { frequency: a, rows });
        }
        Ok(Some(Self {
            fixed: [t0, c0, h],
            modes: prepared,
        }))
    }
}

/// Reserve fixed root slots and every possible coefficient vector together.
fn backing<P: Scalar>(roots: usize, modes: usize) -> Result<u64, LoanError> {
    modes
        .checked_mul(size_of::<Mode<P>>())
        .and_then(|bytes| bytes.checked_add(size_of::<OnceCell<Option<Prelude<P>>>>()))
        .and_then(|row| row.checked_mul(roots))
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or(LoanError::ByteOverflow)
}

/// Authenticate the requested reductions and reserve cleanup on every exit.
fn prepay(modes: usize, count: usize, b: &mut Budget) -> Result<(), LoanError> {
    let tariff = modes
        .checked_mul(12)
        .and_then(|n| n.checked_add(16))
        .and_then(|n| n.checked_mul(count))
        .ok_or(LoanError::CountOverflow)?;
    charge(b, tariff)
}

/// One ordered sequence of borrowed funded publications.
struct Tiles<'a> {
    /// Closed interval results in hull and face order.
    pins: &'a [&'a GeneralBundlePin],
    /// Positive maximum cells per application.
    capacity: usize,
    /// The next tile belongs to the current synchronous request.
    cursor: Cell<usize>,
    /// Native arithmetic environment shared across the reduction.
    ctx: ArithmeticContext,
}

impl Tiles<'_> {
    /// Pay the whole ready row before reading the initial term.
    fn signs<P: Scalar + 'static>(
        &self,
        root: &OnceCell<Option<Prelude<P>>>,
        values: &[Interval],
        time: &Interval,
        order: u8,
        count: usize,
        b: &mut Budget,
    ) -> Result<Option<[i8; 3]>, LoanError> {
        if count == 0 || self.capacity == 0 {
            return Err(LoanError::LayoutMismatch);
        }
        let first = self.cursor.get();
        let tiles = (values.len().saturating_sub(3) / 3).div_ceil(self.capacity);
        self.cursor
            .set(first.checked_add(tiles).ok_or(LoanError::CountOverflow)?);
        if root.get().is_none() {
            root.set(Prelude::prepare(values, &self.ctx, b)?)
                .map_err(|_| LoanError::WrongLoan)?;
        }
        let Some(Prelude {
            fixed: [epoch, offset, level],
            modes,
        }) = root.get().and_then(Option::as_ref)
        else {
            return Ok(None);
        };
        let start = usize::from(order);
        let end = start.checked_add(count).ok_or(LoanError::CountOverflow)?;
        if end > 3 {
            return Err(LoanError::LayoutMismatch);
        }
        b.with_work_phase(crate::loan::FAMILY, "isolation mode reduction", |b| {
            prepay(modes.len(), count, b)
        })?;
        let ctx = &self.ctx;
        let zero = Enclosure::new(P::ZERO, P::ZERO).map_err(|_| LoanError::LayoutMismatch)?;
        let mut sums = [zero; 3];
        let Some(delta) = bounds::<P>(time, ctx, b)?.and_then(|t| t.sub(*epoch, ctx).ok()) else {
            return Ok(None);
        };
        if start == 0 {
            let Ok(initial) = offset.sub(*level, ctx) else {
                return Ok(None);
            };
            sums[0] = initial;
        }
        for (offset, tile) in modes.chunks(self.capacity).enumerate() {
            charge(b, 1)?;
            let Some(pin) = self.pins.get(first + offset) else {
                return Ok(None);
            };
            let payload = pin
                .record
                .bundle
                .payload
                .get()
                .ok_or(LoanError::WrongLoan)?;
            let output = payload.channels.first().ok_or(LoanError::LayoutMismatch)?;
            if output.extent.rows() != tile.len() || output.extent.columns() != 1 {
                return Err(LoanError::LayoutMismatch);
            }
            for (row, mode) in tile.iter().enumerate() {
                let Ok(phase) = mode.frequency.mul(delta, ctx) else {
                    return Ok(None);
                };
                let Some(images) = pair(pin, row, phase, b)? else {
                    return Ok(None);
                };
                let coefficients = &mode.rows;
                for (sum, &terms) in sums.iter_mut().zip(&coefficients[start..end]) {
                    let Some(next) = include(*sum, terms, images, ctx) else {
                        return Ok(None);
                    };
                    *sum = next;
                }
            }
        }
        Ok(Some(sums.map(|sum| {
            if sum.lower().get() > P::ZERO {
                1
            } else if sum.upper().get() < P::ZERO {
                -1
            } else {
                0
            }
        })))
    }
}

/// Independent scalar controls registered by the covering owner.
#[cfg(test)]
pub(super) fn check_rows<P: Scalar + 'static>() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::Rational;
    let mut b = Budget::new(nrz_bindings::Limits::default())?;
    let ctx = ArithmeticContext::new()?;
    let point = |n, b: &mut Budget| {
        let r = Rational::from_ratio(n, 1, b)?;
        let interval = Interval::singleton(&r, b)?;
        bounds::<P>(&interval, &ctx, b)?.ok_or(LoanError::LayoutMismatch)
    };
    let zero = point(0, &mut b)?;
    let one = point(1, &mut b)?;
    let minus = point(-2, &mut b)?;
    let pair = [point(3, &mut b)?, point(5, &mut b)?];
    let images = [one, zero];
    let rows = derivatives(minus, pair, &ctx).ok_or(LoanError::LayoutMismatch)?;
    for (row, result) in rows.into_iter().zip([3, -10, -12]) {
        let sum = include(zero, row, images, &ctx).ok_or(LoanError::LayoutMismatch)?;
        let expected = Rational::from_ratio(result, 1, &mut b)?;
        assert!(
            !export::exact(sum.lower(), &mut b)?
                .compare(&expected, &mut b)?
                .is_gt()
        );
        assert!(
            !export::exact(sum.upper(), &mut b)?
                .compare(&expected, &mut b)?
                .is_lt()
        );
    }
    let twins = include(zero, pair, images, &ctx).ok_or(LoanError::LayoutMismatch)?;
    let opposite = pair.map(Enclosure::negated);
    assert!(
        include(twins, opposite, images, &ctx)
            .ok_or(LoanError::LayoutMismatch)?
            .contains(zero.lower())
    );
    for rate in [
        zero,
        Enclosure::new(minus.lower().get(), one.upper().get())?,
    ] {
        let rotated = derivatives(rate, pair, &ctx).ok_or(LoanError::LayoutMismatch)?;
        assert!(
            rotated[1]
                .iter()
                .chain(&rotated[2])
                .all(|x| x.contains(zero.lower()))
        );
    }
    let closed = NamedPointSupport::DeclaredInterval {
        lower: Rational::zero(),
        upper: Rational::one(),
        lower_closed: true,
        upper_closed: true,
    };
    assert!(covers(&closed, one, &mut b)?);
    assert!(!covers(&closed, minus, &mut b)?);
    assert!(covers(&NamedPointSupport::Singleton, one, &mut b).is_err());
    check_admission::<P>()
}

/// Exercise a constant, an absent tile and both independent resource boundaries.
#[cfg(test)]
fn check_admission<P: Scalar + 'static>() -> Result<(), Box<dyn std::error::Error>> {
    use nrz_bindings::{Limits, Rational};
    let mut b = Budget::new(Limits::default())?;
    let ctx = ArithmeticContext::new()?;
    let empty = Interval::singleton(&Rational::zero(), &mut b)?;
    let unit = Interval::singleton(&Rational::one(), &mut b)?;
    let tiles = Tiles {
        pins: &[],
        capacity: 1,
        cursor: Cell::new(0),
        ctx,
    };
    let constant = [empty.clone(), unit.clone(), empty.clone()];
    let root = OnceCell::new();
    assert_eq!(
        tiles.signs::<P>(&root, &constant, &empty, 0, 3, &mut b)?,
        Some([1, 0, 0])
    );
    assert_eq!(
        tiles.signs::<P>(&root, &constant, &unit, 1, 2, &mut b)?,
        Some([0; 3])
    );
    let two = [
        empty.clone(),
        unit.clone(),
        empty.clone(),
        unit.clone(),
        empty.clone(),
        unit.clone(),
        unit.clone(),
        empty.clone(),
        unit.clone(),
    ];
    let unfunded = OnceCell::new();
    assert!(
        tiles
            .signs::<P>(&unfunded, &two, &unit, 0, 2, &mut b)?
            .is_none()
    );
    assert_eq!(tiles.cursor.get(), 2);
    let bytes = backing::<P>(1, 2)?;
    for used in [bytes, bytes - 1] {
        let mut ledger = Budget::new(Limits {
            staged_payload_bytes: used,
            ..Limits::default()
        })?;
        let trial = ledger.with_retained_payload(bytes, Location::new("coefficient peak"), |_| {
            Ok::<_, LoanError>(())
        });
        assert_eq!(trial.is_ok(), used == bytes);
    }
    let prefix = 17;
    let total = prefix + 2 * (16 + 12 * 2);
    for work in [total, total - 1] {
        let mut budget = Budget::new(Limits {
            work,
            ..Limits::default()
        })?;
        charge(&mut budget, usize::try_from(prefix)?)?;
        let result = prepay(2, 2, &mut budget);
        if work == total {
            result?;
            assert_eq!(budget.usage().work, total);
        } else {
            assert!(matches!(result, Err(LoanError::Budget(_))));
            assert_eq!(budget.usage().work, prefix);
        }
    }
    Ok(())
}

impl ExecutionAccount {
    /// Screen an ordered traversal with funded joint sine/cosine publications.
    /// Each time region consumes consecutive tiles of at most the requested
    /// capacity. The caller retains every borrowed pin through the visit.
    /// Exact replay alone supplies the portable claims.
    ///
    /// # Errors
    /// Refuses foreign pins, changed targets and resource failures. A numerical
    /// absence leaves the corresponding region open to further subdivision.
    pub fn advance_isolation<P: Scalar + 'static>(
        &mut self,
        owner: &mut PhysicalIsolationContinuation<'_>,
        visits: usize,
        capacity: usize,
        evidence: usize,
        pins: &[&GeneralBundlePin],
    ) -> Result<Option<AdmissionError>, LoanError> {
        charge(&mut self.ledger, 1)?;
        if capacity == 0 {
            return Err(LoanError::LayoutMismatch);
        }
        // The evidence ceiling covers the borrowed auxiliary inventory.
        // Each live loan retains its own original bytes and cleanup entitlement.
        let mut available = evidence;
        for pin in pins {
            pin.historical_reader(self)?;
            let bundle = pin
                .record
                .bundle
                .payload
                .get()
                .ok_or(LoanError::WrongLoan)?;
            let channel = bundle.channels.first().ok_or(LoanError::LayoutMismatch)?;
            let rows = channel.extent.rows();
            if rows == 0 || rows > capacity || channel.extent.columns() != 1 {
                return Err(LoanError::LayoutMismatch);
            }
            // One publication, at most one funded law per row and every
            // direct retained input. These edges coexist for the whole call.
            let edges = rows
                .checked_add(1)
                .and_then(|n| n.checked_add(bundle.external.len()))
                .ok_or(LoanError::CountOverflow)?;
            available = available
                .checked_sub(edges)
                .ok_or(LoanError::LayoutMismatch)?;
        }
        let tiles = Tiles {
            pins,
            capacity,
            cursor: Cell::new(0),
            ctx: ArithmeticContext::new().map_err(|_| LoanError::LayoutMismatch)?,
        };
        let (cells, modes) = owner.reduction_shape();
        let bytes = backing::<P>(cells, modes)?;
        self.ledger.with_retained_payload(
            bytes,
            Location::new("isolation coefficients"),
            |ledger| {
                charge(
                    ledger,
                    cells.checked_add(2).ok_or(LoanError::CountOverflow)?,
                )?;
                let mut roots = crate::loan::vector(cells)?;
                roots.resize_with(cells, OnceCell::new);
                let failure = Cell::new(None);
                let result = owner.advance_screened(
                    visits,
                    ledger,
                    |scope, time, (cell, order, count), b| match tiles.signs::<P>(
                        &roots[cell],
                        scope,
                        time,
                        order,
                        count,
                        b,
                    ) {
                        Ok(signs) => Ok(signs),
                        Err(LoanError::Budget(fault)) => Err(fault),
                        Err(error) => {
                            failure.set(Some(error));
                            Err(Fault::invalid(
                                InvalidCode::EndpointMismatch,
                                Location::new("isolation interval application"),
                            ))
                        }
                    },
                );
                if let Some(error) = failure.into_inner() {
                    return Err(error);
                }
                result.map_err(|error| match error {
                    AdmissionError::Algebra(fault) => LoanError::Budget(fault),
                    _ => LoanError::LayoutMismatch,
                })
            },
        )
    }
}
