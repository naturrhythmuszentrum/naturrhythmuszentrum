// SPDX-License-Identifier: AGPL-3.0-only
//! Physical endpoint ownership.
use super::*;
use nrz_cas::enclosure::sinusoid_isolation::Face;

/// ´test:unit:sinusoid-isolation-positions´
#[test]
fn sinusoid_isolation_positions() -> Result<(), AdmissionError> {
    let mut budget = Budget::new(crate::Limits::default())?;
    let face = Face {
        a: Rational::zero(),
        b: Rational::one(),
    };
    let mut window = Window {
        lower: face.clone(),
        upper: face,
        owned: [true, true],
    };
    validate_window(&window, &mut budget)?;
    window.owned[1] = false;
    assert!(validate_window(&window, &mut budget).is_err());
    window.upper.a = Rational::one();
    validate_window(&window, &mut budget)?;
    window.upper.b = Rational::zero();
    assert!(validate_window(&window, &mut budget).is_err());
    window.lower.a = Rational::zero();
    window.lower.b = Rational::zero();
    window.upper.a = Rational::zero();
    window.upper.b = Rational::from_ratio(2, 1, &mut budget)?;
    validate_window(&window, &mut budget)?;
    window.lower.b = Rational::one();
    window.upper.b = Rational::zero();
    window.upper.a = Rational::from_ratio(4, 1, &mut budget)?;
    window.owned = [true, true];
    validate_window(&window, &mut budget)?;
    window.upper.a = Rational::from_ratio(3, 1, &mut budget)?;
    assert!(validate_window(&window, &mut budget).is_err());
    let mut cell = Cell {
        bounds: Vec::new(),
        point: None,
    };
    assert!(validate_witness(&cell, Quantifier::Existential).is_err());
    cell.point = Some(Vec::new());
    validate_witness(&cell, Quantifier::Existential)?;
    assert!(validate_witness(&cell, Quantifier::PerFibre).is_err());
    cell.point = Some(vec![Rational::one()]);
    assert!(validate_witness(&cell, Quantifier::Existential).is_err());
    let domain = Interval::new(Rational::zero(), Rational::one(), &mut budget)?;
    validate_member(&domain, &Rational::zero(), &mut budget)?;
    validate_member(&domain, &Rational::one(), &mut budget)?;
    let outside = Rational::from_ratio(4, 3, &mut budget)?;
    assert!(validate_member(&domain, &outside, &mut budget).is_err());
    assert!(Interval::new(Rational::one(), Rational::zero(), &mut budget).is_err());
    Ok(())
}
