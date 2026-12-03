// SPDX-License-Identifier: AGPL-3.0-only
//! Complete residual operations retain buffers and prior ledger spend at every boundary.

use crate::testing::common::{TestResult, default_budget};
use crate::testing::series_residual::{Fixture, Term, binary, member, rational};
use nrz_cas::limits::{Budget, BudgetKind};
use nrz_cas::syntax::Operator;
use nrz_cas::{Exhaustion, FaultKind, InvalidCode, Location};

/// Independent resource ceilings include solving dimensions and exponent preflight.
const KINDS: [BudgetKind; 18] = [
    BudgetKind::Work,
    BudgetKind::StagedPayloadBytes,
    BudgetKind::PayloadBytes,
    BudgetKind::WitnessBytes,
    BudgetKind::OutputBytes,
    BudgetKind::Depth,
    BudgetKind::ArithmeticSteps,
    BudgetKind::ConditionSteps,
    BudgetKind::ComponentBits,
    BudgetKind::JetOrder,
    BudgetKind::JetEntries,
    BudgetKind::ProofNodes,
    BudgetKind::ReplayWork,
    BudgetKind::IntermediateBits,
    BudgetKind::SolveIdentities,
    BudgetKind::LinearPivots,
    BudgetKind::MatrixEntries,
    BudgetKind::IntegerExponent,
];

/// Every attempt fixes the graph setup, allocation order, retained buffers and unrelated ceilings.
#[expect(
    clippy::too_many_lines,
    reason = "each complete attempt fixes setup, lifetime and rollback in one place"
)]
fn attempt(
    mode: usize,
    reversed: bool,
    dimension: BudgetKind,
    amount: u64,
) -> TestResult<(bool, u64)> {
    let mut limits = crate::testing::half_pi_limits::ceiling(dimension, amount);
    match dimension {
        BudgetKind::JetOrder => limits.jet_order = amount,
        BudgetKind::JetEntries => limits.jet_entries = amount,
        BudgetKind::SolveIdentities => limits.solve_identities = amount,
        BudgetKind::LinearPivots => limits.linear_pivots = amount,
        BudgetKind::MatrixEntries => limits.matrix_entries = amount,
        BudgetKind::IntegerExponent => limits.integer_exponent = amount,
        _ => {}
    }
    if matches!(
        dimension,
        BudgetKind::ComponentBits | BudgetKind::IntermediateBits
    ) && amount == 0
    {
        assert_eq!(
            Budget::new(limits).expect_err("zero bit ceiling").kind,
            FaultKind::Invalid(InvalidCode::Policy)
        );
        return Ok((false, 0));
    }
    let mut f = Fixture::new(&["1", "0"], "0", reversed, false)?;
    let subject = f.compose()?;
    let term = binary(
        Operator::Sub,
        Term::Power(Box::new(Term::Y(0)), 2),
        Term::Q(if mode == 2 { "2" } else { "1" }),
    );
    let (expression, rows) = f.term(&term, 2)?;
    let solving = if mode == 2 {
        f.linear(&[rational("-1")?, rational("0")?])?
    } else {
        member()
    };
    let source_bytes = f.cas.export_witness(&subject, &mut default_budget()?)?;
    let mut retained = 2 * u64::try_from(source_bytes.len())? + 113;
    let saved = if mode >= 3 {
        Some(f.cas.check_evaluated_residual(
            &subject,
            &expression,
            &f.y,
            &rows,
            if mode == 5 { None } else { Some(&solving) },
            &mut default_budget()?,
        )?)
    } else {
        None
    };
    let mut receiver = Fixture::new(&["1", "0"], "0", !reversed, false)?;
    let (expected_residual, expected_solve) =
        receiver.expectations(&term, &[rational("0")?, rational("0")?], 0)?;
    let mut bytes = Vec::new();
    if let Some((residual, solve)) = &saved {
        let witness = if mode == 5 {
            residual
        } else {
            solve.as_ref().ok_or("saved Member")?
        };
        bytes = f.cas.export_witness(witness, &mut default_budget()?)?;
        retained += u64::try_from(
            bytes.len()
                + residual.exported_byte_len()
                + solve
                    .as_ref()
                    .map_or(0, nrz_cas::proof::VerifiedWitness::exported_byte_len),
        )?;
    }
    let before = if mode >= 5 {
        receiver.cas.canonical_snapshot(&mut default_budget()?)?
    } else {
        f.cas.canonical_snapshot(&mut default_budget()?)?
    };
    let export_witness = saved.as_ref().and_then(|(_, solve)| solve.as_ref());
    let mut budget = Budget::new(limits)?;
    budget.work(37, Location::new("residual prior spend"))?;
    let result = budget.with_retained_payload(
        retained,
        Location::new("residual caller buffers"),
        |budget| match mode {
            0..=3 => f
                .cas
                .check_evaluated_residual(
                    &subject,
                    &expression,
                    &f.y,
                    &rows,
                    if mode == 0 { None } else { Some(&solving) },
                    budget,
                )
                .map(|_| ()),
            4 => f
                .cas
                .export_witness(
                    export_witness.ok_or_else(|| {
                        nrz_cas::Fault::invalid(
                            nrz_cas::InvalidCode::Rule,
                            Location::new("missing fixture witness"),
                        )
                    })?,
                    budget,
                )
                .map(|_| ()),
            5 => receiver
                .cas
                .replay(&bytes, &expected_residual, budget)
                .map(|_| ()),
            _ => receiver
                .cas
                .replay_evaluated_residual(&bytes, &expected_residual, &expected_solve, budget)
                .map(|_| ()),
        },
    );
    if let Err(fault) = &result {
        let needed = if dimension == BudgetKind::StagedPayloadBytes {
            match mode {
                2 => 58_668,
                4 => 2088,
                5 | 6 => 58_006,
                _ => 55_836,
            }
        } else {
            amount + 1
        };
        assert_eq!(
            fault.kind,
            FaultKind::Exhausted {
                reason: if matches!(
                    dimension,
                    BudgetKind::ComponentBits | BudgetKind::IntermediateBits
                ) {
                    Exhaustion::ArithmeticRange
                } else {
                    Exhaustion::Limit
                },
                budget: dimension,
                limit: needed - 1,
                needed,
            },
            "{mode} {dimension:?} {amount}"
        );
        let after = if mode >= 5 {
            receiver.cas.canonical_snapshot(&mut default_budget()?)?
        } else {
            f.cas.canonical_snapshot(&mut default_budget()?)?
        };
        assert_eq!(before, after);
        assert_eq!(
            source_bytes,
            f.cas.export_witness(&subject, &mut default_budget()?)?
        );
        assert!(f.cas.expression(&f.y, &mut default_budget()?).is_ok());
    }
    Ok((result.is_ok(), budget.usage().work))
}

/// Measured complete-operation minima, in KINDS order. Work includes the prior 37 units.
const CEILINGS: [[[u64; 18]; 7]; 2] = [
    [
        [
            184_996, 80_257, 14_411, 1_931, 3_641, 3, 783, 2, 1, 1, 30, 2, 0, 2, 0, 0, 0, 2,
        ],
        [
            322_091, 80_321, 15_942, 2_088, 3_641, 3, 1_135, 4, 1, 1, 30, 3, 0, 2, 1, 0, 0, 2,
        ],
        [
            346_388, 82_876, 17_704, 2_311, 3_644, 3, 1_502, 4, 2, 1, 30, 3, 0, 3, 1, 1, 2, 2,
        ],
        [
            321_923, 86_684, 533, 2_088, 5_240, 3, 1_135, 4, 1, 1, 30, 3, 0, 2, 1, 0, 0, 2,
        ],
        [
            2_125, 10_544, 0, 2_088, 2_088, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0,
        ],
        [
            355_171, 67_309, 14_812, 1_931, 3_641, 3, 1_878, 3, 1, 1, 64, 2, 355_134, 2, 0, 0, 0, 2,
        ],
        [
            733_621, 69_554, 15_942, 2_088, 3_641, 3, 2_563, 5, 1, 1, 64, 3, 733_584, 2, 1, 0, 0, 2,
        ],
    ],
    [
        [
            184_996, 80_257, 14_411, 1_931, 3_641, 3, 783, 2, 1, 1, 30, 2, 0, 2, 0, 0, 0, 2,
        ],
        [
            322_091, 80_321, 15_942, 2_088, 3_641, 3, 1_135, 4, 1, 1, 30, 3, 0, 2, 1, 0, 0, 2,
        ],
        [
            346_388, 82_876, 17_704, 2_311, 3_644, 3, 1_502, 4, 2, 1, 30, 3, 0, 3, 1, 1, 2, 2,
        ],
        [
            321_923, 86_684, 533, 2_088, 5_240, 3, 1_135, 4, 1, 1, 30, 3, 0, 2, 1, 0, 0, 2,
        ],
        [
            2_125, 10_544, 0, 2_088, 2_088, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0,
        ],
        [
            355_171, 67_309, 14_812, 1_931, 3_641, 3, 1_878, 3, 1, 1, 64, 2, 355_134, 2, 0, 0, 0, 2,
        ],
        [
            733_621, 69_554, 15_942, 2_088, 3_641, 3, 2_563, 5, 1, 1, 64, 3, 733_584, 2, 1, 0, 0, 2,
        ],
    ],
];

/// Work consumed when the corresponding ceiling is one less, including the prior spend.
const PREFIXES: [[[u64; 18]; 7]; 2] = [
    [
        [
            184_992, 47_178, 59_741, 184_992, 59_028, 296, 159_495, 56_222, 0, 293, 55_997, 59_747,
            0, 47_904, 0, 0, 0, 295,
        ],
        [
            322_087, 47_242, 191_876, 322_087, 59_092, 296, 300_890, 191_524, 0, 293, 56_061,
            191_882, 0, 47_968, 190_995, 0, 0, 295,
        ],
        [
            346_384, 337_594, 208_795, 346_384, 59_525, 296, 334_939, 208_351, 297, 293, 56_490,
            208_801, 0, 55_143, 199_115, 201_699, 193_121, 295,
        ],
        [
            321_919, 47_104, 1_836, 321_919, 58_954, 296, 300_722, 191_368, 0, 293, 55_923, 59_661,
            0, 47_830, 190_839, 0, 0, 295,
        ],
        [37, 37, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [
            355_072, 210_701, 223_264, 874, 222_551, 140, 329_567, 219_745, 0, 137, 219_520, 886,
            355_072, 87_914, 0, 0, 0, 139,
        ],
        [
            733_617, 217_047, 369_959, 835, 228_897, 41, 721_499, 369_607, 0, 38, 225_866, 847,
            733_617, 93_710, 369_078, 0, 0, 40,
        ],
    ],
    [
        [
            184_992, 47_178, 59_741, 184_992, 59_028, 296, 159_495, 56_222, 0, 293, 55_997, 59_747,
            0, 47_904, 0, 0, 0, 295,
        ],
        [
            322_087, 47_242, 191_876, 322_087, 59_092, 296, 300_890, 191_524, 0, 293, 56_061,
            191_882, 0, 47_968, 190_995, 0, 0, 295,
        ],
        [
            346_384, 337_594, 208_795, 346_384, 59_525, 296, 334_939, 208_351, 297, 293, 56_490,
            208_801, 0, 55_143, 199_115, 201_699, 193_121, 295,
        ],
        [
            321_919, 47_104, 1_836, 321_919, 58_954, 296, 300_722, 191_368, 0, 293, 55_923, 59_661,
            0, 47_830, 190_839, 0, 0, 295,
        ],
        [37, 37, 0, 37, 37, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        [
            355_072, 210_701, 223_264, 874, 222_551, 140, 329_567, 219_745, 0, 137, 219_520, 886,
            355_072, 87_914, 0, 0, 0, 139,
        ],
        [
            733_617, 217_047, 369_959, 835, 228_897, 41, 721_499, 369_607, 0, 38, 225_866, 847,
            733_617, 93_710, 369_078, 0, 0, 40,
        ],
    ],
];

/// Construction, Member, contradiction, retained hit, export, fresh and paired replay boundaries.
/// ´test:integration:residual-resource-measurements´
#[test]
fn residual_resource_measurements() -> TestResult {
    for reversed in [false, true] {
        for (mode, ceilings) in CEILINGS[usize::from(reversed)].iter().enumerate() {
            for (index, kind) in KINDS.into_iter().enumerate() {
                let ceiling = ceilings[index];
                assert!(
                    attempt(mode, reversed, kind, ceiling)?.0,
                    "mode {mode} {kind:?}"
                );
                if ceiling > 0 {
                    assert_eq!(
                        attempt(mode, reversed, kind, ceiling - 1)?,
                        (false, PREFIXES[usize::from(reversed)][mode][index]),
                        "mode {mode} {kind:?}"
                    );
                }
            }
        }
    }
    Ok(())
}

/// Growth varies exactly one original syntax dimension, keeping unrelated ceilings fixed.
fn growth(kind: usize, level: usize, reversed: bool, work: u64) -> TestResult<(bool, u64, u64)> {
    let n = if kind == 0 { level + 1 } else { 5 };
    let mut f = Fixture::new(&vec!["1"; n], "0", reversed, false)?;
    let subject = f.compose()?;
    let mut term = Term::Y(if kind == 1 { u32::try_from(level)? } else { 0 });
    if kind == 2 {
        for _ in 0..level {
            term = binary(Operator::Add, term, Term::Y(0));
        }
    }
    if kind == 3 {
        term = Term::Power(Box::new(term), u32::try_from(level)?);
    }
    let order = n - if kind == 1 { level } else { 0 };
    let (expression, rows) = f.term(&term, order)?;
    let before = f.cas.canonical_snapshot(&mut default_budget()?)?;
    let old_bytes = f.cas.export_witness(&subject, &mut default_budget()?)?;
    let mut budget = Budget::new(nrz_cas::limits::Limits {
        work,
        ..nrz_cas::limits::Limits::default()
    })?;
    let result =
        f.cas
            .check_evaluated_residual(&subject, &expression, &f.y, &rows, None, &mut budget);
    if let Err(fault) = &result {
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Work,
                ..
            }
        ));
        assert_eq!(before, f.cas.canonical_snapshot(&mut default_budget()?)?);
        assert_eq!(
            old_bytes,
            f.cas.export_witness(&subject, &mut default_budget()?)?
        );
        assert!(f.cas.expression(&f.y, &mut default_budget()?).is_ok());
    }
    Ok((
        result.is_ok(),
        budget.usage().work,
        budget.usage().jet_entries,
    ))
}

/// Original order, derivative depth, repeated occurrences and exponent each change complete costs.
/// ´test:integration:residual-resource-growth´
#[test]
fn residual_resource_growth() -> TestResult {
    let measured = [
        [
            [(91_075, 5), (140_377, 10), (239_194, 15), (409_193, 20)],
            [(669_838, 25), (693_147, 32), (696_314, 33), (690_730, 28)],
            [(669_838, 25), (710_288, 50), (745_887, 75), (781_567, 100)],
            [(691_924, 35), (715_753, 45), (760_536, 55), (789_113, 65)],
        ],
        [
            [(91_075, 5), (140_377, 10), (239_194, 15), (409_193, 20)],
            [(669_838, 25), (693_147, 32), (696_314, 33), (690_730, 28)],
            [(669_838, 25), (710_288, 50), (745_887, 75), (781_567, 100)],
            [(691_924, 35), (715_753, 45), (760_536, 55), (789_113, 65)],
        ],
    ];
    for reversed in [false, true] {
        for (kind, row) in measured[usize::from(reversed)].into_iter().enumerate() {
            for (level, (work, entries)) in row.into_iter().enumerate() {
                assert_eq!(growth(kind, level, reversed, work)?, (true, work, entries));
                assert!(!growth(kind, level, reversed, work - 1)?.0);
            }
        }
    }
    Ok(())
}
