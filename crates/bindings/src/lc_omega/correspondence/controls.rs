// SPDX-License-Identifier: AGPL-3.0-only
//! Private sealing controls exercise failures unavailable through the public constructor.
use super::*;

#[test]
fn prepaid_overlap_rejects_an_outside_entry_without_spending() -> Result<()> {
    let mut budget = Budget::new(nrz_cas::limits::Limits::default())?;
    let error = LcOmegaCorrespondence::with_prepaid_overlap::<(), AdmissionError>(
        &mut budget,
        0,
        0,
        0,
        |_| Ok(()),
    )
    .expect_err("prepaid overlap must refuse");
    assert!(matches!(
        error,
        AdmissionError::Algebra(nrz_cas::Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::Reference),
            ..
        })
    ));
    assert_eq!(budget.usage().work, 0);
    Ok(())
}

/// Bind a source map only to the original sealed declaration and all its conditions.
pub(in crate::lc_omega) fn source_map(
    declaration: &LcOmegaDeclarationToken,
    budget: &mut Budget,
) -> std::result::Result<(), Box<dyn std::error::Error>> {
    let owner = LcOmegaCorrespondence::construct(declaration, budget)?;
    let original = owner.receipt.request(&owner.cas, budget)?.clone();
    let request = lc_source_substitution::Request {
        root: original.clone(),
        context: original.context.clone(),
        sources: original.inputs.clone(),
        constraints: original.constraints.clone(),
        substitution: original.inputs.clone(),
        targets: original.targets,
        tag: lc_source_substitution::Tag::Box,
        revision: 1,
    };
    let receipt = owner.source_substitution(&request, budget)?;
    assert_eq!(receipt.request(&owner.cas, budget)?, &request);
    let mut changed = request.clone();
    changed.constraints.swap(0, 1);
    assert!(matches!(
        owner.source_substitution(&changed, budget),
        Err(AdmissionError::ValueMismatch)
    ));
    for sources in [
        original.inputs[..original.inputs.len() - 1].to_vec(),
        original.inputs.iter().rev().cloned().collect(),
        {
            let mut duplicated = original.inputs.clone();
            duplicated.push(original.inputs[0].clone());
            duplicated
        },
    ] {
        let mut changed = request.clone();
        changed.sources = sources;
        assert!(matches!(
            owner.source_substitution(&changed, budget),
            Err(AdmissionError::ValueMismatch)
        ));
    }
    Ok(())
}

/// Foreign owner authentication precedes the complete same-store expected-request comparison.
pub(in crate::lc_omega) fn identity(
    declaration: &LcOmegaDeclarationToken,
    budget: &mut Budget,
) -> std::result::Result<(), Box<dyn std::error::Error>> {
    // Owning-layer witness of the exact by-value -> outer-Rc move used by native join.
    // Only this control can retain the private inner Rc; no identity handle is exported.
    let owner = LcOmegaCorrespondence::construct(declaration, budget)?;
    let store = Rc::clone(&owner.cas);
    let moved = Rc::new(owner);
    let same_store_after_move = Rc::ptr_eq(&store, &moved.cas);
    let self_identity = moved.shares_allocation(&moved);
    assert!(same_store_after_move);
    assert!(self_identity);
    let independent = LcOmegaCorrespondence::construct(declaration, budget)?;
    let distinct_store = !moved.shares_allocation(&independent);
    assert!(distinct_store);
    let (cas, expected, _) = prepare(declaration, None, budget)?;
    let (_, _, foreign) = prepare(declaration, None, budget)?;
    let result = seal(cas, foreign, declaration, &expected, budget);
    assert!(matches!(
        result,
        Err(AdmissionError::Algebra(nrz_cas::Fault {
            kind: nrz_cas::FaultKind::Invalid(nrz_cas::InvalidCode::ForeignHandle),
            ..
        }))
    ));
    let (cas, mut expected, receipt) = prepare(declaration, None, budget)?;
    expected.constraints.swap(0, 3);
    assert!(matches!(
        seal(cas, receipt, declaration, &expected, budget),
        Err(AdmissionError::ValueMismatch)
    ));
    Ok(())
}

/// Inspect the actual receiving store policy without exporting any production store capability.
pub(in crate::lc_omega) fn policy(
    declaration: &LcOmegaDeclarationToken,
    expected: u64,
    budget: &mut Budget,
) -> std::result::Result<(), Box<dyn std::error::Error>> {
    let (cas, _) = translate(declaration, budget.limits().clone(), budget)?;
    assert_eq!(cas.limits().name_bytes, expected);
    Ok(())
}

/// Confirm publication before deliberately exhausting the typed seal's final prepaid edge.
pub(in crate::lc_omega) fn published_failure(
    declaration: &LcOmegaDeclarationToken,
    budget: &mut Budget,
) -> Result<LcOmegaCorrespondence> {
    let (cas, request, receipt) =
        budget.with_retained_payload(declaration.retained_bytes()?, AT, |budget| {
            prepare(declaration, None, budget)
        })?;
    let mut inspection = crate::exact::budget()?;
    assert!(receipt.request(&cas, &mut inspection).is_ok());
    assert_eq!(cas.counts().payload_bytes, 20_514 + 10_119 + 1170);
    seal(cas, receipt, declaration, &request, budget)
}

/// Compare separately derived phase tariffs; observations are assertions, never oracle inputs.
pub(in crate::lc_omega) fn source_tariffs(
    declaration: &LcOmegaDeclarationToken,
    budget: &mut Budget,
) -> Result<()> {
    let original = declaration.originals();
    let before = budget.usage().work;
    let policy = policy::receiving(original, budget.limits().clone(), budget)?;
    assert_eq!(
        budget.usage().work - before,
        2 + 30 + 33 + 187 + 2,
        "original policy inventory"
    );
    let mut cas = Cas::new(policy)?;
    let before = budget.usage().work;
    let translated = translation::build(original.question.relation().inputs(), budget)?;
    assert_eq!(
        budget.usage().work - before,
        398 + 1383 + 4160,
        "rational pool and draft assembly"
    );
    let before = budget.usage().work;
    let expected = translated.admit(&mut cas, original.positions, budget)?;
    assert_eq!(
        budget.usage().work - before,
        // Five vertex kinds enter this fresh receiving store.
        44_827 + 128 + 70 + 80 + 5 + 80 + 5,
        "batch admission and expected request"
    );
    let before = budget.usage().work;
    let receipt = cas.construct_lc_root(&expected, budget)?;
    assert_eq!(
        budget.usage().work - before,
        259_400 + 2 + 1 + 2 + 3 + 1 + 1,
        "registered construction"
    );
    let before = budget.usage().work;
    let _sealed = seal(cas, receipt, declaration, &expected, budget)?;
    assert_eq!(budget.usage().work - before, 32, "typed seal and freeze");
    Ok(())
}

/// Defensive internal injection: public callers cannot replace the sealed receipt.
pub(in crate::lc_omega) fn foreign_join_receipt(
    checked: &mut LcOmegaCorrespondence,
    foreign: &mut LcOmegaCorrespondence,
    expected: &LcOmegaDeclarationToken,
    budget: &mut Budget,
) -> Result<()> {
    let owner = &raw const *checked.cas;
    std::mem::swap(&mut checked.receipt, &mut foreign.receipt);
    let result = checked.authenticate_join(expected, 1, budget);
    std::mem::swap(&mut checked.receipt, &mut foreign.receipt);
    assert_eq!(owner, &raw const *checked.cas);
    result
}
