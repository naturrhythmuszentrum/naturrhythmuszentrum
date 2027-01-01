// SPDX-License-Identifier: AGPL-3.0-only
//! Checked Integer-cell fixture shared by cover and inventory controls.

use super::cover::{Edge, Form, Node};
use crate::budget::{Budget, Limits};
use crate::domain_model::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use crate::enclosure::lc_joint::Question;
use crate::graph::{CheckedFutureRay, Draft, Reference};
use crate::model::{AtomicSort, Declaration, Environment, Operator, PredicateKind, Sort};
use crate::proof_model::{ApplicationDraft, Certificate, Statement, VerifiedWitness};
use crate::rule::Primitive;
use crate::solving::{
    CertificateTotalPredicateSplit, PredicateSplitMode, SolveCertificate, SolveSchema,
};
use crate::syntax::ExpressionDraft;
use crate::testing::common::TestResult;
use crate::testing::native::{admit, predicate};
use crate::{Cas, Handle, Rational};

pub(crate) struct PublicUnionControls {
    pub(crate) wire: Vec<u8>,
    pub(crate) receipt: super::Receipt,
    pub(crate) paired_wire: Vec<u8>,
    pub(crate) paired_receipt: super::Receipt,
    pub(crate) split_wire: Vec<u8>,
    pub(crate) split_receipt: super::Receipt,
}

/// Optional foreign clipped and split certificates for first-publication replay.
pub(crate) type ExternalUnion<'a> = Option<(
    &'a [u8],
    &'a super::Receipt,
    &'a [u8],
    &'a super::Receipt,
    bool,
)>;

/// Exercise the private checked inventory against two separately clipped
/// one-branch receipts and their independently checked Forward bridges.
#[expect(
    clippy::too_many_arguments,
    reason = "the root frame, child receipts and bridge handles are independent test authorities"
)]
#[expect(
    clippy::too_many_lines,
    reason = "one exact selector cover is shared by the inventory, window and tail controls"
)]
pub(crate) fn clipped_shared_inventory(
    cas: &mut Cas,
    question: &Question,
    header: &Handle,
    ambient: &Handle,
    domain: &Handle,
    selector: &Handle,
    range: &Handle,
    leaves: &[Handle],
    equalities: &[Handle],
    children: &[crate::enclosure::lc_future_ray::FutureRayRequest],
    receipts: &[CheckedFutureRay],
    bridges: &[Handle],
    lifts: &[Handle],
    sources: &crate::enclosure::lc_future_ray::FutureRayRequest,
    pending: &[(
        crate::wire_build::UnionBridgeClaim,
        Vec<u8>,
        Vec<crate::graph::LogicalId>,
    )],
    external: ExternalUnion<'_>,
) -> TestResult<Option<PublicUnionControls>> {
    use crate::enclosure::lc_affine_fibre::PiAffine;
    if leaves.len() != 2 || equalities.len() != 2 || children.len() != 2 || receipts.len() != 2 {
        return Err("two clipped children".into());
    }
    let partition = crate::region_check::SelectorPartition {
        context: question.context.clone(),
        base: ambient.clone(),
        domain: domain.clone(),
        selector: selector.clone(),
        lower: Rational::zero(),
        upper: Rational::one(),
        cells: leaves.to_vec(),
    };
    let proof = |cas: &mut Cas, conclusion: Statement| -> TestResult<VerifiedWitness> {
        Ok(cas.check_proof(
            &question.context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: question.context.clone(),
                conclusion,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::SelectorPartition(Box::new(partition.clone())),
            }],
            &mut budget()?,
        )?)
    };
    let bounds = proof(
        cas,
        Statement::PredicateFact {
            region: domain.clone(),
            predicate: range.clone(),
        },
    )?;
    let cover = proof(
        cas,
        Statement::Cover {
            domain: domain.clone(),
            members: leaves.to_vec(),
        },
    )?;
    let mut subsets = Vec::new();
    let mut selectors = Vec::new();
    for (cell, equality) in leaves.iter().zip(equalities) {
        subsets.push(cas.check_proof(
            &question.context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: question.context.clone(),
                conclusion: Statement::Subset {
                    subset: cell.clone(),
                    superset: domain.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?);
        selectors.push(proof(
            cas,
            Statement::PredicateFact {
                region: cell.clone(),
                predicate: equality.clone(),
            },
        )?);
    }
    let nodes = vec![
        Node {
            domain: domain.clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: Form::IntegerCells {
                binder: selector.clone(),
                lower: Rational::zero(),
                upper: Rational::one(),
                bounds: 0,
                cover: 1,
                edges: vec![
                    Edge {
                        cell: leaves[0].clone(),
                        target: 1,
                        within_parent: Some(2),
                        into_target: None,
                    },
                    Edge {
                        cell: leaves[1].clone(),
                        target: 2,
                        within_parent: Some(3),
                        into_target: None,
                    },
                ],
            },
        },
        Node {
            domain: leaves[0].clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: Form::Future { child: 0 },
        },
        Node {
            domain: leaves[1].clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: Form::Future { child: 1 },
        },
    ];
    let cover_roots = super::wire::object_roots(&nodes, &mut budget()?)?;
    let cover_wire = super::wire::encode_cover(&nodes, &mut budget()?)?;
    let mut missing = budget()?;
    assert!(super::wire::decode_cover(&cover_wire, &cover_roots[..1], &mut missing).is_err());
    let prepaid = nodes[0].binders.len() + nodes[0].constraints.len();
    assert_eq!(missing.usage().work, 20 + (nodes.len() + prepaid) as u64);
    assert_eq!(
        super::wire::decode_cover(&cover_wire, &cover_roots, &mut budget()?)?,
        nodes
    );
    let authorities = [&bounds, &cover, &subsets[0], &subsets[1]];
    let selector_facts = [&selectors[0], &selectors[1]];
    let values = [Rational::zero(), Rational::one()];
    let branches = [[0, 0], [1, 0]];
    let start = PiAffine::rational(Rational::from_ratio(33, 10, &mut budget()?)?);
    let certificates: Vec<_> = sources
        .branches
        .iter()
        .map(|branch| match &branch.source {
            crate::enclosure::lc_future_ray::FutureRaySource::Timing(_, certificate) => {
                certificate.to_bytes(&mut budget()?).map_err(Into::into)
            }
            _ => Err("timing root source".into()),
        })
        .collect::<TestResult<_>>()?;
    let bindings: Vec<_> = certificates
        .iter()
        .map(|bytes| super::dependencies::RootBranchBinding::Own(bytes))
        .collect();
    let root = std::sync::Arc::new(crate::wire_build::UnionRootClosure {
        question: question.clone(),
        scope: crate::enclosure::lc_future_ray::request_scope(sources, &mut budget()?)?,
        bindings: super::dependencies::encode_root_bindings(&bindings, &mut budget()?)?,
        children: receipts
            .iter()
            .map(|child| child.handle().logical_id())
            .collect(),
    });
    let pending: Vec<_> = pending
        .iter()
        .enumerate()
        .map(|(index, (claim, transcript, paths))| {
            Ok(crate::wire_build::UnionBridgeClosure {
                root: std::sync::Arc::clone(&root),
                child: u32::try_from(index)?,
                claim: claim.clone(),
                transcript: transcript.clone(),
                paths: paths.clone(),
            })
        })
        .collect::<TestResult<_>>()?;
    let claims: Vec<_> = pending.iter().map(|bridge| bridge.claim.clone()).collect();
    let expected = super::wire::ExpectedInventory {
        question,
        sources,
        domain,
        rest: None,
        selectors: std::slice::from_ref(selector),
        children,
        bridges: &claims,
        values: &values,
        branches: &branches,
        start: &start,
    };
    let proposal = super::wire::CandidateInventory {
        root: (*root).clone(),
        bridges: &pending,
        nodes: &nodes,
        cover_authorities: &authorities,
        selector_facts: &selector_facts,
        expected,
    };
    let mut later_bridges = pending.clone();
    later_bridges[0].claim.start = PiAffine::rational(Rational::from_ratio(4, 1, &mut budget()?)?);
    let later_claims: Vec<_> = later_bridges
        .iter()
        .map(|bridge| bridge.claim.clone())
        .collect();
    let later = super::wire::CandidateInventory {
        root: proposal.root.clone(),
        bridges: &later_bridges,
        nodes: proposal.nodes,
        cover_authorities: proposal.cover_authorities,
        selector_facts: proposal.selector_facts,
        expected: super::wire::ExpectedInventory {
            bridges: &later_claims,
            ..proposal.expected
        },
    };
    assert!(super::wire::encode_inventory(cas, &later, &mut budget()?).is_err());
    let mut encode_budget = budget()?;
    let encoded = super::wire::encode_inventory(cas, &proposal, &mut encode_budget)?;
    let mut replay_budget = budget()?;
    super::wire::replay_inventory(cas, &proposal.expected, &encoded, &mut replay_budget)?;
    assert_eq!(encoded.len(), 70_160);
    assert_eq!(encode_budget.usage().work, 2_464_426);
    assert_eq!(replay_budget.usage().work, 18_327_412);
    if external.is_none() {
        assert_canonical_dependencies(&encoded)?;
    }
    let mut short_wire = Budget::new(Limits {
        witness_bytes: 70_159,
        ..Limits::blind_cubic()
    })?;
    assert!(
        super::wire::encode_inventory(cas, &proposal, &mut short_wire).is_err_and(
            |fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::WitnessBytes,
                    ..
                }
            )
        )
    );
    let mut short_encode = Budget::new(Limits {
        work: 2_464_425,
        ..Limits::blind_cubic()
    })?;
    assert!(
        super::wire::encode_inventory(cas, &proposal, &mut short_encode).is_err_and(
            |fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            )
        )
    );
    let mut short_replay_wire = Budget::new(Limits {
        witness_bytes: 70_159,
        ..Limits::blind_cubic()
    })?;
    assert!(
        super::wire::replay_inventory(cas, &proposal.expected, &encoded, &mut short_replay_wire,)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::WitnessBytes,
                    ..
                }
            ))
    );
    let mut short_replay = Budget::new(Limits {
        work: 18_327_411,
        ..Limits::blind_cubic()
    })?;
    assert!(
        super::wire::replay_inventory(cas, &proposal.expected, &encoded, &mut short_replay)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    let mut unknown = encoded.clone();
    unknown[7] = b'2';
    assert!(
        super::wire::replay_inventory(cas, &proposal.expected, &unknown, &mut budget()?)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedVersion)
            ))
    );
    let mut trailing = encoded.clone();
    trailing.push(0);
    assert!(
        super::wire::replay_inventory(cas, &proposal.expected, &trailing, &mut budget()?).is_err()
    );
    let original = super::cover::Original {
        question,
        domain,
        rest: None,
        child_count: 2,
    };
    let input = super::inventory::LeafBridgeInventoryInput {
        original,
        sources,
        start: &start,
        nodes: &nodes,
        cover_authorities: &authorities,
        selectors: std::slice::from_ref(selector),
        selector_values: &values,
        selector_facts: &selector_facts,
        expected_children: children,
        receipts,
        bridges,
        branches: &branches,
    };
    let mut unused_source = sources.clone();
    unused_source.branches.push(sources.branches[0].clone());
    assert!(
        super::inventory::check_leaf_bridge_inventory(
            cas,
            &super::inventory::LeafBridgeInventoryInput {
                sources: &unused_source,
                ..input
            },
            &mut budget()?,
        )
        .is_err()
    );
    let crate::enclosure::lc_future_ray::FutureRaySource::Timing(source, _) =
        &children[0].branches[0].source
    else {
        return Err("timing source".into());
    };
    let pi = source.pi.check(&mut budget()?)?;
    let end = PiAffine::rational(Rational::from_ratio(18, 5, &mut budget()?)?);
    let cut = PiAffine {
        base: Rational::from_ratio(-9, 1, &mut budget()?)?,
        pi: Rational::from_ratio(4, 1, &mut budget()?)?,
    };
    let wraps = [
        super::WrapRange {
            first: Rational::zero(),
            last: Rational::one(),
        },
        super::WrapRange {
            first: Rational::one(),
            last: Rational::from_ratio(2, 1, &mut budget()?)?,
        },
    ];
    let cuts = [start.clone(), cut, end.clone()];
    let window = super::faces::PieceWindow {
        wraps: &wraps,
        start: &start,
        end: &end,
        cuts: &cuts,
        max_copies: 4,
    };
    let check = |budget: &mut Budget| -> Result<(), crate::Fault> {
        let checked = super::inventory::check_leaf_bridge_lines(cas, &input, &start, &pi, budget)?;
        let faces =
            super::inventory::checked_inventory_faces(&checked.view(&input), &window, &pi, budget)?;
        super::window::check_all_faces_full(&faces, budget)?;
        let tail = super::growth::check_outer_growth_tail(
            cas,
            &children[1],
            &receipts[1],
            &end,
            &pi,
            budget,
        )?;
        assert_eq!(tail.begin(), &end);
        Ok(())
    };
    if lifts.len() != 2 {
        return Err("two lifting bridges".into());
    }
    assert!(
        super::attachment::check_leaf_bridge(
            cas,
            question,
            &leaves[0],
            &bridges[0],
            &receipts[0],
            branches[0],
            crate::enclosure::lc_future_fibre_map::relation::Conclusion::Lifting,
            &mut budget()?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
        ))
    );
    for (index, lift) in lifts.iter().enumerate() {
        super::attachment::check_leaf_bridge(
            cas,
            question,
            &leaves[index],
            lift,
            &receipts[index],
            branches[index],
            crate::enclosure::lc_future_fibre_map::relation::Conclusion::Lifting,
            &mut budget()?,
        )?;
    }
    for index in 0..2 {
        let single = super::RayPieceInput {
            expected: &children[index..=index],
            children: &receipts[index..=index],
            wraps: &wraps[index..=index],
            start: &start,
            end: &end,
            cuts: &cuts,
            max_copies: 4,
        };
        let alone = super::check_ray_piece(cas, &single, &pi, &mut budget()?)?;
        assert!(
            super::window::check_all_faces_full(&alone, &mut budget()?).is_err_and(
                |fault| matches!(
                    fault.kind,
                    crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate)
                )
            )
        );
    }
    let mut measured = budget()?;
    check(&mut measured)?;
    assert_eq!(measured.usage().work, 19_781_897);
    let mut short = Budget::new(Limits {
        work: 19_781_896,
        ..Limits::blind_cubic()
    })?;
    assert!(check(&mut short).is_err_and(|fault| matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Work,
            ..
        }
    )));
    let expected = super::ExpectedUnionRequest::from(proposal.expected);
    publication_fields(&expected)?;
    if external.is_none() {
        publication_limits(cas, &expected, &encoded, receipts, bridges)?;
    }
    assert_eq!(
        Cas::lc_future_union_publication_bytes(
            &expected,
            encoded.len(),
            receipts.len(),
            bridges.len(),
        ),
        156_138
    );
    let mut unmatched_values = expected.clone();
    unmatched_values.values.reverse();
    assert!(
        cas.check_lc_future_union(&unmatched_values, &encoded, &mut budget()?)
            .is_err()
    );
    let mut reject_changed = |changed: super::ExpectedUnionRequest| -> TestResult {
        assert!(
            cas.check_lc_future_union(&changed, &encoded, &mut budget()?)
                .is_err()
        );
        Ok(())
    };
    let mut changed = expected.clone();
    changed.branches.reverse();
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.start = PiAffine::rational(Rational::zero());
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.question.constraints.reverse();
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.sources.reference = Rational::zero();
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.domain = selector.clone();
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.rest = Some(domain.clone());
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.selectors = vec![domain.clone()];
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.children.reverse();
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.bridges.reverse();
    reject_changed(changed)?;
    let mut changed = expected.clone();
    changed.bridges[0].direction ^= 1;
    reject_changed(changed)?;
    if let Some((wire, receipt, split_wire, split_receipt, first_split)) = external {
        let (foreign_wire, foreign_receipt) = if first_split {
            (split_wire, split_receipt)
        } else {
            assert_eq!(wire, encoded);
            (wire, receipt)
        };
        assert!(foreign_receipt.claim(cas, &mut budget()?).is_err());
        let replay_work = if first_split { 19_253_460 } else { 18_541_550 };
        let publication = Cas::lc_future_union_publication_bytes(
            &expected,
            foreign_wire.len(),
            receipts.len(),
            bridges.len(),
        );
        assert_eq!(publication, if first_split { 157_302 } else { 156_138 });
        let output_total = if first_split { 298_845 } else { 297_681 };
        let mut short_output = Budget::new(Limits {
            output_bytes: output_total - 1,
            ..Limits::blind_cubic()
        })?;
        short_output.work(17, super::AT)?;
        assert!(
            cas.check_lc_future_union(&expected, foreign_wire, &mut short_output)
                .is_err_and(|fault| matches!(fault.kind, crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::OutputBytes,
                needed,
                ..
            } if needed == output_total))
        );
        let mut short_work = Budget::new(Limits {
            work: replay_work - 1,
            ..Limits::blind_cubic()
        })?;
        short_work.work(17, super::AT)?;
        assert!(
            cas.check_lc_future_union(&expected, foreign_wire, &mut short_work)
                .is_err_and(|fault| matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted {
                        budget: crate::budget::BudgetKind::Work,
                        ..
                    }
                ))
        );
        let staged_total = if first_split { 1_341_431 } else { 1_331_831 };
        let mut short_staged = Budget::new(Limits {
            work: replay_work,
            staged_payload_bytes: staged_total - 1,
            witness_bytes: foreign_wire.len() as u64,
            output_bytes: output_total,
            ..Limits::blind_cubic()
        })?;
        short_staged.work(17, super::AT)?;
        assert!(
            cas.check_lc_future_union(&expected, foreign_wire, &mut short_staged)
                .is_err_and(|fault| matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted {
                        budget: crate::budget::BudgetKind::StagedPayloadBytes,
                        ..
                    }
                ))
        );
        let mut exact = Budget::new(Limits {
            work: replay_work,
            staged_payload_bytes: staged_total,
            witness_bytes: foreign_wire.len() as u64,
            output_bytes: output_total,
            ..Limits::blind_cubic()
        })?;
        exact.work(17, super::AT)?;
        let imported = cas.check_lc_future_union(&expected, foreign_wire, &mut exact)?;
        assert_eq!(exact.usage().work, replay_work);
        assert_eq!(imported.claim(cas, &mut budget()?)?, &expected);
        assert_eq!(imported.certificate(cas, &mut budget()?)?, foreign_wire);
        return Ok(None);
    }
    let public_children: Vec<_> = receipts
        .iter()
        .map(|child| child.handle().clone())
        .collect();
    let public_paths: Vec<Vec<_>> = pending
        .iter()
        .map(|bridge| bridge.paths.iter().map(|id| cas.handle(*id)).collect())
        .collect();
    let public_bridges: Vec<_> = pending
        .iter()
        .zip(&public_paths)
        .map(|(bridge, paths)| super::UnionBridgeEvidence {
            child: bridge.child,
            claim: bridge.claim.clone(),
            transcript: &bridge.transcript,
            paths,
        })
        .collect();
    let public_request = super::UnionConstructionRequest {
        expected: &expected,
        children: &public_children,
        root_bindings: &bindings,
        bridges: &public_bridges,
        cover: &nodes,
        cover_authorities: &authorities,
        selector_facts: &selector_facts,
    };
    let foreign = Cas::new(Limits::blind_cubic())?;
    let foreign_handle = |handle: &Handle| foreign.handle(handle.logical_id());
    let mut foreign_children = public_children.clone();
    foreign_children[0] = foreign_handle(&public_children[0]);
    let changed = super::UnionConstructionRequest {
        children: &foreign_children,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
            ))
    );
    let mut foreign_paths = public_paths.clone();
    foreign_paths[0][0] = foreign_handle(&public_paths[0][0]);
    let foreign_bridges: Vec<_> = pending
        .iter()
        .zip(&foreign_paths)
        .map(|(bridge, paths)| super::UnionBridgeEvidence {
            child: bridge.child,
            claim: bridge.claim.clone(),
            transcript: &bridge.transcript,
            paths,
        })
        .collect();
    let changed = super::UnionConstructionRequest {
        bridges: &foreign_bridges,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
            ))
    );
    let mut foreign_cover = nodes.clone();
    foreign_cover[0].domain = foreign_handle(&nodes[0].domain);
    let changed = super::UnionConstructionRequest {
        cover: &foreign_cover,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
            ))
    );
    let mut foreign_witness = authorities[0].clone();
    foreign_witness.proof = foreign_handle(authorities[0].proof());
    let mut witnesses: Vec<_> = authorities.to_vec();
    witnesses[0] = &foreign_witness;
    let changed = super::UnionConstructionRequest {
        cover_authorities: &witnesses,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
            ))
    );
    let mut changed_claims = public_bridges.clone();
    changed_claims[0].claim.direction ^= 1;
    let changed = super::UnionConstructionRequest {
        bridges: &changed_claims,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err()
    );
    let mut changed_transcript = pending[0].transcript.clone();
    changed_transcript[0] ^= 1;
    let mut changed_bridges = public_bridges.clone();
    changed_bridges[0].transcript = &changed_transcript;
    let changed = super::UnionConstructionRequest {
        bridges: &changed_bridges,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err()
    );
    let wrong_binding = [super::dependencies::RootBranchBinding::Own(&[0])];
    let changed = super::UnionConstructionRequest {
        root_bindings: &wrong_binding,
        ..public_request
    };
    assert!(
        cas.construct_lc_future_union(&changed, &mut budget()?)
            .is_err()
    );
    let mut short_construct = Budget::new(Limits {
        work: 21_068_111,
        ..Limits::blind_cubic()
    })?;
    short_construct.work(17, super::AT)?;
    assert!(
        cas.construct_lc_future_union(&public_request, &mut short_construct)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    for (kind, limits) in [
        (
            crate::budget::BudgetKind::StagedPayloadBytes,
            Limits {
                staged_payload_bytes: 1_331_830,
                ..Limits::blind_cubic()
            },
        ),
        (
            crate::budget::BudgetKind::OutputBytes,
            Limits {
                output_bytes: 297_680,
                ..Limits::blind_cubic()
            },
        ),
    ] {
        let mut short = Budget::new(limits)?;
        short.work(17, super::AT)?;
        let Err(fault) = cas.construct_lc_future_union(&public_request, &mut short) else {
            return Err(format!("one-below first construction bytes {kind:?}").into());
        };
        assert!(matches!(fault.kind, crate::FaultKind::Exhausted { budget, .. } if budget == kind));
    }
    let mut exact_bytes = Budget::new(Limits {
        work: 21_068_112,
        staged_payload_bytes: 1_331_831,
        output_bytes: 297_681,
        ..Limits::blind_cubic()
    })?;
    exact_bytes.work(17, super::AT)?;
    let receipt = cas.construct_lc_future_union(&public_request, &mut exact_bytes)?;
    let judgment = cas.retain_lc_future_union(
        expected.clone(),
        &encoded,
        receipts,
        bridges,
        &mut budget()?,
    )?;
    assert_eq!(&judgment, receipt.judgment());
    let mut unequal = expected.clone();
    unequal.branches.reverse();
    assert!(
        cas.retain_lc_future_union(unequal, &encoded, receipts, bridges, &mut budget()?)
            .is_err()
    );
    assert_eq!(exact_bytes.usage().work, 21_068_112);
    let public_window = super::UnionWindowProposal {
        start: start.clone(),
        end: end.clone(),
        wraps: wraps.to_vec(),
        cuts: cuts.to_vec(),
        max_copies: 4,
    };
    let outer = cas.check_lc_future_union_window(
        &receipt,
        &expected,
        &public_window,
        super::UnionWindowClaim::OuterFull,
        &mut budget()?,
    )?;
    assert_eq!(
        outer.conclusion,
        super::CheckedUnionWindowConclusion::OuterFull
    );
    let physical = cas.check_lc_future_union_window(
        &receipt,
        &expected,
        &public_window,
        super::UnionWindowClaim::PhysicalFull { lifts },
        &mut budget()?,
    )?;
    assert_eq!(
        physical.conclusion,
        super::CheckedUnionWindowConclusion::PhysicalFull
    );
    assert!(
        cas.check_lc_future_union_window(
            &receipt,
            &expected,
            &public_window,
            super::UnionWindowClaim::PhysicalFull { lifts: &[] },
            &mut budget()?,
        )
        .is_err()
    );
    let growing = super::UnionGrowthProposal {
        window: public_window.clone(),
        tail_leaf: 1,
    };
    let outer_ray = cas.check_lc_future_union_growth_ray(
        &receipt,
        &expected,
        &growing,
        super::UnionGrowthClaim::OuterFullRay,
        &mut budget()?,
    )?;
    assert_eq!(
        outer_ray.conclusion,
        super::CheckedUnionRayConclusion::OuterFullRay
    );
    let physical_ray = cas.check_lc_future_union_growth_ray(
        &receipt,
        &expected,
        &growing,
        super::UnionGrowthClaim::PhysicalFullRay { lifts },
        &mut budget()?,
    )?;
    assert_eq!(
        physical_ray.conclusion,
        super::CheckedUnionRayConclusion::PhysicalFullRay
    );
    assert!(
        cas.check_lc_future_union_growth_ray(
            &receipt,
            &expected,
            &growing,
            super::UnionGrowthClaim::PhysicalFullRay { lifts: &[] },
            &mut budget()?,
        )
        .is_err()
    );
    let nonconstant = super::UnionRelativePeriodProposal {
        fundamental: public_window.clone(),
        period: PiAffine {
            base: Rational::zero(),
            pi: Rational::from_ratio(2, 1, &mut budget()?)?,
        },
        drift: PiAffine::rational(Rational::one()),
        windings: vec![Rational::zero(), Rational::one()],
    };
    assert!(
        cas.check_lc_future_union_relative_period(
            &receipt,
            &expected,
            &nonconstant,
            super::UnionRelativeClaim::OuterFullRay,
            &mut budget()?,
        )
        .is_err()
    );
    let mut short_physical_work = Budget::new(Limits {
        work: 38_185_896,
        ..Limits::blind_cubic()
    })?;
    short_physical_work.work(17, super::AT)?;
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            lifts,
            1,
            &mut short_physical_work,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    assert!(short_physical_work.usage().work >= 17);
    let mut short_physical_staged = Budget::new(Limits {
        staged_payload_bytes: 1_557_616,
        ..Limits::blind_cubic()
    })?;
    short_physical_staged.work(17, super::AT)?;
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            lifts,
            1,
            &mut short_physical_staged,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ))
    );
    assert!(short_physical_staged.usage().work >= 17);
    let mut physical_budget = Budget::new(Limits {
        work: 38_185_897,
        staged_payload_bytes: 1_557_617,
        ..Limits::blind_cubic()
    })?;
    physical_budget.work(17, super::AT)?;
    assert_eq!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            lifts,
            1,
            &mut physical_budget,
        )?,
        super::physical::CheckedPhysicalUnionRay::Full,
    );
    assert_eq!(physical_budget.usage().work, 38_185_897);
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            &lifts[..1],
            1,
            &mut budget()?,
        )
        .is_err()
    );
    let mut forward_only = lifts.to_vec();
    forward_only[0] = bridges[0].clone();
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            &forward_only,
            1,
            &mut budget()?,
        )
        .is_err()
    );
    let mut wrong_kind = lifts.to_vec();
    wrong_kind[0] = public_children[0].clone();
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            &wrong_kind,
            1,
            &mut budget()?,
        )
        .is_err()
    );
    let mut wrong_cell = lifts.to_vec();
    wrong_cell.swap(0, 1);
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            &wrong_cell,
            1,
            &mut budget()?,
        )
        .is_err()
    );
    let mut foreign_expected = expected.clone();
    foreign_expected.question.context = foreign_handle(&expected.question.context);
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &foreign_expected,
            &window,
            &end,
            lifts,
            1,
            &mut budget()?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
        ))
    );
    let mut foreign_lifts = lifts.to_vec();
    foreign_lifts[0] = foreign_handle(&lifts[0]);
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            &foreign_lifts,
            1,
            &mut budget()?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Invalid(crate::InvalidCode::ForeignHandle)
        ))
    );
    let later = end.add(&PiAffine::rational(Rational::one()), &mut budget()?)?;
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &later,
            lifts,
            1,
            &mut budget()?,
        )
        .is_err()
    );
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &PiAffine::rational(Rational::zero()),
            lifts,
            1,
            &mut budget()?,
        )
        .is_err()
    );
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            lifts,
            0,
            &mut budget()?,
        )
        .is_err()
    );
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &window,
            &end,
            lifts,
            2,
            &mut budget()?,
        )
        .is_err()
    );
    let mut narrow_wraps = wraps.clone();
    narrow_wraps[1].first = Rational::zero();
    narrow_wraps[1].last = Rational::zero();
    // The second child's image lies outside band zero, so its proposed
    // wrap range is refused before any angular face is built.
    let missing_band = super::faces::PieceWindow {
        wraps: &narrow_wraps,
        ..window
    };
    assert!(
        super::physical::check_physical_union_ray(
            cas,
            &receipt,
            &expected,
            &missing_band,
            &end,
            lifts,
            1,
            &mut budget()?,
        )
        .is_err()
    );
    let mut short_repeat = Budget::new(Limits {
        work: 21_068_094,
        ..Limits::blind_cubic()
    })?;
    short_repeat.work(17, super::AT)?;
    assert!(
        cas.construct_lc_future_union(&public_request, &mut short_repeat)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    for (kind, limits) in [
        (
            crate::budget::BudgetKind::StagedPayloadBytes,
            Limits {
                staged_payload_bytes: 1_487_968,
                ..Limits::blind_cubic()
            },
        ),
        (
            crate::budget::BudgetKind::OutputBytes,
            Limits {
                output_bytes: 453_818,
                ..Limits::blind_cubic()
            },
        ),
    ] {
        let mut short = Budget::new(limits)?;
        short.work(17, super::AT)?;
        let Err(fault) = cas.construct_lc_future_union(&public_request, &mut short) else {
            return Err(format!("one-below repeat construction bytes {kind:?}").into());
        };
        assert!(matches!(fault.kind, crate::FaultKind::Exhausted { budget, .. } if budget == kind));
    }
    let mut repeat_budget = Budget::new(Limits {
        work: 21_068_095,
        staged_payload_bytes: 1_487_969,
        output_bytes: 453_819,
        ..Limits::blind_cubic()
    })?;
    repeat_budget.work(17, super::AT)?;
    let public_receipt = cas.construct_lc_future_union(&public_request, &mut repeat_budget)?;
    assert_eq!(repeat_budget.usage().work, 21_068_095);
    assert_eq!(public_receipt.claim(cas, &mut budget()?)?, &expected);
    assert_eq!(
        cas.export_lc_future_union(&public_receipt, &mut budget()?)?,
        encoded
    );
    let citation = cas
        .state
        .graph
        .edge_indices()
        .next_back()
        .ok_or("union citation")?;
    assert!(matches!(
        cas.state.graph.edge_weight(citation),
        Some(crate::graph::Edge::CheckedEvidence)
    ));
    *cas.state
        .graph
        .edge_weight_mut(citation)
        .ok_or("union citation")? = crate::graph::Edge::Input(0);
    assert!(receipt.claim(cas, &mut budget()?).is_err());
    *cas.state
        .graph
        .edge_weight_mut(citation)
        .ok_or("union citation")? = crate::graph::Edge::CheckedEvidence;
    assert_eq!(
        cas.lc_future_union_claim(receipt.judgment(), &mut budget()?)?,
        &expected
    );
    assert_eq!(receipt.claim(cas, &mut budget()?)?, &expected);
    let mut public_export = budget()?;
    public_export.work(17, super::AT)?;
    assert_eq!(receipt.certificate(cas, &mut public_export)?, encoded);
    assert_eq!(public_export.usage().work, 70_178);
    let mut short_public_export = Budget::new(Limits {
        work: 70_177,
        ..Limits::blind_cubic()
    })?;
    short_public_export.work(17, super::AT)?;
    assert!(
        receipt
            .certificate(cas, &mut short_public_export)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    for (kind, limits) in [
        (
            crate::budget::BudgetKind::StagedPayloadBytes,
            Limits {
                staged_payload_bytes: 70_159,
                ..Limits::blind_cubic()
            },
        ),
        (
            crate::budget::BudgetKind::OutputBytes,
            Limits {
                output_bytes: 70_159,
                ..Limits::blind_cubic()
            },
        ),
    ] {
        let mut short = Budget::new(limits)?;
        short.work(17, super::AT)?;
        assert!(
            receipt
                .certificate(cas, &mut short)
                .is_err_and(|fault| matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted { budget, .. } if budget == kind
                ))
        );
    }
    let mut exact_bytes = Budget::new(Limits {
        staged_payload_bytes: 70_160,
        output_bytes: 70_160,
        ..Limits::blind_cubic()
    })?;
    exact_bytes.work(17, super::AT)?;
    assert_eq!(receipt.certificate(cas, &mut exact_bytes)?, encoded);
    let foreign = Cas::new(Limits::blind_cubic())?;
    assert!(receipt.claim(&foreign, &mut budget()?).is_err());
    let mut paired_nodes = nodes.clone();
    for (node, child) in paired_nodes.iter_mut().skip(1).zip([1, 0]) {
        let Form::Future { child: position } = &mut node.form else {
            return Err("paired future leaf".into());
        };
        *position = child;
    }
    let mut paired_children = children.to_vec();
    paired_children.reverse();
    let mut paired_root = proposal.root.clone();
    paired_root.children.reverse();
    let mut paired_bridges = proposal.bridges.to_vec();
    for bridge in &mut paired_bridges {
        bridge.root = std::sync::Arc::new(paired_root.clone());
        bridge.child = 1 - bridge.child;
    }
    let paired_expected = super::wire::ExpectedInventory {
        question,
        sources,
        domain,
        rest: None,
        selectors: std::slice::from_ref(selector),
        children: &paired_children,
        bridges: &claims,
        values: &values,
        branches: &branches,
        start: &start,
    };
    let paired = super::wire::CandidateInventory {
        root: paired_root,
        bridges: &paired_bridges,
        nodes: &paired_nodes,
        cover_authorities: &authorities,
        selector_facts: &selector_facts,
        expected: paired_expected,
    };
    let paired_receipt = cas.construct_lc_future_union_candidate(&paired, &mut budget()?)?;
    let paired_wire = paired_receipt.certificate(cas, &mut budget()?)?;
    assert_ne!(paired_wire, encoded);
    assert_ne!(paired_receipt.judgment(), receipt.judgment());
    let split_expression = question.variables[0].clone();
    let zero = admit(
        cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Scalar(crate::model::Field::Real)),
            operator: Operator::Rational(Rational::zero()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let equality = predicate(
        cas,
        header,
        PredicateKind::Equal,
        &[split_expression.clone(), zero],
    )?;
    let mut split_cells = Vec::new();
    for positive in [true, false] {
        split_cells.push(admit(
            cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: if positive {
                    RegionExpr::GuardTrue {
                        base: Reference::Existing(domain.clone()),
                        predicate: Reference::Existing(equality.clone()),
                    }
                } else {
                    RegionExpr::GuardFalse {
                        base: Reference::Existing(domain.clone()),
                        predicate: Reference::Existing(equality.clone()),
                    }
                },
            }),
        )?);
    }
    let split_cover = cas.check_proof(
        &question.context,
        &[ApplicationDraft {
            rule: Primitive::Solve(SolveSchema::TotalPredicateSplit),
            context: question.context.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: split_cells.clone(),
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::Solve(Box::new(SolveCertificate::TotalPredicateSplit(
                CertificateTotalPredicateSplit {
                    mode: PredicateSplitMode::ZeroNonzero,
                    expression: split_expression,
                    region: domain.clone(),
                    children: split_cells.clone(),
                    branches: Vec::new(),
                    cover: None,
                },
            ))),
        }],
        &mut budget()?,
    )?;
    let mut split_subsets = Vec::new();
    for cell in &split_cells {
        split_subsets.push(cas.check_proof(
            &question.context,
            &[ApplicationDraft {
                rule: Primitive::RegionConstruct,
                context: question.context.clone(),
                conclusion: Statement::Subset {
                    subset: cell.clone(),
                    superset: domain.clone(),
                },
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::None,
            }],
            &mut budget()?,
        )?);
    }
    let mut inner = nodes[0].clone();
    let Form::IntegerCells { edges, .. } = &mut inner.form else {
        return Err("integer cover".into());
    };
    for edge in edges {
        edge.target += 3;
    }
    let split_nodes = vec![
        Node {
            domain: domain.clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: Form::Split {
                authority: 4,
                disjoint: None,
                edges: [
                    Edge {
                        cell: split_cells[0].clone(),
                        target: 1,
                        within_parent: Some(5),
                        into_target: None,
                    },
                    Edge {
                        cell: split_cells[1].clone(),
                        target: 2,
                        within_parent: Some(6),
                        into_target: None,
                    },
                ],
            },
        },
        Node {
            domain: split_cells[0].clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: Form::Identity(Edge {
                cell: split_cells[0].clone(),
                target: 3,
                within_parent: None,
                into_target: Some(5),
            }),
        },
        Node {
            domain: split_cells[1].clone(),
            binders: question.variables.clone(),
            constraints: question.constraints.clone(),
            form: Form::Identity(Edge {
                cell: split_cells[1].clone(),
                target: 3,
                within_parent: None,
                into_target: Some(6),
            }),
        },
        inner,
        nodes[1].clone(),
        nodes[2].clone(),
    ];
    let split_authorities = [
        &bounds,
        &cover,
        &subsets[0],
        &subsets[1],
        &split_cover,
        &split_subsets[0],
        &split_subsets[1],
    ];
    let split_proposal = super::wire::CandidateInventory {
        root: proposal.root.clone(),
        bridges: proposal.bridges,
        nodes: &split_nodes,
        cover_authorities: &split_authorities,
        selector_facts: &selector_facts,
        expected: proposal.expected,
    };
    let mut changed_split = expected.clone();
    changed_split.values.reverse();
    let mut split_encode_budget = budget()?;
    let split_wire = super::wire::encode_inventory(cas, &split_proposal, &mut split_encode_budget)?;
    assert_eq!(split_wire.len(), 70_742);
    assert_eq!(split_encode_budget.usage().work, 2_537_885);
    if external.is_none() {
        assert_canonical_dependencies(&split_wire)?;
    }
    assert!(
        cas.check_lc_future_union(&changed_split, &split_wire, &mut budget()?)
            .is_err()
    );
    let split_receipt = cas.construct_lc_future_union_candidate(&split_proposal, &mut budget()?)?;
    let mut split_export_budget = budget()?;
    split_export_budget.work(17, super::AT)?;
    let split_export = split_receipt.certificate(cas, &mut split_export_budget)?;
    assert_eq!(split_export_budget.usage().work, 70_760);
    assert_eq!(split_export, split_wire);
    assert_eq!(split_receipt.certificate(cas, &mut budget()?)?, split_wire);
    assert_ne!(split_wire, encoded);
    assert_ne!(split_wire, paired_wire);
    let mut short_split_export = Budget::new(Limits {
        work: 70_759,
        ..Limits::blind_cubic()
    })?;
    short_split_export.work(17, super::AT)?;
    assert!(
        split_receipt
            .certificate(cas, &mut short_split_export)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    for (kind, limits) in [
        (
            crate::budget::BudgetKind::StagedPayloadBytes,
            Limits {
                staged_payload_bytes: 70_741,
                ..Limits::blind_cubic()
            },
        ),
        (
            crate::budget::BudgetKind::OutputBytes,
            Limits {
                output_bytes: 70_741,
                ..Limits::blind_cubic()
            },
        ),
    ] {
        let mut short = Budget::new(limits)?;
        short.work(17, super::AT)?;
        assert!(
            split_receipt
                .certificate(cas, &mut short)
                .is_err_and(|fault| matches!(
                    fault.kind,
                    crate::FaultKind::Exhausted { budget, .. } if budget == kind
                ))
        );
    }
    let mut exact_split_bytes = Budget::new(Limits {
        work: 70_760,
        staged_payload_bytes: 70_742,
        output_bytes: 70_742,
        ..Limits::blind_cubic()
    })?;
    exact_split_bytes.work(17, super::AT)?;
    assert_eq!(
        split_receipt.certificate(cas, &mut exact_split_bytes)?,
        split_wire
    );
    Ok(Some(PublicUnionControls {
        wire: encoded,
        receipt: public_receipt,
        paired_wire,
        paired_receipt,
        split_wire,
        split_receipt,
    }))
}

/// Exercise the inner boundary directly after successful authenticated replay.
fn publication_limits(
    cas: &mut Cas,
    expected: &super::ExpectedUnionRequest,
    wire: &[u8],
    children: &[CheckedFutureRay],
    bridges: &[Handle],
) -> TestResult {
    use crate::budget::BudgetKind;
    use crate::testing::work_trace::{observed, without_observation};
    let prior = 17;
    let units = expected.publication_units(super::AT).ok_or("inventory")?;
    let tariff =
        1 + units + 2 * u64::try_from(wire.len())? + u64::try_from(children.len() + bridges.len())?;
    let bytes =
        Cas::lc_future_union_publication_bytes(expected, wire.len(), children.len(), bridges.len());
    // The independently metered reservation registers the owner's record too.
    let mut setup = budget()?;
    cas.judgment_reservation(cas.retained_judgment_bytes(), &mut setup, super::AT)?;
    let staged_total = bytes + setup.registered_judgment_bytes();
    let reserved = prior + 1 + setup.usage().work;
    let paid = prior + tariff + setup.usage().work;
    let mut limits = Limits::blind_cubic();
    let attempt = |store: &mut Cas, limits: Limits| -> TestResult<(crate::FaultKind, u64)> {
        let mut ledger = Budget::new(limits)?;
        ledger.work(prior, super::AT)?;
        let error = store
            .retain_lc_future_union(expected.clone(), wire, children, bridges, &mut ledger)
            .expect_err("publication must stop by lookup");
        Ok((error.kind, ledger.usage().work))
    };
    for (work, staged, output, kind, spent) in [
        (prior, bytes, bytes, BudgetKind::Work, prior),
        (prior, 0, 0, BudgetKind::Work, prior),
        (prior + 1, staged_total, bytes, BudgetKind::Work, prior + 1),
        (
            reserved,
            staged_total - 1,
            0,
            BudgetKind::StagedPayloadBytes,
            reserved,
        ),
        (
            reserved,
            staged_total,
            bytes - 1,
            BudgetKind::OutputBytes,
            reserved,
        ),
        (paid - 1, staged_total, bytes, BudgetKind::Work, reserved),
        (paid, staged_total, bytes, BudgetKind::Work, paid),
        (
            paid + u64::try_from(wire.len())? + 3,
            staged_total,
            bytes,
            BudgetKind::Work,
            paid + u64::try_from(wire.len())? + 3,
        ),
    ] {
        limits.work = work;
        limits.staged_payload_bytes = staged;
        limits.output_bytes = output;
        let (actual, report) = observed(4096, || attempt(cas, limits.clone()));
        let (fault, usage) = actual?;
        assert!(
            matches!(fault, crate::FaultKind::Exhausted { budget, .. } if budget == kind),
            "{fault:?} for {kind:?} at {work}"
        );
        assert_eq!(usage, spent);
        assert!(report.complete);
        assert!(report.ledgers.values().any(|ledger| {
            ledger.last == usage && ledger.classified + ledger.remainder == usage - ledger.first
        }));
        assert_eq!(
            (fault, usage),
            without_observation(|| attempt(cas, limits.clone()))?
        );
    }
    Ok(())
}

/// Check repeated roles, optional handles and both pair positions independently.
fn publication_fields(expected: &super::ExpectedUnionRequest) -> TestResult {
    let mut claim = expected.clone();
    let original = claim.publication_units(super::AT).ok_or("inventory")?;
    claim.rest = Some(claim.domain.clone());
    claim
        .selectors
        .extend([claim.domain.clone(), claim.domain.clone()]);
    claim.branches.extend([[0, 0], [0, 0]]);
    claim.values.extend([
        Rational::zero(),
        Rational::from_ratio(257, 513, &mut budget()?)?,
    ]);
    assert_eq!(claim.publication_units(super::AT), Some(original + 14));
    let bridge = &mut claim.bridges[0];
    bridge.restrictions.push(super::UnionInitialRestriction {
        source_position: 0,
        source_version: 0,
        initial_role: 0,
        declaration: 0,
        root: [0, 0],
        child_occurrence: 0,
    });
    bridge.roles.push(0);
    bridge.occurrences.push([0, 0]);
    bridge.leaf_guards.push([0, 0]);
    bridge.coordinates.clock = Some(claim.domain.clone());
    bridge.coordinates.offset = Some(claim.domain.clone());
    for present in [true, false] {
        bridge
            .coordinates
            .observations
            .push(super::UnionBridgeObservation {
                time: present.then(|| claim.domain.clone()),
                error: present.then(|| claim.domain.clone()),
                turn: claim.domain.clone(),
            });
    }
    assert_eq!(claim.publication_units(super::AT), Some(original + 32));
    Ok(())
}

fn assert_canonical_dependencies(encoded: &[u8]) -> TestResult {
    let mut inspect_store = Cas::new(Limits::blind_cubic())?;
    let mut inspect_budget = budget()?;
    let mut reader = crate::wire_read::Reader::new(encoded, &mut inspect_budget)?;
    assert_eq!(reader.take(8)?, b"NRZLFU01");
    let dependency_len = reader.count(crate::budget::BudgetKind::WitnessBytes, 1, 0)?;
    let dependencies = reader.take(dependency_len)?;
    let shared = crate::wire_decode::inspect_union_dependencies(
        &mut inspect_store,
        dependencies,
        reader.budget,
    )?;
    assert_eq!(shared.root.closure.children.len(), 2);
    assert_eq!(shared.bridges.len(), 2);
    assert!(shared.bridges.iter().all(|bridge| {
        bridge.root.closure.question == shared.root.closure.question
            && bridge.root.closure.scope == shared.root.closure.scope
            && bridge.root.closure.bindings == shared.root.closure.bindings
            && bridge.root.closure.children == shared.root.closure.children
    }));
    Ok(())
}

/// ´test:unit:lc-future-union-two-projection-window´
/// Two checked lift projections with the requested gap-filling time cut.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs two checked source fibres and their exact circular window"
)]
fn two_lift_gap_filling_window() -> TestResult {
    use crate::enclosure::lc_affine_fibre::PiAffine;
    use crate::enclosure::lc_future_ray::{FutureRaySource, future_ray_test_request};
    let frame = fixture()?;
    let mut cas = frame.cas;
    let mut first = future_ray_test_request(&cas)?;
    let reference = Rational::from_ratio(33, 10, &mut budget()?)?;
    first.reference = reference.clone();
    first.safe_reference = PiAffine::rational(reference.clone());
    let FutureRaySource::Timing(source, certificate) = &mut first.branches[0].source else {
        return Err("timing source".into());
    };
    let rate = [Rational::one(), Rational::from_ratio(2, 1, &mut budget()?)?];
    let initial = [
        Rational::zero(),
        Rational::from_ratio(6, 1, &mut budget()?)?,
    ];
    let time = [Rational::one(), Rational::one()];
    let phase = [
        Rational::from_ratio(-2, 1, &mut budget()?)?,
        Rational::from_ratio(2, 1, &mut budget()?)?,
    ];
    source.nominal = vec![Rational::one()];
    source.rate = rate.clone();
    source.initial = initial.clone();
    source.rate_declarations = vec![rate];
    source.initial_declarations = vec![initial];
    source.observations[0].time = time.clone();
    source.observations[0].time_declarations = vec![time];
    source.observations[0].phase = phase.clone();
    source.observations[0].phase_declarations = vec![phase];
    let first_sum = Rational::from_ratio(74, 375, &mut budget()?)?.add(
        &Rational::from_ratio(1, 15_625, &mut budget()?)?,
        &mut budget()?,
    )?;
    let second_sum = Rational::from_ratio(1, 239, &mut budget()?)?.sub(
        &Rational::from_ratio(1, 40_955_757, &mut budget()?)?,
        &mut budget()?,
    )?;
    source.pi = crate::pi_bounds::PiBoundCertificate {
        version: 1,
        terms: [3, 2],
        sums: [first_sum, second_sum],
        lower: Rational::from_ratio(3141, 1000, &mut budget()?)?,
        upper: Rational::from_ratio(3142, 1000, &mut budget()?)?,
    };
    source.initial = [Rational::zero(), Rational::one()];
    source.initial_declarations = vec![source.initial.clone()];
    source.observations[0].lift_domain = [0, 0];
    *certificate = cas
        .construct_lc_affine_timing(source, &mut budget()?)?
        .certificate(&cas, &mut budget()?)?;
    let mut second = first.clone();
    second.branches[0].id = 1;
    let FutureRaySource::Timing(source, certificate) = &mut second.branches[0].source else {
        return Err("timing source".into());
    };
    source.observations[0].lift = 1;
    source.initial = [
        Rational::from_ratio(2, 1, &mut budget()?)?,
        Rational::from_ratio(6, 1, &mut budget()?)?,
    ];
    source.initial_declarations = vec![source.initial.clone()];
    source.observations[0].lift_domain = [1, 1];
    *certificate = cas
        .construct_lc_affine_timing(source, &mut budget()?)?
        .certificate(&cas, &mut budget()?)?;
    let first_receipt = cas.construct_lc_future_ray(&first, &mut budget()?)?;
    let second_receipt = cas.construct_lc_future_ray(&second, &mut budget()?)?;
    let checked_first =
        cas.retain_checked_future_ray(first_receipt, &frame.context, &mut budget()?)?;
    let checked_second =
        cas.retain_checked_future_ray(second_receipt, &frame.context, &mut budget()?)?;
    let pi = match &first.branches[0].source {
        FutureRaySource::Timing(source, _) => source.pi.clone().check(&mut budget()?)?,
        _ => return Err("timing source".into()),
    };
    let start = PiAffine::rational(reference);
    let end = PiAffine::rational(Rational::from_ratio(18, 5, &mut budget()?)?);
    let cut = PiAffine {
        base: Rational::from_ratio(-9, 1, &mut budget()?)?,
        pi: Rational::from_ratio(4, 1, &mut budget()?)?,
    };
    let children = [first, second];
    let receipts = [checked_first, checked_second];
    let first_bytes = cas
        .checked_future_ray_certificate(&receipts[0], &mut budget()?)?
        .to_bytes(&mut budget()?)?;
    let second_bytes = cas
        .checked_future_ray_certificate(&receipts[1], &mut budget()?)?
        .to_bytes(&mut budget()?)?;
    assert_eq!((first_bytes.len(), second_bytes.len()), (1_175, 1_388));
    for (bytes, one_below) in [(&first_bytes, 1_174), (&second_bytes, 1_387)] {
        let mut limits = Limits::blind_cubic();
        limits.witness_bytes = one_below;
        assert!(
            crate::enclosure::lc_future_ray::FutureRayCertificate::from_bytes(
                bytes,
                &mut Budget::new(limits)?,
            )
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::WitnessBytes,
                    ..
                }
            ))
        );
    }
    for (bytes, one_below) in [(&first_bytes, 1_174), (&second_bytes, 1_387)] {
        let mut exact = Limits::blind_cubic();
        exact.staged_payload_bytes = bytes.len() as u64;
        crate::enclosure::lc_future_ray::FutureRayCertificate::from_bytes(
            bytes,
            &mut Budget::new(exact)?,
        )?;
        let mut short = Limits::blind_cubic();
        short.staged_payload_bytes = one_below;
        assert!(
            crate::enclosure::lc_future_ray::FutureRayCertificate::from_bytes(
                bytes,
                &mut Budget::new(short)?,
            )
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::StagedPayloadBytes,
                    ..
                }
            ))
        );
    }
    let wraps = [
        super::WrapRange {
            first: Rational::zero(),
            last: Rational::one(),
        },
        super::WrapRange {
            first: Rational::one(),
            last: Rational::from_ratio(2, 1, &mut budget()?)?,
        },
    ];
    let mut piece_budget = budget()?;
    let cuts = [start.clone(), cut, end.clone()];
    let input = super::RayPieceInput {
        expected: &children,
        children: &receipts,
        wraps: &wraps,
        start: &start,
        end: &end,
        cuts: &cuts,
        max_copies: 4,
    };
    let faces = super::check_ray_piece(&cas, &input, &pi, &mut piece_budget)?;
    assert_eq!(faces.strata.len(), 5);
    assert_eq!(faces.singleton_gaps.as_slice(), &[]);
    assert_eq!(faces.open_gaps.as_slice(), &[]);
    super::window::check_all_faces_full(&faces, &mut piece_budget)?;
    assert_eq!(piece_budget.usage().work, 19_758_942);
    let mut short = Limits::blind_cubic();
    short.work = 19_758_941;
    let mut short = Budget::new(short)?;
    let result = super::check_ray_piece(&cas, &input, &pi, &mut short)
        .and_then(|faces| super::window::check_all_faces_full(&faces, &mut short));
    assert!(result.is_err_and(|fault| matches!(
        fault.kind,
        crate::FaultKind::Exhausted {
            budget: crate::budget::BudgetKind::Work,
            limit: 19_758_941,
            needed: 19_758_942,
            ..
        }
    )));
    let missing_cut = [start.clone(), end.clone()];
    assert!(
        super::check_ray_piece(
            &cas,
            &super::RayPieceInput {
                cuts: &missing_cut,
                ..input
            },
            &pi,
            &mut budget()?,
        )
        .is_err()
    );
    let tail = super::growth::check_outer_growth_tail(
        &cas,
        &children[1],
        &receipts[1],
        &end,
        &pi,
        &mut budget()?,
    )?;
    assert_eq!(tail.begin(), &end);
    assert!(
        super::growth::check_outer_growth_tail(
            &cas,
            &children[1],
            &receipts[1],
            &start,
            &pi,
            &mut budget()?,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn selector_predicate_reader_preserves_both_graph_forms() -> TestResult {
    let mut frame = fixture()?;
    let condition = frame.cas.checked(&frame.range, &mut budget()?)?;
    let crate::graph::Vertex::Condition(range) = frame.cas.state.node(condition, &mut budget()?)?
    else {
        return Err("range condition".into());
    };
    let operands: Vec<_> = range
        .arguments
        .iter()
        .map(|id| frame.cas.handle(*id))
        .collect();
    let range_expression = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::IntegerRange),
            binding: None,
            operands: operands.into_iter().map(Reference::Existing).collect(),
        }),
    )?;
    for (predicate, kind, expected) in [
        (&frame.range, PredicateKind::IntegerRange, 3),
        (&range_expression, PredicateKind::IntegerRange, 3),
        (&frame.zero_equality, PredicateKind::Equal, 2),
        (&frame.zero_expression, PredicateKind::Equal, 2),
    ] {
        let arguments = crate::region_check::selector_predicate_arguments(
            &frame.cas,
            predicate.logical_id(),
            &kind,
            &mut budget()?,
        )?;
        assert_eq!(arguments.len(), expected);
    }
    Ok(())
}

fn budget() -> TestResult<Budget> {
    Ok(Budget::new(Limits::blind_cubic())?)
}

/// Proof-backed Integer cells and their original question ingredients.
pub(super) struct Fixture {
    pub(super) cas: Cas,
    pub(super) header: Handle,
    pub(super) context: Handle,
    pub(super) domain: Handle,
    pub(super) k: Handle,
    pub(super) range: Handle,
    pub(super) minus_one: Rational,
    pub(super) zero_expression: Handle,
    pub(super) foreign_expression: Handle,
    pub(super) negative_equality: Handle,
    pub(super) zero_equality: Handle,
    pub(super) nodes: [Node; 3],
    pub(super) bounds: VerifiedWitness,
    pub(super) cover: VerifiedWitness,
    pub(super) wide_bounds: VerifiedWitness,
    pub(super) subsets: Vec<VerifiedWitness>,
    pub(super) selector_certificate: Option<crate::region_check::SelectorPartition>,
}

/// Build a checked signed two-cell cover with both range authorities.
pub(super) fn fixture() -> TestResult<Fixture> {
    fixture_with_frame(&[], AmbientDomain::Integer("k".into()))
}

/// Build the same finite selector cover with source-coordinate declarations.
pub(super) fn source_frame_fixture() -> TestResult<Fixture> {
    fixture_with_frame(
        &[
            ("a", AtomicSort::Scalar(crate::model::Field::Real)),
            ("alpha", AtomicSort::Scalar(crate::model::Field::Real)),
            ("t", AtomicSort::Scalar(crate::model::Field::Real)),
            ("r", AtomicSort::Scalar(crate::model::Field::Real)),
            ("turn", AtomicSort::Integer),
        ],
        AmbientDomain::Assignments,
    )
}

#[expect(
    clippy::too_many_lines,
    reason = "the fixture constructs checked Integer cells and their separate proof authorities"
)]
fn fixture_with_frame(
    extras: &[(&str, AtomicSort)],
    ambient_domain: AmbientDomain,
) -> TestResult<Fixture> {
    let mut cas = Cas::new(Limits::blind_cubic())?;
    let mut declarations = vec![
        Declaration {
            key: "k".into(),
            display_name: "k".into(),
            sort: Sort::Value(AtomicSort::Integer),
        },
        Declaration {
            key: "z".into(),
            display_name: "z".into(),
            sort: Sort::Value(AtomicSort::Integer),
        },
    ];
    declarations.extend(extras.iter().map(|(name, sort)| Declaration {
        key: (*name).into(),
        display_name: (*name).into(),
        sort: Sort::Value(sort.clone()),
    }));
    let header = admit(
        &mut cas,
        Draft::Header(HeaderDraft::Core(Environment {
            declarations,
            ..Environment::default()
        })),
    )?;
    let ambient = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient_domain.clone(),
            expression: RegionExpr::Ambient,
        }),
    )?;
    let mut integer = |operator| {
        admit(
            &mut cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                sort: Sort::Value(AtomicSort::Integer),
                operator,
                binding: None,
                operands: Vec::new(),
            }),
        )
    };
    let k = integer(Operator::Free("k".into()))?;
    let z = integer(Operator::Free("z".into()))?;
    let minus_one = Rational::from_ratio(-1, 1, &mut budget()?)?;
    let zero = Rational::zero();
    let one = Rational::one();
    let two = Rational::from_ratio(2, 1, &mut budget()?)?;
    let low = integer(Operator::Rational(minus_one.clone()))?;
    let middle = integer(Operator::Rational(zero.clone()))?;
    let high = integer(Operator::Rational(one))?;
    let wide_high = integer(Operator::Rational(two))?;
    let range = predicate(
        &mut cas,
        &header,
        PredicateKind::IntegerRange,
        &[k.clone(), low.clone(), high],
    )?;
    let wide_range = predicate(
        &mut cas,
        &header,
        PredicateKind::IntegerRange,
        &[k.clone(), low.clone(), wide_high],
    )?;
    let negative_equality = predicate(&mut cas, &header, PredicateKind::Equal, &[k.clone(), low])?;
    let zero_equality = predicate(
        &mut cas,
        &header,
        PredicateKind::Equal,
        &[k.clone(), middle.clone()],
    )?;
    let zero_expression = admit(
        &mut cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::Equal),
            binding: None,
            operands: vec![
                Reference::Existing(k.clone()),
                Reference::Existing(middle.clone()),
            ],
        }),
    )?;
    let foreign_expression = admit(
        &mut cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::Equal),
            binding: None,
            operands: vec![Reference::Existing(z), Reference::Existing(middle)],
        }),
    )?;
    let relative = ambient_domain == AmbientDomain::Assignments;
    let range_domain = if relative {
        Some(admit(
            &mut cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: ambient_domain.clone(),
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(ambient.clone()),
                    predicate: Reference::Existing(range.clone()),
                },
            }),
        )?)
    } else {
        None
    };
    let cell_base = range_domain.as_ref().unwrap_or(&ambient).clone();
    let negative = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient_domain.clone(),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(cell_base.clone()),
                predicate: Reference::Existing(negative_equality.clone()),
            },
        }),
    )?;
    let zero_cell = admit(
        &mut cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(header.clone()),
            scope: Vec::new(),
            ambient: ambient_domain.clone(),
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(cell_base),
                predicate: Reference::Existing(zero_equality.clone()),
            },
        }),
    )?;
    let domain = if let Some(domain) = range_domain {
        domain
    } else {
        admit(
            &mut cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(header.clone()),
                scope: Vec::new(),
                ambient: ambient_domain,
                expression: RegionExpr::Union(vec![
                    Reference::Existing(negative.clone()),
                    Reference::Existing(zero_cell.clone()),
                ]),
            }),
        )?
    };
    let context = admit(
        &mut cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let bound_statement = Statement::PredicateFact {
        region: domain.clone(),
        predicate: range.clone(),
    };
    let selector_certificate = crate::region_check::SelectorPartition {
        context: context.clone(),
        base: ambient,
        domain: domain.clone(),
        selector: k.clone(),
        lower: minus_one.clone(),
        upper: zero.clone(),
        cells: vec![negative.clone(), zero_cell.clone()],
    };
    let bound_certificate = if relative {
        Certificate::SelectorPartition(Box::new(selector_certificate.clone()))
    } else {
        Certificate::Region(crate::region_check::evidence(
            &mut cas,
            &bound_statement,
            &mut budget()?,
        )?)
    };
    let bounds = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: bound_statement,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: bound_certificate,
        }],
        &mut budget()?,
    )?;
    let wide_statement = Statement::PredicateFact {
        region: domain.clone(),
        predicate: wide_range,
    };
    let wide_bounds = if relative {
        bounds.clone()
    } else {
        let wide_certificate =
            crate::region_check::evidence(&mut cas, &wide_statement, &mut budget()?)?;
        cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: context.clone(),
                conclusion: wide_statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate: Certificate::Region(wide_certificate),
            }],
            &mut budget()?,
        )?
    };
    let cover_statement = Statement::Cover {
        domain: domain.clone(),
        members: vec![negative.clone(), zero_cell.clone()],
    };
    let cover_certificate = if relative {
        Certificate::SelectorPartition(Box::new(selector_certificate.clone()))
    } else {
        Certificate::Region(crate::region_check::evidence(
            &mut cas,
            &cover_statement,
            &mut budget()?,
        )?)
    };
    let cover = cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: cover_statement,
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: cover_certificate,
        }],
        &mut budget()?,
    )?;
    let mut subsets = Vec::new();
    for cell in [&negative, &zero_cell] {
        let statement = Statement::Subset {
            subset: cell.clone(),
            superset: domain.clone(),
        };
        let certificate = if relative {
            Certificate::None
        } else {
            Certificate::Region(crate::region_check::evidence(
                &mut cas,
                &statement,
                &mut budget()?,
            )?)
        };
        subsets.push(cas.check_proof(
            &context,
            &[ApplicationDraft {
                rule: if relative {
                    Primitive::RegionConstruct
                } else {
                    Primitive::RegionDecide
                },
                context: context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            }],
            &mut budget()?,
        )?);
    }
    let nodes = [
        Node {
            domain: domain.clone(),
            binders: vec![k.clone()],
            constraints: Vec::new(),
            form: Form::IntegerCells {
                binder: k.clone(),
                lower: minus_one.clone(),
                upper: zero,
                bounds: 0,
                cover: 1,
                edges: vec![
                    Edge {
                        cell: negative.clone(),
                        target: 1,
                        within_parent: Some(3),
                        into_target: None,
                    },
                    Edge {
                        cell: zero_cell.clone(),
                        target: 2,
                        within_parent: Some(4),
                        into_target: None,
                    },
                ],
            },
        },
        Node {
            domain: negative,
            binders: vec![k.clone()],
            constraints: Vec::new(),
            form: Form::Future { child: 0 },
        },
        Node {
            domain: zero_cell,
            binders: vec![k.clone()],
            constraints: Vec::new(),
            form: Form::Future { child: 1 },
        },
    ];
    Ok(Fixture {
        cas,
        header,
        context,
        domain,
        k,
        range,
        minus_one,
        zero_expression,
        foreign_expression,
        negative_equality,
        zero_equality,
        nodes,
        bounds,
        cover,
        wide_bounds,
        subsets,
        selector_certificate: relative.then_some(selector_certificate),
    })
}

/// `test:unit:lc-future-union-source-frame-selector-cover`.
#[test]
fn source_frame_selector_cover_is_checked() -> TestResult {
    let frame = source_frame_fixture()?;
    assert_eq!(frame.nodes.len(), 3);
    assert_ne!(frame.header, frame.k);
    let bytes = frame.cover.bytes;
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let imported = receiver.inspect(&bytes, &mut budget()?)?;
    assert_eq!(imported.bytes, bytes);
    assert!(imported.is_unconditional());
    Ok(())
}

/// Build the same relative two-cell theorem over an independently chosen base.
fn relative_cover_on_base(frame: &mut Fixture, base: &Handle) -> TestResult<VerifiedWitness> {
    let region = |base: &Handle, predicate: &Handle| RegionDraft {
        header: Reference::Existing(frame.header.clone()),
        scope: Vec::new(),
        ambient: AmbientDomain::Assignments,
        expression: RegionExpr::GuardTrue {
            base: Reference::Existing(base.clone()),
            predicate: Reference::Existing(predicate.clone()),
        },
    };
    let domain = admit(&mut frame.cas, Draft::Region(region(base, &frame.range)))?;
    let negative = admit(
        &mut frame.cas,
        Draft::Region(region(&domain, &frame.negative_equality)),
    )?;
    let zero = admit(
        &mut frame.cas,
        Draft::Region(region(&domain, &frame.zero_equality)),
    )?;
    let context = admit(
        &mut frame.cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(frame.header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    Ok(frame.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: vec![negative.clone(), zero.clone()],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(
                crate::region_check::SelectorPartition {
                    context: context.clone(),
                    base: base.clone(),
                    domain,
                    selector: frame.k.clone(),
                    lower: frame.minus_one.clone(),
                    upper: Rational::zero(),
                    cells: vec![negative, zero],
                },
            )),
        }],
        &mut budget()?,
    )?)
}

/// A selector fact follows its member cell through a later guard.
/// ´test:unit:lc-future-union-nested-selector-fact´
#[test]
fn nested_selector_fact_reaches_member_cell() -> TestResult {
    let mut frame = source_frame_fixture()?;
    let member = frame.nodes[1].domain.clone();
    let descendant = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(member),
                predicate: Reference::Existing(frame.foreign_expression.clone()),
            },
        }),
    )?;
    let certificate = frame
        .selector_certificate
        .clone()
        .ok_or("selector certificate")?;
    let witness = frame.cas.check_proof(
        &frame.context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: frame.context.clone(),
            conclusion: Statement::PredicateFact {
                region: descendant,
                predicate: frame.negative_equality.clone(),
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(certificate)),
        }],
        &mut budget()?,
    )?;
    assert!(witness.is_unconditional());
    Ok(())
}

/// A selector range is found through a later admissible guard.
/// ´test:unit:lc-future-union-selector-ancestor-range´
#[test]
fn selector_range_reaches_guarded_domain() -> TestResult {
    let mut frame = source_frame_fixture()?;
    let guarded = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(frame.domain.clone()),
                predicate: Reference::Existing(frame.foreign_expression.clone()),
            },
        }),
    )?;
    let mut cells = Vec::new();
    for equality in [&frame.negative_equality, &frame.zero_equality] {
        cells.push(admit(
            &mut frame.cas,
            Draft::Region(RegionDraft {
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::GuardTrue {
                    base: Reference::Existing(guarded.clone()),
                    predicate: Reference::Existing(equality.clone()),
                },
            }),
        )?);
    }
    let mut certificate = frame
        .selector_certificate
        .clone()
        .ok_or("selector certificate")?;
    certificate.domain = guarded.clone();
    certificate.cells.clone_from(&cells);
    let witness = frame.cas.check_proof(
        &frame.context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: frame.context.clone(),
            conclusion: Statement::Cover {
                domain: guarded,
                members: cells,
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(certificate)),
        }],
        &mut budget()?,
    )?;
    assert!(witness.is_unconditional());
    Ok(())
}

/// `test:unit:lc-future-union-relative-selector-preserves-source-base`.
#[test]
fn relative_selector_keeps_repeated_source_and_empty_base() -> TestResult {
    let mut frame = source_frame_fixture()?;
    let real = Sort::Value(AtomicSort::Scalar(crate::model::Field::Real));
    let mut free = |name: &str| {
        admit(
            &mut frame.cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                sort: real.clone(),
                operator: Operator::Free(name.into()),
                binding: None,
                operands: Vec::new(),
            }),
        )
    };
    let a = free("a")?;
    let alpha = free("alpha")?;
    let mixed = predicate(
        &mut frame.cas,
        &frame.header,
        PredicateKind::Equal,
        &[a, alpha],
    )?;
    let ambient = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Ambient,
        }),
    )?;
    let guarded = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(ambient),
                predicate: Reference::Existing(mixed.clone()),
            },
        }),
    )?;
    let repeated = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(guarded),
                predicate: Reference::Existing(mixed),
            },
        }),
    )?;
    let repeated_cover = relative_cover_on_base(&mut frame, &repeated)?;
    assert!(repeated_cover.is_unconditional());
    let empty = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::Empty,
        }),
    )?;
    let empty_cover = relative_cover_on_base(&mut frame, &empty)?;
    assert!(empty_cover.is_unconditional());
    Ok(())
}

/// `test:unit:lc-future-union-relative-selector-singleton`.
#[test]
fn relative_selector_singleton_has_one_exact_cell() -> TestResult {
    let mut frame = source_frame_fixture()?;
    let mut setup = budget()?;
    let source = frame
        .cas
        .state
        .region(frame.cas.checked(&frame.domain, &mut setup)?, &mut setup)?;
    let RegionExpr::GuardTrue { base, .. } = source.expression else {
        return Err("source range".into());
    };
    let base = frame.cas.handle(base);
    let lower = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Integer),
            operator: Operator::Rational(frame.minus_one.clone()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let upper = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Integer),
            operator: Operator::Rational(Rational::zero()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let range = predicate(
        &mut frame.cas,
        &frame.header,
        PredicateKind::IntegerRange,
        &[frame.k.clone(), lower, upper],
    )?;
    let region = |base: &Handle, predicate: &Handle| RegionDraft {
        header: Reference::Existing(frame.header.clone()),
        scope: Vec::new(),
        ambient: AmbientDomain::Assignments,
        expression: RegionExpr::GuardTrue {
            base: Reference::Existing(base.clone()),
            predicate: Reference::Existing(predicate.clone()),
        },
    };
    let domain = admit(&mut frame.cas, Draft::Region(region(&base, &range)))?;
    let cell = admit(
        &mut frame.cas,
        Draft::Region(region(&domain, &frame.negative_equality)),
    )?;
    let context = admit(
        &mut frame.cas,
        Draft::Context(ContextDraft::Root {
            header: Reference::Existing(frame.header.clone()),
            admissible: Reference::Existing(domain.clone()),
            assumptions: Vec::new(),
        }),
    )?;
    let witness = frame.cas.check_proof(
        &context,
        &[ApplicationDraft {
            rule: Primitive::RegionDecide,
            context: context.clone(),
            conclusion: Statement::Cover {
                domain: domain.clone(),
                members: vec![cell.clone()],
            },
            premises: Vec::new(),
            substitutions: Vec::new(),
            certificate: Certificate::SelectorPartition(Box::new(
                crate::region_check::SelectorPartition {
                    context: context.clone(),
                    base,
                    domain,
                    selector: frame.k.clone(),
                    lower: frame.minus_one.clone(),
                    upper: frame.minus_one.clone(),
                    cells: vec![cell],
                },
            )),
        }],
        &mut budget()?,
    )?;
    assert!(witness.is_unconditional());
    let mut receiver = Cas::new(Limits::blind_cubic())?;
    let replayed = receiver.inspect(&witness.bytes, &mut budget()?)?;
    assert_eq!(replayed.bytes, witness.bytes);
    assert!(replayed.is_unconditional());
    Ok(())
}

/// `test:unit:lc-future-union-relative-selector-refusals`.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the relative partition fixture checks each resource and malformed claim independently"
)]
fn relative_selector_partition_refuses_changed_claims() -> TestResult {
    let frame = source_frame_fixture()?;
    let mut setup = budget()?;
    let domain = frame
        .cas
        .state
        .region(frame.cas.checked(&frame.domain, &mut setup)?, &mut setup)?;
    let RegionExpr::GuardTrue { base, .. } = domain.expression else {
        return Err("range guard".into());
    };
    let original = crate::region_check::SelectorPartition {
        context: frame.context.clone(),
        base: frame.cas.handle(base),
        domain: frame.domain.clone(),
        selector: frame.k.clone(),
        lower: frame.minus_one.clone(),
        upper: Rational::zero(),
        cells: frame.nodes[1..]
            .iter()
            .map(|node| node.domain.clone())
            .collect(),
    };
    let draft = |certificate: crate::region_check::SelectorPartition| ApplicationDraft {
        rule: Primitive::RegionDecide,
        context: frame.context.clone(),
        conclusion: Statement::Cover {
            domain: frame.domain.clone(),
            members: certificate.cells.clone(),
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::SelectorPartition(Box::new(certificate)),
    };
    let mut measured = budget()?;
    crate::region_check::selector_partition(
        &frame.cas,
        &draft(original.clone()),
        &[],
        &mut measured,
    )?;
    assert_eq!(measured.usage().work, 2_028);
    let mut exact_work = Limits::blind_cubic();
    exact_work.work = 2_028;
    crate::region_check::selector_partition(
        &frame.cas,
        &draft(original.clone()),
        &[],
        &mut Budget::new(exact_work)?,
    )?;
    let mut short_work = Limits::blind_cubic();
    short_work.work = 2_027;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &draft(original.clone()),
            &[],
            &mut Budget::new(short_work)?
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    let mut exact_bytes = Limits::blind_cubic();
    exact_bytes.staged_payload_bytes = 48;
    crate::region_check::selector_partition(
        &frame.cas,
        &draft(original.clone()),
        &[],
        &mut Budget::new(exact_bytes)?,
    )?;
    let mut short_bytes = Limits::blind_cubic();
    short_bytes.staged_payload_bytes = 47;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &draft(original.clone()),
            &[],
            &mut Budget::new(short_bytes)?
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ))
    );
    let mut short_cells = Limits::blind_cubic();
    short_cells.region_cells = 1;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &draft(original.clone()),
            &[],
            &mut Budget::new(short_cells)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::RegionCells,
                ..
            }
        ))
    );
    let mut changed = original.clone();
    changed.base = frame.domain.clone();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.upper = Rational::one();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.cells.reverse();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.cells.pop();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.cells[1] = changed.cells[0].clone();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed_claim = draft(original.clone());
    if let Statement::Cover { members, .. } = &mut changed_claim.conclusion {
        members[1] = members[0].clone();
    }
    assert!(
        crate::region_check::selector_partition(&frame.cas, &changed_claim, &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original.clone();
    changed.context = frame.domain.clone();
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    let mut changed = original;
    changed.selector = frame.zero_expression;
    assert!(
        crate::region_check::selector_partition(&frame.cas, &draft(changed), &[], &mut budget()?)
            .is_err()
    );
    Ok(())
}

/// Compose two checked source cells and physical child tails.
#[test]
#[expect(
    clippy::too_many_lines,
    reason = "the fixture binds two independent child rays to the checked finite selector cover"
)]
fn integer_cell_bridge_frame_is_checked() -> TestResult {
    use crate::enclosure::lc_affine_fibre::PiAffine;
    use crate::enclosure::lc_future_fibre_map::{
        Coordinates, ExpectedAttachment, ObservationCoordinates, check_pending_attachment,
        elaborate,
    };
    use crate::enclosure::lc_future_ray::future_ray_test_request;
    use crate::enclosure::lc_joint::Question;
    let mut frame = source_frame_fixture()?;
    let fact_draft = ApplicationDraft {
        rule: Primitive::RegionDecide,
        context: frame.context.clone(),
        conclusion: Statement::PredicateFact {
            region: frame.nodes[1].domain.clone(),
            predicate: frame.negative_equality.clone(),
        },
        premises: Vec::new(),
        substitutions: Vec::new(),
        certificate: Certificate::SelectorPartition(Box::new(
            frame
                .selector_certificate
                .clone()
                .ok_or("selector certificate")?,
        )),
    };
    let mut fact_budget = budget()?;
    crate::region_check::selector_partition(&frame.cas, &fact_draft, &[], &mut fact_budget)
        .expect("selector cell predicate fact");
    assert_eq!(fact_budget.usage().work, 2_026);
    let mut short_fact = Limits::blind_cubic();
    short_fact.work = 2_025;
    assert!(
        crate::region_check::selector_partition(
            &frame.cas,
            &fact_draft,
            &[],
            &mut Budget::new(short_fact)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    let mut free = |name: &str, sort: Sort| -> TestResult<Handle> {
        admit(
            &mut frame.cas,
            Draft::Expression(ExpressionDraft {
                space: None,
                header: Reference::Existing(frame.header.clone()),
                scope: Vec::new(),
                sort,
                operator: Operator::Free(name.into()),
                binding: None,
                operands: Vec::new(),
            }),
        )
    };
    let real = Sort::Value(AtomicSort::Scalar(crate::model::Field::Real));
    let coordinates = Coordinates {
        rate: free("a", real.clone())?,
        initial: free("alpha", real.clone())?,
        clock: None,
        offset: None,
        observations: vec![ObservationCoordinates {
            time: Some(free("t", real.clone())?),
            error: None,
            turn: free("turn", Sort::Value(AtomicSort::Integer))?,
        }],
    };
    let future = free("r", real)?;
    let child = future_ray_test_request(&frame.cas)?;
    let mut second = child.clone();
    second.branches[0].id = 1;
    let mut source_root = child.clone();
    source_root.branches.push(second.branches[0].clone());
    let source = &child.branches[0].source;
    let fibre = elaborate(
        &mut frame.cas,
        &frame.header,
        source,
        child.form,
        &coordinates,
        &future,
        &mut budget()?,
    )?;
    let constraints: Vec<_> = std::iter::once(fibre.rate_positive.clone())
        .chain(
            fibre
                .occurrences
                .iter()
                .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
        )
        .collect();
    let mut variables = fibre.coordinates.clone();
    variables.push(frame.k.clone());
    let question = Question {
        context: frame.context.clone(),
        variables,
        constraints: constraints.clone(),
        predicates: constraints,
        denominators: vec![fibre.coordinates[0].clone()],
        queries: vec![fibre.future_phase],
        solve_problem: None,
        solve_domain: None,
    };
    let roles = (0..fibre.coordinates.len())
        .map(u32::try_from)
        .collect::<Result<Vec<_>, _>>()?;
    let occurrences = (0..fibre.occurrences.len())
        .map(|index| Ok([u32::try_from(index * 2 + 1)?, u32::try_from(index * 2 + 2)?]))
        .collect::<Result<Vec<_>, std::num::TryFromIntError>>()?;
    let receipt = frame.cas.construct_lc_future_ray(&child, &mut budget()?)?;
    let checked =
        frame
            .cas
            .retain_checked_future_ray(receipt, &question.context, &mut budget()?)?;
    let start = PiAffine::rational(child.reference.clone());
    let expected = ExpectedAttachment {
        question: &question,
        cell: &frame.nodes[1].domain,
        sources: &source_root,
        coordinates: &coordinates,
        roles: &roles,
        occurrences: &occurrences,
        leaf_guards: &[],
        initial_restrictions: &[],
        branch: [0, 0],
        future_time: &future,
        child: &child,
        checked: &checked,
        start: &start,
    };
    check_pending_attachment(&mut frame.cas, &expected, &mut budget()?)?;
    let first_forward = frame.cas.check_lc_future_fibre_map(
        &expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Forward,
        &[],
        &[],
        &mut budget()?,
    )?;
    let root = crate::enclosure::lc_future_fibre_map::domain::complete(
        &mut frame.cas,
        &question,
        &frame.nodes[1].domain,
        &mut budget()?,
    )?;
    let targets = crate::enclosure::lc_future_fibre_map::domain::true_guard_targets(
        &frame.cas,
        &frame.header,
        &root,
        &mut budget()?,
    )?;
    let nonzero = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Boolean),
            operator: Operator::Predicate(PredicateKind::NonZero),
            binding: None,
            operands: vec![Reference::Existing(coordinates.rate.clone())],
        }),
    )?;
    let sources: Vec<_> = std::iter::once(fibre.rate_positive.clone())
        .chain(
            fibre
                .occurrences
                .iter()
                .flat_map(|item| [item.lower.clone(), item.upper.clone()]),
        )
        .chain(std::iter::once(nonzero))
        .collect();
    let root_paths: Vec<_> = targets
        .iter()
        .map(|target| {
            let source = if target == &frame.negative_equality || target == &frame.range {
                0
            } else {
                u32::try_from(
                    sources
                        .iter()
                        .position(|item| item == target)
                        .ok_or("source")?,
                )?
            };
            Ok(
                crate::enclosure::lc_future_fibre_map::direction::OccurrencePath::identity_for_test(
                    source,
                ),
            )
        })
        .collect::<TestResult<_>>()?;
    let first_lift = frame.cas.check_lc_future_fibre_map(
        &expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Lifting,
        &[],
        &root_paths,
        &mut budget()?,
    )?;
    let wrong_paths: Vec<_> = targets
        .iter()
        .map(|target| {
            let source = if target == &frame.negative_equality || target == &frame.range {
                1
            } else {
                u32::try_from(
                    sources
                        .iter()
                        .position(|item| item == target)
                        .ok_or("source")?,
                )?
            };
            Ok(
                crate::enclosure::lc_future_fibre_map::direction::OccurrencePath::identity_for_test(
                    source,
                ),
            )
        })
        .collect::<TestResult<_>>()?;
    assert!(
        frame
            .cas
            .check_lc_future_fibre_map(
                &expected,
                crate::enclosure::lc_future_fibre_map::direction::Direction::Lifting,
                &[],
                &wrong_paths,
                &mut budget()?,
            )
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let second_receipt = frame.cas.construct_lc_future_ray(&second, &mut budget()?)?;
    let second_checked =
        frame
            .cas
            .retain_checked_future_ray(second_receipt, &question.context, &mut budget()?)?;
    let second_expected = ExpectedAttachment {
        cell: &frame.nodes[2].domain,
        branch: [1, 0],
        child: &second,
        checked: &second_checked,
        ..expected
    };
    let second_forward = frame.cas.check_lc_future_fibre_map(
        &second_expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Forward,
        &[],
        &[],
        &mut budget()?,
    )?;
    let second_root = crate::enclosure::lc_future_fibre_map::domain::complete(
        &mut frame.cas,
        &question,
        &frame.nodes[2].domain,
        &mut budget()?,
    )?;
    let second_targets = crate::enclosure::lc_future_fibre_map::domain::true_guard_targets(
        &frame.cas,
        &frame.header,
        &second_root,
        &mut budget()?,
    )?;
    let second_paths: Vec<_> = second_targets
        .iter()
        .map(|target| {
            let source = if target == &frame.zero_equality || target == &frame.range {
                0
            } else {
                u32::try_from(
                    sources
                        .iter()
                        .position(|item| item == target)
                        .ok_or("source")?,
                )?
            };
            Ok(
                crate::enclosure::lc_future_fibre_map::direction::OccurrencePath::identity_for_test(
                    source,
                ),
            )
        })
        .collect::<TestResult<_>>()?;
    let second_lift = frame.cas.check_lc_future_fibre_map(
        &second_expected,
        crate::enclosure::lc_future_fibre_map::direction::Direction::Lifting,
        &[],
        &second_paths,
        &mut budget()?,
    )?;
    assert_ne!(second_forward.judgment(), second_lift.judgment());
    let mut selectors = Vec::new();
    for (cell, predicate) in [
        (&frame.nodes[1].domain, &frame.negative_equality),
        (&frame.nodes[2].domain, &frame.zero_equality),
    ] {
        let statement = Statement::PredicateFact {
            region: cell.clone(),
            predicate: predicate.clone(),
        };
        let certificate = Certificate::SelectorPartition(Box::new(
            frame
                .selector_certificate
                .clone()
                .ok_or("selector certificate")?,
        ));
        selectors.push(frame.cas.check_proof(
            &frame.context,
            &[ApplicationDraft {
                rule: Primitive::RegionDecide,
                context: frame.context.clone(),
                conclusion: statement,
                premises: Vec::new(),
                substitutions: Vec::new(),
                certificate,
            }],
            &mut budget()?,
        )?);
    }
    let selectors: [VerifiedWitness; 2] = selectors.try_into().map_err(|_| "selectors")?;
    let pi = match &child.branches[0].source {
        crate::enclosure::lc_future_ray::FutureRaySource::Timing(source, _) => {
            source.pi.clone().check(&mut budget()?)?
        }
        _ => return Err("expected timing source".into()),
    };
    let horizon_start = PiAffine::rational(Rational::from_ratio(10, 1, &mut budget()?)?);
    let horizon_end = PiAffine::rational(Rational::from_ratio(1001, 100, &mut budget()?)?);
    let foreign_value = admit(
        &mut frame.cas,
        Draft::Expression(ExpressionDraft {
            space: None,
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            sort: Sort::Value(AtomicSort::Scalar(crate::model::Field::Real)),
            operator: Operator::Rational(Rational::one()),
            binding: None,
            operands: Vec::new(),
        }),
    )?;
    let foreign_guard = predicate(
        &mut frame.cas,
        &frame.header,
        PredicateKind::Equal,
        &[coordinates.rate.clone(), foreign_value],
    )?;
    let foreign_cell = admit(
        &mut frame.cas,
        Draft::Region(RegionDraft {
            header: Reference::Existing(frame.header.clone()),
            scope: Vec::new(),
            ambient: AmbientDomain::Assignments,
            expression: RegionExpr::GuardTrue {
                base: Reference::Existing(frame.nodes[1].domain.clone()),
                predicate: Reference::Existing(foreign_guard),
            },
        }),
    )?;
    let mut foreign_nodes = frame.nodes.clone();
    foreign_nodes[1].domain = foreign_cell;
    let original = super::cover::Original {
        question: &question,
        domain: &frame.domain,
        rest: None,
        child_count: 2,
    };
    assert!(
        super::inventory::check_selector_product(
            &frame.cas,
            &original,
            &foreign_nodes,
            std::slice::from_ref(&frame.k),
            &mut budget()?,
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let children = [child, second];
    let receipts = [checked, second_checked];
    let forwards = [
        first_forward.judgment().clone(),
        second_forward.judgment().clone(),
    ];
    let lifts = [
        first_lift.judgment().clone(),
        second_lift.judgment().clone(),
    ];
    let mut bridge_nodes = frame.nodes.clone();
    for node in &mut bridge_nodes {
        node.binders.clone_from(&question.variables);
        node.constraints.clone_from(&question.constraints);
    }
    let bridge_authorities = [
        &frame.bounds,
        &frame.cover,
        &frame.wide_bounds,
        &frame.subsets[0],
        &frame.subsets[1],
    ];
    let selector_facts = [&selectors[0], &selectors[1]];
    let selector_values = [frame.minus_one.clone(), Rational::zero()];
    let branches = [[0, 0], [1, 0]];
    let bridge_input = super::inventory::LeafBridgeInventoryInput {
        original,
        sources: &source_root,
        start: &horizon_start,
        nodes: &bridge_nodes,
        cover_authorities: &bridge_authorities,
        selectors: std::slice::from_ref(&frame.k),
        selector_values: &selector_values,
        selector_facts: &selector_facts,
        expected_children: &children,
        receipts: &receipts,
        bridges: &forwards,
        branches: &branches,
    };
    let checked_lines = super::inventory::check_leaf_bridge_lines(
        &frame.cas,
        &bridge_input,
        &horizon_start,
        &pi,
        &mut budget()?,
    )?;
    let checked_view = checked_lines.view(&bridge_input);
    for (child, branch) in receipts.iter().zip([0_u32, 0]) {
        assert!(checked_view.contains_child(child, Some(branch), &mut budget()?)?);
    }
    let wraps = [
        super::faces::WrapRange {
            first: Rational::one(),
            last: Rational::from_ratio(3, 1, &mut budget()?)?,
        },
        super::faces::WrapRange {
            first: Rational::one(),
            last: Rational::from_ratio(3, 1, &mut budget()?)?,
        },
    ];
    let cuts = [horizon_start.clone(), horizon_end.clone()];
    let faces = super::inventory::checked_inventory_faces(
        &checked_view,
        &super::faces::PieceWindow {
            wraps: &wraps,
            start: &horizon_start,
            end: &horizon_end,
            cuts: &cuts,
            max_copies: 6,
        },
        &pi,
        &mut budget()?,
    )?;
    super::window::check_all_faces_full(&faces, &mut budget()?)?;
    assert!(
        super::inventory::check_leaf_bridge_inventory(
            &frame.cas,
            &super::inventory::LeafBridgeInventoryInput {
                bridges: &forwards[..1],
                ..bridge_input
            },
            &mut budget()?,
        )
        .is_err()
    );
    let mut composed_budget = budget()?;
    super::inventory::check_two_leaf_full_ray(
        &frame.cas,
        &frame,
        &question,
        &source_root,
        &children,
        &receipts,
        &forwards,
        &lifts,
        &selectors,
        &horizon_start,
        &horizon_end,
        &pi,
        &mut composed_budget,
    )?;
    assert_eq!(composed_budget.usage().work, 54_725_460);
    let mut one_below_limits = Limits::blind_cubic();
    one_below_limits.work = 54_725_459;
    assert!(
        super::inventory::check_two_leaf_full_ray(
            &frame.cas,
            &frame,
            &question,
            &source_root,
            &children,
            &receipts,
            &forwards,
            &lifts,
            &selectors,
            &horizon_start,
            &horizon_end,
            &pi,
            &mut Budget::new(one_below_limits)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::Work,
                ..
            }
        ))
    );
    let dependencies: Vec<_> = forwards
        .iter()
        .map(|handle| (super::dependencies::Role::Forward, handle))
        .chain(
            lifts
                .iter()
                .map(|handle| (super::dependencies::Role::Lift, handle)),
        )
        .collect();
    let mut wire_budget = budget()?;
    let wire = super::dependencies::encode(&frame.cas, &dependencies, &mut wire_budget)?;
    super::dependencies::matches(&frame.cas, &wire, &dependencies, &mut wire_budget)?;
    assert_eq!(wire.len(), 66_165);
    assert_eq!(wire_budget.usage().work, 595_200);
    let mut exact_match_input = Limits::blind_cubic();
    exact_match_input.witness_bytes = 66_165;
    super::dependencies::matches(
        &frame.cas,
        &wire,
        &dependencies,
        &mut Budget::new(exact_match_input)?,
    )?;
    let mut one_below_match_input = Limits::blind_cubic();
    one_below_match_input.witness_bytes = 66_164;
    assert!(
        super::dependencies::matches(
            &frame.cas,
            &wire,
            &dependencies,
            &mut Budget::new(one_below_match_input)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::WitnessBytes,
                ..
            }
        ) && fault.location == super::AT)
    );
    let mut exact_wire_output = Limits::blind_cubic();
    exact_wire_output.witness_bytes = 66_165;
    assert_eq!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(exact_wire_output)?,
        )?,
        wire
    );
    let mut one_below_wire_output = Limits::blind_cubic();
    one_below_wire_output.witness_bytes = 66_164;
    assert!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(one_below_wire_output)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::WitnessBytes,
                ..
            }
        ) && fault.location == super::AT)
    );
    let mut one_below_wire_work = Limits::blind_cubic();
    one_below_wire_work.work = 595_199;
    let mut work_budget = Budget::new(one_below_wire_work)?;
    let same_wire = super::dependencies::encode(&frame.cas, &dependencies, &mut work_budget)?;
    assert_eq!(same_wire, wire);
    assert!(
        super::dependencies::matches(&frame.cas, &wire, &dependencies, &mut work_budget)
            .is_err_and(|fault| matches!(
                fault.kind,
                crate::FaultKind::Exhausted {
                    budget: crate::budget::BudgetKind::Work,
                    ..
                }
            ))
    );
    let mut one_below_wire_bytes = Limits::blind_cubic();
    one_below_wire_bytes.staged_payload_bytes = 66_260;
    assert!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(one_below_wire_bytes)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ) && fault.location == super::AT)
    );
    let mut exact_wire_bytes = Limits::blind_cubic();
    exact_wire_bytes.staged_payload_bytes = 66_261;
    assert_eq!(
        super::dependencies::encode(
            &frame.cas,
            &dependencies,
            &mut Budget::new(exact_wire_bytes)?,
        )?,
        wire
    );
    let mut reordered = dependencies.clone();
    reordered.swap(0, 1);
    assert!(
        super::dependencies::matches(&frame.cas, &wire, &reordered, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let role_start = wire.len() - dependencies.len() * 5;
    let mut wrong_role = wire.clone();
    wrong_role[role_start] = 2;
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_role, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut wrong_index = wire.clone();
    wrong_index[role_start + 1..role_start + 5].copy_from_slice(&u32::MAX.to_le_bytes());
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_index, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let shared = [
        (super::dependencies::Role::Forward, &forwards[0]),
        (super::dependencies::Role::Lift, &forwards[0]),
    ];
    let shared_wire = super::dependencies::encode(&frame.cas, &shared, &mut budget()?)?;
    assert_eq!(&shared_wire[1..5], &1_u32.to_le_bytes());
    super::dependencies::matches(&frame.cas, &shared_wire, &shared, &mut budget()?)?;
    let distinct = [
        (super::dependencies::Role::Forward, &forwards[0]),
        (super::dependencies::Role::Forward, &forwards[1]),
        (super::dependencies::Role::Lift, &forwards[0]),
    ];
    let distinct_wire = super::dependencies::encode(&frame.cas, &distinct, &mut budget()?)?;
    let mut exact_match_stage = Limits::blind_cubic();
    exact_match_stage.staged_payload_bytes = 32;
    super::dependencies::matches(
        &frame.cas,
        &distinct_wire,
        &distinct,
        &mut Budget::new(exact_match_stage)?,
    )?;
    let mut short_match_stage = Limits::blind_cubic();
    short_match_stage.staged_payload_bytes = 31;
    assert!(
        super::dependencies::matches(
            &frame.cas,
            &distinct_wire,
            &distinct,
            &mut Budget::new(short_match_stage)?,
        )
        .is_err_and(|fault| matches!(
            fault.kind,
            crate::FaultKind::Exhausted {
                budget: crate::budget::BudgetKind::StagedPayloadBytes,
                ..
            }
        ))
    );
    let first_end = 9 + usize::try_from(u32::from_le_bytes(distinct_wire[5..9].try_into()?))?;
    let second_end = first_end
        + 4
        + usize::try_from(u32::from_le_bytes(
            distinct_wire[first_end..first_end + 4].try_into()?,
        ))?;
    let mut permuted = vec![distinct_wire[0]];
    permuted.extend_from_slice(&2_u32.to_le_bytes());
    permuted.extend_from_slice(&distinct_wire[first_end..second_end]);
    permuted.extend_from_slice(&distinct_wire[5..first_end]);
    permuted.extend_from_slice(&distinct_wire[second_end..]);
    let references = permuted.len() - distinct.len() * 5;
    permuted[references + 1..references + 5].copy_from_slice(&1_u32.to_le_bytes());
    permuted[references + 6..references + 10].copy_from_slice(&0_u32.to_le_bytes());
    permuted[references + 11..references + 15].copy_from_slice(&1_u32.to_le_bytes());
    assert!(
        super::dependencies::matches(&frame.cas, &permuted, &distinct, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let first_entry_end = 9 + usize::try_from(u32::from_le_bytes(wire[5..9].try_into()?))?;
    let mut duplicate_table = vec![wire[0]];
    duplicate_table.extend_from_slice(&2_u32.to_le_bytes());
    duplicate_table.extend_from_slice(&wire[5..first_entry_end]);
    duplicate_table.extend_from_slice(&wire[5..first_entry_end]);
    duplicate_table.extend_from_slice(&2_u32.to_le_bytes());
    duplicate_table.extend_from_slice(&[0, 0, 0, 0, 0, 1, 1, 0, 0, 0]);
    assert!(
        super::dependencies::matches(&frame.cas, &duplicate_table, &shared, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut wrong_kind = dependencies.clone();
    wrong_kind[0].1 = receipts[0].handle();
    assert!(
        super::dependencies::matches(&frame.cas, &wire, &wrong_kind, &mut budget()?).is_err_and(
            |fault| fault.kind == crate::FaultKind::Invalid(crate::InvalidCode::Reference)
        )
    );
    let mut wrong_version = wire.clone();
    wrong_version[0] += 1;
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_version, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut wrong_count = wire.clone();
    wrong_count[1] += 1;
    assert!(
        super::dependencies::matches(&frame.cas, &wrong_count, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    assert!(
        super::dependencies::matches(
            &frame.cas,
            &wire[..wire.len() - 1],
            &dependencies,
            &mut budget()?
        )
        .is_err_and(|fault| fault.kind
            == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    let mut trailing = wire.clone();
    trailing.push(0);
    assert!(
        super::dependencies::matches(&frame.cas, &trailing, &dependencies, &mut budget()?)
            .is_err_and(|fault| fault.kind
                == crate::FaultKind::Invalid(crate::InvalidCode::UnsupportedCertificate))
    );
    Ok(())
}
