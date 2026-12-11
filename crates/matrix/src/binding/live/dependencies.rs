// SPDX-License-Identifier: AGPL-3.0-only
//! Extract immutable reading and proof closures once and reuse them for every write.

use super::{
    DependencyPolicy, Group, LiveBindingError, ProofDependency, RegionTicket, admission::charge,
};
use crate::{ReadingCoverage, SymbolState};
use nrz_bindings::{
    Budget,
    readings::algebra::{Cas, readings::DependencyInventory},
};
use std::{cell::Cell, rc::Rc};

/// Retained exact admission evidence or the flattened actual operand closure.
#[derive(Debug)]
pub(crate) enum ReadDependencies {
    /// Any write in the shared graph invalidates every reading.
    WholeBase,
    /// One authenticated dependency inventory per admitted reading.
    Entries(Vec<DependencyInventory>),
    /// Every published reading depends on all selected antecedents of its solve.
    Operands,
}

/// Prepare all exact closures before storage allocation or result evaluation.
#[expect(
    clippy::too_many_arguments,
    reason = "sealed group needs every admission component"
)]
pub(crate) fn prepare(
    graph: Rc<Cas>,
    coverage: ReadingCoverage<usize>,
    companions: Vec<crate::CompanionAdapter<usize>>,
    tickets: Vec<RegionTicket>,
    policy: DependencyPolicy,
    format: (u64, nrz_scalar::Precision),
    extent_limit: u64,
    budget: &mut Budget,
) -> Result<Rc<Group>, LiveBindingError> {
    let mut extent = super::extent::Measure::new(extent_limit);
    extent.coverage(&coverage)?;
    for companion in &companions {
        extent.companion(companion)?;
    }
    for ticket in &tickets {
        extent.add(ticket.layout.logical_extent()?)?;
        extent.count(ticket.versions.len())?;
    }
    charge::<DependencyInventory>(coverage.readings().len(), budget)?;
    let mut reads = Vec::new();
    let mut proofs = Vec::new();
    if policy == DependencyPolicy::Entries {
        for (index, adapter) in coverage.readings().iter().enumerate() {
            let inventory = graph.reading_dependencies(adapter.reading().node(), budget)?;
            extent.add(1)?;
            extent.dependency(&inventory)?;
            reads.push(inventory);
            let inventory =
                graph.witness_dependencies(adapter.representation().witness(), budget)?;
            extent.add(3)?; // proof member, reader vector and its one index
            extent.dependency(&inventory)?;
            proofs.push(ProofDependency {
                inventory,
                readers: vec![index],
            });
        }
        for relation in coverage.overlaps() {
            let readers: Vec<_> = coverage
                .readings()
                .iter()
                .enumerate()
                .filter_map(|(index, adapter)| {
                    let left = adapter.reading() == relation.left().reading();
                    let right = adapter.reading() == relation.right().reading();
                    (left || right).then_some(index)
                })
                .collect();
            let inventory = graph.witness_dependencies(relation.witness(), budget)?;
            extent.add(2)?; // proof member and reader vector
            extent.count(readers.len())?;
            extent.dependency(&inventory)?;
            proofs.push(ProofDependency { inventory, readers });
        }
    }
    let homogeneous = homogeneous(&graph, &coverage, &mut extent, budget)?;
    let mut companion_reads = Vec::new();
    // Whole-base writes already invalidate every reader before these fine inventories
    // could be queried. Extract them only for the policy that consumes them.
    if policy == DependencyPolicy::Entries {
        for companion in &companions {
            let inventory = graph.reading_dependencies(companion.companion().node(), budget)?;
            extent.add(1)?;
            extent.dependency(&inventory)?;
            companion_reads.push(inventory);
        }
    }
    let states = (0..coverage.readings().len())
        .map(|_| Cell::new(SymbolState::Pending))
        .collect();
    let mut group = Group {
        extent_limit,
        local_extent: 0,
        complete_extent: 0,
        scope: format.0,
        owner_spot: Cell::new(None),
        precision: format.1,
        graph,
        coverage,
        tickets,
        states,
        reads: match policy {
            DependencyPolicy::Entries => ReadDependencies::Entries(reads),
            DependencyPolicy::WholeBase => ReadDependencies::WholeBase,
        },
        proofs,
        homogeneous,
        companions,
        companion_reads,
        native: Vec::new(),
        antecedents: Vec::new(),
        result_definition: None,
        phasor_inputs: None,
        copies: Vec::new(),
    };
    super::extent::check_group(&mut group, extent_limit)?;
    Ok(Rc::new(group))
}

/// Cache selected symbols while preserving the bindings-owned numerical-only distinction.
fn homogeneous(
    graph: &Rc<Cas>,
    coverage: &ReadingCoverage<usize>,
    extent: &mut super::extent::Measure,
    budget: &mut Budget,
) -> Result<Vec<Option<nrz_bindings::BindingSymbols>>, LiveBindingError> {
    let mut result = Vec::new();
    for adapter in coverage.readings() {
        let reading = adapter.reading();
        let symbols = if reading.numerical_input_point() {
            nrz_bindings::BindingSymbols::from_numerical_point_reading(
                Rc::clone(graph),
                reading,
                budget,
            )
        } else {
            nrz_bindings::BindingSymbols::from_reading(Rc::clone(graph), reading, budget)
        };
        match symbols {
            Ok(symbols) => {
                extent.add(1)?;
                extent.binding_symbols(&symbols)?;
                result.push(Some(symbols));
            }
            // Noncoherent parameter measures remain valid general readings; only the
            // optional coherent homogeneous recipe is unavailable for them.
            Err(
                nrz_bindings::AdmissionError::UnsupportedRecipe
                | nrz_bindings::AdmissionError::ValueMismatch,
            ) => {
                extent.add(1)?;
                result.push(None);
            }
            Err(cause) => return Err(crate::HeapError::from(cause).into()),
        }
    }
    Ok(result)
}
