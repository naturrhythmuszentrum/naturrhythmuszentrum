// SPDX-License-Identifier: AGPL-3.0-only
//! Two certified current means share one actual original voltage reading and one covariance parameter.

use super::reading_testing::{Fixture, TestResult, ledger, meaning};
use super::{blocks, parameters};
use super::{fresh_budget, policy};
use nrz_bindings::{
    BinaryOp, Budget, CompanionKind, ExponentPolicy, Registry,
    readings::{
        CompanionReadingKind, CoordinateNormalization, ParameterErrorReading,
        PhasorBlockCorrespondence, PhasorConvention, PhasorResidualNorm, PhasorResidualTransfer,
        PhasorSolveDefinition,
    },
};
use nrz_matrix::{
    CompanionAdapter, CompanionExecution, DependencyPolicy, EntryTicket, Extent, Heap, HeapLimits,
    PhasorOperand, PhasorSolve, PhasorSolvePublication, PublishedPhasorSolve, ReadingAdapter,
    ReadingBinding, ReadingCoverage, ReadingRegion,
};
use nrz_scalar::{ArithmeticContext, LiteralLimits, Scalar};
use std::rc::Rc;

/// A complete statistical request with every exact result and companion declared before execution.
pub(super) struct Case<P: Scalar> {
    /// Original graph permits independent dependency-inventory inspection.
    pub(super) graph: Rc<nrz_bindings::readings::algebra::Cas>,
    /// Cumulative operation Work after equations, covariance laws, metrics and input/publication plans.
    pub(super) construction: [u64; 4],
    /// Numerical owner of the shared source, both means and all parameter versions.
    pub(super) heap: Heap,
    /// Both current publication plans retain the same original voltage operand.
    pub(super) publications: [PhasorSolvePublication<P>; 2],
    /// Original source whole/scalar views, then source variance and parameter error.
    pub(super) bindings: Vec<ReadingBinding<P>>,
    /// Predeclared exact variance/cross/variance error transports.
    pub(super) exact: [Rc<ParameterErrorReading>; 3],
    /// Actual scalar or complete vector target selected before numerical execution.
    target: usize,
}

/// Original shared voltage and covariance laws with both impedance output groups unoccupied.
pub(super) struct ForwardCase<P: Scalar> {
    /// Unattempted heap carrying the original common voltage and its sources.
    pub(super) heap: Heap,
    /// Original exact graph shared by the declared producers.
    pub(super) graph: Rc<nrz_bindings::readings::algebra::Cas>,
    /// The two original current equations.
    pub(super) definitions: [PhasorSolveDefinition; 2],
    /// Impedance output declarations without occupied roots.
    pub(super) impedance: [blocks::Block; 2],
    /// Original voltage input declaration for identity substitution controls.
    pub(super) voltage_block: blocks::Block,
    /// Two current output inventories.
    pub(super) outputs: [blocks::Block; 2],
    /// Declared coordinate normalizations of the two equations.
    pub(super) frames: [CoordinateNormalization; 2],
    /// Bound common voltage readings.
    pub(super) voltage: Vec<ReadingBinding<P>>,
    /// Actual variance and parameter error sources.
    pub(super) sources: [ReadingBinding<P>; 2],
    /// Exact variance, cross and variance laws.
    pub(super) exact: [Rc<ParameterErrorReading>; 3],
    /// Optional zero-reactance equation on the same voltage and exact graph.
    resonant: Option<(PhasorSolveDefinition, blocks::Block, blocks::Block)>,
}

/// One declared current route's source and output pieces.
type CurrentParts<P> = (
    PhasorResidualTransfer,
    PhasorOperand<P>,
    ReadingCoverage<usize>,
    Vec<nrz_matrix::CompanionAdapter<usize>>,
);

impl<P: Scalar + 'static> ForwardCase<P> {
    /// Remap one impedance declaration to its local unoccupied output group.
    pub(super) fn impedance_parts(
        &self,
        index: usize,
        budget: &mut Budget,
    ) -> TestResult<(
        ReadingCoverage<usize>,
        Vec<nrz_matrix::CompanionAdapter<usize>>,
    )> {
        let block = if index == 2 {
            &self.resonant.as_ref().ok_or("resonant row")?.1
        } else {
            &self.impedance[index]
        };
        let readings = block
            .adapters
            .iter()
            .map(|adapter| remap(adapter, 0, budget))
            .collect::<TestResult<Vec<_>>>()?;
        let companions = block
            .companions
            .iter()
            .map(|item| {
                let [target] = item.targets() else {
                    return Err("one scalar radius target".into());
                };
                let [ticket] = target.entries() else {
                    return Err("one scalar radius position".into());
                };
                let region = match item.companion().kind() {
                    CompanionReadingKind::Radius(CompanionKind::DeterministicBound) => 1,
                    CompanionReadingKind::Radius(CompanionKind::NumericalError) => 2,
                    CompanionReadingKind::Covariance => return Err("radius kind".into()),
                };
                Ok(CompanionAdapter::new(
                    item.companion().clone(),
                    vec![EntryTicket {
                        region,
                        index: ticket.index,
                    }],
                    vec![remap(target, 0, budget)?],
                    budget,
                )?)
            })
            .collect::<TestResult<Vec<_>>>()?;
        Ok((
            ReadingCoverage::new(
                super::tickets(0, &[0, 1, 2, 3]),
                readings,
                block.overlaps.clone(),
                budget,
            )?,
            companions,
        ))
    }

    /// Return one original current transfer, voltage and complete output inventory.
    pub(super) fn current_parts(
        &self,
        index: usize,
        budget: &mut Budget,
    ) -> TestResult<CurrentParts<P>> {
        let (definition, output) = if index == 2 {
            let (definition, _, output) = self.resonant.as_ref().ok_or("resonant row")?;
            (definition, output)
        } else {
            (&self.definitions[index], &self.outputs[index])
        };
        let transfer = PhasorResidualTransfer::new(
            definition.clone(),
            self.frames.clone(),
            PhasorResidualNorm::ComponentEuclidean,
            budget,
        )?;
        Ok((
            transfer,
            operand(&self.voltage, 0, budget)?,
            output.coverage()?,
            output.companions.clone(),
        ))
    }

    /// The zero-reactance equation, when the shared-voltage rebound declared it.
    #[allow(
        dead_code,
        reason = "the resonant point is used by the physics rebound fixture"
    )]
    pub(super) fn resonant_definition(&self) -> Option<&PhasorSolveDefinition> {
        self.resonant.as_ref().map(|(definition, _, _)| definition)
    }

    /// Import an equal-looking voltage into a distinct heap group for identity controls.
    pub(super) fn duplicate_voltage(
        &mut self,
        budget: &mut Budget,
    ) -> TestResult<PhasorOperand<P>> {
        let readings = self
            .voltage_block
            .adapters
            .iter()
            .map(|adapter| remap(adapter, 0, budget))
            .collect::<TestResult<Vec<_>>>()?;
        let coverage = ReadingCoverage::new(
            super::tickets(0, &[0, 1, 2, 3]),
            readings,
            self.voltage_block.overlaps.clone(),
            budget,
        )?;
        let region = ReadingRegion {
            extent: Extent::new(2, 2)?,
            values: vec![P::from_u8(3), P::ZERO, P::ZERO, P::from_u8(3)],
        };
        let imported = self.heap.import_readings(
            Rc::clone(&self.graph),
            coverage,
            Vec::new(),
            &[region],
            DependencyPolicy::WholeBase,
            budget,
        )?;
        operand(imported.bindings(), 0, budget)
    }
}

/// Preserve one exact reading while selecting a new local group region.
fn remap(
    adapter: &ReadingAdapter<usize>,
    region: usize,
    budget: &mut Budget,
) -> TestResult<ReadingAdapter<usize>> {
    let entries = adapter
        .entries()
        .iter()
        .map(|ticket| EntryTicket {
            region,
            index: ticket.index,
        })
        .collect();
    Ok(ReadingAdapter::new(
        adapter.representation().clone(),
        entries,
        budget,
    )?)
}

impl<P: Scalar + 'static> Case<P> {
    /// Publish deterministic mean families before constructing their versioned statistical executor.
    pub(super) fn means(
        &mut self,
        budget: &mut Budget,
    ) -> TestResult<[PublishedPhasorSolve<P>; 2]> {
        let context = ArithmeticContext::new()?;
        Ok([
            self.heap
                .publish_phasor_solve(&self.publications[0], &context, budget)?,
            self.heap
                .publish_phasor_solve(&self.publications[1], &context, budget)?,
        ])
    }
    /// All three exact companion maps read the same original variance/error pair.
    pub(super) fn executions(
        &self,
        means: &[PublishedPhasorSolve<P>; 2],
        budget: &mut Budget,
    ) -> TestResult<[CompanionExecution<P>; 3]> {
        let mut result = Vec::new();
        for (index, left, right) in [(0, 0, 0), (1, 0, 1), (2, 1, 1)] {
            result.push(CompanionExecution::new(
                Rc::clone(&self.exact[index]),
                [self.bindings[15].clone(), self.bindings[16].clone()],
                vec![
                    means[left].readings().bindings()[self.target].clone(),
                    means[right].readings().bindings()[self.target].clone(),
                ],
                LiteralLimits::default(),
                budget,
            )?);
        }
        result
            .try_into()
            .map_err(|_| "three companion executions".into())
    }
}

/// Fixed `-75i,+75i` impedances and one shared real voltage amplitude define both exact affine solves.
pub(super) fn case<P: Scalar + 'static>() -> TestResult<Case<P>> {
    case_with_budget(&mut fresh_budget()?)
}

/// One caller ledger covers both equations, all covariance laws and complete source/publication admission.
pub(super) fn case_with_budget<P: Scalar + 'static>(resources: &mut Budget) -> TestResult<Case<P>> {
    build(
        resources,
        false,
        DependencyPolicy::WholeBase,
        None,
        false,
        false,
    )
}

/// Add complete real-copy radius coverage for the original axis consumer without changing old fixtures.
pub(super) fn axis_case<P: Scalar + 'static>() -> TestResult<Case<P>> {
    build(
        &mut fresh_budget()?,
        false,
        DependencyPolicy::WholeBase,
        None,
        true,
        false,
    )
}

/// Reprove equal-content equations on the same graph for an identity barrier control.
pub(super) fn axis_case_rebuilt_equations<P: Scalar + 'static>() -> TestResult<Case<P>> {
    build(
        &mut fresh_budget()?,
        false,
        DependencyPolicy::WholeBase,
        None,
        true,
        true,
    )
}

/// Keep both original impedance groups free while admitting the one common voltage source.
pub(super) fn forward_case<P: Scalar + 'static>() -> TestResult<ForwardCase<P>> {
    forward_case_with_resonance(false)
}

/// Add a zero-reactance equation to the original two-row shared-voltage fixture.
#[allow(
    dead_code,
    reason = "the three-row rebound is exercised by the physics plan"
)]
pub(super) fn rebound_case<P: Scalar + 'static>() -> TestResult<ForwardCase<P>> {
    forward_case_with_resonance(true)
}

/// Build the same original voltage and two outer rows, optionally with a resonant middle row.
fn forward_case_with_resonance<P: Scalar + 'static>(resonance: bool) -> TestResult<ForwardCase<P>> {
    let resources = &mut fresh_budget()?;
    let mut fixture = declarations(false, true, resonance)?;
    let voltage = meaning("voltage", [2, 1, -3, -1, 0, 0, 0])?;
    let impedance = meaning("impedance", [2, 1, -3, -2, 0, 0, 0])?;
    let current = meaning("current", [0, 0, 0, 1, 0, 0, 0])?;
    let mut inputs = [
        blocks::input(&mut fixture, "below", impedance.clone(), Some(-75), 0)?,
        blocks::input(&mut fixture, "above", impedance, Some(75), 1)?,
        blocks::input(&mut fixture, "voltage", voltage, None, 2)?,
    ];
    blocks::cover_reactance(&mut fixture, "below", &mut inputs[0], 0)?;
    blocks::cover_reactance(&mut fixture, "above", &mut inputs[1], 2)?;
    blocks::cover_axis_real(&mut fixture, "below", &mut inputs[0], 0)?;
    blocks::cover_axis_real(&mut fixture, "above", &mut inputs[1], 2)?;
    let outputs = [
        blocks::output(&mut fixture, "first", current.clone())?,
        blocks::output(&mut fixture, "second", current)?,
    ];
    let definitions = equations(&mut fixture, &inputs, &outputs, resources)?;
    let resonant = if resonance {
        let mut impedance = blocks::input(
            &mut fixture,
            "middle",
            meaning("impedance", [2, 1, -3, -2, 0, 0, 0])?,
            Some(0),
            0,
        )?;
        blocks::cover_reactance(&mut fixture, "middle", &mut impedance, 0)?;
        blocks::cover_axis_real(&mut fixture, "middle", &mut impedance, 0)?;
        let output = blocks::output(
            &mut fixture,
            "third",
            meaning("current", [0, 0, 0, 1, 0, 0, 0])?,
        )?;
        let definition = equation(&mut fixture, &impedance, &inputs[2], &output, resources)?;
        Some((definition, impedance, output))
    } else {
        None
    };
    let targets = [
        outputs[0].adapters[2].reading().clone(),
        outputs[1].adapters[2].reading().clone(),
    ];
    let (parameters, exact) = parameters::prepare(&mut fixture, &definitions, &targets, resources)?;
    let frames = [
        CoordinateNormalization::new(
            &mut fixture.cas,
            &fixture.context,
            definitions[0].voltage().reading().entries(),
            resources,
        )?,
        CoordinateNormalization::new(
            &mut fixture.cas,
            &fixture.context,
            definitions[0].output().reading().entries(),
            resources,
        )?,
    ];
    let (heap, bindings, graph) = import_forward::<P>(fixture, &inputs[2], &parameters, resources)?;
    let [below, above, voltage_block] = inputs;
    Ok(ForwardCase {
        heap,
        graph,
        definitions,
        impedance: [below, above],
        voltage_block,
        outputs,
        frames,
        voltage: bindings[..5].to_vec(),
        sources: [bindings[5].clone(), bindings[6].clone()],
        exact,
        resonant,
    })
}

/// Full two-coordinate targets exercise both covariance axes without a scalar statistics facade.
pub(super) fn vector_case<P: Scalar + 'static>() -> TestResult<Case<P>> {
    vector_case_with_budget(&mut fresh_budget()?)
}

/// Measure the complete vector-target construction on the caller's cumulative ledger.
pub(super) fn vector_case_with_budget<P: Scalar + 'static>(
    resources: &mut Budget,
) -> TestResult<Case<P>> {
    build(
        resources,
        true,
        DependencyPolicy::WholeBase,
        None,
        false,
        false,
    )
}

/// Isolate fine admission on its unchanged caller policy before numerical lifecycle requests.
pub(super) fn entries_case() -> TestResult<Case<f64>> {
    lifecycle_case(DependencyPolicy::Entries, &mut fresh_budget()?)
}

/// Keep one intended storage admission on its own supplied cumulative ledger.
pub(super) fn lifecycle_case(
    dependencies: DependencyPolicy,
    admission: &mut Budget,
) -> TestResult<Case<f64>> {
    build(
        &mut fresh_budget()?,
        false,
        dependencies,
        Some(admission),
        false,
        false,
    )
}

/// Scalar and vector requests retain their complete inventories before importing any values.
fn build<P: Scalar + 'static>(
    resources: &mut Budget,
    full: bool,
    dependencies: DependencyPolicy,
    admission: Option<&mut Budget>,
    axis: bool,
    rebuilt_equations: bool,
) -> TestResult<Case<P>> {
    let mut fixture = declarations(full, axis, false)?;
    let voltage = meaning("voltage", [2, 1, -3, -1, 0, 0, 0])?;
    let impedance = meaning("impedance", [2, 1, -3, -2, 0, 0, 0])?;
    let current = meaning("current", [0, 0, 0, 1, 0, 0, 0])?;
    let mut inputs = [
        blocks::input(&mut fixture, "below", impedance.clone(), Some(-75), 0)?,
        blocks::input(&mut fixture, "above", impedance, Some(75), 1)?,
        blocks::input(&mut fixture, "voltage", voltage, None, 2)?,
    ];
    blocks::cover_reactance(&mut fixture, "below", &mut inputs[0], 0)?;
    blocks::cover_reactance(&mut fixture, "above", &mut inputs[1], 2)?;
    if axis {
        blocks::cover_axis_real(&mut fixture, "below", &mut inputs[0], 0)?;
        blocks::cover_axis_real(&mut fixture, "above", &mut inputs[1], 2)?;
    }
    let outputs = [
        blocks::output(&mut fixture, "first", current.clone())?,
        blocks::output(&mut fixture, "second", current)?,
    ];
    let definitions = equations(&mut fixture, &inputs, &outputs, resources)?;
    let equation_work = resources.usage().work;
    let target = if full { 5 } else { 2 };
    let targets = [
        outputs[0].adapters[target].reading().clone(),
        outputs[1].adapters[target].reading().clone(),
    ];
    let rebuilt = if rebuilt_equations {
        Some(equations(&mut fixture, &inputs, &outputs, resources)?)
    } else {
        None
    };
    let (parameters, exact) = parameters::prepare(
        &mut fixture,
        rebuilt.as_ref().unwrap_or(&definitions),
        &targets,
        resources,
    )?;
    let covariance_work = resources.usage().work;
    let frames = [
        CoordinateNormalization::new(
            &mut fixture.cas,
            &fixture.context,
            definitions[0].voltage().reading().entries(),
            resources,
        )?,
        CoordinateNormalization::new(
            &mut fixture.cas,
            &fixture.context,
            definitions[0].output().reading().entries(),
            resources,
        )?,
    ];
    let metric_work = resources.usage().work;
    let (mut heap, bindings, graph) = import::<P>(
        fixture,
        &inputs,
        &parameters,
        dependencies,
        resources,
        admission,
        axis,
    )
    .map_err(|error| format!("source admission ({dependencies:?}): {error}"))?;
    let publications = publications(&definitions, &outputs, &bindings, &frames, resources)?;
    heap.compact()?;
    let construction = [
        equation_work,
        covariance_work,
        metric_work,
        resources.usage().work,
    ];
    Ok(Case {
        graph,
        construction,
        heap,
        publications,
        bindings,
        exact,
        target,
    })
}

/// Every exact symbol is available in the shared graph before any numerical computation.
fn declarations(full: bool, axis: bool, resonance: bool) -> TestResult<Fixture> {
    let mut declarations = Vec::new();
    for prefix in ["below", "above", "voltage"] {
        blocks::declare(&mut declarations, prefix, 1, false);
    }
    for prefix in ["first", "second"] {
        blocks::declare(&mut declarations, prefix, 2, true);
    }
    if resonance {
        blocks::declare(&mut declarations, "middle", 1, false);
        blocks::declare(&mut declarations, "third", 2, true);
        blocks::error_declarations(&mut declarations, "middle");
        blocks::axis_error_declarations(&mut declarations, "middle");
    }
    for prefix in ["below", "above"] {
        blocks::error_declarations(&mut declarations, prefix);
        if axis {
            blocks::axis_error_declarations(&mut declarations, prefix);
        }
    }
    parameters::declare(&mut declarations, full);
    let borrowed = declarations
        .iter()
        .map(|(key, sort)| (key.as_str(), sort.clone()))
        .collect::<Vec<_>>();
    Fixture::with_limits(&borrowed, policy())
}

/// Physical impedance/current multiplication is registered explicitly, independently of equal dimensions.
fn equations(
    fixture: &mut Fixture,
    inputs: &[blocks::Block; 3],
    outputs: &[blocks::Block; 2],
    budget: &mut Budget,
) -> TestResult<[PhasorSolveDefinition; 2]> {
    let mut definitions = Vec::new();
    for (input, output) in inputs[..2].iter().zip(outputs) {
        definitions.push(equation(fixture, input, &inputs[2], output, budget)?);
    }
    definitions
        .try_into()
        .map_err(|_| "two exact solves".into())
}

/// Prove one original expression and its output assignment for the selected row.
fn equation(
    fixture: &mut Fixture,
    impedance: &blocks::Block,
    voltage: &blocks::Block,
    output: &blocks::Block,
    budget: &mut Budget,
) -> TestResult<PhasorSolveDefinition> {
    let mut registry = Registry::new(ExponentPolicy::Rational);
    registry.register_binary(
        BinaryOp::Multiply,
        impedance.representation.reading().entries()[0]
            .descriptor()
            .kind()
            .clone(),
        output.representation.reading().entries()[0]
            .descriptor()
            .kind()
            .clone(),
        voltage.representation.reading().entries()[0]
            .descriptor()
            .kind()
            .clone(),
    )?;
    let law = PhasorBlockCorrespondence::prove(
        &mut fixture.cas,
        [
            impedance.representation.clone(),
            output.representation.clone(),
        ],
        PhasorConvention::PositiveTimePassive,
        budget,
    )?;
    Ok(PhasorSolveDefinition::new(
        &fixture.cas,
        law,
        voltage.representation.clone(),
        &registry,
        budget,
    )?)
}

/// Storage owner, selected original inputs and their exact dependency authority.
type Imported<P> = (
    Heap,
    Vec<ReadingBinding<P>>,
    Rc<nrz_bindings::readings::algebra::Cas>,
);

/// Source means and both original parameter channels enter one complete atomic input group.
fn import<P: Scalar + 'static>(
    fixture: Fixture,
    inputs: &[blocks::Block; 3],
    parameters: &[nrz_matrix::ReadingAdapter<usize>; 2],
    dependencies: DependencyPolicy,
    budget: &mut Budget,
    admission: Option<&mut Budget>,
    axis: bool,
) -> TestResult<Imported<P>> {
    let mut adapters = inputs
        .iter()
        .flat_map(|block| block.adapters.iter().cloned())
        .collect::<Vec<_>>();
    adapters.extend_from_slice(parameters);
    let overlaps = inputs
        .iter()
        .flat_map(|block| block.overlaps.iter().cloned())
        .collect();
    let universe = (0..3)
        .flat_map(|region| (0..4).map(move |index| EntryTicket { region, index }))
        .chain([
            EntryTicket {
                region: 3,
                index: 0,
            },
            EntryTicket {
                region: 4,
                index: 0,
            },
        ])
        .collect();
    let coverage = ReadingCoverage::new(universe, adapters, overlaps, &mut ledger()?)?;
    let mut heap = Heap::new(HeapLimits::default())?;
    budget.work(
        32,
        nrz_bindings::readings::algebra::Location::new("fixed reactance literal import"),
    )?;
    let imported = nrz_scalar::NumericLiteral::new("75", LiteralLimits::new(1024, 4096, 32))?
        .decode::<P>(&ArithmeticContext::new()?)?;
    let nominal = imported.center().get();
    let import_error = imported.displacement().get();
    let mut regions = vec![
        ReadingRegion {
            extent: Extent::new(2, 2)?,
            values: vec![P::ZERO, -nominal, nominal, P::ZERO],
        },
        ReadingRegion {
            extent: Extent::new(2, 2)?,
            values: vec![P::ZERO, nominal, -nominal, P::ZERO],
        },
        ReadingRegion {
            extent: Extent::new(2, 2)?,
            values: vec![P::from_u8(3), P::ZERO, P::ZERO, P::from_u8(3)],
        },
        ReadingRegion {
            extent: Extent::new(1, 1)?,
            values: vec![P::ONE / P::from_u8(4)],
        },
        ReadingRegion {
            extent: Extent::new(1, 1)?,
            values: vec![P::ZERO],
        },
        ReadingRegion {
            extent: Extent::new(4, 1)?,
            values: vec![import_error; 4],
        },
        ReadingRegion {
            extent: Extent::new(4, 1)?,
            values: vec![import_error; 4],
        },
    ];
    if axis {
        for _ in 0..2 {
            regions.push(ReadingRegion {
                extent: Extent::new(4, 1)?,
                values: vec![P::ZERO; 4],
            });
        }
    }
    let graph = Rc::new(fixture.cas);
    let bindings = admit_group(
        &mut heap,
        Rc::clone(&graph),
        coverage,
        inputs,
        &regions,
        dependencies,
        admission.unwrap_or(budget),
    )?;
    Ok((heap, bindings, graph))
}

/// Admit only the original shared voltage and its two parameter sources.
fn import_forward<P: Scalar + 'static>(
    fixture: Fixture,
    voltage: &blocks::Block,
    parameters: &[nrz_matrix::ReadingAdapter<usize>; 2],
    budget: &mut Budget,
) -> TestResult<Imported<P>> {
    let mut adapters = voltage.adapters.clone();
    adapters.extend_from_slice(parameters);
    let mut entries = super::tickets(2, &[0, 1, 2, 3]);
    entries.extend([
        EntryTicket {
            region: 3,
            index: 0,
        },
        EntryTicket {
            region: 4,
            index: 0,
        },
    ]);
    let coverage = ReadingCoverage::new(entries, adapters, voltage.overlaps.clone(), budget)?;
    let empty = Extent::new(0, 0)?;
    let mut regions = (0..9)
        .map(|_| ReadingRegion {
            extent: empty,
            values: Vec::new(),
        })
        .collect::<Vec<_>>();
    regions[2] = ReadingRegion {
        extent: Extent::new(2, 2)?,
        values: vec![P::from_u8(3), P::ZERO, P::ZERO, P::from_u8(3)],
    };
    regions[3] = ReadingRegion {
        extent: Extent::new(1, 1)?,
        values: vec![P::ONE / P::from_u8(4)],
    };
    regions[4] = ReadingRegion {
        extent: Extent::new(1, 1)?,
        values: vec![P::ZERO],
    };
    let graph = Rc::new(fixture.cas);
    let mut heap = Heap::new(HeapLimits::default())?;
    let imported = heap.import_readings(
        Rc::clone(&graph),
        coverage,
        voltage.companions.clone(),
        &regions,
        DependencyPolicy::WholeBase,
        budget,
    )?;
    heap.compact()?;
    Ok((heap, imported.bindings().to_vec(), graph))
}

/// The isolated admission uses the same graph, regions and policy as the cumulative fixture.
fn admit_group<P: Scalar + 'static>(
    heap: &mut Heap,
    graph: Rc<nrz_bindings::readings::algebra::Cas>,
    coverage: ReadingCoverage<usize>,
    inputs: &[blocks::Block; 3],
    regions: &[ReadingRegion<P>],
    dependencies: DependencyPolicy,
    budget: &mut Budget,
) -> TestResult<Vec<ReadingBinding<P>>> {
    let before = format!("{heap:?}");
    let imported = heap.import_readings(
        graph,
        coverage,
        inputs
            .iter()
            .flat_map(|block| block.companions.iter().cloned())
            .collect(),
        regions,
        dependencies,
        budget,
    );
    if imported.is_err() {
        assert_eq!(format!("{heap:?}"), before);
    }
    if dependencies == DependencyPolicy::Entries && imported.is_err() {
        assert!(matches!(
            &imported,
            Err(nrz_matrix::LiveBindingError::Exact(
                nrz_bindings::readings::algebra::Fault {
                    kind: nrz_bindings::readings::algebra::FaultKind::Exhausted {
                        budget: nrz_bindings::readings::algebra::limits::BudgetKind::Work,
                        ..
                    },
                    ..
                }
            ))
        ));
    }
    Ok(imported?.bindings().to_vec())
}

/// Both solves read the same complete voltage operand without declaring another uncertain source.
fn publications<P: Scalar>(
    definitions: &[PhasorSolveDefinition; 2],
    outputs: &[blocks::Block; 2],
    bindings: &[ReadingBinding<P>],
    frames: &[CoordinateNormalization; 2],
    budget: &mut Budget,
) -> TestResult<[PhasorSolvePublication<P>; 2]> {
    let mut result = Vec::new();
    for (index, definition) in definitions.iter().enumerate() {
        let transfer = PhasorResidualTransfer::new(
            definition.clone(),
            [frames[0].clone(), frames[1].clone()],
            PhasorResidualNorm::ComponentEuclidean,
            budget,
        )?;
        let solve = PhasorSolve::new(
            transfer,
            [
                operand(bindings, index * 5, budget)?,
                operand(bindings, 10, budget)?,
            ],
            LiteralLimits::default(),
            budget,
        )?;
        result.push(PhasorSolvePublication::new(
            solve,
            outputs[index].coverage()?,
            outputs[index].companions.clone(),
            budget,
        )?);
    }
    result
        .try_into()
        .map_err(|_| "two publication plans".into())
}

/// Original scalar-copy selections retain their actual imported group and versions.
fn operand<P: Scalar>(
    bindings: &[ReadingBinding<P>],
    start: usize,
    budget: &mut Budget,
) -> TestResult<PhasorOperand<P>> {
    Ok(PhasorOperand::new(
        bindings[start].clone(),
        bindings[start + 1..start + 5]
            .to_vec()
            .try_into()
            .map_err(|_| "four copies")?,
        budget,
    )?)
}

/// Fine admission fits the unchanged caller policy, succeeds exactly at N and refuses atomically at N−1.
/// ´test:integration:driven-entries-admission-work-boundary´
#[test]
fn driven_entries_admission_work_boundary() -> TestResult {
    let needed = 13_603_383;
    for (work, success) in [(16_000_000, true), (needed, true), (needed - 1, false)] {
        let mut admission = Budget::new(nrz_bindings::Limits { work, ..policy() })?;
        let result = build::<f64>(
            &mut fresh_budget()?,
            false,
            DependencyPolicy::Entries,
            Some(&mut admission),
            false,
            false,
        );
        assert_eq!(
            result.is_ok(),
            success,
            "admission at {work}: {:?}",
            result.as_ref().err()
        );
        if success {
            assert_eq!(result?.bindings.len(), 17);
            assert_eq!(admission.usage().work, needed);
        }
    }
    Ok(())
}
