// SPDX-License-Identifier: AGPL-3.0-only
//! Portable physical declarations and checked covering evidence.

use super::{AT, AdmissionError, BAD, Budget, BudgetKind};
use super::{Cell, CoordinateBound, Interval, Predicate, Quantifier, Rational, Window};
use super::{
    Certificate, CheckedSinusoidIsolation, OwnedSinusoidIsolation, SinusoidIsolationRequest,
};
use crate::CheckedExpression;
use crate::LcQuantity as Q;
use crate::readings::{CoordinateFamily, EntryMeaning, PhysicalReading, ReadingDefinition};
use crate::{BinaryOp, ExponentPolicy, Kind, LcQuantity, Registry, RegistryLimits};
use crate::{BindingSymbols, Context, Descriptor, LcRelation, LcWaveformRole as Tag};
use crate::{
    CheckedDeclarations, LcWaveformBinding, LcWaveformDeclaration, LcWaveformDeclarationToken,
};
use crate::{
    LcWaveformEmbedding, LcWaveformOccurrence, LcWaveformPosition, Measure, ReferenceDefinition,
    Role,
};
use crate::{NumericalInputNode as Node, SinusoidOrder, SinusoidRequest};
use nrz_cas::Handle;
use nrz_cas::domain::{AmbientDomain, ContextDraft, HeaderDraft, RegionDraft, RegionExpr};
use nrz_cas::enclosure::sinusoid_isolation::Face;
use nrz_cas::readings::{AffineMap, EntryIndex, SelectionSpec};
use nrz_cas::source::WalkEvent;
use nrz_cas::syntax::{
    AtomicSort, Declaration as Symbol, Draft, Environment, ExpressionDraft, Extent, Field,
    Operator, Sort,
};
use nrz_cas::{Cas, Reference};
use std::rc::Rc;

/// Magic, revision and three fixed-width section extents.
const HEADER: usize = 34;
/// Fixed prefix includes the big-endian revision.
const PREFIX: &[u8; 10] = b"NRZISOSN\x00\x01";
/// Size arithmetic and allocation failures.
const LIMIT: AdmissionError = AdmissionError::ResourceLimit;

/// Both inventories in one declared order.
type Formulas = (Vec<Rc<CheckedExpression>>, Vec<Vec<Node>>);
/// Physical root, source declarations, embeddings and selected readings.
type Rows = (
    LcRelation,
    Vec<LcWaveformPosition>,
    Vec<LcWaveformOccurrence>,
    Vec<LcWaveformEmbedding>,
    Vec<LcWaveformBinding>,
);

/// The schedules borrow only during checking. The admitted declaration owns its originals.
struct Inventory {
    /// Checked requested expressions and positions.
    declaration: LcWaveformDeclaration,
    /// Independent correspondence.
    token: LcWaveformDeclarationToken,
    /// Selected original occurrences in caller order.
    bindings: Vec<LcWaveformBinding>,
    /// Original coordinates in expression postorder.
    recipes: Vec<Vec<Node>>,
}

/// Preserve the original exhausted resource.
fn refusal(fault: nrz_cas::Fault) -> AdmissionError {
    if matches!(fault.kind, nrz_cas::FaultKind::Exhausted { .. }) {
        AdmissionError::Algebra(fault)
    } else {
        BAD
    }
}

/// Recover resource refusals from physical checking.
fn diagnostic(error: crate::Diagnostic) -> AdmissionError {
    match error.failure {
        crate::Failure::Algebra(fault) | crate::Failure::Coordinates(fault) => refusal(fault),
        _ => BAD,
    }
}

/// Retain the ledger reason for rejected entries.
fn reading_error(error: crate::readings::ReadingError) -> AdmissionError {
    match error {
        crate::readings::ReadingError::Algebra(fault) => refusal(fault),
        _ => BAD,
    }
}

/// Only leaves can recur, bounding expansion.
fn recipe(
    input: &mut &[u8],
    rows: &[Row],
    b: &mut Budget,
) -> Result<(Vec<Node>, String), AdmissionError> {
    let n = count(input)?;
    if n == 0 || n > input.len() / 9 || n > 256 {
        return Err(BAD);
    }
    b.work(3 + n as u64, AT)?;
    let mut nodes = Vec::with_capacity(n);
    let mut forms = Vec::<Option<String>>::with_capacity(n);
    let mut used = vec![false; n];
    for _ in 0..n {
        let tag = take(input, 1)?[0];
        let index = count(input)?;
        let mut operand = |i: usize| {
            let slot = forms.get_mut(i).ok_or(BAD)?;
            used[i] = true;
            if matches!(nodes.get(i), Some(Node::Leaf(_))) {
                slot.clone().ok_or(BAD)
            } else {
                slot.take().ok_or(BAD)
            }
        };
        let (node, text) = match tag {
            0 => (Node::Leaf(index), rows.get(index).ok_or(BAD)?.name.clone()),
            1 => {
                let x = operand(index)?;
                b.work(4 + x.len() as u64, AT)?;
                (Node::Neg(index), format!("-({x})"))
            }
            2 | 3 => {
                let other = count(input)?;
                let x = operand(index)?;
                let y = operand(other)?;
                b.work(6 + x.len() as u64 + y.len() as u64, AT)?;
                if tag == 2 {
                    (Node::Mul(index, other), format!("({x})*({y})"))
                } else {
                    (Node::Add(index, other), format!("({x})+({y})"))
                }
            }
            _ => return Err(BAD),
        };
        nodes.push(node);
        forms.push(Some(text));
    }
    let text = forms.pop().flatten().ok_or(BAD)?;
    if used[..n - 1].contains(&false) {
        return Err(BAD);
    }
    Ok((nodes, text))
}

/// Admit every expression in a fresh physical checker.
fn formulas(
    input: &mut &[u8],
    context: &Context,
    rows: &[Row],
    order: u8,
    b: &mut Budget,
) -> Result<Formulas, AdmissionError> {
    if take(input, 1)? != [order] {
        return Err(BAD);
    }
    let pairs = records(input, 18, b, |bytes, ledger| {
        let label = key(bytes, ledger)?;
        let (nodes, text) = recipe(bytes, rows, ledger)?;
        let original = context
            .parse_cumulative(&label, &text, ledger)
            .map_err(diagnostic)?;
        let checked = context
            .check_cumulative(&original, ledger)
            .map_err(diagnostic)?;
        Ok((Rc::new(checked), nodes))
    })?;
    Ok(pairs.into_iter().unzip())
}

/// Version one uses one coherent independent selected entry per original occurrence.
fn physical_rows(
    epoch: String,
    rows: &[Row],
    owner: &Rc<CheckedDeclarations>,
    b: &mut Budget,
) -> Result<Rows, AdmissionError> {
    let root = LcRelation::new(epoch, 2, vec![], b).map_err(|e| match e {
        crate::LcRelationError::Algebra(fault) => refusal(fault),
        _ => BAD,
    })?;
    let mut positions = Vec::new();
    let mut occurrences = Vec::new();
    let mut embeddings = Vec::new();
    let mut bindings = Vec::new();
    for (role, quantity) in [
        (Tag::Inductance, LcQuantity::Inductance),
        (Tag::Capacitance, LcQuantity::Capacitance),
    ] {
        embeddings.push(LcWaveformEmbedding {
            position: positions.len(),
            quantity,
            root_input: None,
        });
        positions.push(LcWaveformPosition::new(
            role,
            0,
            None,
            None,
            None,
            quantity.descriptor()?,
        )?);
    }
    let mut sample = 0;
    for (i, row) in rows.iter().enumerate() {
        b.work(9, AT)?;
        let descriptor = row.role.descriptor()?;
        let time = if row.role == Tag::Time {
            sample += 1;
            Some(sample - 1)
        } else {
            None
        };
        let position = positions.len();
        positions.push(LcWaveformPosition::new(
            row.role,
            0,
            time,
            None,
            Some(i),
            descriptor.clone(),
        )?);
        occurrences.push(LcWaveformOccurrence {
            position,
            source: i,
            support: crate::LcInterval::unbounded(),
        });
        if row.role == Tag::AngularFrequency {
            embeddings.push(LcWaveformEmbedding {
                position,
                quantity: LcQuantity::AngularFrequency,
                root_input: None,
            });
        }
        bindings.push(LcWaveformBinding {
            occurrence: i,
            selection: 0,
            symbols: selected(&descriptor, &row.reading, b)?,
            snapshot: Some(owner.id().clone()),
            original_key: Some(row.name.clone()),
            conversion: descriptor.conversion_to(&descriptor)?,
        });
    }
    Ok((root, positions, occurrences, embeddings, bindings))
}

/// Receiver graph, original question rows and the two independent derivative declarations.
struct Reconstructed {
    /// Frozen engine.
    owner: Rc<CheckedDeclarations>,
    /// Orders one and two.
    orders: [Inventory; 2],
    /// Original scalar identities.
    coordinates: Vec<Handle>,
}

/// Validate the complete scalar symbol inventory before creating the receiver.
fn symbols(input: &mut &[u8], b: &mut Budget) -> Result<Vec<Row>, AdmissionError> {
    records(input, 37, b, |bytes, ledger| {
        let role = *ROLES.get(usize::from(take(bytes, 1)?[0])).ok_or(BAD)?;
        let name = key(bytes, ledger)?;
        if !name.starts_with(|c: char| c.is_ascii_alphabetic())
            || !name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_')
        {
            return Err(BAD);
        }
        let reading = [
            key(bytes, ledger)?,
            key(bytes, ledger)?,
            key(bytes, ledger)?,
        ];
        Ok(Row {
            name,
            role,
            reading,
        })
    })
}

/// Rebuild the declaration table and admit both derivative authorities.
fn reconstruct(mut input: &[u8], b: &mut Budget) -> Result<Reconstructed, AdmissionError> {
    let registry = read_registry(&mut input, b)?;
    let epoch = key(&mut input, b)?;
    let rows = symbols(&mut input, b)?;
    let environment = Environment {
        declarations: rows
            .iter()
            .map(|row| Symbol {
                key: row.name.clone(),
                display_name: row.name.clone(),
                sort: Sort::Value(AtomicSort::Scalar(Field::Real)),
            })
            .collect(),
        ..Environment::default()
    };
    let limits = b.limits().clone();
    let mut context =
        Context::with_cas_limits_cumulative(registry, limits.clone(), environment, limits, b)?;
    for row in &rows {
        b.work(2 + row.name.len() as u64, AT)?;
        context
            .declare(
                row.name.clone(),
                crate::Declaration::Input {
                    descriptor: row.role.descriptor()?,
                    nonzero: false,
                    evidence: crate::Evidence::default(),
                },
            )
            .map_err(|_| BAD)?;
    }
    let first = formulas(&mut input, &context, &rows, 0, b)?;
    let second = formulas(&mut input, &context, &rows, 1, b)?;
    if !input.is_empty() {
        return Err(BAD);
    }
    let coordinates = rows
        .iter()
        .map(|row| {
            context
                .parse_cumulative(&row.name, &row.name, b)
                .map(|form| form.syntax)
                .map_err(diagnostic)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let checks = context.check_all_cumulative(b).map_err(diagnostic)?;
    let owner = Rc::new(CheckedDeclarations::new(context, checks));
    let (root, positions, occurrences, embeddings, bindings) =
        physical_rows(epoch, &rows, &owner, b)?;
    let mut admit = |role,
                     kind,
                     (inputs, recipes): (Vec<Rc<CheckedExpression>>, Vec<Vec<Node>>)|
     -> Result<Inventory, AdmissionError> {
        b.work(2 + bindings.len() as u64, AT)?;
        let mut slots = positions.clone();
        let value = LcQuantity::VoltageAmplitude.descriptor()?;
        let target = Descriptor::new(kind, Measure::coherent(), Role::Difference)?;
        for (tag, d) in [(Tag::VoltageSample, value), (role, target)] {
            slots.push(LcWaveformPosition::new(tag, 0, Some(0), None, None, d)?);
        }
        let declaration = LcWaveformDeclaration::new_with_requested(
            &root,
            &slots,
            &occurrences,
            &embeddings,
            &bindings,
            &inputs,
            b,
        )?;
        let token = LcWaveformDeclarationToken::admit(&declaration, &bindings, b)?;
        Ok(Inventory {
            declaration,
            token,
            bindings: bindings.clone(),
            recipes,
        })
    };
    let orders = [
        admit(Tag::VoltageDerivative, Kind::voltage_per_time()?, first)?,
        admit(
            Tag::VoltageSecondDerivative,
            Kind::voltage_per_time_squared()?,
            second,
        )?,
    ];
    Ok(Reconstructed {
        owner,
        orders,
        coordinates,
    })
}

/// Temporary views never escape independent admission.
impl Inventory {
    /// Borrow locally reconstructed recipes for one derivative order.
    fn request<'a>(
        &'a self,
        owner: &'a Rc<CheckedDeclarations>,
        schedules: &'a [&'a [Node]],
        order: SinusoidOrder,
    ) -> SinusoidRequest<'a> {
        SinusoidRequest {
            owner,
            declaration: &self.declaration,
            token: &self.token,
            bindings: &self.bindings,
            schedules,
            order,
        }
    }
}

impl CheckedSinusoidIsolation<'_> {
    /// Reconstruct and verify a historical publication in a fresh graph.
    /// # Errors
    /// Refuses noncanonical declarations, invalid evidence and exhausted ledgers.
    pub fn replay_snapshot(
        bytes: &[u8],
        budget: &mut Budget,
    ) -> Result<HistoricalSinusoidIsolation, AdmissionError> {
        budget.with_work_phase("bindings.sinusoid_isolation", "historical", |b| {
            let [physical, question, wire] = sections(bytes, b)?;
            let (physical, check) = physical.split_last_chunk::<8>().ok_or(BAD)?;
            if frame_check([physical, question, wire], b)? != *check {
                return Err(BAD);
            }
            let outer = (bytes.len() - wire.len()) as u64;
            let reconstructed =
                b.with_retained_payload(bytes.len() as u64, AT, |b| reconstruct(physical, b))?;
            let [x, y] = &reconstructed.orders;
            let inputs = b.with_retained_payload(bytes.len() as u64, AT, |b| {
                read_question(question, &reconstructed.coordinates, x.bindings.len(), b)
            })?;
            let left = x.recipes.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let right = y.recipes.iter().map(Vec::as_slice).collect::<Vec<_>>();
            let first = x.request(&reconstructed.owner, &left, SinusoidOrder::First);
            let second = y.request(&reconstructed.owner, &right, SinusoidOrder::Second);
            let request = SinusoidIsolationRequest {
                first: &first,
                second: &second,
                cells: &inputs.cells,
                window: inputs.window.clone(),
                predicate: inputs.predicate,
                quantifier: inputs.quantifier,
                tau: inputs.limits[0].clone(),
                epsilon: inputs.limits[1].clone(),
                versions: &inputs.versions,
            };
            let question_bytes = super::question_backing(&request, &inputs.cells, b)?
                .checked_add(super::backing(&inputs.versions))
                .and_then(|n| n.checked_add(size_of::<HistoricalSinusoidIsolation>() as u64))
                .ok_or(LIMIT)?;
            let mut guards = super::backing(&reconstructed.coordinates);
            for order in &reconstructed.orders {
                b.work(2 + order.recipes.len() as u64, AT)?;
                for bytes in [
                    super::backing(&order.recipes),
                    super::backing(&order.bindings),
                    order.recipes.iter().map(super::backing).sum(),
                    (order.recipes.len() * size_of::<&[Node]>()) as u64,
                ] {
                    guards = guards.checked_add(bytes).ok_or(LIMIT)?;
                }
            }
            let staged = outer
                .checked_add(question_bytes)
                .and_then(|n| n.checked_add(guards))
                .ok_or(LIMIT)?;
            let certificate = b.with_retained_payload(staged, AT, |b| {
                request.run(
                    "historical-check",
                    size_of::<HistoricalSinusoidIsolation>(),
                    b,
                    |cas, q, b| {
                        let (certificate, storage) =
                            cas.decode_sinusoid_isolation_measured(q, wire, b)?;
                        let retained = question_bytes.checked_add(storage).ok_or(LIMIT)?;
                        b.check(BudgetKind::OutputBytes, retained, AT)?;
                        b.check(BudgetKind::PayloadBytes, retained, AT)?;
                        b.with_retained_payload(storage, AT, |b| {
                            let receipt = cas.replay_sinusoid_isolation(q, wire, b)?;
                            cas.sinusoid_isolation_claim(&receipt, q, &certificate, b)?;
                            Ok::<_, AdmissionError>(())
                        })?;
                        Ok(certificate)
                    },
                )
            })?;
            Ok(HistoricalSinusoidIsolation {
                _owner: reconstructed.owner,
                question: inputs,
                certificate,
            })
        })
    }
}

/// Re-admit a scalar entry of a real coordinate family with independent graph ownership.
fn selected(
    d: &Descriptor,
    keys: &[String; 3],
    b: &mut Budget,
) -> Result<BindingSymbols, AdmissionError> {
    let mut cas = Cas::new(b.limits().clone())?;
    let matrix = Sort::Value(AtomicSort::Matrix {
        field: Field::Real,
        rows: Extent::Literal(1),
        columns: Extent::Literal(1),
    });
    let sorts = [matrix, Sort::Value(AtomicSort::Scalar(Field::Real))];
    let env = Environment {
        declarations: keys
            .iter()
            .zip(&sorts)
            .map(|(key, sort)| Symbol {
                key: key.clone(),
                display_name: key.clone(),
                sort: sort.clone(),
            })
            .collect(),
        ..Environment::default()
    };
    let nodes = cas.admit(
        &[
            Draft::Header(HeaderDraft::Core(env)),
            Draft::Region(RegionDraft {
                header: Reference::Local(0),
                scope: Vec::new(),
                ambient: AmbientDomain::Assignments,
                expression: RegionExpr::Ambient,
            }),
            Draft::Context(ContextDraft::Root {
                header: Reference::Local(0),
                admissible: Reference::Local(1),
                assumptions: Vec::new(),
            }),
        ],
        b,
    )?;
    let mut symbol = |key: &str, sort| -> Result<Handle, AdmissionError> {
        let draft = Draft::Expression(ExpressionDraft {
            operator: Operator::Free(key.into()),
            sort,
            header: Reference::Existing(nodes[0].clone()),
            scope: Vec::new(),
            binding: None,
            space: None,
            operands: Vec::new(),
        });
        cas.admit(&[draft], b)?.pop().ok_or(BAD)
    };
    let root = symbol(&keys[0], sorts[0].clone())?;
    let value = symbol(&keys[1], sorts[1].clone())?;
    let reference = ReferenceDefinition::unit(keys[2].clone(), d).map_err(|_| BAD)?;
    let entry = EntryMeaning::new(d.clone(), reference, None, b).map_err(reading_error)?;
    let family = CoordinateFamily::new(&cas, &nodes[2], &root, vec![entry.clone()], b)
        .map_err(reading_error)?;
    let definition = ReadingDefinition {
        symbol: value,
        selection: SelectionSpec::Entry(EntryIndex { row: 0, column: 0 }),
        map: AffineMap::identity(1, b)?,
        entries: vec![entry],
    };
    let reading =
        PhysicalReading::define(&mut cas, &family, definition, b).map_err(reading_error)?;
    let graph = Rc::new(cas);
    if d == &d.coherent() {
        BindingSymbols::from_reading(graph, &reading, b)
    } else {
        BindingSymbols::from_numerical_point_reading(graph, &reading, b)
    }
}

/// Read one bounded original identifier.
fn key(input: &mut &[u8], b: &mut Budget) -> Result<String, AdmissionError> {
    let length = count(input)?;
    if !(1..=256).contains(&length) {
        return Err(BAD);
    }
    b.work(2 + length as u64, AT)?;
    Ok(std::str::from_utf8(take(input, length)?)
        .map_err(|_| BAD)?
        .to_owned())
}

/// Free inputs, their physical meanings and sender-independent reading definitions.
struct Row {
    /// Original key.
    name: String,
    /// Position tag.
    role: Tag,
    /// Family symbol, output symbol and unit reference.
    reading: [String; 3],
}

/// Supported scalar voltage basis. Row order is independent of declaration spelling.
const ROLES: &[Tag] = &[
    Tag::Time,
    Tag::InitialVoltage,
    Tag::VoltageLevel,
    Tag::AngularFrequency,
    Tag::ElementRatio,
    Tag::InitialCurrent,
    Tag::InitialAngle,
    Tag::VoltageAmplitude,
    Tag::CurrentAmplitude,
];

/// Preserve original postorder, without any references into the sender's graph.
fn schedule(output: &mut Vec<u8>, nodes: &[Node], b: &mut Budget) -> Result<(), AdmissionError> {
    b.work(1 + nodes.len() as u64, AT)?;
    reserve(output, 8, b)?;
    word(output, nodes.len());
    for node in nodes {
        reserve(
            output,
            if matches!(node, Node::Mul(..) | Node::Add(..)) {
                17
            } else {
                9
            },
            b,
        )?;
        match *node {
            Node::Leaf(i) => {
                output.push(0);
                word(output, i);
            }
            Node::Neg(i) => {
                output.push(1);
                word(output, i);
            }
            Node::Mul(i, j) | Node::Add(i, j) => {
                output.push(if matches!(node, Node::Mul(..)) { 2 } else { 3 });
                word(output, i);
                word(output, j);
            }
            Node::Rational(_) => return Err(BAD),
        }
    }
    Ok(())
}

/// Version one reconstructs unguarded inputs with empty provenance.
fn plain_input(owner: &CheckedDeclarations, name: &str) -> Result<(), AdmissionError> {
    let Some(crate::Declaration::Input {
        nonzero: false,
        evidence,
        ..
    }) = owner.declarations().get(name)
    else {
        return Err(BAD);
    };
    if !evidence.source.is_empty() || !evidence.assurance.is_empty() {
        return Err(BAD);
    }
    Ok(())
}

/// Publish both original inventories, retaining source keys separately from expression structure.
fn declaration<'a>(
    q: &SinusoidIsolationRequest<'a>,
    b: &mut Budget,
) -> Result<(Vec<u8>, Vec<&'a str>), AdmissionError> {
    let first = q.first;
    let original = first.declaration;
    let root = original.root();
    if !root.inputs().is_empty() || root.observations() != 2 || !first.owner.functions().is_empty()
    {
        return Err(BAD);
    }
    let registry = first.owner.registry();
    let mut out = registry_prefix(registry, b)?;
    let mut rebuilt = read_registry(&mut out.as_slice(), b)?;
    blob(&mut out, root.epoch().as_bytes(), b)?;
    let mut keys = Vec::new();
    let graph = first.owner.cas()?;
    reserve(&mut out, 8, b)?;
    word(&mut out, first.bindings.len());
    b.work(2 + first.bindings.len() as u64, AT)?;
    let slots = first
        .bindings
        .len()
        .checked_mul(size_of::<&str>())
        .ok_or(LIMIT)?;
    b.check(
        BudgetKind::StagedPayloadBytes,
        slots as u64 + out.len() as u64,
        AT,
    )?;
    keys.try_reserve_exact(first.bindings.len())
        .map_err(|_| LIMIT)?;
    for (i, row) in first.bindings.iter().enumerate() {
        b.work(8, AT)?;
        let occurrence = original.occurrences().get(row.occurrence).ok_or(BAD)?;
        let position = original.positions().get(occurrence.position).ok_or(BAD)?;
        if row.occurrence != i
            || occurrence.position != i + 2
            || position.source() != Some(i)
            || position.descriptor() != &position.role().descriptor()?
            || row.selection != 0
            || occurrence.source != i
            || occurrence.support != crate::LcInterval::unbounded()
            || row.symbols.bound().is_some()
            || row.symbols.error().is_some()
        {
            return Err(BAD);
        }
        let role = ROLES
            .iter()
            .position(|&tag| tag == position.role())
            .ok_or(BAD)?;
        rebuilt.admit(&position.role().descriptor()?)?;
        reserve(&mut out, 1, b)?;
        out.push(u8::try_from(role).map_err(|_| LIMIT)?);
        let name = row.original_key.as_ref().ok_or(BAD)?;
        blob(&mut out, name.as_bytes(), b)?;
        plain_input(first.owner, name)?;
        keys.push(name.as_str());
        let value = row.symbols.value();
        let reading = value.reading().ok_or(BAD)?;
        let cas = value.cas()?;
        if reading.family().shape() != [1, 1]
            || reading.entries().len() != 1
            || reading.map() != &AffineMap::identity(1, b)?
            || reading.family().root() != reading.family().node()
        {
            return Err(BAD);
        }
        for symbol in [reading.family().root(), reading.symbol()] {
            let (Operator::Free(k), _) = cas.expression(symbol, b)? else {
                return Err(BAD);
            };
            blob(&mut out, k.as_bytes(), b)?;
        }
        let meaning = &reading.entries()[0];
        let reference = meaning.reference().reference().name();
        blob(&mut out, reference.as_bytes(), b)?;
        let d = position.descriptor();
        let reference = meaning.reference();
        reference.validate(first.owner).map_err(|_| BAD)?;
        if reference.descriptor() != d
            || meaning.descriptor() != d
            || meaning.origin().is_some()
            || !meaning
                .magnitude()
                .structurally_equal(d.measure().scale(), b)?
        {
            return Err(BAD);
        }
        reading.family().entries()[0]
            .check(meaning)
            .map_err(|_| BAD)?;
    }
    if !registry.matches_waveform_inventory(&rebuilt) {
        return Err(BAD);
    }
    formulas_on_wire(&mut out, q, &graph, b)?;
    drop(graph);
    Ok((out, keys))
}

/// Keep original labels and operand order for both independently checked requests.
fn formulas_on_wire(
    out: &mut Vec<u8>,
    q: &SinusoidIsolationRequest<'_>,
    graph: &Cas,
    b: &mut Budget,
) -> Result<(), AdmissionError> {
    for (order, request) in [q.first, q.second].into_iter().enumerate() {
        reserve(out, 9, b)?;
        out.push(u8::try_from(order).map_err(|_| LIMIT)?);
        word(out, request.schedules.len());
        for (expr, nodes) in request
            .declaration
            .requested()
            .iter()
            .zip(request.schedules)
        {
            let walk = graph
                .walk_original(&expr.original().root, b)
                .map_err(|error| refusal(error.fault))?;
            let Some(WalkEvent::Visit(visit)) = walk.events.last() else {
                return Err(BAD);
            };
            blob(out, visit.source.as_ref().ok_or(BAD)?.key.as_bytes(), b)?;
            schedule(out, nodes, b)?;
        }
    }
    Ok(())
}

/// Version one omits only implied position fields. Verify that both supplied physical
/// declarations are representable before admitting bytes to the historical owner.
fn check_layout(
    q: &SinusoidIsolationRequest<'_>,
    physical: &[u8],
    question: &[u8],
    evidence: &[u8],
    b: &mut Budget,
) -> Result<(), AdmissionError> {
    b.work(1, AT)?;
    let receiver = reconstruct(physical, b)?;
    for (source, target) in [q.first, q.second].into_iter().zip(&receiver.orders) {
        let a = source.declaration;
        let c = &target.declaration;
        b.work(4 + a.positions().len() as u64, AT)?;
        b.work(a.occurrences().len() as u64, AT)?;
        b.work(a.embeddings().len() as u64, AT)?;
        if a.positions() != c.positions()
            || a.occurrences() != c.occurrences()
            || a.embeddings() != c.embeddings()
        {
            return Err(BAD);
        }
    }
    let [x, y] = &receiver.orders;
    let left = x.recipes.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let right = y.recipes.iter().map(Vec::as_slice).collect::<Vec<_>>();
    let first = x.request(&receiver.owner, &left, SinusoidOrder::First);
    let second = y.request(&receiver.owner, &right, SinusoidOrder::Second);
    first.check(b)?;
    second.check(b)?;
    let inputs = read_question(question, &receiver.coordinates, x.bindings.len(), b)?;
    let request = SinusoidIsolationRequest {
        first: &first,
        second: &second,
        cells: &inputs.cells,
        window: inputs.window.clone(),
        predicate: inputs.predicate,
        quantifier: inputs.quantifier,
        tau: inputs.limits[0].clone(),
        epsilon: inputs.limits[1].clone(),
        versions: &inputs.versions,
    };
    let storage = super::question_backing(&request, &inputs.cells, b)?
        .checked_add(super::backing(&inputs.versions))
        .ok_or(LIMIT)?;
    b.with_retained_payload(storage, AT, |b| {
        request.run("capture-check", 0, b, |cas, q, b| {
            cas.decode_sinusoid_isolation_measured(q, evidence, b)?;
            Ok(())
        })
    })
}

/// Historical graph and checked forest without publication authority.
#[derive(Debug)]
pub struct HistoricalSinusoidIsolation {
    /// Retain the graph behind the original free coordinates.
    _owner: Rc<CheckedDeclarations>,
    /// Independent original inputs.
    question: HistoricalQuestion,
    /// Rechecked complete covering forest.
    certificate: Certificate,
}

impl HistoricalSinusoidIsolation {
    /// Original guards, window, event, scope, tolerances and source versions.
    #[must_use]
    pub const fn question(&self) -> &HistoricalQuestion {
        &self.question
    }

    /// Independently checked evidence, including unresolved leaves.
    #[must_use]
    pub const fn certificate(&self) -> &Certificate {
        &self.certificate
    }
}

impl OwnedSinusoidIsolation {
    /// Copy the frozen frame after the physical requests have expired.
    /// # Errors
    /// Refuses ordinary owners or insufficient funding.
    pub fn export_snapshot(&self, budget: &mut Budget) -> Result<Vec<u8>, AdmissionError> {
        budget.with_work_phase("bindings.sinusoid_isolation", "export", |b| {
            b.work(1, AT)?;
            let bytes = self.frame.as_deref().ok_or(BAD)?;
            let length = bytes.len() as u64;
            b.check(BudgetKind::WitnessBytes, length, AT)?;
            b.check(BudgetKind::OutputBytes, length, AT)?;
            b.check(
                BudgetKind::StagedPayloadBytes,
                self.retained.checked_add(length).ok_or(LIMIT)?,
                AT,
            )?;
            b.work(length.checked_add(2).ok_or(LIMIT)?, AT)?;
            let mut output = Vec::new();
            output.try_reserve_exact(bytes.len()).map_err(|_| LIMIT)?;
            output.extend_from_slice(bytes);
            Ok(output)
        })
    }
}

/// Write one length-prefixed byte sequence.
fn blob(out: &mut Vec<u8>, bytes: &[u8], b: &mut Budget) -> Result<(), AdmissionError> {
    let n = bytes.len().checked_add(8).ok_or(LIMIT)?;
    b.work(2 + n as u64, AT)?;
    reserve(out, n, b)?;
    word(out, bytes.len());
    out.extend_from_slice(bytes);
    Ok(())
}

/// Admit the full prefix before extending a section.
fn reserve(out: &mut Vec<u8>, n: usize, b: &Budget) -> Result<(), AdmissionError> {
    b.check(
        BudgetKind::StagedPayloadBytes,
        out.len().checked_add(n).ok_or(LIMIT)? as u64,
        AT,
    )?;
    out.try_reserve_exact(n).map_err(|_| LIMIT)
}

/// Canonical ordinal.
fn word(out: &mut Vec<u8>, value: usize) {
    out.extend_from_slice(&(value as u64).to_be_bytes());
}

/// Write the arithmetic owner's reduced spelling.
fn number(out: &mut Vec<u8>, r: &Rational, b: &mut Budget) -> Result<(), AdmissionError> {
    let text = r.exact_string(b)?;
    blob(out, text.as_bytes(), b)
}

/// Keep declaration ordinals independent of graph-local handles.
fn write_question(
    q: &SinusoidIsolationRequest<'_>,
    keys: &[&str],
    b: &mut Budget,
) -> Result<Vec<u8>, AdmissionError> {
    let mut out = Vec::new();
    let cas = q.first.owner.cas()?;
    reserve(&mut out, 8, b)?;
    word(&mut out, q.cells.len());
    for cell in q.cells {
        b.work(1, AT)?;
        reserve(&mut out, 8, b)?;
        word(&mut out, cell.bounds.len());
        for bound in &cell.bounds {
            let (Operator::Free(key), _) = cas.expression(&bound.coordinate, b)? else {
                return Err(BAD);
            };
            b.work(keys.len() as u64, AT)?;
            reserve(&mut out, 8, b)?;
            word(&mut out, keys.iter().position(|k| *k == key).ok_or(BAD)?);
            number(&mut out, bound.interval.lower(), b)?;
            number(&mut out, bound.interval.upper(), b)?;
        }
        reserve(&mut out, 1, b)?;
        out.push(u8::from(cell.point.is_some()));
        if let Some(point) = &cell.point {
            reserve(&mut out, 8, b)?;
            word(&mut out, point.len());
            for value in point {
                number(&mut out, value, b)?;
            }
        }
    }
    for face in [&q.window.lower, &q.window.upper] {
        number(&mut out, &face.a, b)?;
        number(&mut out, &face.b, b)?;
    }
    reserve(&mut out, 4, b)?;
    out.extend(q.window.owned.map(u8::from));
    out.push(match q.predicate {
        Predicate::Level => 0,
        Predicate::Rising => 1,
        Predicate::Falling => 2,
        Predicate::Touch => 3,
        Predicate::Minimum => 4,
        Predicate::Maximum => 5,
    });
    out.push(u8::from(q.quantifier == Quantifier::Existential));
    number(&mut out, &q.tau, b)?;
    number(&mut out, &q.epsilon, b)?;
    b.work(q.versions.len() as u64, AT)?;
    reserve(
        &mut out,
        q.versions
            .len()
            .checked_mul(8)
            .and_then(|n| n.checked_add(8))
            .ok_or(LIMIT)?,
        b,
    )?;
    word(&mut out, q.versions.len());
    for version in q.versions {
        out.extend_from_slice(&version.to_be_bytes());
    }
    Ok(out)
}

/// CRC-64/ECMA-182 detects transport errors in metadata outside the CAS claim.
/// It conveys no source identity. The receiver still verifies the complete claim.
fn frame_check(parts: [&[u8]; 3], b: &mut Budget) -> Result<[u8; 8], AdmissionError> {
    let mut crc = 0_u64;
    for bytes in parts {
        b.work(8 + bytes.len() as u64, AT)?;
        for byte in (bytes.len() as u64)
            .to_be_bytes()
            .into_iter()
            .chain(bytes.iter().copied())
        {
            crc ^= u64::from(byte) << 56;
            for _ in 0..8 {
                let top = crc >> 63;
                crc = (crc << 1) ^ (0x42f0_e1eb_a9ea_3693 * top);
            }
        }
    }
    Ok(crc.to_be_bytes())
}

/// Capture from the same moved guards used to check the original forest.
pub(super) fn capture(
    q: &SinusoidIsolationRequest<'_>,
    evidence: &[u8],
    b: &mut Budget,
) -> Result<Box<[u8]>, AdmissionError> {
    b.with_work_phase("bindings.sinusoid_isolation", "capture", |b| {
        let (physical, keys) = declaration(q, b)?;
        let staged = super::backing(&physical)
            .checked_add(super::backing(&keys))
            .ok_or(LIMIT)?;
        let question = b.with_retained_payload(staged, AT, |b| write_question(q, &keys, b))?;
        drop(keys);
        let shared = super::backing(&question)
            .checked_add(super::backing(&physical))
            .ok_or(LIMIT)?;
        b.with_retained_payload(shared, AT, |b| {
            check_layout(q, &physical, &question, evidence, b)
        })?;
        b.work(2, AT)?;
        let mut size = HEADER + 8;
        for section in [&physical[..], &question[..], evidence] {
            size = size.checked_add(section.len()).ok_or(LIMIT)?;
        }
        b.check(BudgetKind::WitnessBytes, size as u64, AT)?;
        b.check(BudgetKind::OutputBytes, size as u64, AT)?;
        let peak = super::backing(&physical)
            .checked_add(super::backing(&question))
            .and_then(|n| n.checked_add(size as u64))
            .ok_or(LIMIT)?;
        b.check(BudgetKind::StagedPayloadBytes, peak, AT)?;
        b.work(2 + size as u64, AT)?;
        let mut out = Vec::new();
        out.try_reserve_exact(size).map_err(|_| LIMIT)?;
        out.extend_from_slice(PREFIX);
        let parts = [&physical[..], &question[..], evidence];
        let check = frame_check(parts, b)?;
        word(&mut out, physical.len() + check.len());
        word(&mut out, question.len());
        word(&mut out, evidence.len());
        out.extend_from_slice(&physical);
        out.extend_from_slice(&check);
        out.extend_from_slice(&question);
        out.extend_from_slice(evidence);
        Ok(out.into_boxed_slice())
    })
}

/// Consume only the requested prefix, retaining the original borrowed storage.
fn take<'a>(input: &mut &'a [u8], count: usize) -> Result<&'a [u8], AdmissionError> {
    let (value, rest) = input.split_at_checked(count).ok_or(BAD)?;
    *input = rest;
    Ok(value)
}

/// Portable byte extent or ordinal.
fn count(input: &mut &[u8]) -> Result<usize, AdmissionError> {
    usize::try_from(u64::from_be_bytes(
        take(input, 8)?.try_into().map_err(|_| BAD)?,
    ))
    .map_err(|_| LIMIT)
}

/// Validate the entire framing before accepting a declaration.
fn sections<'a>(mut input: &'a [u8], budget: &mut Budget) -> Result<[&'a [u8]; 3], AdmissionError> {
    budget.work(1, AT)?;
    budget.check(BudgetKind::WitnessBytes, input.len() as u64, AT)?;
    let mut header = take(&mut input, HEADER)?.strip_prefix(PREFIX).ok_or(BAD)?;
    let mut frames = [&[][..]; 3];
    for frame in &mut frames {
        budget.work(1, AT)?;
        let length = count(&mut header)?;
        if length == 0 {
            return Err(BAD);
        }
        *frame = take(&mut input, length)?;
    }
    if !input.is_empty() {
        return Err(BAD);
    }
    Ok(frames)
}

/// Fixed tag order for coherent waveform operands. Sample indices belong to positions.
fn vocabulary() -> Result<[Kind; 17], AdmissionError> {
    let kind = |q: Q| q.descriptor().map(|d| d.kind().clone());
    Ok([
        kind(Q::Inductance)?,
        kind(Q::Capacitance)?,
        kind(Q::InitialPhase)?,
        kind(Q::Time(0))?,
        kind(Q::VoltageAmplitude)?,
        kind(Q::CurrentAmplitude)?,
        kind(Q::Energy)?,
        kind(Q::Product)?,
        kind(Q::NaturalTime)?,
        kind(Q::AmplitudeRatio)?,
        kind(Q::AngularFrequency)?,
        kind(Q::Rate)?,
        Kind::voltage_per_time()?,
        Kind::voltage_per_time_squared()?,
        Kind::current_per_time()?,
        Kind::current_per_time_squared()?,
        Kind::electric_charge()?,
    ])
}

/// Reconstruct in registration order. Each rule scans earlier keys and can bind three names.
fn read_registry(input: &mut &[u8], budget: &mut Budget) -> Result<Registry, AdmissionError> {
    budget.work(1, AT)?;
    let policy = match take(input, 1)? {
        [0] => ExponentPolicy::Rational,
        [1] => ExponentPolicy::Integral,
        _ => return Err(BAD),
    };
    let limits = RegistryLimits {
        entries: count(input)?,
        entry_bytes: u64::from_be_bytes(take(input, 8)?.try_into().map_err(|_| BAD)?),
    };
    let n = count(input)?;
    if n > input.len() / 4 || n > limits.entries {
        return Err(BAD);
    }
    budget.check(BudgetKind::MatrixEntries, n as u64, AT)?;
    let mut registry = Registry::with_waveform(policy)?;
    registry.set_limits(limits)?;
    let kinds = vocabulary()?;
    let lookup = |tag: u8| {
        if tag == 8 {
            Err(BAD)
        } else {
            kinds.get(usize::from(tag)).cloned().ok_or(BAD)
        }
    };
    for index in 0..n {
        budget.work(1 + index as u64, AT)?;
        let [op, left, right, result] = take(input, 4)? else {
            return Err(BAD);
        };
        let operation = match op {
            0 => BinaryOp::Multiply,
            1 => BinaryOp::Divide,
            _ => return Err(BAD),
        };
        registry.register_binary(operation, lookup(*left)?, lookup(*right)?, lookup(*result)?)?;
    }
    Ok(registry)
}

/// Re-admission detects extra names even when the measure keys agree.
fn registry_prefix(registry: &Registry, budget: &mut Budget) -> Result<Vec<u8>, AdmissionError> {
    budget.work(1, AT)?;
    let rules = registry.binary_rules();
    budget.check(BudgetKind::MatrixEntries, rules.len() as u64, AT)?;
    let size = rules
        .len()
        .checked_mul(4)
        .and_then(|n| n.checked_add(25))
        .ok_or(LIMIT)?;
    budget.check(BudgetKind::StagedPayloadBytes, size as u64, AT)?;
    budget.work(2 + size as u64, AT)?;
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(size).map_err(|_| LIMIT)?;
    bytes.push(match registry.exponent_policy() {
        ExponentPolicy::Rational => 0,
        ExponentPolicy::Integral => 1,
    });
    bytes.extend_from_slice(&(registry.limits().entries as u64).to_be_bytes());
    bytes.extend_from_slice(&registry.limits().entry_bytes.to_be_bytes());
    bytes.extend_from_slice(&(rules.len() as u64).to_be_bytes());
    let kinds = vocabulary()?;
    for ((op, left, right), result) in rules {
        bytes.push(match op {
            BinaryOp::Multiply => 0,
            BinaryOp::Divide => 1,
            _ => return Err(BAD),
        });
        for kind in [left, right, result] {
            budget.work(kinds.len() as u64, AT)?;
            let index = kinds.iter().position(|k| k == kind).ok_or(BAD)?;
            bytes.push(u8::try_from(index).map_err(|_| LIMIT)?);
        }
    }
    Ok(bytes)
}

/// Exercise the unextended catalog separately from the original declarations.
#[cfg(test)]
fn write_registry(registry: &Registry, budget: &mut Budget) -> Result<Vec<u8>, AdmissionError> {
    let bytes = registry_prefix(registry, budget)?;
    let rebuilt = read_registry(&mut bytes.as_slice(), budget)?;
    if !registry.matches_waveform_inventory(&rebuilt) {
        return Err(BAD);
    }
    Ok(bytes)
}

/// Question independent of the schedule views used by physical checking.
#[derive(Debug)]
pub struct HistoricalQuestion {
    /// Ordered cells using receiver-local declaration handles.
    cells: Vec<Cell>,
    /// Time faces and their separate ownership flags.
    window: Window,
    /// Requested event class.
    predicate: Predicate,
    /// Scope of positive statements.
    quantifier: Quantifier,
    /// Width and export tolerances in that order.
    limits: [Rational; 2],
    /// Historical publication words.
    versions: Vec<u64>,
}

impl HistoricalQuestion {
    /// Ordered original guard boxes.
    #[must_use]
    pub fn cells(&self) -> &[Cell] {
        &self.cells
    }

    /// Historical source revisions in the checked publication order.
    #[must_use]
    pub fn versions(&self) -> &[u64] {
        &self.versions
    }

    /// Original exact time domain.
    #[must_use]
    pub const fn window(&self) -> &Window {
        &self.window
    }

    /// Requested event class and scope.
    #[must_use]
    pub const fn selection(&self) -> (Predicate, Quantifier) {
        (self.predicate, self.quantifier)
    }

    /// Original width and export precision targets.
    #[must_use]
    pub const fn limits(&self) -> &[Rational; 2] {
        &self.limits
    }
}

/// Check the logical count and minimum wire extent before reservation.
fn records<T>(
    bytes: &mut &[u8],
    minimum: usize,
    budget: &mut Budget,
    mut read: impl FnMut(&mut &[u8], &mut Budget) -> Result<T, AdmissionError>,
) -> Result<Vec<T>, AdmissionError> {
    let length = count(bytes)?;
    if length == 0 || length > bytes.len() / minimum {
        return Err(BAD);
    }
    budget.check(BudgetKind::MatrixEntries, length as u64, AT)?;
    let size = length.checked_mul(size_of::<T>()).ok_or(LIMIT)?;
    budget.check(BudgetKind::StagedPayloadBytes, size as u64, AT)?;
    budget.work(2 + length as u64, AT)?;
    let mut result = Vec::new();
    result.try_reserve_exact(length).map_err(|_| LIMIT)?;
    for _ in 0..length {
        result.push(read(bytes, budget)?);
    }
    Ok(result)
}

/// Require the exact spelling chosen by the arithmetic owner.
fn rational(input: &mut &[u8], budget: &mut Budget) -> Result<Rational, AdmissionError> {
    let n = count(input)?;
    budget.work(n as u64, AT)?;
    let text = std::str::from_utf8(take(input, n)?).map_err(|_| BAD)?;
    let value = Rational::parse(text, budget)?;
    budget.work(n as u64, AT)?;
    if value.exact_string(budget)? != text {
        return Err(BAD);
    }
    Ok(value)
}

/// Reject reserved flag values even when the low bit would match.
fn flag(input: &mut &[u8]) -> Result<bool, AdmissionError> {
    match take(input, 1)? {
        [0] => Ok(false),
        [1] => Ok(true),
        _ => Err(BAD),
    }
}

/// Original free declaration references and exact guard endpoints.
fn read_cell(
    input: &mut &[u8],
    coordinates: &[Handle],
    budget: &mut Budget,
) -> Result<Cell, AdmissionError> {
    let bounds = records(input, 26, budget, |bytes, b| {
        let coordinate = coordinates.get(count(bytes)?).ok_or(BAD)?.clone();
        let interval = Interval::new(rational(bytes, b)?, rational(bytes, b)?, b)?;
        Ok(CoordinateBound {
            coordinate,
            interval,
        })
    })?;
    let point = if flag(input)? {
        let values = records(input, 9, budget, rational)?;
        if values.len() != bounds.len() {
            return Err(BAD);
        }
        Some(values)
    } else {
        None
    };
    Ok(Cell { bounds, point })
}

/// Reject unknown event classes and inconsistent source inventories before CAS replay.
fn read_question(
    mut bytes: &[u8],
    coordinates: &[Handle],
    sources: usize,
    budget: &mut Budget,
) -> Result<HistoricalQuestion, AdmissionError> {
    budget.work(1, AT)?;
    let cells = records(&mut bytes, 35, budget, |input, b| {
        read_cell(input, coordinates, b)
    })?;
    let mut face = || -> Result<Face, AdmissionError> {
        Ok(Face {
            a: rational(&mut bytes, budget)?,
            b: rational(&mut bytes, budget)?,
        })
    };
    let window = Window {
        lower: face()?,
        upper: face()?,
        owned: [flag(&mut bytes)?, flag(&mut bytes)?],
    };
    super::validate_window(&window, budget)?;
    let predicate = match take(&mut bytes, 1)? {
        [0] => Predicate::Level,
        [1] => Predicate::Rising,
        [2] => Predicate::Falling,
        [3] => Predicate::Touch,
        [4] => Predicate::Minimum,
        [5] => Predicate::Maximum,
        _ => return Err(BAD),
    };
    let quantifier = if flag(&mut bytes)? {
        Quantifier::Existential
    } else {
        Quantifier::PerFibre
    };
    let limits = [rational(&mut bytes, budget)?, rational(&mut bytes, budget)?];
    if limits.iter().any(|r| r.is_zero() || r.is_negative()) {
        return Err(BAD);
    }
    let words = sources.checked_mul(5).ok_or(LIMIT)?;
    let remaining = words
        .checked_mul(8)
        .and_then(|n| n.checked_add(8))
        .ok_or(LIMIT)?;
    if bytes.len() != remaining {
        return Err(BAD);
    }
    let versions = records(&mut bytes, 8, budget, |input, _| {
        Ok(u64::from_be_bytes(
            take(input, 8)?.try_into().map_err(|_| BAD)?,
        ))
    })?;
    if !bytes.is_empty()
        || versions.len() != words
        || versions.as_chunks::<5>().0.iter().any(|row| row[0] == 0)
    {
        return Err(BAD);
    }
    Ok(HistoricalQuestion {
        cells,
        window,
        predicate,
        quantifier,
        limits,
        versions,
    })
}

/// ´test:unit:snapshot-resealed-fields´
#[test]
fn snapshot_resealed_fields() -> Result<(), AdmissionError> {
    let (original, coordinates) = question_fixture()?;
    let budget = &mut Budget::new(crate::Limits::default())?;
    let rows = [Row {
        name: "v".into(),
        role: ROLES[0],
        reading: std::array::from_fn(|_| "v".into()),
    }];
    let mut operands = Vec::new();
    schedule(&mut operands, &[Node::Leaf(0)], budget)?;
    recipe(&mut operands.as_slice(), &rows, budget)?;
    // First version, lower face owner, lower endpoint digit and leaf ordinal.
    for offset in [116, 79, 32, 0] {
        let mut question = original.clone();
        let mut physical = operands.clone();
        if offset == 0 {
            physical[16] = 1;
        } else {
            question[offset] = if offset == 116 { 0 } else { 0xff };
        }
        let mut frame = PREFIX.to_vec();
        word(&mut frame, physical.len() + 8);
        word(&mut frame, question.len());
        word(&mut frame, 1);
        frame.extend_from_slice(&physical);
        frame.extend_from_slice(&frame_check([&physical, &question, &[0]], budget)?);
        frame.extend_from_slice(&question);
        frame.push(0);
        let [body, inputs, wire] = sections(&frame, budget)?;
        let (mut data, crc) = body.split_last_chunk::<8>().ok_or(BAD)?;
        assert_eq!(*crc, frame_check([data, inputs, wire], budget)?);
        if offset == 0 {
            assert!(recipe(&mut data, &rows, budget).is_err());
        } else {
            assert!(read_question(inputs, &coordinates, 1, budget).is_err());
        }
    }
    Ok(())
}

/// One interval, one owned face and one source with five revision words.
#[cfg(test)]
fn question_fixture() -> Result<(Vec<u8>, Vec<Handle>), AdmissionError> {
    let mut budget = Budget::new(crate::Limits::default())?;
    let mut cas = super::Cas::new(crate::Limits::default())?;
    let coordinates = cas.admit(
        &[Draft::Header(HeaderDraft::Core(Environment::default()))],
        &mut budget,
    )?;
    let mut bytes = Vec::new();
    for word in [1_u64, 1, 0] {
        bytes.extend_from_slice(&word.to_be_bytes());
    }
    let scalar = |data: &mut Vec<u8>, value: u8| {
        data.extend_from_slice(&1_u64.to_be_bytes());
        data.push(value);
    };
    scalar(&mut bytes, b'0');
    scalar(&mut bytes, b'1');
    bytes.push(0);
    for value in b"0010" {
        scalar(&mut bytes, *value);
    }
    bytes.extend_from_slice(&[1, 0, 0, 0]);
    scalar(&mut bytes, b'1');
    scalar(&mut bytes, b'1');
    for version in [5_u64, 1, 2, 3, 4, 5] {
        bytes.extend_from_slice(&version.to_be_bytes());
    }
    Ok((bytes, coordinates))
}

/// ´test:unit:snapshot-question-fields´
#[test]
fn snapshot_question_fields() -> Result<(), AdmissionError> {
    let mut budget = Budget::new(crate::Limits::default())?;
    let (mut bytes, coordinates) = question_fixture()?;
    let question = read_question(&bytes, &coordinates, 1, &mut budget)?;
    assert_eq!(question.cells.len(), 1);
    assert_eq!(question.window.owned, [true, false]);
    assert_eq!(question.predicate, Predicate::Level);
    assert_eq!(question.quantifier, Quantifier::PerFibre);
    assert_eq!(question.limits, [Rational::one(), Rational::one()]);
    assert_eq!(question.versions, [1, 2, 3, 4, 5]);
    for index in [7, 15, 23, 42, 79, 80, 81, 82, 91, 100, 108] {
        let saved = bytes[index];
        bytes[index] = u8::MAX;
        assert!(read_question(&bytes, &coordinates, 1, &mut budget).is_err());
        bytes[index] = saved;
    }
    assert!(read_question(&bytes, &coordinates, 2, &mut budget).is_err());
    for text in ["01", "2/2", "-0"] {
        let mut wire = (text.len() as u64).to_be_bytes().to_vec();
        wire.extend_from_slice(text.as_bytes());
        assert!(rational(&mut wire.as_slice(), &mut budget).is_err());
    }
    Ok(())
}

/// ´test:unit:snapshot-registry-encoding´
#[test]
fn snapshot_registry_encoding() -> Result<(), AdmissionError> {
    let mut budget = Budget::new(crate::Limits::default())?;
    for policy in [ExponentPolicy::Rational, ExponentPolicy::Integral] {
        let mut registry = Registry::with_waveform(policy)?;
        registry.register_binary(
            BinaryOp::Multiply,
            Kind::angular_frequency()?,
            LcQuantity::VoltageAmplitude.descriptor()?.kind().clone(),
            Kind::voltage_per_time()?,
        )?;
        let mut bytes = write_registry(&registry, &mut budget)?;
        let mut cursor = bytes.as_slice();
        let rebuilt = read_registry(&mut cursor, &mut budget)?;
        assert_eq!(cursor, [] as [u8; 0]);
        assert_eq!(registry.binary_rules(), rebuilt.binary_rules());
        assert_eq!(registry.limits(), rebuilt.limits());
        assert_eq!(registry.exponent_policy(), rebuilt.exponent_policy());
        assert_eq!(bytes, write_registry(&rebuilt, &mut budget)?);
        for i in [26, 27, 28] {
            let original = bytes[i];
            bytes[i] = 8;
            assert!(read_registry(&mut bytes.as_slice(), &mut budget).is_err());
            bytes[i] = original;
        }
        for i in [0, 25, 26, 27, 28] {
            let saved = bytes[i];
            bytes[i] = u8::MAX;
            assert!(read_registry(&mut bytes.as_slice(), &mut budget).is_err());
            bytes[i] = saved;
        }
        registry.register_measure("extra", &LcQuantity::Time(0).descriptor()?)?;
        assert!(write_registry(&registry, &mut budget).is_err());
    }
    Ok(())
}

/// ´test:unit:snapshot-section-extents´
#[test]
fn snapshot_section_extents() -> Result<(), AdmissionError> {
    let mut budget = Budget::new(crate::Limits::default())?;
    let mut bytes = PREFIX.to_vec();
    for n in 1_u64..=3 {
        bytes.extend_from_slice(&n.to_be_bytes());
    }
    bytes.extend_from_slice(b"abcdef");
    assert_eq!(
        sections(&bytes, &mut budget)?,
        [b"a".as_slice(), b"bc", b"def"]
    );
    for length in 0..bytes.len() {
        assert!(sections(&bytes[..length], &mut budget).is_err());
    }
    for i in 0..HEADER {
        bytes[i] ^= 128;
        assert!(sections(&bytes, &mut budget).is_err());
        bytes[i] ^= 128;
    }
    bytes.push(0);
    assert!(sections(&bytes, &mut budget).is_err());
    Ok(())
}
