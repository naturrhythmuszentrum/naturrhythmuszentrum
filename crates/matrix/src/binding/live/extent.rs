// SPDX-License-Identifier: AGPL-3.0-only
//! Checked logical extent of retained exact evidence, independent of physical allocation bytes.

use super::{Group, ResultDefinition, dependencies::ReadDependencies};
use crate::HeapError;
use crate::{CompanionAdapter, ReadingAdapter, ReadingCoverage};
use nrz_bindings::readings::algebra::{
    Rational,
    readings::{AffineMap, DependencyInventory, EntrySelection},
    syntax::{AtomicSort, Declaration, Extent, Field, Sort},
};
use nrz_bindings::readings::{PhysicalReading, ReadingProjection};
use nrz_bindings::{BindingSymbols, QuantitySymbol};

/// A bounded sum stops on the first oversized borrowed child, before it is copied.
pub(super) struct Measure {
    /// Checked accumulated logical units.
    total: u64,
    /// Installed ceiling used by every increment.
    limit: u64,
}

impl Measure {
    /// Start a bounded measurement for one proposed owner.
    pub(super) const fn new(limit: u64) -> Self {
        Self { total: 0, limit }
    }

    /// Return the checked sum after all members were visited.
    pub(super) const fn total(&self) -> u64 {
        self.total
    }

    /// Add logical units, refusing overflow or an oversized proposal.
    pub(super) fn add(&mut self, units: u64) -> Result<(), HeapError> {
        self.total = self.total.checked_add(units).ok_or(HeapError::Capacity)?;
        if self.total > self.limit {
            return Err(HeapError::Capacity);
        }
        Ok(())
    }

    /// Convert one container length into checked logical units.
    pub(super) fn count(&mut self, count: usize) -> Result<(), HeapError> {
        self.add(u64::try_from(count).map_err(|_| HeapError::Capacity)?)
    }

    /// Count a fixed region/index/version ticket tuple per entry.
    fn tickets(&mut self, count: usize) -> Result<(), HeapError> {
        self.add(
            u64::try_from(count)
                .map_err(|_| HeapError::Capacity)?
                .checked_mul(3)
                .ok_or(HeapError::Capacity)?,
        )
    }

    /// Count one byte-container header and every retained byte.
    pub(super) fn bytes(&mut self, bytes: &[u8]) -> Result<(), HeapError> {
        self.add(1)?;
        self.count(bytes.len())
    }

    /// Count a UTF-8 string by its stored byte length.
    pub(super) fn string(&mut self, text: &str) -> Result<(), HeapError> {
        self.bytes(text.as_bytes())
    }

    /// Count the encoded numerator and denominator of an exact scalar.
    pub(super) fn rational(&mut self, value: &Rational) -> Result<(), HeapError> {
        let (numerator, denominator) = value.component_bits();
        self.add(1)?;
        self.add(numerator.div_ceil(8))?;
        self.add(denominator.div_ceil(8))
    }

    /// Count every rational coefficient and offset of an affine map.
    pub(super) fn affine(&mut self, map: &AffineMap) -> Result<(), HeapError> {
        self.add(4)?; // map, input/output extents and coefficient container
        for value in map.coefficients() {
            self.rational(value)?;
        }
        self.add(1)?;
        for value in map.offsets() {
            self.rational(value)?;
        }
        Ok(())
    }

    /// Count shape, extent and selected entry indices.
    pub(super) fn selection(&mut self, selection: &EntrySelection) -> Result<(), HeapError> {
        self.add(5)?; // selection, source extents, shape and index container
        self.tickets(selection.indices().len())?;
        self.add(2 * u64::from(selection.shape().is_some()))
    }

    /// Count all portable dependency records and nested declaration payloads.
    pub(super) fn dependency(&mut self, inventory: &DependencyInventory) -> Result<(), HeapError> {
        let contents = inventory.contents();
        self.add(3)?; // owner, contents, local base-vector container
        self.count(contents.bases.len())?; // one fixed local identity per retained base
        self.add(2)?; // records container and root index
        for record in &contents.records {
            self.bytes(record)?;
        }
        self.add(1)?; // declarations container
        for declaration in &contents.declarations {
            self.add(2)?; // member and header index
            self.declaration(&declaration.declaration)?;
        }
        self.add(1)?; // selections container
        for selection in &contents.selections {
            self.add(3)?; // member, node, base
            self.selection(&selection.selection)?;
        }
        self.add(1)?; // definitions container
        for definition in &contents.definitions {
            self.add(4)?; // member, node, symbol, source
            self.affine(&definition.map)?;
        }
        self.add(1)?; // bases container
        for base in &contents.bases {
            self.add(2)?; // member and node
            self.string(&base.symbol)?;
            self.bytes(&base.snapshot)?;
            self.bytes(&base.definition)?;
            self.add(1)?; // entry list
            self.tickets(base.entries.len())?;
        }
        self.add(1)?; // premises container
        for _ in &contents.premises {
            self.add(3)?; // member, node, role
        }
        Ok(())
    }

    /// Count a physical reading and every family and selected entry meaning.
    pub(super) fn physical(&mut self, reading: &PhysicalReading) -> Result<(), HeapError> {
        self.add(5)?; // reading, symbol, node, selected source and family reference
        let family = reading.family();
        self.add(7)?; // family, context, root, node, shape and two extent members
        self.add(1)?;
        for meaning in family.entries() {
            self.add(meaning.logical_extent().ok_or(HeapError::Capacity)?)?;
        }
        self.add(1)?;
        for meaning in family.original_entries() {
            self.add(meaning.logical_extent().ok_or(HeapError::Capacity)?)?;
        }
        self.selection(reading.selection())?;
        self.affine(reading.map())?;
        self.sort(reading.sort())?;
        self.add(1)?;
        for meaning in reading.entries() {
            self.add(meaning.logical_extent().ok_or(HeapError::Capacity)?)?;
        }
        Ok(())
    }

    /// Count one selected adapter, its representation and witness bytes.
    pub(super) fn reading_adapter(
        &mut self,
        adapter: &ReadingAdapter<usize>,
    ) -> Result<(), HeapError> {
        self.add(2)?; // adapter and selected-position container
        self.tickets(adapter.entries().len())?;
        let representation = adapter.representation();
        self.add(4)?; // representation, expected reconstruction, kind and fixed node
        self.physical(representation.reading())?;
        self.affine(representation.expansion())?;
        self.add(1)?; // witness reference
        self.count(representation.witness().exported_byte_len())
    }

    /// Count a projected reading and its coordinate and entry payloads.
    fn projection(&mut self, projection: &ReadingProjection) -> Result<(), HeapError> {
        self.add(3)?; // projection, space and fixed node
        self.physical(projection.reading())?;
        self.add(1)?;
        self.count(projection.coordinates().len())?;
        self.add(1)?;
        for meaning in projection.entries() {
            self.add(meaning.logical_extent().ok_or(HeapError::Capacity)?)?;
        }
        Ok(())
    }

    /// Count the complete entry universe, adapters and overlap relations.
    pub(super) fn coverage(&mut self, coverage: &ReadingCoverage<usize>) -> Result<(), HeapError> {
        self.add(2)?; // coverage and entries container
        self.tickets(coverage.entries().len())?;
        self.add(1)?; // readings container
        for reading in coverage.readings() {
            self.reading_adapter(reading)?;
        }
        self.add(1)?; // overlaps container
        for overlap in coverage.overlaps() {
            self.add(2)?; // relation and witness reference
            self.projection(overlap.left())?;
            self.projection(overlap.right())?;
            self.count(overlap.witness().exported_byte_len())?;
        }
        Ok(())
    }

    /// Count a companion, its targets, parameters and physical definitions.
    pub(super) fn companion(&mut self, adapter: &CompanionAdapter<usize>) -> Result<(), HeapError> {
        self.add(3)?; // adapter, entries and targets containers
        self.tickets(adapter.entries().len())?;
        for target in adapter.targets() {
            self.reading_adapter(target)?;
        }
        let companion = adapter.companion();
        self.add(5)?; // definition, fixed symbol/node, kind and parameters
        let parameters = companion.parameters();
        self.add(3)?; // context, node and target-list container
        self.count(parameters.targets().len())?;
        self.add(1)?; // parameter unit container
        for unit in parameters.units() {
            self.add(unit.logical_extent().ok_or(HeapError::Capacity)?)?;
        }
        self.affine(companion.map())?;
        self.add(1)?;
        for target in companion.targets() {
            self.physical(target)?;
        }
        self.add(1)?;
        for unit in companion.units() {
            self.add(unit.logical_extent().ok_or(HeapError::Capacity)?)?;
        }
        if let Some(law) = companion.phasor_law() {
            self.add(law.retained_payload_bytes())?;
        }
        Ok(())
    }

    /// Count every present homogeneous value, bound and error symbol.
    pub(super) fn binding_symbols(&mut self, symbols: &BindingSymbols) -> Result<(), HeapError> {
        self.add(1)?;
        self.quantity_symbol(symbols.value())?;
        if let Some(bound) = symbols.bound() {
            self.quantity_symbol(bound)?;
        }
        if let Some(error) = symbols.error() {
            self.quantity_symbol(error)?;
        }
        Ok(())
    }

    /// Walk and count each source-linked quantity symbol once per use.
    fn quantity_symbol(&mut self, symbol: &QuantitySymbol) -> Result<(), HeapError> {
        let mut current = Some(symbol);
        while let Some(symbol) = current {
            self.add(7)?; // owner, graph, node, shape, kind, relation and target
            self.sort(symbol.sort())?;
            self.add(
                symbol
                    .descriptor()
                    .logical_extent()
                    .ok_or(HeapError::Capacity)?,
            )?;
            if let Some(reading) = symbol.reading() {
                self.physical(reading)?;
            }
            current = symbol.source();
        }
        Ok(())
    }

    /// Local validation counts every field on this owner, without expanding antecedent owners.
    pub(super) fn group_local(&mut self, group: &Group) -> Result<(), HeapError> {
        self.add(5)?; // group, scope, precision, graph authority and installed extent policy
        self.coverage(&group.coverage)?;
        self.add(1)?; // tickets container
        for ticket in &group.tickets {
            self.add(7)?; // ticket and fixed identity, generation, schema, precision, key, scope
            self.add(ticket.layout.logical_extent()?)?;
            self.add(1)?;
            self.count(ticket.versions.len())?;
        }
        self.add(1)?;
        self.count(group.states.len())?;
        self.add(1)?; // dependency-policy variant
        if let ReadDependencies::Entries(reads) = &group.reads {
            self.add(1)?;
            for inventory in reads {
                self.dependency(inventory)?;
            }
        }
        self.add(1)?; // homogeneous container
        for symbols in &group.homogeneous {
            self.add(1)?; // option member, including None
            if let Some(symbols) = symbols {
                self.binding_symbols(symbols)?;
            }
        }
        self.add(1)?; // proof container
        for proof in &group.proofs {
            self.add(2)?; // proof and reader-index container
            self.dependency(&proof.inventory)?;
            self.count(proof.readers.len())?;
        }
        self.add(1)?; // companion container
        for companion in &group.companions {
            self.companion(companion)?;
        }
        self.add(1)?; // companion dependency container
        for inventory in &group.companion_reads {
            self.dependency(inventory)?;
        }
        self.add(1)?;
        self.add(
            u64::try_from(group.copies.len())
                .map_err(|_| HeapError::Capacity)?
                .checked_mul(18)
                .ok_or(HeapError::Capacity)?,
        )?;
        self.add(1)?; // native companion container
        for companion in &group.native {
            self.add(6)?; // member, key, target, stamp, schema and layout
            self.add(companion.layout.logical_extent()?)?;
        }
        self.add(1)?; // flattened source container
        self.add(
            u64::try_from(group.antecedents.len())
                .map_err(|_| HeapError::Capacity)?
                .checked_mul(2)
                .ok_or(HeapError::Capacity)?,
        )?;
        if let Some(definition) = &group.result_definition {
            self.result_definition(definition)?;
        }
        if group.phasor_inputs.is_some() {
            self.add(3)?; // option plus two fixed coverage modes
        }
        Ok(())
    }

    /// Count the sealed result variant and its retained validation evidence.
    pub(super) fn result_definition(
        &mut self,
        definition: &ResultDefinition,
    ) -> Result<(), HeapError> {
        self.add(1)?; // variant member
        match definition {
            ResultDefinition::Phase(_) => Ok(()),
            ResultDefinition::Coordinate(origin) => {
                self.add(origin.snapshot.logical_extent(self.limit)?)
            }
            ResultDefinition::DeterministicProjection(origin) => {
                self.add(origin.logical_extent(self.limit)?)
            }
            ResultDefinition::Product(product) => {
                self.add(product.retained_payload_bytes())?;
                self.add(product.correspondence().retained_payload_bytes())
            }
            ResultDefinition::Solve(solve) => {
                self.add(solve.retained_payload_bytes())?;
                self.add(solve.correspondence().retained_payload_bytes())
            }
            ResultDefinition::AngularFrequency(origin) => {
                self.add(origin.logical_extent(self.limit)?)
            }
            ResultDefinition::Frequency(origin) => self.add(origin.logical_extent(self.limit)?),
            ResultDefinition::Spectral(spectral) => {
                self.add(spectral.retained_payload_bytes())?;
                self.add(spectral.law().retained_payload_bytes())
            }
            ResultDefinition::LcImpedance(driven) => {
                self.add(driven.retained_payload_bytes())?;
                self.add(driven.law().retained_payload_bytes())
            }
        }
    }

    /// Count one named exact declaration and its sort.
    fn declaration(&mut self, declaration: &Declaration) -> Result<(), HeapError> {
        self.add(1)?;
        self.string(&declaration.key)?;
        self.string(&declaration.display_name)?;
        self.sort(&declaration.sort)
    }

    /// Count a possibly nested syntax sort.
    fn sort(&mut self, sort: &Sort) -> Result<(), HeapError> {
        self.add(1)?;
        match sort {
            Sort::Value(value) | Sort::Set(value) => self.atomic(value),
            Sort::Function { inputs, output } => {
                self.add(1)?;
                for input in inputs {
                    self.atomic(input)?;
                }
                self.atomic(output)
            }
            Sort::Test | Sort::Distribution => Ok(()),
        }
    }

    /// Count one scalar or matrix atomic sort.
    fn atomic(&mut self, sort: &AtomicSort) -> Result<(), HeapError> {
        self.add(1)?;
        match sort {
            AtomicSort::Integer | AtomicSort::Boolean => Ok(()),
            AtomicSort::Scalar(field) => self.field(field),
            AtomicSort::Matrix {
                field,
                rows,
                columns,
            } => {
                self.field(field)?;
                self.extent(rows)?;
                self.extent(columns)
            }
        }
    }

    /// Count a field marker and optional named payload.
    fn field(&mut self, field: &Field) -> Result<(), HeapError> {
        self.add(1)?;
        if let Field::Named(name) = field {
            self.string(name)?;
        }
        Ok(())
    }

    /// Count a syntax extent and optional parameter name.
    fn extent(&mut self, extent: &Extent) -> Result<(), HeapError> {
        self.add(1)?;
        if let Extent::Parameter(name) = extent {
            self.string(name)?;
        }
        Ok(())
    }
}

/// Refresh both scalar summaries while the group is still private to admission.
pub(super) fn check_group(group: &mut Group, limit: u64) -> Result<(), HeapError> {
    let mut local = Measure::new(limit);
    local.group_local(group)?;
    let local_extent = local.total();
    let mut complete = Measure::new(limit);
    complete.add(local_extent)?;
    for source in &group.antecedents {
        complete.add(source.group.local_extent)?;
    }
    group.local_extent = local_extent;
    group.complete_extent = complete.total();
    Ok(())
}
