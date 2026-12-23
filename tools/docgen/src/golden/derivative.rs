// SPDX-License-Identifier: AGPL-3.0-only
//! Closed scalar-derivative golden admission beside the prepared-value format.

use std::{
    cmp::Ordering,
    collections::{BTreeMap, BTreeSet},
};

use nrz_cas::{
    Rational,
    limits::{Budget, Limits as CasLimits},
};
use serde_json::Value;

use super::{Cause, Error, Limits, Record, ensure, interval, invalid, payload_work, rational};

/// Adopted scalar derivative format name.
const NAMESPACE: &str = "org.naturrhythmuszentrum.test.golden.scalar-derivatives";
/// Binary64 sign bit.
const SIGN: u64 = 1 << 63;
/// Largest finite positive binary64 pattern.
const MAX: u64 = 0x7fef_ffff_ffff_ffff;

/// Member admission profile, including squared reciprocal extrema.
fn checker_limits() -> CasLimits {
    CasLimits {
        work: 3_190_477_918,
        literal_bytes: 1913,
        component_bits: 4196,
        integer_exponent: 1074,
        ..CasLimits::default()
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
/// Closed member law selected by the original operation and profile together.
enum Member {
    /// IntegerPower(2) of the operand.
    Square,
    /// Div(1, operand) with a nonzero domain obligation.
    Reciprocal,
}

/// Evaluate the exact local partial on one operand point.
fn derivative_at(
    law: Member,
    operand: &Rational,
    two: &Rational,
    budget: &mut Budget,
) -> Result<Rational, Error> {
    match law {
        Member::Square => Ok(two.mul(operand, budget)?),
        Member::Reciprocal => {
            let q = Rational::one().div(operand, budget)?;
            Ok(q.mul(&q, budget)?.negated(budget)?)
        }
    }
}

/// Reject an operation/profile substitution before checking numerical evidence.
fn member(operation: &str, profile: &str, path: &str) -> Result<Member, Error> {
    match (operation, profile) {
        ("square", "square-host-centered-binary64") => Ok(Member::Square),
        ("reciprocal", "reciprocal-host-centered-binary64") => Ok(Member::Reciprocal),
        _ => Err(invalid(Cause::Operation, path)),
    }
}

/// Reject a numerical claim only when exact input bounds prove its reason false.
pub(super) fn disproves_reciprocal_refusal(
    center: &Rational,
    radius: &Rational,
    reason: &str,
    channel: &str,
    budget: &mut Budget,
    path: &str,
) -> Result<bool, Error> {
    let lower = center.sub(radius, budget)?;
    let upper = center.add(radius, budget)?;
    let zero = Rational::zero();
    let (near, far) = if lower.compare(&zero, budget)? == Ordering::Greater {
        (lower, upper)
    } else if upper.compare(&zero, budget)? == Ordering::Less {
        (upper.negated(budget)?, lower.negated(budget)?)
    } else {
        // Beyond the proposal: on a zero box the native domain guard refuses first, so a finite claim is false.
        return Ok(reason == "finite-representation");
    };
    if channel == "derivative" {
        // An unrepresentable value or box already refuses on the value channel.
        let maximum = bits("0x7fefffffffffffff", false, budget, path)?;
        if near
            .mul(&maximum, budget)?
            .compare(&Rational::one(), budget)?
            == Ordering::Less
            || far.compare(&maximum, budget)? == Ordering::Greater
        {
            return Ok(true);
        }
    }
    let domain_limit = bits("0x0000000000000002", false, budget, path)?;
    if reason == "domain" {
        return Ok(near.compare(&domain_limit, budget)? != Ordering::Less);
    }
    let value_limit = bits("0x0008000000000000", false, budget, path)?;
    let derivative_limit = bits("0x2000000000000000", false, budget, path)?;
    let upper_limit = bits("0x7feffffffffffffe", false, budget, path)?;
    // Beyond the proposal: it asks for completion of both channels; the value channel has its own limit here.
    let limit = if channel == "value" {
        &value_limit
    } else {
        &derivative_limit
    };
    Ok(near.compare(limit, budget)? != Ordering::Less
        && far.compare(&upper_limit, budget)? != Ordering::Greater)
}

/// Admit one payload on the caller's cumulative exact ledger.
pub(super) fn validate(value: &Value, limits: Limits, budget: &mut Budget) -> Result<(), Error> {
    envelope(value, limits, &mut |row, ids, sources, labels| {
        entry(row, ids, sources, labels, limits, budget)
    })
}

/// Each authored row receives its own finite budget; spent Work is retained on failure.
pub(super) fn validate_profiled(value: &Value, limits: Limits) -> Result<(), Error> {
    validate_profiled_with(value, limits, |_| checker_limits())
}

/// Profile override keeps exact and one-below checks on the same admission path.
pub(super) fn validate_profiled_with(
    value: &Value,
    limits: Limits,
    mut profile: impl FnMut(usize) -> CasLimits,
) -> Result<(), Error> {
    let count = Record::new(value, "$")?.array("entries")?.len();
    ensure(count <= limits.entries, Cause::Entries, "$.entries")?;
    let mut total_limits = checker_limits();
    total_limits.work = payload_work(count, total_limits.work)?;
    let mut total = Budget::new(total_limits)?;
    let mut index = 0;
    envelope(value, limits, &mut |row, ids, sources, labels| {
        let mut budget = Budget::new(profile(index))?;
        index += 1;
        let result = budget.with_work_phase("scalar-derivative-golden", "nrz.prepare", |budget| {
            entry(row, ids, sources, labels, limits, budget)
        });
        total.work(
            budget.usage().work,
            nrz_cas::Location::new("derivative golden payload"),
        )?;
        result
    })
}

/// Check the exact envelope, ordered routes and all row identities.
#[expect(
    clippy::too_many_lines,
    reason = "the closed envelope and cross-row identities are one admission boundary"
)]
fn envelope(
    value: &Value,
    limits: Limits,
    check: &mut impl FnMut(&Record<'_>, &[&str], &[String], &[String]) -> Result<(), Error>,
) -> Result<(), Error> {
    let root = Record::new(value, "$")?;
    root.keys(&[
        "namespace",
        "version",
        "owner",
        "license",
        "sources",
        "labels",
        "routes",
        "entries",
    ])?;
    ensure(
        root.text("namespace")? == NAMESPACE,
        Cause::Namespace,
        "$.namespace",
    )?;
    ensure(
        root.get("version")? == &serde_json::json!([1, 1, 0]),
        Cause::Version,
        "$.version",
    )?;
    ensure(
        root.text("owner")? == "NRZ" && root.text("license")? == "CC0-1.0",
        Cause::Envelope,
        "$",
    )?;
    let sources = strings(
        root.array("sources")?,
        "sources",
        crate::envelope::normal_path,
    )?;
    let labels = strings(
        root.array("labels")?,
        "labels",
        crate::envelope::valid_label,
    )?;
    let routes = root.array("routes")?;
    ensure(routes.len() == 2, Cause::Routes, "$.routes")?;
    let mut ids = Vec::new();
    for (value, kind) in routes
        .iter()
        .zip(["nrz-cas-enclosure", "directed-rational-interval"])
    {
        let route = Record::new(value, "$.routes")?;
        route.keys(&["id", "kind", "tool", "revision", "precision", "argument"])?;
        ensure(
            route.text("kind")? == kind,
            Cause::RouteKind,
            "$.routes.kind",
        )?;
        let id = nonempty(&route, "id", Cause::Routes)?;
        ensure(
            !ids.iter().any(|old| old == id),
            Cause::Routes,
            "$.routes.id",
        )?;
        ids.push(id.to_owned());
        nonempty(&route, "tool", Cause::Routes)?;
        nonempty(&route, "revision", Cause::Routes)?;
        locator(
            route.get("argument")?,
            &sources,
            &labels,
            "$.routes.argument",
        )?;
        let precision = route.record("precision")?;
        if kind == "nrz-cas-enclosure" {
            precision.keys(&["kind", "bits"])?;
            ensure(
                precision.text("kind")? == "bits"
                    && precision.get("bits")?.as_u64().is_some_and(|n| n > 0),
                Cause::Routes,
                "$.routes.precision",
            )?;
        } else {
            precision.keys(&["kind"])?;
            ensure(
                precision.text("kind")? == "exact",
                Cause::Routes,
                "$.routes.precision",
            )?;
        }
    }
    let entries = root.array("entries")?;
    ensure(entries.len() <= limits.entries, Cause::Entries, "$.entries")?;
    let mut names = BTreeSet::new();
    let mut constructions = BTreeMap::new();
    let mut source_roles = BTreeMap::new();
    for (index, value) in entries.iter().enumerate() {
        let path = format!("$.entries[{index}]");
        let row = Record::new(value, &path)?;
        row.keys(&["id", "original", "routes", "outcome"])?;
        ensure(
            names.insert(nonempty(&row, "id", Cause::EntryId)?.to_owned()),
            Cause::EntryId,
            &path,
        )?;
        let original = row.record("original")?;
        original.keys(&[
            "expression",
            "context",
            "coordinate",
            "operand",
            "input",
            "profile",
            "law_revision",
            "schedule_revision",
            "regularity",
            "assurance",
        ])?;
        let expression = original.record("expression")?;
        expression.keys(&["id", "operation", "operand"])?;
        let context = original.record("context")?;
        context.keys(&["id", "domain"])?;
        let coordinate = original.record("coordinate")?;
        coordinate.keys(&["id", "total", "nominal"])?;
        let operand = original.record("operand")?;
        operand.keys(&["id", "total", "nominal", "role"])?;
        let expression_id = nonempty(&expression, "id", Cause::Original)?;
        let context_id = nonempty(&context, "id", Cause::Original)?;
        let coordinate_id = nonempty(&coordinate, "id", Cause::Original)?;
        let operand_id = nonempty(&operand, "id", Cause::Original)?;
        member(
            expression.text("operation")?,
            original.text("profile")?,
            &path,
        )?;
        ensure(
            expression.text("operand")? == operand_id,
            Cause::Operation,
            &path,
        )?;
        ensure(context.text("domain")? == "real", Cause::Original, &path)?;
        ensure(
            expression_id != coordinate_id && expression_id != operand_id,
            Cause::Original,
            &path,
        )?;
        let role = operand.text("role")?;
        ensure(
            matches!(role, "coordinate" | "fixed-parameter"),
            Cause::Original,
            &path,
        )?;
        ensure(
            (role == "coordinate") == (coordinate_id == operand_id),
            Cause::Original,
            &path,
        )?;
        for (source, source_role) in [(coordinate_id, "coordinate"), (operand_id, role)] {
            let key = (context_id.to_owned(), source.to_owned());
            if let Some(prior) = source_roles.insert(key, source_role.to_owned()) {
                ensure(prior == source_role, Cause::Original, &path)?;
            }
        }
        for field in ["law_revision", "schedule_revision"] {
            let revision = original.text(field)?;
            ensure(
                revision.len() == 40
                    && revision
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
                Cause::Original,
                &path,
            )?;
        }
        ensure(
            original.text("regularity")? == "c1"
                && original.text("assurance")? == "represented-inputs",
            Cause::Original,
            &path,
        )?;
        let signature = format!(
            "{}:{context_id}:{coordinate_id}:{operand_id}:{role}",
            expression.text("operation")?
        );
        if let Some(prior) = constructions.insert(expression_id.to_owned(), signature.clone()) {
            ensure(prior == signature, Cause::Original, &path)?;
        }
        let refs = row.array("routes")?;
        ensure(
            refs.len() == 2
                && refs
                    .iter()
                    .zip(&ids)
                    .all(|(value, id)| value.as_str() == Some(id.as_str())),
            Cause::Routes,
            &path,
        )?;
        let borrowed_ids = ids.iter().map(String::as_str).collect::<Vec<_>>();
        check(&row, &borrowed_ids, &sources, &labels)?;
    }
    Ok(())
}

/// Admit a distinct nonempty envelope string registry under its owner's syntax.
fn strings(
    values: &[Value],
    path: &str,
    valid: impl Fn(&str) -> bool,
) -> Result<Vec<String>, Error> {
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    for value in values {
        let text = value
            .as_str()
            .ok_or_else(|| invalid(Cause::Envelope, path))?;
        ensure(valid(text) && seen.insert(text), Cause::Envelope, path)?;
        result.push(text.to_owned());
    }
    Ok(result)
}

/// Read a required identity without admitting empty or whitespace-only names.
fn nonempty<'a>(record: &'a Record<'_>, field: &str, cause: Cause) -> Result<&'a str, Error> {
    let text = record.text(field)?;
    ensure(!text.trim().is_empty(), cause, record.path)?;
    Ok(text)
}

/// Bind a provenance locator to both admitted envelope registries.
fn locator(value: &Value, sources: &[String], labels: &[String], path: &str) -> Result<(), Error> {
    let record = Record::new(value, path)?;
    record.keys(&["source", "label"])?;
    ensure(
        sources
            .iter()
            .any(|source| source == record.text("source").unwrap_or(""))
            && labels
                .iter()
                .any(|label| label == record.text("label").unwrap_or("")),
        Cause::Envelope,
        path,
    )
}

/// One row's exact original boxes and associated evidence.
#[expect(
    clippy::too_many_lines,
    reason = "the closed original and outcome are checked together"
)]
fn entry(
    row: &Record<'_>,
    ids: &[&str],
    sources: &[String],
    labels: &[String],
    limits: Limits,
    budget: &mut Budget,
) -> Result<(), Error> {
    let path = row.path;
    let original = row.record("original")?;
    let expression = original.record("expression")?;
    let law = member(
        expression.text("operation")?,
        original.text("profile")?,
        path,
    )?;
    let context = original.record("context")?;
    let coordinate = original.record("coordinate")?;
    let operand = original.record("operand")?;
    let input = original.record("input")?;
    input.keys(&["center", "total", "error"])?;
    let center = bits(input.text("center")?, false, budget, path)?;
    let total = bits(input.text("total")?, true, budget, path)?;
    let error = bits(input.text("error")?, true, budget, path)?;
    ensure(
        error.compare(&total, budget)? != Ordering::Greater,
        Cause::Original,
        path,
    )?;
    let operand_total = interval(operand.get("total")?, limits, budget, path)?;
    let operand_nominal = interval(operand.get("nominal")?, limits, budget, path)?;
    let coordinate_total = interval(coordinate.get("total")?, limits, budget, path)?;
    let coordinate_nominal = interval(coordinate.get("nominal")?, limits, budget, path)?;
    let expected_total = [center.sub(&total, budget)?, center.add(&total, budget)?];
    let expected_nominal = [center.sub(&error, budget)?, center.add(&error, budget)?];
    ensure(
        operand_total == expected_total && operand_nominal == expected_nominal,
        Cause::Original,
        path,
    )?;
    ensure(
        contains(&coordinate_total, &coordinate_nominal, budget)?,
        Cause::Original,
        path,
    )?;
    if operand.text("role")? == "coordinate" {
        ensure(
            coordinate_total == operand_total && coordinate_nominal == operand_nominal,
            Cause::Original,
            path,
        )?;
    }
    let outcome = row.record("outcome")?;
    match outcome.text("kind")? {
        "refusal" => {
            outcome.keys(&["kind", "reason", "channel", "argument"])?;
            let reason = outcome.text("reason")?;
            let channel = outcome.text("channel")?;
            match law {
                Member::Square => {
                    ensure(
                        reason == "finite-representation" && channel == "value",
                        Cause::Expected,
                        path,
                    )?;
                    let safe_endpoint = bits("0x5fe6a09e667f3bcc", false, budget, path)?;
                    let negative_safe = safe_endpoint.negated(budget)?;
                    ensure(
                        expected_total[0].compare(&negative_safe, budget)? == Ordering::Less
                            || expected_total[1].compare(&safe_endpoint, budget)?
                                == Ordering::Greater,
                        Cause::Expected,
                        path,
                    )?;
                }
                Member::Reciprocal => {
                    ensure(
                        matches!(
                            (reason, channel),
                            ("domain", "value") | ("finite-representation", "value" | "derivative")
                        ),
                        Cause::Expected,
                        path,
                    )?;
                    ensure(
                        !disproves_reciprocal_refusal(
                            &center, &total, reason, channel, budget, path,
                        )?,
                        Cause::Expected,
                        path,
                    )?;
                }
            }
            locator(outcome.get("argument")?, sources, labels, path)
        }
        "enclosure" => {
            outcome.keys(&["kind", "range", "nominal", "native"])?;
            match law {
                Member::Square => {
                    let maximum = bits("0x7fefffffffffffff", false, budget, path)?;
                    ensure(
                        expected_total[0]
                            .mul(&expected_total[0], budget)?
                            .compare(&maximum, budget)?
                            != Ordering::Greater
                            && expected_total[1]
                                .mul(&expected_total[1], budget)?
                                .compare(&maximum, budget)?
                                != Ordering::Greater,
                        Cause::Expected,
                        path,
                    )?;
                }
                Member::Reciprocal => {
                    let maximum = bits("0x7fefffffffffffff", false, budget, path)?;
                    let zero = Rational::zero();
                    let (near, far) =
                        if expected_total[0].compare(&zero, budget)? == Ordering::Greater {
                            (expected_total[0].clone(), expected_total[1].clone())
                        } else if expected_total[1].compare(&zero, budget)? == Ordering::Less {
                            (
                                expected_total[1].negated(budget)?,
                                expected_total[0].negated(budget)?,
                            )
                        } else {
                            return Err(invalid(Cause::Expected, path));
                        };
                    ensure(
                        near.mul(&near, budget)?
                            .compare(&Rational::one().div(&maximum, budget)?, budget)?
                            != Ordering::Less
                            && far.compare(&maximum, budget)? != Ordering::Greater,
                        Cause::Expected,
                        path,
                    )?;
                }
            }
            let original_ids = [
                expression.text("id")?,
                context.text("id")?,
                coordinate.text("id")?,
                operand.text("id")?,
            ];
            let role = operand.text("role")?;
            let zero = Rational::zero();
            let two = Rational::from_ratio(2, 1, budget)?;
            let expected_range = if role == "coordinate" {
                let first = derivative_at(law, &operand_total[0], &two, budget)?;
                let last = derivative_at(law, &operand_total[1], &two, budget)?;
                if law == Member::Reciprocal
                    && operand_total[1].compare(&zero, budget)? == Ordering::Less
                {
                    [last, first]
                } else {
                    [first, last]
                }
            } else {
                [zero.clone(), zero.clone()]
            };
            let expected_nominal = if role == "coordinate" {
                let first = derivative_at(law, &operand_nominal[0], &two, budget)?;
                let last = derivative_at(law, &operand_nominal[1], &two, budget)?;
                if law == Member::Reciprocal
                    && operand_nominal[1].compare(&zero, budget)? == Ordering::Less
                {
                    [last, first]
                } else {
                    [first, last]
                }
            } else {
                [zero.clone(), zero.clone()]
            };
            let range = outcome.record("range")?;
            range.keys(&["routes", "golden"])?;
            let golden = range.record("golden")?;
            golden.keys(&["infimum", "supremum"])?;
            let lower = interval(golden.get("infimum")?, limits, budget, path)?;
            let upper = interval(golden.get("supremum")?, limits, budget, path)?;
            ensure(
                lower[0] == lower[1]
                    && upper[0] == upper[1]
                    && lower[0] == expected_range[0]
                    && upper[0] == expected_range[1],
                Cause::Derivative,
                path,
            )?;
            let routes = range.array("routes")?;
            ensure(routes.len() == 2, Cause::Association, path)?;
            let mut extrema = Vec::new();
            for (route, id) in routes.iter().zip(ids) {
                let record = Record::new(route, path)?;
                record.keys(&[
                    "route",
                    "expression",
                    "context",
                    "coordinate",
                    "operand",
                    "family",
                    "enclosure",
                    "infimum",
                    "supremum",
                    "coverage",
                    "attainment",
                ])?;
                associations(&record, id, &original_ids, sources, labels)?;
                family(
                    record.get("family")?,
                    &coordinate_total,
                    &operand_total,
                    limits,
                    budget,
                    path,
                )?;
                let enclosure = interval(record.get("enclosure")?, limits, budget, path)?;
                let infimum = interval(record.get("infimum")?, limits, budget, path)?;
                let supremum = interval(record.get("supremum")?, limits, budget, path)?;
                ensure(
                    contains(&enclosure, &infimum, budget)?
                        && contains(&enclosure, &supremum, budget)?,
                    Cause::Association,
                    path,
                )?;
                ensure(
                    infimum[1].compare(&supremum[0], budget)? != Ordering::Greater,
                    Cause::Ordering,
                    path,
                )?;
                let attainment = record.record("attainment")?;
                attainment.keys(&["lower", "upper"])?;
                for (field, extremum) in [("lower", &infimum), ("upper", &supremum)] {
                    let witness = attainment.record(field)?;
                    witness.keys(&["coordinate", "operand"])?;
                    let x = rational(witness.get("coordinate")?, limits, budget, path)?;
                    let u = rational(witness.get("operand")?, limits, budget, path)?;
                    ensure(
                        within(&coordinate_total, &x, budget)?
                            && within(&operand_total, &u, budget)?,
                        Cause::Association,
                        path,
                    )?;
                    if role == "coordinate" {
                        ensure(x == u, Cause::Association, path)?;
                    }
                    let derivative = if role == "coordinate" {
                        derivative_at(law, &u, &two, budget)?
                    } else {
                        zero.clone()
                    };
                    ensure(
                        within(extremum, &derivative, budget)?,
                        Cause::Derivative,
                        path,
                    )?;
                }
                extrema.push((infimum, supremum));
            }
            for (field, n, expected) in [
                ("infimum", 0, &expected_range[0]),
                ("supremum", 1, &expected_range[1]),
            ] {
                let first = if n == 0 { &extrema[0].0 } else { &extrema[0].1 };
                let second = if n == 0 { &extrema[1].0 } else { &extrema[1].1 };
                let published = interval(golden.get(field)?, limits, budget, path)?;
                intersection(first, second, &published, budget, path)?;
                ensure(&published[0] == expected, Cause::Derivative, path)?;
            }
            let nominal = outcome.record("nominal")?;
            nominal.keys(&["kind", "routes", "golden"])?;
            let kind = if operand_nominal[0] == operand_nominal[1]
                && coordinate_nominal[0] == coordinate_nominal[1]
            {
                "point"
            } else {
                "family"
            };
            ensure(nominal.text("kind")? == kind, Cause::Association, path)?;
            let published = interval(nominal.get("golden")?, limits, budget, path)?;
            ensure(
                published == expected_nominal && contains(&expected_range, &published, budget)?,
                Cause::Derivative,
                path,
            )?;
            let routes = nominal.array("routes")?;
            ensure(routes.len() == 2, Cause::Association, path)?;
            let mut intervals = Vec::new();
            for (route, id) in routes.iter().zip(ids) {
                let record = Record::new(route, path)?;
                record.keys(&[
                    "route",
                    "expression",
                    "context",
                    "coordinate",
                    "operand",
                    "family",
                    "interval",
                    "coverage",
                ])?;
                associations(&record, id, &original_ids, sources, labels)?;
                family(
                    record.get("family")?,
                    &coordinate_nominal,
                    &operand_nominal,
                    limits,
                    budget,
                    path,
                )?;
                intervals.push(interval(record.get("interval")?, limits, budget, path)?);
            }
            intersection(&intervals[0], &intervals[1], &published, budget, path)?;
            let native = outcome.record("native")?;
            native.keys(&["center", "total", "error"])?;
            let d = bits(native.text("center")?, false, budget, path)?;
            let r = bits(native.text("total")?, true, budget, path)?;
            let e = bits(native.text("error")?, true, budget, path)?;
            ensure(
                e.compare(&r, budget)? != Ordering::Greater,
                Cause::Containment,
                path,
            )?;
            let native_total = [d.sub(&r, budget)?, d.add(&r, budget)?];
            let native_nominal = [d.sub(&e, budget)?, d.add(&e, budget)?];
            ensure(
                contains(&native_total, &expected_range, budget)?
                    && contains(&native_nominal, &published, budget)?,
                Cause::Containment,
                path,
            )
        }
        _ => Err(invalid(Cause::Expected, path)),
    }
}

/// Match a route's ordered identities and referenced coverage locator.
fn associations(
    record: &Record<'_>,
    id: &str,
    original: &[&str; 4],
    sources: &[String],
    labels: &[String],
) -> Result<(), Error> {
    ensure(
        record.text("route")? == id
            && [
                record.text("expression")?,
                record.text("context")?,
                record.text("coordinate")?,
                record.text("operand")?,
            ] == *original,
        Cause::Association,
        record.path,
    )?;
    locator(record.get("coverage")?, sources, labels, record.path)
}

/// Compare an evidence family's two boxes with the original scope.
fn family(
    value: &Value,
    coordinate: &[Rational; 2],
    operand: &[Rational; 2],
    limits: Limits,
    budget: &mut Budget,
    path: &str,
) -> Result<(), Error> {
    let record = Record::new(value, path)?;
    record.keys(&["coordinate", "operand"])?;
    ensure(
        interval(record.get("coordinate")?, limits, budget, path)? == *coordinate
            && interval(record.get("operand")?, limits, budget, path)? == *operand,
        Cause::Association,
        path,
    )
}

/// Require the published interval to equal the exact two-route intersection.
fn intersection(
    first: &[Rational; 2],
    second: &[Rational; 2],
    published: &[Rational; 2],
    budget: &mut Budget,
    path: &str,
) -> Result<(), Error> {
    let lower = if first[0].compare(&second[0], budget)? == Ordering::Less {
        &second[0]
    } else {
        &first[0]
    };
    let upper = if first[1].compare(&second[1], budget)? == Ordering::Greater {
        &second[1]
    } else {
        &first[1]
    };
    ensure(
        lower.compare(upper, budget)? != Ordering::Greater,
        Cause::EmptyIntersection,
        path,
    )?;
    ensure(
        &published[0] == lower && &published[1] == upper,
        Cause::Intersection,
        path,
    )
}

/// Exact whole-interval containment.
fn contains(
    outer: &[Rational; 2],
    inner: &[Rational; 2],
    budget: &mut Budget,
) -> Result<bool, Error> {
    Ok(outer[0].compare(&inner[0], budget)? != Ordering::Greater
        && outer[1].compare(&inner[1], budget)? != Ordering::Less)
}

/// Exact membership in one closed interval.
fn within(interval: &[Rational; 2], value: &Rational, budget: &mut Budget) -> Result<bool, Error> {
    Ok(interval[0].compare(value, budget)? != Ordering::Greater
        && interval[1].compare(value, budget)? != Ordering::Less)
}

/// Decode exact finite bits without a floating-point operation.
pub(super) fn bits(
    text: &str,
    bound: bool,
    budget: &mut Budget,
    path: &str,
) -> Result<Rational, Error> {
    ensure(
        text.len() == 18
            && text.starts_with("0x")
            && text[2..]
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)),
        Cause::Bits,
        path,
    )?;
    let raw = u64::from_str_radix(&text[2..], 16).map_err(|_| invalid(Cause::Bits, path))?;
    ensure(
        raw & !SIGN <= MAX && (!bound || raw & SIGN == 0),
        Cause::Bits,
        path,
    )?;
    let magnitude = raw & !SIGN;
    let field = magnitude >> 52;
    let significand = (magnitude & ((1 << 52) - 1)) + if field == 0 { 0 } else { 1 << 52 };
    if significand == 0 {
        return Ok(Rational::zero());
    }
    let exponent = if field == 0 {
        -1074
    } else {
        field.cast_signed() - 1075
    };
    let signed = if raw & SIGN == 0 {
        significand.cast_signed()
    } else {
        -significand.cast_signed()
    };
    let numerator = Rational::from_ratio(signed, 1, budget)?;
    let scale = Rational::from_ratio(2, 1, budget)?.pow(exponent, budget)?;
    Ok(numerator.mul(&scale, budget)?)
}
