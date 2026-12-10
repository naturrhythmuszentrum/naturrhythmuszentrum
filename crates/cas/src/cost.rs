// SPDX-License-Identifier: AGPL-3.0-only
//! Immutable cost catalogs are admitted separately from requests that cite them.

use std::fmt;
use std::sync::Arc;

use crate::budget::{Budget, BudgetKind};
use crate::encoding::Encoder;
use crate::error::{Fault, InvalidCode, Location};
use crate::graph::{Cas, LogicalId, State, Vertex, size};
use crate::rule::{PRIMITIVES, Primitive};

/// One compiled rule and its positive logical transition weight.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PolicyRule {
    /// The closed, compiled checker whose key and revision are cited.
    pub primitive: Primitive,
    /// Positive logical transition weight, at most 1,000,000.
    pub weight: u64,
}

/// Construct the default complete interpretation at compile time.
const fn default_rules() -> [PolicyRule; PRIMITIVES.len()] {
    let mut rules = [PolicyRule {
        primitive: PRIMITIVES[0],
        weight: 1,
    }; PRIMITIVES.len()];
    let mut position = 0;
    while position < PRIMITIVES.len() {
        let primitive = PRIMITIVES[position];
        rules[position] = PolicyRule {
            primitive,
            weight: primitive.specification().weight,
        };
        position += 1;
    }
    rules
}

/// Fixed complete interpretation shared by all stores without runtime admission.
#[expect(
    clippy::redundant_pub_crate,
    reason = "shared within the private crate module"
)]
pub(crate) static DEFAULT_RULES: [PolicyRule; PRIMITIVES.len()] = default_rules();

/// Positive logical weights; costs do not assert mathematical truth or runtime.
#[derive(Clone)]
pub struct CostPolicy {
    /// Stable caller-chosen policy identity.
    pub(crate) key: String,
    /// Positive version; different contents require a different identity or version.
    pub(crate) version: u32,
    /// Authenticated owner of a custom catalog; absent for the compile-time default.
    owner: Option<Arc<[PolicyRule]>>,
}

impl PartialEq for CostPolicy {
    fn eq(&self, other: &Self) -> bool {
        self.key == other.key
            && self.version == other.version
            && match (&self.owner, &other.owner) {
                (None, None) => true,
                (Some(left), Some(right)) => Arc::ptr_eq(left, right),
                _ => false,
            }
    }
}

impl Eq for CostPolicy {}

impl fmt::Debug for CostPolicy {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CostPolicy")
            .field("key_bytes", &self.key.len())
            .field("version", &self.version)
            .field("custom", &self.owner.is_some())
            .finish_non_exhaustive()
    }
}

impl Default for CostPolicy {
    fn default() -> Self {
        Self {
            key: "logical".into(),
            version: 26,
            owner: None,
        }
    }
}

/// Cost-table validation location.
const AT: Location = Location::new("cost policy");

impl CostPolicy {
    /// Borrow the immutable catalog identity.
    #[must_use]
    pub fn key(&self) -> &str {
        &self.key
    }

    /// Read the immutable catalog version.
    #[must_use]
    pub const fn version(&self) -> u32 {
        self.version
    }

    /// Borrow the admitted rules without copying them.
    #[must_use]
    pub fn rules(&self) -> &[PolicyRule] {
        self.owner.as_deref().unwrap_or(&DEFAULT_RULES)
    }

    /// Check local fields and the bounded authenticated reference.
    pub(crate) fn validate(&self, budget: &mut Budget) -> Result<(), Fault> {
        budget.check(BudgetKind::NameBytes, size(self.key.len(), AT)?, AT)?;
        budget.work(size(self.key.len(), AT)?.saturating_add(1), AT)?;
        let is_default = self.key == "logical" && self.version == 26 && self.owner.is_none();
        let is_custom = self.key != "logical" && self.version != 0 && self.owner.is_some();
        if self.key.is_empty() || !(is_default || is_custom) {
            return Err(Fault::invalid(InvalidCode::Policy, AT));
        }
        Ok(())
    }

    /// Read the weight of one selected used rule.
    pub(crate) fn eligible_weight(&self, primitive: Primitive) -> Option<u64> {
        let Some(rules) = self.owner.as_deref() else {
            return Some(primitive.specification().weight);
        };
        let key = primitive.specification().key;
        rules
            .binary_search_by_key(&key, |entry| entry.primitive.specification().key)
            .ok()
            .and_then(|index| rules.get(index))
            .map(|entry| entry.weight)
    }

    /// Read the weight of a rule that this request selected.
    pub(crate) fn weight(&self, primitive: Primitive) -> Result<u64, Fault> {
        self.eligible_weight(primitive)
            .ok_or_else(|| Fault::invalid(InvalidCode::Policy, AT))
    }

    /// Emit only the bounded portable catalog citation.
    pub(crate) fn encode(&self, out: &mut Encoder<'_>) -> Result<(), Fault> {
        out.name(&self.key)?;
        crate::wire::index(self.version, out)
    }
}

impl Cas {
    /// Admit a custom catalog before any request cites it.
    ///
    /// Entries are ordered by compiled key. Search and retained snapshots skip transitions
    /// whose charged rule is omitted, checking a retained proof's root rule. A fixed-route
    /// request whose charged rule is omitted refuses with `Invalid(Policy)` and keeps spent Work.
    /// Existing identity reuse compares
    /// the complete supplied catalog and refuses changed content. This operation charges
    /// the supplied key and every entry even if validation later refuses. A supplied list
    /// longer than the compiled registry refuses by a fixed check without charging Work.
    /// Stored catalog
    /// count reuses the configured vertex ceiling; catalog bytes have a separate total
    /// ceiling equal to the configured payload-byte ceiling, without consuming graph payload.
    /// # Errors
    /// Refuses malformed, duplicate, unsorted or conflicting entries and exhausted resources.
    pub fn admit_cost_policy(
        &mut self,
        key: String,
        version: u32,
        rules: &[PolicyRule],
        budget: &mut Budget,
    ) -> Result<CostPolicy, Fault> {
        budget.check(BudgetKind::NameBytes, size(key.len(), AT)?, AT)?;
        if rules.len() > PRIMITIVES.len() {
            return Err(Fault::invalid(InvalidCode::Policy, AT));
        }
        let mut charge = size(key.len(), AT)?;
        for rule in rules {
            charge = charge.saturating_add(
                size(rule.primitive.specification().key.len(), AT)?.saturating_add(2),
            );
        }
        budget.work(charge, AT)?;
        let mut previous = "";
        for rule in rules {
            let spec = rule.primitive.specification();
            if spec.key <= previous || rule.weight == 0 || rule.weight > 1_000_000 {
                return Err(Fault::invalid(InvalidCode::Policy, AT));
            }
            previous = spec.key;
        }
        if key.is_empty() || key == "logical" || version == 0 || rules.is_empty() {
            return Err(Fault::invalid(InvalidCode::Policy, AT));
        }
        let identity = (key.clone(), version);
        if let Some(existing) = self.catalogs.get(&identity) {
            if existing.as_ref() != rules {
                return Err(Fault::invalid(InvalidCode::Policy, AT));
            }
            return Ok(CostPolicy {
                key,
                version,
                owner: Some(Arc::clone(existing)),
            });
        }
        let count = size(self.catalogs.len(), AT)?.saturating_add(1);
        if count > self.limits.vertices {
            return Err(Fault::exhausted(
                BudgetKind::Vertices,
                self.limits.vertices,
                count,
                AT,
            ));
        }
        let bytes = size(rules.len(), AT)?
            .saturating_mul(32)
            .saturating_add(size(key.len(), AT)?)
            .saturating_add(8);
        let catalog_bytes = self.catalog_bytes.saturating_add(bytes);
        budget.check(BudgetKind::PayloadBytes, catalog_bytes, AT)?;
        if catalog_bytes > self.limits.payload_bytes {
            return Err(Fault::exhausted(
                BudgetKind::PayloadBytes,
                self.limits.payload_bytes,
                catalog_bytes,
                AT,
            ));
        }
        let owner: Arc<[PolicyRule]> = Arc::from(rules);
        self.catalogs.insert(identity, Arc::clone(&owner));
        self.catalog_bytes = catalog_bytes;
        Ok(CostPolicy {
            key,
            version,
            owner: Some(owner),
        })
    }

    /// Resolve a portable identity only among explicitly admitted catalogs.
    pub(crate) fn resolve_cost_policy(
        &self,
        key: &str,
        version: u32,
        budget: &mut Budget,
    ) -> Result<CostPolicy, Fault> {
        budget.work(1, AT)?;
        if key == "logical" && version == 26 {
            return Ok(CostPolicy::default());
        }
        let owner = self
            .catalogs
            .get(&(key.to_owned(), version))
            .ok_or_else(|| Fault::invalid(InvalidCode::Policy, AT))?;
        Ok(CostPolicy {
            key: key.to_owned(),
            version,
            owner: Some(Arc::clone(owner)),
        })
    }

    /// Pin a table in a private request transaction; conflicting identity reuse is refused.
    pub(crate) fn pin_policy(
        &mut self,
        policy: &CostPolicy,
        budget: &mut Budget,
    ) -> Result<LogicalId, Fault> {
        policy.validate(budget)?;
        let local = self.resolve_cost_policy(&policy.key, policy.version, budget)?;
        if local != *policy {
            return Err(Fault::invalid(InvalidCode::Policy, AT));
        }
        let key_bytes = size(policy.key.len(), AT)?;
        let old_floor = budget.work_tariff(|| {
            key_bytes
                .checked_add(1)
                .ok_or_else(|| Fault::capacity(BudgetKind::Work, AT))
        })?;
        let identity = (policy.key.clone(), policy.version);
        let position = match self.state.policies.find(&identity, old_floor, budget, AT)? {
            Ok(position) => {
                let id = *self
                    .state
                    .policies
                    .at(position)
                    .ok_or_else(|| Fault::invalid(InvalidCode::Reference, AT))?
                    .1;
                let Vertex::Policy(previous) = self.state.node(id, budget)? else {
                    return Err(Fault::invalid(InvalidCode::Policy, AT));
                };
                if *previous == *policy {
                    return Ok(id);
                }
                return Err(Fault::invalid(InvalidCode::Policy, AT));
            }
            Err(position) => position,
        };
        let journaled = self.state.is_journaled();
        let _inverse_credit = self
            .state
            .policies
            .prepare_insert(position, journaled, budget, AT)?;
        let mut state = std::mem::replace(&mut self.state, State::new());
        let result = self.insert(&mut state, Vertex::Policy(policy.clone()), &[], 0, budget);
        if let Ok(id) = &result {
            state.policies.insert_prepared(position, identity, *id);
        }
        self.state = state;
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::budget::Limits;
    use crate::error::FaultKind;

    type TestResult = Result<(), Box<dyn std::error::Error>>;

    fn ledger() -> Result<Budget, Fault> {
        Budget::new(Limits::default())
    }

    fn policy_fault<T>(result: Result<T, Fault>) -> TestResult {
        let fault = result.err().ok_or("policy citation accepted")?;
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Policy));
        Ok(())
    }

    /// A default citation has one fixed catalog in fresh stores, with no admission.
    /// ´test:unit:default-policy-cites-shared-compiled-catalog´
    #[test]
    fn default_policy_cites_shared_compiled_catalog() -> TestResult {
        let mut first = Cas::new(Limits::default())?;
        let mut second = Cas::new(Limits::default())?;
        assert!(first.catalogs.is_empty());
        assert!(second.catalogs.is_empty());
        assert_eq!(first.catalog_bytes, 0);
        assert_eq!(second.catalog_bytes, 0);
        let policy = CostPolicy::default();
        assert_eq!(policy.rules().as_ptr(), DEFAULT_RULES.as_ptr());
        let mut first_budget = ledger()?;
        let mut second_budget = ledger()?;
        first.pin_policy(&policy, &mut first_budget)?;
        second.pin_policy(&policy, &mut second_budget)?;
        assert_eq!(first_budget.usage().work, second_budget.usage().work);
        assert!(first.catalogs.is_empty());
        assert!(second.catalogs.is_empty());
        Ok(())
    }

    /// An unused catalog entry leaves both new and retained policy-pin Work unchanged.
    /// ´test:unit:policy-catalog-unused-rules-do-not-change-pin-work´
    #[test]
    fn policy_catalog_unused_rules_do_not_change_pin_work() -> TestResult {
        let mut small_store = Cas::new(Limits::default())?;
        let mut large_store = Cas::new(Limits::default())?;
        let used = PolicyRule {
            primitive: Primitive::Reflexivity,
            weight: 1,
        };
        let small =
            small_store.admit_cost_policy("small-ids".into(), 1, &[used], &mut ledger()?)?;
        let large =
            large_store.admit_cost_policy("large-ids".into(), 1, &DEFAULT_RULES, &mut ledger()?)?;
        assert_eq!(
            small.weight(Primitive::Reflexivity)?,
            large.weight(Primitive::Reflexivity)?,
        );
        let mut small_miss = ledger()?;
        let mut large_miss = ledger()?;
        small_store.pin_policy(&small, &mut small_miss)?;
        large_store.pin_policy(&large, &mut large_miss)?;
        assert_eq!(small_miss.usage().work, large_miss.usage().work);
        let mut small_hit = ledger()?;
        let mut large_hit = ledger()?;
        small_store.pin_policy(&small, &mut small_hit)?;
        large_store.pin_policy(&large, &mut large_hit)?;
        assert_eq!(small_hit.usage().work, large_hit.usage().work);
        Ok(())
    }

    /// Missing catalogs, foreign owners and altered identity all refuse at citation.
    /// ´test:unit:policy-citation-requires-admitted-owner-and-identity´
    #[test]
    fn policy_citation_requires_admitted_owner_and_identity() -> TestResult {
        let rules = [PolicyRule {
            primitive: Primitive::Reflexivity,
            weight: 1,
        }];
        let mut producer = Cas::new(Limits::default())?;
        let original =
            producer.admit_cost_policy("custom-one".into(), 1, &rules, &mut ledger()?)?;
        let mut receiver = Cas::new(Limits::default())?;
        policy_fault(receiver.pin_policy(&original, &mut ledger()?))?;
        let local = receiver.admit_cost_policy("custom-one".into(), 1, &rules, &mut ledger()?)?;
        policy_fault(receiver.pin_policy(&original, &mut ledger()?))?;
        receiver.pin_policy(&local, &mut ledger()?)?;
        let other = receiver.admit_cost_policy("custom-two".into(), 1, &rules, &mut ledger()?)?;
        let mut changed = local;
        changed.key = other.key;
        policy_fault(receiver.pin_policy(&changed, &mut ledger()?))?;
        Ok(())
    }

    /// Complete admission compares every weight under a reused identity.
    /// ´test:unit:policy-admission-rejects-changed-weight´
    #[test]
    fn policy_admission_rejects_changed_weight() -> TestResult {
        let mut store = Cas::new(Limits::default())?;
        let mut rules = [PolicyRule {
            primitive: Primitive::Reflexivity,
            weight: 1,
        }];
        store.admit_cost_policy("custom-one".into(), 1, &rules, &mut ledger()?)?;
        let prior_bytes = store.catalog_bytes;
        rules[0].weight = 2;
        let fault = store
            .admit_cost_policy("custom-one".into(), 1, &rules, &mut ledger()?)
            .err()
            .ok_or("changed weight accepted")?;
        assert_eq!(fault.kind, FaultKind::Invalid(InvalidCode::Policy));
        assert_eq!(store.catalog_bytes, prior_bytes);
        assert_eq!(store.catalogs.len(), 1);
        Ok(())
    }

    /// Each malformed admission refuses after charging its supplied catalog, without storage.
    /// ´test:unit:policy-catalog-admission-refusals´
    #[test]
    fn policy_catalog_admission_refusals() -> TestResult {
        let first = PolicyRule {
            primitive: PRIMITIVES[0],
            weight: 1,
        };
        let second = PolicyRule {
            primitive: PRIMITIVES[1],
            weight: 1,
        };
        let cases = [
            ("empty", 1, vec![]),
            ("zero", 1, vec![PolicyRule { weight: 0, ..first }]),
            (
                "heavy",
                1,
                vec![PolicyRule {
                    weight: 1_000_001,
                    ..first
                }],
            ),
            ("duplicate", 1, vec![first, first]),
            ("reversed", 1, vec![second, first]),
            ("", 1, vec![first]),
            ("logical", 1, vec![first]),
            ("version", 0, vec![first]),
        ];
        for (key, version, rules) in cases {
            let mut store = Cas::new(Limits::default())?;
            let mut budget = ledger()?;
            let result = store.admit_cost_policy(key.into(), version, &rules, &mut budget);
            policy_fault(result)?;
            let charge = key.len() as u64
                + rules
                    .iter()
                    .map(|rule| rule.primitive.specification().key.len() as u64 + 2)
                    .sum::<u64>();
            assert_eq!(budget.usage().work, charge, "{key}");
            assert!(store.catalogs.is_empty(), "{key}");
            assert_eq!(store.catalog_bytes, 0, "{key}");
        }
        Ok(())
    }

    /// Oversized supplied catalogs refuse before the uncharged, per-entry length sum.
    /// ´test:unit:policy-catalog-supplied-count-bound´
    #[test]
    fn policy_catalog_supplied_count_bound() -> TestResult {
        let repeated = PolicyRule {
            primitive: Primitive::Reflexivity,
            weight: 1,
        };
        let rules = vec![repeated; PRIMITIVES.len() + 1];
        let mut store = Cas::new(Limits::default())?;
        let mut budget = Budget::new(Limits {
            work: 0,
            ..Limits::default()
        })?;
        policy_fault(store.admit_cost_policy("oversized".into(), 1, &rules, &mut budget))?;
        assert_eq!(budget.usage().work, 0);
        assert!(store.catalogs.is_empty());
        assert_eq!(store.catalog_bytes, 0);
        Ok(())
    }

    /// Explicit inventory admission has exact Work and finite stored-byte boundaries.
    /// ´test:unit:policy-catalog-admission-resource-boundaries´
    #[test]
    fn policy_catalog_admission_resource_boundaries() -> TestResult {
        let rules = [PolicyRule {
            primitive: Primitive::Reflexivity,
            weight: 1,
        }];
        let charge = 3 + size(rules[0].primitive.specification().key.len(), AT)? + 2;
        let stored = 32 + 3 + 8;
        let mut store = Cas::new(Limits::default())?;
        let short = Limits {
            work: charge - 1,
            ..Limits::default()
        };
        let fault = store
            .admit_cost_policy("one".into(), 1, &rules, &mut Budget::new(short)?)
            .err()
            .ok_or("one-below admission Work accepted")?;
        assert!(matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::Work, needed, ..
        } if needed == charge));
        assert!(store.catalogs.is_empty());

        let exact = Limits {
            work: charge,
            ..Limits::default()
        };
        let policy = store.admit_cost_policy("one".into(), 1, &rules, &mut Budget::new(exact)?)?;
        assert_eq!(policy.rules(), rules);
        assert_eq!(store.catalog_bytes, stored);

        let mut small_store = Cas::new(Limits {
            payload_bytes: stored - 1,
            ..Limits::default()
        })?;
        let fault = small_store
            .admit_cost_policy("one".into(), 1, &rules, &mut ledger()?)
            .err()
            .ok_or("one-below catalog storage accepted")?;
        assert!(matches!(fault.kind, FaultKind::Exhausted {
            budget: BudgetKind::PayloadBytes, needed, ..
        } if needed == stored));
        assert!(small_store.catalogs.is_empty());

        let mut counted = Cas::new(Limits {
            vertices: 1,
            ..Limits::default()
        })?;
        counted.admit_cost_policy("one".into(), 1, &rules, &mut ledger()?)?;
        let fault = counted
            .admit_cost_policy("two".into(), 1, &rules, &mut ledger()?)
            .err()
            .ok_or("one-below catalog count accepted")?;
        assert!(matches!(
            fault.kind,
            FaultKind::Exhausted {
                budget: BudgetKind::Vertices,
                needed: 2,
                ..
            }
        ));
        assert_eq!(counted.catalogs.len(), 1);
        Ok(())
    }
}
