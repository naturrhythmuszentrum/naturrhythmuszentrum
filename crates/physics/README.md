<!-- SPDX-License-Identifier: CC0-1.0 -->

# Physical plans · `guide:physics:plans`

## First LC owner · `sec:physics:lc-plan`

`nrz-physics` retains checked physical schemas and binds them to numerical instances. The first LC owner declares a finite ordered set of spectrum slots, each with a stable point key. It retains one checked `LcSpectralSchema`; each binding authenticates fresh L/C readings through that schema and delegates the autonomous root attempt to `LcSpectralBatch`. A bound plan exposes the batch's historical status and validates live results through the batch. Binding another heap creates new local numerical owners without changing the checked declaration.

## Dependencies and public surface · `sec:physics:lc-plan-surface`

The crate depends on bindings for the cumulative budget and checked original meaning, matrix for live readings and original-expression impedance and connected-frequency publication, and scalar for both binary formats. `LcPlan` owns the immutable slot declaration; `LcBoundPlan` owns one local numerical instance. `LcImpedanceSlot` supplies a point's written driven expression and fresh output symbols. `LcFrequencySlot` supplies the original derivative, native joint source, source-free pi owner and connected output declaration. `LcEnergySlot` supplies the original restored state, L/C selections and six checked native operations. `LcPlanError` distinguishes declaration, allowance and delegated numerical refusals.

## Guarantees and limits · `sec:physics:lc-plan-boundary`

Point keys are strictly increasing and distinct. The declaration and every binding pass have finite caller-supplied point ceilings and retain spent Work on refusal. A bound instance inherits the matrix batch's one-attempt execution, live revalidation, shared compatible roots and explicit key and storage limits. The physical wrapper adds no numerical retry or second execution schedule.

Binding validates each source declaration against the batch's admitted spectrum before autonomous execution. A frequency slot declares its statistical request, source-free pi owner and complete connected output before that execution; `publish_frequency` attaches only the named retained statistical evaluation and publishes through the matrix owner. A refused publication keeps the declaration available. After execution, `publish_impedance` validates the retained root and delegates the retained original-expression publication on the same ledger. A separate RHS write preserves that output through its recorded L/C source closure; an L or C write retires it. An energy chain declares its restored selections and native producer edges before numerical execution, then `advance_energy` attaches one operation at a time; a refusal blocks its declared descendants, while cumulative exhaustion stops the suffix. This slice does not publish phase or shared-voltage covariance, or own a general graph walk or whole-attempt resource receipt.

`execute` currently runs only the autonomous stratum; a driven plan consumes the unattempted autonomous batch inside the bound plan before any attempt.

## Verification · `sec:physics:lc-plan-verification`

Public integration controls rebind one checked schema on several heaps in binary32 and binary64, check original root enclosures, reject reversed or duplicate keys and foreign or missing readings, and exercise the declaration's Work, capacity and output-byte refusals and the binding entry refusal. Original-expression controls publish impedance for points sharing L/C in both formats, refuse a mismatched declaration during binding, preserve it over an RHS write and retire it after either L or C changes. The bind byte control pins the retained publication-handle inventory and its one-below refusal. Connected-frequency controls publish two distinct outputs from one sealed root in both formats, refuse duplicate output ownership before execution, and pin the frequency-slot shell byte check with its one-below refusal. Native energy controls bind the chain before restoration, enclose the independent original box in both formats, refuse a substituted checked owner, and refuse a non-half coefficient at bind; the matrix forward-chain controls cover wrong later producers and descendant blocking.
