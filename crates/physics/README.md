<!-- SPDX-License-Identifier: CC0-1.0 -->

# Physical plans · `guide:physics:plans`

## First LC owner · `sec:physics:lc-plan`

`nrz-physics` retains checked physical schemas and binds them to numerical instances. The first LC owner declares a finite ordered set of spectrum slots, each with a stable point key. It retains one checked `LcSpectralSchema`; each binding authenticates fresh L/C readings through that schema and delegates the autonomous root attempt to `LcSpectralBatch`. A bound plan exposes the batch's historical status and validates live results through the batch. Binding another heap creates new local numerical owners without changing the checked declaration.

## Dependencies and public surface · `sec:physics:lc-plan-surface`

The crate depends on bindings for the cumulative budget and checked original meaning, matrix for live readings and autonomous root execution, and scalar for both binary formats. `LcPlan` owns the immutable slot declaration; `LcBoundPlan` owns one local numerical instance. `LcPlanError` distinguishes declaration, allowance and delegated numerical refusals.

## Guarantees and limits · `sec:physics:lc-plan-boundary`

Point keys are strictly increasing and distinct. The declaration and every binding pass have finite caller-supplied point ceilings and retain spent Work on refusal. A bound instance inherits the matrix batch's one-attempt execution, live revalidation, shared compatible roots and explicit key and storage limits. The physical wrapper adds no numerical retry or second execution schedule.

This slice publishes no driven row, phase, energy or covariance. It does not own a general graph walk or a whole-attempt resource receipt.

`execute` currently runs only the autonomous stratum; a driven plan consumes the unattempted autonomous batch inside the bound plan before any attempt.

## Verification · `sec:physics:lc-plan-verification`

Public integration controls rebind one checked schema on several heaps in binary32 and binary64, check original root enclosures, reject reversed or duplicate keys and foreign or missing readings, and exercise the declaration's Work, capacity and output-byte refusals and the binding entry refusal.
