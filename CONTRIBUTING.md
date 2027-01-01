<!-- SPDX-License-Identifier: CC0-1.0 -->

# Contributing to Naturrhythmuszentrum · `guide:nrz:contributing`

## Commits · `sec:nrz:contributing-commits`

**Rule (Coherent main commits)** · `rule:nrz:coherent-main-commits`

A commit on main is one meaningful unit of work: one coherent change that is reviewable alone and green alone. It is neither a fragment, a mixture of unrelated work, nor a repair needed to make the preceding commit acceptable. Tests accompany the behavior they validate. An indivisible change across packages remains together when splitting it would make intermediate commits incoherent. This preserves a history whose boundaries explain and verify the change independently (`rule:vision:meaningful-commit-series`), (`prin:vision:reviewable-boundaries`).

**Rule (Contributions from other platforms)** · `rule:nrz:other-platform-contributions`

Bug reports and patches from other platforms, such as WebAssembly or aarch64, are welcome when they make the code more robust across platforms. Submit them through the repository's usual contribution route, with their own tests and the same review and verification requirements (`rule:nrz:coherent-main-commits`), (`rule:nrz:required-verification`). The accompanying tests run and pass under the gate of record on x86_64 Linux; behaviour only observable on the reporting platform is recorded as unverified. Landing such a fix improves portability without widening official support: the claim remains x86_64 Linux only, and widening it requires test runs on the new target first under (`dec:vision:supported-platform`).

**Rule (Commit subject and body)** · `rule:nrz:commit-subject-and-body`

Each commit has one Conventional Commits subject of at most 72 characters in total and a non-empty body stating why the change is needed. The subject names the coherent change; the body supplies its justification so the reviewer can assess purpose as well as implementation. The gate checks subject syntax and body presence over every commit past the base (`gate:nrz:verification-of-candidate`).

The accepted subject forms are `type: description`, `type(scope): description`, `type!: description`, and `type(scope)!: description`. The optional scope contains one or more lowercase ASCII letters, digits, `.`, `_`, or `-`; the optional `!` immediately before the colon marks a breaking change. The colon is followed by one space and a description starting with a lowercase ASCII letter (`a` through `z`). The project's 72-character total limit includes the type, scope, punctuation, spaces, and description.

Use one of these nine types:

- `feat`: add engine or tooling capabilities.
- `fix`: correct faulty behavior.
- `docs`: change documentation, including measurement and dataset records; use the scope `engineering` for engineering records.
- `chore`: maintain repository housekeeping.
- `refactor`: restructure code without changing its behavior.
- `test`: add or correct tests and their supporting fixtures.
- `perf`: improve runtime or memory performance.
- `build`: change build configuration or dependencies.
- `style`: change code formatting or whitespace without changing behavior.

Generated renders travel with their cause under the cause's type (`rule:nrz:generated-artifacts-with-causes`). Subjects starting with `squash:` never ship; fold working squashes before shipping (`rule:nrz:fold-working-squashes`). The body must remain non-empty after ignoring blank lines and `Co-Authored-By:`, `Signed-off-by:`, and `Reviewed-by:` trailers; trailers alone do not explain why the change is needed.

**Rule (Reviewed changes to pinned figures)** · `rule:nrz:reviewed-figure-changes`

An engine Work, byte, capacity, limit, default or ceiling figure, including a pinned tariff, may change when the change is reasonable: derive it from the source's own events, byte inventories or measurements on the Work and byte ledgers, measure the new literal wherever it can be measured, state in the commit why it moves, and have review judge that derivation. No separate personal approval is required beyond that review. Pins make a change of cost visible and deliberate; a stated derivation under review preserves that purpose. Apply this rule repository-wide to those engine figures, together with the relevant evidence and verification requirements (`rule:nrz:commit-subject-and-body`), (`rule:nrz:coherent-main-commits`), (`rule:nrz:required-verification`). Host timing remains bounded by (`rule:nrz:compute-design-authority`). Repository conventions such as the commit subject limit and dependency pins are outside this rule. A statement that a design or change leaves figures unchanged records its own scope and does not bar a later reviewed change.

**Rule (Diagnostic observations are not pinned)** · `rule:nrz:diagnostic-observation-no-pins`

Diagnostic layout and realization observations describe an execution; they are not stable admission contracts. Do not make their production visit, comparison, allocation, copy, arithmetic or timing values exact or one-below test expectations, normative document figures or maintained old/new ledgers. A changed observed count or component timing is a finding to investigate, not conformance failure by itself. Retain a historical report with its source revision, scope and limitations without refreshing its numbers after a refactor. This preserves evidence while allowing a representation to change independently of its mathematical and admission contracts. Work and admission-byte figures, capacities and limits keep their pins and (`rule:nrz:reviewed-figure-changes`); a Work receipt remains admission evidence even when displayed beside diagnostic events. A semantic prohibition on a forbidden operation is also distinct from a diagnostic count prediction: prove that law with its owning semantic control rather than pin a realization vector.

Classify intertwined assertions by what they establish. Keep exact/one-below Work and byte refusal controls and their reviewed ledger; separate purely diagnostic vector assertions for migration. Pin-pair and stale-figure checks apply to maintained admission figures, not historical diagnostic reports or prediction/observation comparisons. They must not require a replacement diagnostic numeral or an old/new layout ledger. This changes their policy scope, not their implementation here, and creates no checker or inventory. Existing diagnostic pins await the scheduled migration; their continued presence is not authority for maintaining or adding them. A change that moves an existing diagnostic assertion or documented diagnostic numeral removes it or converts it to an availability/identity/unit control in that same change, with no replacement numeral or old/new ledger; until the checks are rescoped, such a change states that classification.

Test observer integrity through availability when enabled, identities and units, valid interval/transfer joins, explicit loss/incompleteness, bounded storage and unchanged semantic results and admission accounts with observation disabled. Independently constructed synthetic event streams and fixed host rows may retain exact expected totals, subtraction results and statistics: these check the instrument against independent input, not a production route's realization. Do not disguise a recorded production vector as a synthetic oracle. The synthetic and projected-ledger controls in (`req:nrz:tiles-streams-observer-evidence`) remain, as do admission controls under (`req:nrz:tiles-streams-work-trace-layer`). The LC use of findings and the numerical conditions that still prevent acceptance are (`rule:nrz:lc-overhead-verdict`).

**Rule (Neutral role terms)** · `rule:nrz:neutral-role-terms`

In tracked files, commit subjects and bodies, and forge issues, comments and pull requests, describe authorship, implementation, verification and sign-off through human roles such as developer, contributor, maintainer and reviewer. State review independence as separation of the reviewer from the work’s authors and from the means used to produce it, so shared blind spots do not pass for independent sign-off. Tool, model and process identifiers name a particular way of working rather than the obligation, and those identifiers go stale as that way changes. Process identifiers remain governed by (`rule:nrz:public-text-names-work`).

**Rule (Public text names the work)** · `rule:nrz:public-text-names-work`

Tracked files, commit subjects and bodies, and forge issues, comments and pull requests describe the work itself. Do not carry lane, run, round, step, review-finding, diagnostic-run, gate or candidate identifiers, ordinal schedule codes, or relative pointers to an earlier sweep or a later search effort into those surfaces. Such names become stale when the process advances and give an outside reader scheduling context instead of an enduring explanation, as described by the shared environment rule ``rule:environment:process-names-stay-in-process-records`` and principle (`[ORCHESTRATION-prin:environment:timeless-on-its-merits]`). Name a change by what it does, a commit id or a stable label, including a plan's `step:nrz:…` label. Retain a measured result with its scope, date and commit while removing only the process name for its measurement. A name that belongs to the product, such as a program diagnostic code or a fixture named for the behavior it reproduces, remains valid.

**Rule (Generated artifacts accompany their causes)** · `rule:nrz:generated-artifacts-with-causes`

Renders, derived datasets, and the lock file belong in the commit that causes them to change. During import, a server-generated lock file is amended into the commit that changed dependencies. Keeping causes and generated effects together makes each commit reproducible and prevents a later repair commit from supplying evidence missing from its predecessor (`rule:vision:meaningful-commit-series`), (`rule:vision:fixed-point-gate-and-bootstrap`), (`alg:nrz:import-commit-series`).

**Rule (Fold working squashes before shipping)** · `rule:nrz:fold-working-squashes`

Contributors fold their working squash commits before shipping a named series. They never appear on main, and the gate rejects squash prefixes. This keeps the shipped history composed of meaningful, independently green units rather than intermediate working fragments (`gate:nrz:verification-of-candidate`). The signed import of the named series follows (`alg:nrz:import-commit-series`).

## Engine Work · `sec:nrz:contributing-engine-work`

**Definition (An operation's request scope)** · `def:nrz:work-request-scope`

A Work operation's request scope consists of its explicit inputs, the dependency closure needed from those inputs for its result, the nodes and edges it creates, and the output it produces. A lookup or scan does not add incidental visited entries to that closure. A request names a whole population only when that population is the subject of its result or effect, such as an inventory, sweep or reclaim; naming the index searched for a particular identity does not make the request population-scoped. Such a request includes its named members, but not vacant slots, owners outside that population or restarts caused by other operations. An input whose required size is fixed by a registry or policy inventory remains inventory-dependent rather than independent request content. A request's own lineage consists of receipts and entitlements that it owns or that were transferred to it.

**Rule (Work independent of global state)** · `rule:nrz:work-independent-of-global-state`

Every Work charge, floor, allowance, tariff, prepayment and credit for a performed operation is determined by its request scope (`def:nrz:work-request-scope`). No calculation depends on state outside its request scope: retained population, registry or policy inventory size, cache or index occupancy, allocator or physical capacity, unrelated residents, or the history and order of earlier unrelated operations. Which operations run may depend on whether the request's own exact identity or a shared subterm is retained, or its own lineage prepaid an obligation; any charge for a performed operation remains request-derived; this does not require a separate charge for every step. A charge recorded as nonconforming in (`step:nrz:backlog-work-global-state-conformance`) remains nonconforming until its reviewed replacement under (`rule:nrz:reviewed-figure-changes`), or until a reviewed correction shows that the recorded charge conformed at its recorded source, with the reason stated where the record is corrected. Every other charge must conform; a charge found later to depend on global state is nonconforming and is added to that record. Storage residence may still determine capacity refusal. Searches, movements and relocation still consume real machine resources without authorizing global-state-dependent Work.

**Rule (Bounded real effort)** · `rule:nrz:work-bounded-effort`

An operation is judged by its own real effort, including work performed before failure. Its effort, charged or not, must lie within a finite envelope stated from its request scope (`def:nrz:work-request-scope`), charged Work and configured finite limits. The envelope covers its nested calls, internal loops and retries, rollback and disposal. A cheap early refusal bounded by a fixed check before any request-size-dependent work needs no Work charge; a caller repeating that refusal does not make the operation unbounded. This exception does not cover traversal, arithmetic or other effort that grows with the request, retained stores or number of elements: that effort needs its stated envelope, charge or limit.

Calls sharing a cumulative caller ledger must preserve Work already spent: a child or nested operation transfers its consumed Work on every outcome, including failure, and returning or reborrowing the ledger never loses that spend. A finite child allowance does not excuse performing substantial work and dropping its consumed Work before return. This preservation requirement does not combine arbitrarily many externally repeated fixed-check refusals into one unbounded operation or widen an individual operation's charge scope. Where a call shares a cumulative caller ledger, real work beyond a cheap fixed-check refusal leaves a charge on that ledger on every outcome: the work actually spent, or one unit that bounds its repetition. This holds whether the work ran on a child ledger, a private ledger or none. Bounded undebited steps and separately bounded private phases remain permitted inside a call that leaves such a charge; neither requires a detailed count.

With the request, charge and configured limits fixed, an uncharged part that can grow without limit, including an internal uncharged loop or retry, is unbounded. Unbounded effort, lost spent Work or a missing enclosing-call charge required above is nonconforming until charged, preserved or otherwise limited as appropriate. Record each such case in (`step:nrz:backlog-work-global-state-conformance`), identifying this rule as violated. A recorded case remains nonconforming until a reviewed replacement establishes the required effort envelope and preserves spent Work, with any changed figures reviewed under (`rule:nrz:reviewed-figure-changes`), or a reviewed correction shows that the case conformed at its recorded source, with the reason stated where the record is corrected. Add later-discovered cases to the same record; the record does not postpone this rule for new operations. An uncounted step is not a defect by itself; finer counting is governed by (`goal:nrz:work-accounting-accuracy`), not by conformance. A Work count is not classified as incomplete; missing measurement evidence, interrupted execution and mathematical completeness retain their separate meanings.

A configured finite storage capacity may supply the envelope for undebited shared-index search and movement, provided both the cost of one traversal and the number of traversals within the operation are bounded. This capacity-envelope clause permits no global-state-dependent Work calculation or occupancy-driven refusal other than actual storage-capacity refusal under (`rule:nrz:work-independent-of-global-state`). Machine resources may be observed without adding a refusing counter. A finite capacity does not bound endless revisits, and a store without such a limit needs another explicit finite envelope or an implemented limit.

**Goal (Accuracy of Work accounting)** · `goal:nrz:work-accounting-accuracy`

A step whose real effort is bounded may count as one unit of Work, whatever its detail. Charging by that detail makes the count follow real effort more closely: this is accounting accuracy. Greater accuracy can be useful for a step that dominates or varies widely, or where callers budget by its cost, but it is a subjective goal weighed against cost and simplicity. Less detail is not a defect. Record the judgement with the tariff where it matters; no review finding, backlog standing or closing claim rests on accuracy alone. Prefer the simplest conforming tariff, retaining detail where it serves that judgement or supplies the effort bound. Tariff detail must remain request-derived: accuracy never admits global state (`rule:nrz:work-independent-of-global-state`). A changed figure still requires its reviewed old/new ledger under (`rule:nrz:reviewed-figure-changes`).

**Rule (Work choice for new public routes)** · `rule:nrz:new-route-work-choice`

A new public route chooses abstract Work or the existing request-derived Work system case by case, whichever is cheaper to implement while preserving bounded effort and metering. Classify extensions to existing owners under (`def:nrz:work-observation-new-route`), and record the choice and its argument with the route under (`dec:nrz:work-observation-choice-record`). For abstract Work state the mathematical measure, checked entry tariff and finite effort envelope; for the existing system state the request-derived charging schedule and finite effort envelope. Both obey (`rule:nrz:work-independent-of-global-state`) and (`rule:nrz:work-bounded-effort`) across shared helpers, legacy children, failures and cancellation. Conservation here means that a bounded step stays bounded, not that an old Work amount is preserved. Meter realization beside Work through existing spans and receipts, stating loss and completeness, without a second admission budget. Mixed totals, versioning and charged legacy children follow (`dec:nrz:work-observation-composition`); mirrored event ownership follows (`dec:nrz:work-observation-mirroring`). The choice applies prospectively from adoption; implementation of the designated pilots and migration of existing routes proceed continuously in parallel with LC closing under (`dec:nrz:work-observation-scope`). This preserves the simpler conforming implementation without making accounting accuracy a new conformance condition (`goal:nrz:work-accounting-accuracy`).

## Documentation · `sec:nrz:contributing-documentation`

**Rule (Edit documentation sources)** · `rule:nrz:edit-documentation-sources`

Every repository Markdown file is a committed render of a minijinja template. Change the owning template and TOML inputs, regenerate derived JSON and Markdown, and include the effects in the causing commit. Templates live at `templates/{output}.j2`; root and cross-cutting inputs and datasets use `data/`. Input envelopes identify the document or dataset, labels, ownership reference, license classification, and source relationships; exact fields follow the actual linter schema. Derived data excludes live clocks, network responses, unordered traversal, and live benchmark timings because reproducibility requires committed, identified sources (`prin:vision:documentation-is-reproducible`), (`dec:vision:documentation-layout`), (`rule:vision:documentation-envelope-and-derivation`), (`rule:nrz:generated-artifacts-with-causes`).

**Rule (Verify the documentation fixed point)** · `rule:nrz:document-fixed-point`

Use `nrz-docgen data` to derive datasets, `nrz-docgen render` to render documents, and `nrz-docgen check` to verify the committed result. The check regenerates into an isolated output area, compares bytes and output inventory, and verifies that another generation produces no change. It exits 3 on drift. This catches edited renders, stale or missing outputs, and transformations that feed their own output back into later generations (`rule:vision:fixed-point-gate-and-bootstrap`), (`step:nrz:increment-documentation-generator`).

**Rule (Stable labels and resolving citations)** · `rule:nrz:stable-labels-and-citations`

A label has three colon-separated components: a lowercase alphanumeric kind, a lowercase alphanumeric area, and a lowercase semantic name with hyphens between words. Each name is unique within its area, including across kinds, and remains stable across file moves. A head mints its label in one backtick span after the middle-dot separator: document titles use a level-one heading, sections use a section heading, and environment heads use the bold environment name and title as the first line of a paragraph. These identities make references independent of file layout (`dec:vision:labels-and-ownership`).

Document-title kinds are `spec` for the architecture, `reg` for the register, `plan` for the plan, and `guide` for the readme and contributing guide. Sections use `sec`. Environment name and kind pairs are Definition `def`, Decision `dec`, Rule `rule`, Requirement `req`, Principle `prin`, Invariant `inv`, Convention `conv`, Table `tab`, Step `step`, Caveat `cav`, Open Question `open`, Example `ex`, Problem `prob`, Counterexample `cex`, Criterion `crit`, Procedure `alg`, Gate `gate`, and Register `reg`. The architecture uses area `vision`, the register uses `exemplars`, and these three new documents use `nrz`.

A citation is its label as a backtick span inside parentheses in running text, never in square brackets, and resolves to exactly one mint. These five documents share one owner, so citations across them use the same ordinary form. Never enclose an inline-code span in bare square brackets. Prose paragraphs occupy one line, tables use Markdown, and these five documents use no code fences except the readme's single three-command fence and the contributing guide's verification-command fence. The linter checks the label and citation structure so that a rendered explanation remains traceable.

**Rule (Check ownership and metadata)** · `rule:nrz:linter-and-ownership`

Sources, inputs, templates, datasets, and renders carry the required metadata and pass the host linter's `check` and `fmt --check`. Ownership follows the declared subtree responsibility: NRZ owns the root files and declarations, while DOCS owns the design and engineering documents, README and this contributing guide, together with their templates. Package owners hold their declared partitions. Every owner may cite the root corpus; root prose cannot import a package premise. DOCS cites package statements through its declared imports. Use the actual linter configuration to resolve owner identities and envelope fields. This keeps generated and handwritten material within the same ownership and traceability rules (`dec:vision:labels-and-ownership`), (`rule:vision:metadata-and-licenses`), (`cav:vision:ownership-schema-and-reproducibility`).

## Invariants and their sources · `sec:nrz:contributing-invariants`

Use the existing label and citation form (`rule:nrz:stable-labels-and-citations`) and the registered Invariant/`inv` kind (`[ORCHESTRATION-sec:kinds:invariants]`). Keep this table current for every repository document that mints an `inv` statement. External invariant labels and their source locations resolve through `.linter/imports/orchestration.toml`.

|Document|Place|
|--------|-----|
|`docs/design/cas-design.md`|Retained-index target coverage (`inv:nrz:cas-backend-target-coverage`).|

A property cited under another kind, such as a rule, decision or requirement, is already written authority and needs no entry here. Stable collection order (`rule:nrz:stable-collection-order`) and Work independence from global state (`rule:nrz:work-independent-of-global-state`) are such rules.

## Verification · `sec:nrz:contributing-verification`

**Rule (Required verification)** · `rule:nrz:required-verification`

Every shipped unit must meet the gate of record (`gate:nrz:verification-of-candidate`). After fetching the candidate, first check commit policy over every commit past the base: a Conventional Commits subject of at most 72 characters, a non-empty body explaining why, and no `squash:` prefix, then pass each subject and body to `nrz-docgen check-message` on standard input (`rule:nrz:commit-subject-and-body`), (`rule:nrz:fold-working-squashes`).

Classify the union of paths changed by each commit past the base against its own parent, including both sides of renames. A later revert therefore keeps the original change in scope. Print the base commit, compiler version, selection mode, selected packages, sections run and sections skipped on every invocation. On the same nightly compiler as the verified base (`dec:nrz:toolchain-tracks-nightly`), untouched packages outside the selected set retain the base commit's formatter, clippy, rustdoc and test verification (`rule:vision:gate-of-record`).

Apply the following rules in order.

- **Entire workspace.** Select all members and run the full commands below if the compiler changes, base verification is uncertain or any path has uncertain ownership or impact. This mode also applies to any changed `Cargo.toml`, including a member manifest, because architecture tests inspect manifests across the workspace. Other shared inputs include `Cargo.lock`, `clippy.toml`, `.linter/`, `rust-toolchain*` and, where present, `.cargo/` and `rustfmt.toml`. Any shared input or unclassified path requires the full workspace.
- **Documentation only.** If every change is a Markdown render, a `.md.j2` template or `LICENSE-DOCS` that no package reads, the entire Rust workspace retains its base verification. Select no packages and skip `cargo fmt`, `cargo clippy`, `cargo doc` and `cargo test`. Count crate documentation, doctests, build scripts and tests as readers.
- **Package scope.** Select every touched workspace member under `crates/<member>/` and select `nrz-docgen` for `tools/docgen/`. Add every package that reads a changed input, including Markdown and templates. Apply all matching mappings below.

A member's `README.md` under `crates/<member>/` or `tools/docgen/` and its corresponding `templates/` source ending in `README.md.j2` select the owning member. Both `templates/docs/compute/` and the paired renders under `docs/compute/` select `nrz-docgen`, as does `templates/docs/design/compute-benchmarks.md.j2`, which the documentation generator's admission tests read. All of `data/` selects `nrz-docgen`. Additionally, `data/golden/` selects `nrz-matrix` and `data/fixtures/compute/` selects `nrz-compute`.

For package scope, use the workspace members' dependency declarations from `cargo metadata --no-deps` to follow normal, build and development dependencies in reverse. Add all direct and transitive workspace dependents, including packages connected only through development dependencies. For example, selecting `nrz-docgen` also selects `nrz-matrix` through a development dependency. Run the workspace formatter and replace `--workspace` in the clippy, rustdoc and test commands with one `-p <pkg>` per selected package. A scoped build may omit optional features enabled by other members. For example, omitting `nrz-compute` can leave the `benchmark` feature of `nrz-matrix` disabled.

Run the selected commands from the repository root in order. Always run the final documentation fixed-point check.

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
RUSTDOCFLAGS=-Dwarnings cargo doc --locked --workspace --no-deps
cargo test --locked --workspace --no-fail-fast
cargo run -q --locked -p nrz-docgen -- check
```

After these commands, run the project's label linter with `superloop-lint check` and `superloop-lint fmt --check .` from this repository's root on the host. The linter's source is published in [superloop-lint](https://github.com/coraxloop/superloop-lint) at tag `v0.36.1`. This is the source of the gate's linter, so outside contributors can reproduce its verdicts. Build it from that tag with its committed lockfile using `SUPERLOOP_LINT_RELEASE_TAG=v0.36.1 cargo build -p superloop-lint --release --locked`. The repository ships its own `Cargo.lock` and no prebuilt binaries. This release refuses imports that name an `owner` instead of using `renames`, and it refuses fingerprint allowance rows.

Before 1.0, any later linter release may change its commands or findings without compatibility guarantees. The linter used by the gate of record decides whether the candidate passes (`gate:nrz:verification-of-candidate`).

Appropriate package and integration tests, acceptance and rejection cases for dimensions, measures, counts, semantic kinds and affine roles, implemented data-time algebraic validation and assembly-time block checks (`def:vision:dimensions`), (`def:vision:measures`), (`def:vision:counts`), (`rule:vision:semantic-kinds-and-roles`), (`req:vision:algebraic-unit-checks`), architecture dependency checks, and relevant supported feature configurations supply the required evidence (`rule:vision:gate-of-record`), (`rule:vision:verification-locations`), (`rule:vision:layer-enforcement`). Unit-facing changes also verify intrinsic measurement and computational companions: each uncertainty has its own derived descriptor, affine offsets do not enter differences or radii, covariance uses product dimensions, and count standard uncertainty need not be integral (`def:vision:intrinsic-uncertainty-companions`), (`rule:vision:uncertainty-unit-algebra`). Data expressions require declared symbols and an explicit migration; table-shape checks alone do not prove algebraic consistency (`req:vision:expression-and-symbol-contract`), (`req:vision:unit-data-migration`). A contributor submits a named commit series through the approved Git transport for review. A maintainer fetches it into an isolated private repository and reviews its complete diff as text before any of it runs. After that review, the maintainer authorizes each transfer to the verification repository; only then does a verifier run the gate of record there over every submitted commit past the base before the maintainer imports accepted changes.

Workspace rustc and clippy groups are denied except nursery and cargo, which are configured to warn; the gate still uses its stated warnings-denied clippy invocation. Unsafe code is forbidden. Missing documentation, missing Debug implementations, unreachable public items, unwrap, todo, unimplemented, dbg, and print macros are denied. Routine tooling output uses fallible I/O. Numerical verification combines exact or independently bounded cases, adversarial fixtures, structural identities, and whole worked problems because any one oracle has limited coverage (`rule:vision:gate-of-record`), (`rule:vision:independent-numerical-evidence`). The workspace safety rule does not assert that dependency internals contain no unsafe code (`cav:vision:transitive-unsafe-code`).

**Decision (Workspace toolchain tracks nightly)** · `dec:nrz:toolchain-tracks-nightly`

The workspace selects the floating `nightly` channel with the rustfmt and clippy components and deliberately pins no dated toolchain. During young development, tracking the current compiler keeps the project from settling on one compiler's lints, diagnostics, or feature set and lets it move in small steps. When a channel move turns a gate red through a new lint or diagnostic, fix the tree rather than hold the compiler back. A commit is green on the compiler used by its gate, and a fix required by a channel move is its own commit (`rule:nrz:coherent-main-commits`). The first build after a move is a full rebuild. Compute measurements retain the compiler version in their environments (`req:nrz:compute-provenance`); observations on either side of a channel move do not share an environment, so they are not compared as like for like (`rule:nrz:engineering-measurement-comparison`); cross-run compute comparisons identify the compiler difference rather than pool the runs under one name (`rule:nrz:compute-comparison`).

**Procedure (Contributor verification and acceptance)** · `alg:nrz:contributor-verification-and-acceptance`

The contributor identifies the named commit series and its evidence for the verifier. Acceptance depends on the gate of record, and a maintainer imports accepted commits through the named-commit procedure (`gate:nrz:verification-of-candidate`), (`alg:nrz:import-commit-series`). The submission record names the series and its evidence; the verification record states the gate result. Both records are kept with the submission, outside the committed tree. LC standing and remaining work are committed in its closing register and backlog, while the plan retains its obligations and completion criteria (`conv:nrz:status-records`), (`rule:vision:completion-boundaries`).

## Licensing · `sec:nrz:contributing-licensing`

**Rule (Source license classification)** · `rule:nrz:source-license-classification`

Code is AGPL-3.0-only under `LICENSE-CODE`; data and documentation are CC0-1.0 under `LICENSE-DOCS`. Code sources, including generator logic, carry `SPDX-License-Identifier: AGPL-3.0-only`. Documentation, data inputs, and narrative documentation templates carry `SPDX-License-Identifier: CC0-1.0`. Fixtures and generated outputs receive their applicable explicit classification, so generation does not transfer a tooling file's license to unrelated content. Third-party material retains its applicable attribution. These distinctions preserve the intended code and content boundaries through the generation pipeline (`rule:vision:metadata-and-licenses`).
