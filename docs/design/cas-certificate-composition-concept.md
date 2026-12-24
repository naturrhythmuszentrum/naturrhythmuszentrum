<!-- SPDX-License-Identifier: CC0-1.0 -->

# Certificate scope and domain composition · `spec:nrz:cas-certificate-composition-concept`

**Caveat (Concept boundary)** · `cav:nrz:certificate-composition-status`

This concept proposes mathematical obligations and architectural boundaries for composing finite certificates. It introduces no executable schema, wire version, public interface or tariff. Existing certificates retain their meanings. Implementation requires a separately reviewed design under (`rule:nrz:cas-design-closed-registration`).

## Original scope and premises · `sec:nrz:certificate-composition-scope`

**Definition (Composition question)** · `def:nrz:certificate-composition-question`

A composition question names an original target or ordered target tuple, its mathematical context, an ordered variable frame, its domain, its requested relation and its evidence dependencies. Each child has its own explicit statement and frame. A proposed alignment relates those frames to the original question; neither matching names nor equal numerical bounds establish alignment.

**Requirement (Checked frame transport)** · `req:nrz:certificate-composition-frames`

Check declaration identity, scalar or aggregate sort, coordinate order, binder scope, branch conventions and every coordinate map before transporting a child statement. Renaming is capture-free. Substitution is simultaneous and retains its domain of definition. A nonidentity coordinate change supplies the relevant map theorem; an invertible change additionally supplies both inverse identities on their stated domains. Transport hypotheses and qualified local assumptions through the same maps as the expressions. These obligations specialize (`rule:nrz:cas-enclosures-target`) and (`rule:nrz:cas-conditional-witnesses`).

**Requirement (Original claim and conditional authority)** · `req:nrz:certificate-composition-premises`

The checker receives the intended original claim independently of the proposed certificate. A statement about a substituted intermediate is connected to that claim by checked substitution evidence. Conjoin all transported hypotheses and definedness obligations needed by the selected inference. An unresolved obligation remains explicit, a refuted obligation blocks that inference, and an inconsistent or possibly empty context does not establish existence. A conditional result cannot silently become an unconditional result by restricting its domain (`rule:nrz:cas-conditional-witnesses`).

**Requirement (Exact constants retain their meaning)** · `req:nrz:certificate-composition-constants`

Shared exact constants retain their registered mathematical identity and all witness dependencies. Two checked enclosures of pi can constrain the same constant without having identical endpoints. Two radical expressions require a checked identity with the appropriate sign and branch premises before being identified; overlapping enclosures do not prove equality. Shared evidence may be referenced once while each use retains its required premises and scope (`rule:nrz:cas-enclosures-target`), (`rule:nrz:cas-enclosures-refinement`).

## Closed composition families · `sec:nrz:certificate-composition-combinators`

**Requirement (Finite registered inference)** · `req:nrz:certificate-composition-registration`

Each admitted composition family has a closed schema with explicit premise kinds, conclusion kind, quantifiers, frame maps, domain obligations and semantic version. The checker reconstructs the conclusion from those premises. A producer cannot introduce a new law by supplying a familiar combinator name, and a valid child theorem cannot authorize a different implication direction (`rule:nrz:cas-design-closed-registration`), (`rule:nrz:enclosures-design-checker`).

**Requirement (Aligned intersection)** · `req:nrz:certificate-composition-intersection`

For two checked bounds on the same target under aligned premises and a common domain, their interval intersection is a valid bound under the conjunction of the required premises. An empty intersection requires investigation of compatibility or conditional domain emptiness; it is not an ordinary numerical refinement result. Bounds on different targets or different coordinates are not intersected as though they constrain one value (`rule:nrz:cas-enclosures-refinement`).

**Requirement (Simultaneous tuples and products)** · `req:nrz:certificate-composition-products`

For targets f and g on a shared domain D, component bounds establish a tuple bound for (f(x),g(x)) at the same x. Their Cartesian enclosure may overapproximate the attainable tuple set and supplies no independence or surjectivity claim. For separate domains, the product statement quantifies over both input tuples and retains all coupling predicates. Joining parameterized families requires equality of every reconstructed shared original coordinate, both transported child guards and all remaining original predicates. Original coordinates omitted by the child inventories remain explicit; otherwise the conclusion names only the covered projection. A full exact family needs both original-to-family coverage and family-to-original reconstruction. Outer children yield only an outer conclusion unless further checked evidence supplies the missing direction (`rule:nrz:cas-enclosures-target`), (`rule:nrz:cas-conditional-witnesses`).

**Requirement (Pullback and image chaining)** · `req:nrz:certificate-composition-chaining`

Let f be defined on D, let E contain f(D), and let g be defined with a checked result on D'. Composition requires checked inclusion E subseteq D', or a direct checked inclusion f(D) subseteq D' when an available outer E is too broad. Pull back every remaining premise of g along f and retain the premises of f. The resulting statement concerns g(f(x)) on the original D. Failure of an outer enclosure to fit D' is insufficient evidence, not proof that the composition is undefined. A strict-positive domain requires strict positivity; an interval touching zero cannot justify a reciprocal or positive-branch operation that excludes zero. Restricting D to make the check succeed produces a separately scoped result, not the original whole-domain claim (`rule:nrz:cas-enclosures-target`), (`rule:nrz:cas-conditional-witnesses`).

**Requirement (Image direction and lifting)** · `req:nrz:certificate-composition-lifting`

An image enclosure proves containment, not attainability. A lifting theorem for f supplies, for every point y in its stated image domain, a defined reconstruction s(y) in the original domain with f(s(y)) = y, or with an explicitly stated weaker relation such as equality of phase modulo a full turn. An inverse theorem additionally proves that f maps the original domain into that image domain and that s(f(x)) = x throughout the original domain. Keep containment, lifting, invertibility and nonemptiness as distinct conclusions. Composing forward maps preserves forward containment; for g after f, composing a lifting t of g with a lifting s of f as s(t(z)) requires checked inclusion of the values of t in the stated image domain of s, which is not the forward range inclusion. A weaker lifting relation for f additionally requires proof that g respects it. The result preserves only the stated quantifiers.

**Requirement (Exhaustive finite covers)** · `req:nrz:certificate-composition-covers`

A finite family of child regions D_k supports a whole-domain result on D only with checked coverage D subseteq union_k D_k and checked applicability of every child theorem on the part it covers. Overlap is permitted for a cover; disjointness requires separate evidence when a partition or unique selector is claimed. Bounds combine by enclosing the union of child ranges, rather than intersecting ranges from different regions. A universal predicate or its universal negation requires the corresponding result throughout the cover. A local counterexample instead needs a checked original point and its membership and predicate evidence; failure of a sufficient test supplies neither kind of refutation.

**Requirement (Boundary and tail evidence)** · `req:nrz:certificate-composition-boundaries`

Coverage records retain strict and inclusive endpoint semantics, lower-dimensional faces, selector boundaries and every unresolved branch. Box subdivisions account for shared faces. Decision cuts account for equality faces and definedness of the tested predicate. Circular covers retain the periodic identification and wrap seams. A ray decomposition proves coverage of its finite window and its unbounded tail using a finite tail theorem, with compatible membership at the joining point. Finitely many samples, a finite list of proposed branches or a large finite window cannot establish missing coverage.

## Shared evidence and portability · `sec:nrz:certificate-composition-evidence`

**Requirement (Shared dependency graph)** · `req:nrz:certificate-composition-dag`

Represent shared immutable dependencies by references in a finite typed directed acyclic graph. Preserve ordered root uses and original occurrences even when their evidence is shared. Portable records use bounded child-before-parent references, explicit versions and complete context and domain dependencies. Check reference kinds, bounds, reachability and dependency order before publication; reject cycles and malformed or unsupported records. Repeated syntax under different frames is not coalesced without checking its complete meaning (`rule:nrz:enclosures-design-checker`).

**Requirement (Receiving-store reconstruction)** · `req:nrz:certificate-composition-replay`

A portable multi-certificate artifact contains its complete mathematical dependency closure relative to the registered checker foundation. A fresh receiving store reconstructs that closure and checks the independently supplied expected original roots and their composition. Store tokens, handles, cached success flags and byte equality alone supply no portable authority. Exhaustion or an invalid dependency publishes no completed parent certificate. Local receipts retain their existing context, lifetime and rollback requirements; reuse and portability remain separate contracts (`spec:nrz:reuse-concept`), (`rule:nrz:enclosures-design-checker`).

**Open Question (Encoding boundary)** · `open:nrz:certificate-composition-wire`

Compare extending the existing indexed witness representation with an envelope that references existing complete child wires. The indexed representation can share syntax and proof dependencies across roots; the envelope can preserve existing codec boundaries but may duplicate nested closures. Prefer a shared representation where repeated closure size dominates, while retaining existing formats until compatibility and independent replay controls justify a change. The design must select canonical root order, cross-schema reference rules, decoding limits and version transitions without creating a second expression registry.

## Work and concrete resources · `sec:nrz:certificate-composition-resources`

**Requirement (Request-derived Work choice)** · `req:nrz:certificate-composition-work`

Choose abstract Work or the existing request-derived system for each proposed public route, recording the cheaper conforming implementation and its finite effort envelope. Candidate abstract measures include supplied root occurrences, distinct required dependency vertices, dependency incidences, frame-map entries, supplied domain pieces and exact input extents. State how measure acquisition is bounded and paid. Generated memo lengths, unrelated retained populations, duplicate lookup hit positions, ABI sizes and allocation capacities do not determine the new symbolic tariff (`prin:nrz:work-symbolic-abstraction`), (`rule:nrz:new-route-work-choice`).

**Requirement (Child accounting and failure)** · `req:nrz:certificate-composition-ledger`

Use the cumulative caller ledger for parent phases and ordinary charged child operations. Transfer consumed child Work on success, refusal and cancellation; rollback removes speculative evidence without erasing expenditure. Bound the number of child calls as well as each child's effort. A prepaid implementation leaf is covered only when its complete execution and cleanup belong to the enclosing phase's stated envelope; other callers retain its ordinary charged entry. Count each charged body once and retain tariff and transfer identities. Do not retry with a reset allowance or suppress a legacy debit to obtain a desired total (`rule:nrz:work-bounded-effort`), (`dec:nrz:work-observation-composition`).

**Requirement (Composed resource envelope)** · `req:nrz:certificate-composition-storage`

Keep concrete StagedVertices, StagedEdges, StagedPayloadBytes, ProofNodes, WitnessBytes, OutputBytes and Depth limits alongside Work and ReplayWork. Account for simultaneous parent and child staging, retained previous results, decoding buffers, canonical tables, exact arithmetic scratch, growth overlap and failure cleanup. Sum simultaneously live disjoint allocations and count shared physical storage once while accounting for every reference. Include complete aggregate output and temporary child encodings. Compute depth from the longest composed dependency path, including the parent, rather than taking independent child depths or summing unrelated branches. Use checked count arithmetic and refuse before an allocation or traversal exceeds its limit. ABI sizes and actual capacities may describe concrete byte residence without entering symbolic Work. Existing arithmetic, shape and condition limits remain applicable (`rule:nrz:work-bounded-effort`).

## Applications and design evidence · `sec:nrz:certificate-composition-applications`

**Example (Coupled oscillators and physical pipelines)** · `ex:nrz:certificate-composition-pipelines`

A coupled two-inductor two-capacitor model can share component parameters, exact constants and radical mode evidence across modal and observation calculations. Shared parameters remain one original assignment; independently feasible modal boxes do not prove joint feasibility. A multistage physical pipeline can compose a parameter transformation, a certified range and a downstream response only after checking range inclusion and all physical-coordinate correspondences. Numerical enclosure composition does not certify the physical adequacy of the model.

**Example (Radical and phase interfaces)** · `ex:nrz:certificate-composition-radical-phase`

A monomial or radical transformation can supply a domain map with positivity, nonzero and branch evidence. A harmonic phase-cone calculation can supply a range or guarded phase relation with periodic seam evidence. Their combination requires checked shared coordinates and a range inclusion between the two domains; neither interface inherits the other's completeness or lifting claim. These are prospective applications, not assertions that either general capability is implemented.

**Requirement (Coexistence)** · `req:nrz:certificate-composition-coexistence`

Develop general composition separately from the existing LC-specific joint and future-union capabilities. Retain the joint relation's graph-owned meaning and supported fragment under (`dec:nrz:enclosures-joint-combination-checking`), and the crate-internal future-union judgment and obligations under (`[CAS-thm:cas:lc-future-union]`) and (`dec:nrz:enclosures-future-inventory-checking`). Any later adapter or extraction proves compatibility explicitly instead of changing an existing receipt's meaning. This concept adds no prerequisite or completion claim to LC closing.

**Open Question (Design choices and acceptance evidence)** · `open:nrz:certificate-composition-design`

The design must settle the first finite domain grammar, frame-map representation, supported implication directions, exact-constant sharing, producer strategy, schema versions, wire representation and resource ownership through existing checking, domain, condition, encoding and budget mechanisms. Compare a small set of explicit schemas with a general composition language; prefer explicit schemas initially because their finite obligations are independently inspectable, and defer broader syntax until its checker and effort envelope are justified. Supply independent exact examples and adversarial controls for changed targets, reordered coordinates, captured binders, lost hypotheses, false radical branches, unsupported versions, missing faces, strict-boundary gaps, incomplete tails, cycles, foreign receipts and corrupted dependencies. Include shared-diamond evidence, fresh-store replay, refusal atomicity, preserved child expenditure and aggregate resource boundaries.

**Caveat (Nonclaims)** · `cav:nrz:certificate-composition-nonclaims`

No automatic discharge of unproved hypotheses, cross-store trust of cached receipts, arbitrary user-defined proof language, infinite cover completeness or silent narrowing of the requested target is proposed. Finite open covers may be admitted only with explicit finite coverage evidence; openness itself proves nothing about completeness. No universal equality decision, guaranteed finite-budget success, automatic exact image, physical-model validation or performance improvement is claimed.
