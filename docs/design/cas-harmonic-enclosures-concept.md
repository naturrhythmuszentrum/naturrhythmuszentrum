<!-- SPDX-License-Identifier: CC0-1.0 -->

# Harmonic circular enclosures · `spec:nrz:cas-harmonic-enclosures-concept`

**Caveat (Concept standing)** · `cav:nrz:harmonic-standing`

This concept proposes domain-independent circular phase geometry in `cas::enclosure::harmonic`. It selects mathematical boundaries and evidence distinctions, not an executable API, registered theorem or completed numerical service. Concrete representations, algorithms and tariffs require a subsequent design. Existing capabilities retain their contracts; the proposal neither broadens their certificates nor changes their completion standing.

## Phase families and exact coordinates · `sec:nrz:harmonic-phase-families`

**Definition (Scoped affine phase family)** · `def:nrz:harmonic-phase-family`

A phase family consists of an original source domain D, an ordered source frame s, a declared time coordinate t with reference t0, and exact expressions omega(s) and phi(s), defined on D. Its lifted phase is theta(t,s)=omega(s)*(t-t0)+phi(s), and its circular phase is the equivalence class of theta modulo tau=2*Pi. The expression omega(s)*t+phi(s) is the corresponding zero-reference convention. Changing reference transports the intercept by an exact checked identity. The law is affine in time for fixed s; products with varying source coordinates need not be jointly affine. Zero, positive and negative rates are distinct admitted strata, not implicit physical assumptions.

**Definition (Exact affine-Pi coordinate)** · `def:nrz:harmonic-pi-coordinate`

A `PiAffine` value denotes a+b*Pi for exact rationals a and b. Addition, subtraction and rational scaling preserve this representation. Arbitrary multiplication and division do not: a product can introduce Pi squared, and a quotient need not have affine-Pi form. The proposed initial geometric fragment uses rational rate coordinates and affine-Pi intercepts and time faces where the required operations remain closed. Other exact coefficients and crossing expressions retain their original graph form and need separately admitted comparison evidence under (`dec:nrz:enclosures-inference-coefficients`). A bounded comparison that cannot decide a sign leaves the dependent stratum unresolved.

**Definition (Turn strata)** · `def:nrz:harmonic-turn-strata`

A full turn is tau, a half turn is Pi, and a quarter turn is Pi/2. An exact Integer winding k relates representatives by theta2=theta1+k*tau. Quarter-turn reconstruction uses exact Integer residues modulo four; half-turn reconstruction uses residues modulo two. Equality to a stratum is a checked exact relation, not proximity to a numerical angle. The original Integer domain and every dependent guard are transported with a representative change. Periodic substitution alone supplies no proof that an enumerated set contains every winding.

## Circular sets and seams · `sec:nrz:harmonic-circular-sets`

**Definition (Circular interval image)** · `def:nrz:harmonic-circular-image`

A circular interval image is the quotient image of a lifted interval with exact ordered endpoints and separate lower and upper inclusion predicates. The original interval, its source scope and any lifting evidence remain attached. Empty, singleton, proper arc and full-circle cases are distinct. Equal printed representatives cannot distinguish these cases without the lift and endpoint predicates.

**Argument (Endpoint ownership and complete Boolean operations)** · `arg:nrz:harmonic-seams`

Use a half-open chart [0,tau) with an explicit identification of tau and zero. Intersect lifted intervals with every checked relevant band [k*tau,(k+1)*tau), then translate by -k*tau, retaining original endpoint ownership. A lifted endpoint exactly at a band's right face belongs to the next band if the original interval owns it. Partition the circle into distinct endpoint singletons and intervening open segments. Union and intersection evaluate membership on every such face; complement reverses membership relative to the entire circle, including the seam point. These operations also transport assurance. Unions and intersections of outer images remain outer, but the complement of an outer image is an inner bound of the true complement: its faces are proved gaps, while a covered face is not proved attained. Intersecting two circular images does not prove a common source for a shared value. Unknown membership remains unresolved. This extends the all-face discipline of (`dec:nrz:enclosures-horizon-union-checking`) rather than treating a chart interval hull as a circular set.

For an interval of width less than tau, its circular image cannot be full. Width greater than tau gives full coverage regardless of endpoint inclusion. At width exactly tau, coverage is full if at least one endpoint is included; excluding both leaves their common circular point missing. These statements require an actual interval image. An outer hull of disconnected source images can be full even when the original image has gaps.

## Rays, envelopes and horizons · `sec:nrz:harmonic-rays`

**Definition (Forward phase envelope)** · `def:nrz:harmonic-forward-envelope`

For t>=t0, the lifted image is the set of theta(t,s) over s in D. A checked convex coefficient domain in (omega,phi) has a continuous interval image at each fixed time. For a finite polytope, its lower and upper envelopes are the minimum and maximum of its vertex phase lines. Their active vertices can change at exact crossings. A general correlated, nonconvex or residual-constrained source domain retains separate components or outer assurance. The term phase cone describes the proposed spreading geometry and does not assert that every envelope is a convex cone with a common apex.

**Argument (Finite windows and infinite tails)** · `arg:nrz:harmonic-window-tail`

A finite window admits a finite partition by endpoint crossings, wrap-band changes and boundary singletons when the coefficient comparisons and wrap bounds are checked. Enumerated winding ranges come from the original bounded window and exact endpoint bounds; representation ceilings do not create mathematical bounds. A whole forward ray additionally needs a finite tail theorem. Candidate tail forms are affine width growth after the last relevant extremum change, or an exact relative-period law with a complete fundamental-window proof. A successful finite window, repeated samples or a materialization limit establishes no infinite tail. Finite affine-sign proofs follow the distinction already used by (`dec:nrz:enclosures-inverse-time-tail`).

**Definition (Eventual circular coverage boundary)** · `def:nrz:harmonic-coverage-boundary`

Let C(t) be the stated circular image on the declared forward ray. An eventual coverage boundary concerns the infimum of starts B for which C(t) is the full circle at every later admitted time. A sufficient start, an earliest boundary, inclusion of the boundary itself and absence of any eventual full tail are separate conclusions. Outer-image coverage and exact source-image coverage are separate assurances. This eventual property differs from the first time a precision or exclusion predicate fails; neither is called a certainty horizon without naming its predicate and quantifiers.

**Argument (Rate spread and source quantifiers)** · `arg:nrz:harmonic-spread`

For a nonempty independent rectangle omega in [a,b] and phi in [c,d], closed at every face, the lifted image at elapsed time u>=0 has width (b-a)*u+(d-c). If b>a, full circular coverage begins at u=max(0,(tau-(d-c))/(b-a)); if b=a, the width is constant. With rational rates and affine-Pi intercepts this quotient is affine-Pi; with other exact rates it need not be. Open endpoint variants need the endpoint test at equality. Correlated domains instead use their checked envelopes and active extrema; the rectangle formula is not a general correlated-source formula. An outer rectangle supplies only outer coverage unless a total lifting proves that every asserted image value has an original source.

A full image at every time means that for each time and each circular value there exists a source realizing that value. The source may depend on both. It does not assert one source realizing all values, or a single source selection shared across unrelated queries. Earliestness requires exclusion evidence before the boundary and complete family scope wherever a gap is claimed. A sufficient full tail from one lifted component need not be the earliest full tail of the union.

## Fibre correspondence · `sec:nrz:harmonic-fibre-maps`

**Definition (Direction-normalized phase correspondence)** · `def:nrz:harmonic-correspondence`

For original domain D and geometric domain G, a forward map f:D->G proves definedness, domain transport and equality of circular phases for every point and every declared time. A total lifting g:G->D proves definedness, membership in D with all original predicates restored, and equality of circular phases for every point of G and every declared time; the reverse image inclusion follows. These conclusions are separately tagged. Invertibility additionally proves g(f(x))=x on D and f(g(y))=y on G, component by component. Equal phase images alone do not prove inverse recovery of source tuples.

For an affine coordinate substitution y=A*x+b, inverse evidence includes the admitted exact inverse identities and domain transport, not merely a nonsingular numerical matrix. Other useful transformations can be nonlinear in the original coordinates and need their own closed correspondence laws. Projection with a witness-selection map is not an invertible affine map. Time-independent tuple maps and time-dependent image witnesses have different statement shapes.

**Argument (Normalized direction and original scope)** · `arg:nrz:harmonic-direction`

Normalize every correspondence by its declared source and destination frames, time coordinate and phase orientation. A sign reversal, phase translation or time reparameterization is an explicit checked transformation; negative rate does not silently reverse the requested forward-time ray. Wrapped equality retains an exact Integer difference and its scope. Ordered predicate occurrences, shared coordinates, strictness, residual constraints and repeated declarations survive transport. The original-domain cover and the map directions compose according to (`dec:nrz:enclosures-future-inventory-checking`); no projected hull authenticates an omitted original constraint.

## Several phases · `sec:nrz:harmonic-tori`

**Argument (Products and commensurate restrictions)** · `arg:nrz:harmonic-products`

Several phase laws take values in a product of circles. Coordinatewise enclosures give an outer product bound, while exact joint coverage needs the shared source relation and joint lifting. Full coordinate projections do not imply a full product: equal phases can describe a diagonal with both projections full. A finite source cover and finite time windows generalize with explicit product-face and proof-size bounds; their cost can grow rapidly with dimension.

Checked integer relations among exact rates can identify a commensurate subtorus or periodic curve. A common period requires exact identities omega_j*P=tau*k_j with P>0 and Integer k_j; a relative-period statement additionally names the common drift being factored out. These identities permit a fundamental-window reduction for the stated property when its transport is proved. A rational approximation to a frequency ratio supplies no exact lock. Higher harmonics of one phase retain their shared winding and cannot be treated as independent circles.

**Caveat (Global multi-frequency nonclaims)** · `cav:nrz:harmonic-global-nonclaims`

This concept supplies no decision procedure for rational independence of arbitrary exact expressions, incommensurate global density, Diophantine approximation, general quasi-periodic root isolation or arbitrary nonlinear phase elimination. Density is not exact attainment, full-circle coverage at a fixed time or a finite time bound. Finite-sum derivative and event certificates remain separately scoped under (`dec:nrz:enclosures-sinusoid-derivatives`) and (`dec:nrz:enclosures-sinusoid-certificates`). General nonlinear elimination remains the separate question of (`spec:nrz:lc-waveform-inverse-concept`).

## Proof registration and replay · `sec:nrz:harmonic-proof-boundary`

**Proposal (Closed geometric evidence families)** · `proposal:nrz:harmonic-schemas`

Candidate closed families cover representative transport, circular face operations, affine extrema and source interpolation, finite-window partitions, forward correspondence, total lifting, inverse correspondence, width-growth tails and exact periodic transport. The subsequent design assigns formal names, semantic versions, statement shapes and ordered premise kinds under (`req:nrz:cas-enclosures-formal-laws`) and (`rule:nrz:cas-design-closed-registration`). These candidates are not registered schemas or Theorems. Existing graph expressions, proof dependencies and certificate dispatch are extended rather than duplicated by a second expression language or caller-defined proof script.

**Argument (Receiving-store authority)** · `arg:nrz:harmonic-replay`

Portable evidence retains the independently expected original domain, ordered frames and predicate occurrences, exact coefficients, time reference, winding domains, endpoint flags, assurance, map directions and complete dependency closure. Replay validates bounded canonical decoding, schema versions, references and acyclicity, then independently reconstructs the claimed finite relations and authenticates their premises under (`rule:nrz:enclosures-design-checker`). A store-local handle, cached verdict, producer-selected inventory or matching numerical endpoint is insufficient. Shared proof nodes retain checks on every incoming scope association. Unknown versions and unsupported coefficient operations do not inherit authority by resemblance.

An invalid certificate refuses; valid insufficient evidence retains its unresolved obligations. A resource failure cannot publish a partially checked coverage theorem. The mathematical tail argument is a finite closed law with checked premises, not an instruction to enumerate infinitely many members.

## Work and physical resources · `sec:nrz:harmonic-resources`

**Proposal (Symbolic admission and explicit child boundaries)** · `proposal:nrz:harmonic-work`

Prefer request-derived symbolic measures for new geometric phases: supplied coordinate and constraint counts, input face and component counts, supplied proof records and edges, exact operand extents, and supplied canonical certificate length. Separate construction inputs from verification inputs: generated transcript size cannot set construction's entry price, while a supplied transcript is a legitimate verification input. The subsequent design compares this option with existing request-derived charging and records the cheaper conforming choice per route under (`prin:nrz:work-symbolic-abstraction`) and (`rule:nrz:new-route-work-choice`). No numerical tariff or tariff revision is fixed here.

A checked entry tariff is acquired with bounded charged effort before the covered phase. Abstract prices do not depend on ABI widths, allocation capacity, cache occupancy, duplicate-hit positions or realized traversal counts. Exact arithmetic, graph authentication and legacy replay remain separately charged children unless a documented prepayment includes their complete bodies and disposal. Child spend transfers on every outcome through the existing cumulative ledger under (`dec:nrz:work-observation-composition`). Observation records describe realization without becoming a second admission budget.

**Argument (Finite effort and complete residence)** · `arg:nrz:harmonic-bounds`

Finite ceilings cover operand bits, expression and proof depth, original constraints, vertices, components, wrap copies, time strata, pair comparisons, proof edges, refinement attempts and explicit output. A pairwise algorithm can be acceptable when its quadratic comparison count and each comparison's payload cost are bounded; early success does not erase the worst-case envelope. Producer and checker effort include failed comparisons, nested calls, rollback and disposal under (`rule:nrz:work-bounded-effort`). Bounded unresolved results remain useful without a promise of complete classification.

Concrete byte accounting separately includes record widths, rational limbs, actual vector capacities, retained dependency edges, producer and checker scratch, canonical buffers and overlapping old and replacement allocations. Shared storage is counted once with its retaining references represented. Capacity refusal remains meaningful even though capacity does not set symbolic Work. A cheap symbolic tariff alone establishes neither a physical storage bound nor an effort bound.

## Specialization and further design · `sec:nrz:harmonic-specialization`

**Proposal (Coexistence before extraction)** · `proposal:nrz:harmonic-coexistence`

Keep `lc_affine_fibre` and `lc_future_*` as existing specialized routes while developing the general concept independently of LC closing. Physical declaration roles, calibration, sample semantics and physical witness reconstruction remain outside the primitive definitions. A later adapter can establish a checked correspondence from a specialized request to admitted geometric input. Shared arithmetic or checking can subsequently be factored only with preserved specialized contracts and independent equivalence, replay and resource evidence. Renaming a receipt supplies no such evidence.

General circular facilities also exist outside those routes. `cas::lattice` owns `PiIntervalCover`, the complete floor-cell cover of one closed rational interval, and `PiWidthHorizon`, the eventual full-turn threshold of one nonnegative, nondecreasing affine width with rational coefficients (`[CAS-rule:cas:pi-interval-cover]`), (`[CAS-rule:cas:pi-width-horizon]`). Bindings consumes both, so their contracts are preserved as well. Beyond these two owners, the proposed scope adds affine-Pi and open endpoints, moving and multiple components, circular set operations, graph-retained judgments and portable replay. The subsequent design decides whether to extend these owners or cite them as premises, and which existing affine-Pi carrier, `PiAffine` or `PiAffineEndpoint`, the general fragment uses, so that no third carrier is needed.

This separation is preferred to an immediate module move because existing certificates bind more than geometry. Duplication is also undesirable: the subsequent design identifies which existing arithmetic, graph, registration and replay facilities to extend and which specialized structures remain adapters. A general nonlinear solver, unrestricted coefficient field and automatic torus generalization are deferred because their proof and termination obligations exceed the admitted circular fragment.

**Open Question (Admitted grammar and delivery evidence)** · `open:nrz:harmonic-design`

Which rational and affine-Pi source domains admit complete image interpolation, exact crossing expressions and bounded comparison? Which open-face polytopes and nonconvex covers are supported? What exact map grammar permits direction normalization and both inverse compositions without an arbitrary implication solver? Which finite tail laws suffice for useful earliest-boundary claims, and which questions retain only sufficient bounds?

The subsequent design settles canonical circular-set representation, empty and full encodings, coefficient extensions, closed schema inventory, per-route Work choices and byte residence, and specialization adapters. Independent evidence includes seam singletons, both-open full-turn intervals, negative and zero rates, correlated-source hull counterexamples, changing extremizers, omitted winding branches, false inverse maps, changed original predicates, unknown versions and fresh-store replay. Resource controls include prior spend, failed nested checks, overflow, interrupted construction and atomic refusal. Multi-phase controls include a diagonal with full marginal projections and an exact commensurate family. These obligations precede implementation; the concept itself establishes no executable capability.
