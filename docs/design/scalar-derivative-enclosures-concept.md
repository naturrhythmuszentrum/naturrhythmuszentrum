<!-- SPDX-License-Identifier: CC0-1.0 -->

# Scalar derivative enclosures · `spec:nrz:scalar-derivative-concept`

**Caveat (Concept standing)** · `cav:nrz:scalar-derivative-standing`

This concept proposes the meaning and obligations of native scalar derivative enclosures and one-coordinate composition. Its `proposal:` statements select a conceptual direction for review, not an implemented member, an adopted layout or an invocation allowance. Existing contracts keep their scope. The following design would expose the authority, representation, theorem, dataset and lifecycle commitments in (`proposal:nrz:scalar-derivative-design`). This work is outside LC closing and adds no prerequisite to (`rule:nrz:backlog-lc-order`); advanced matrix work retains (`rule:nrz:cas-enclosures-matrix-boundary`).

## The mathematical object · `sec:nrz:scalar-derivative-meaning`

**Definition (A whole-box scalar derivative reading)** · `def:nrz:scalar-derivative-reading`

Fix an original real coordinate s in a nonempty finite closed interval S and a declared parameter family P. Parameters are held fixed when differentiating with respect to s, although the enclosure must cover every admitted parameter value. For a scalar expression h(s;p), a smooth derivative reading is an interval D with h_s(s;p) in D for every admitted (s,p) in S×P, together with the original expression, coordinate, bindings and domain premises. Smoothness means a continuously differentiable extension on a neighbourhood of that family sufficient for the stated chain rules. A point box is permitted, but carries only point coverage. A finite D supplies inclusion, not a sharp range, an endpoint-accuracy target or a bound on a different derivative. Constrained families may use a checked enclosing box; the original constraints and shared sources remain part of the reading even when numerical interval evaluation relaxes them.

**Definition (Local partials and a composed derivative)** · `def:nrz:scalar-derivative-partials`

A scalar member f of one or two scalar arguments has local partial derivative enclosures over its admitted incoming value box. These partials refer to its formal argument coordinates. A composed derivative refers instead to the original coordinate s of (`def:nrz:scalar-derivative-reading`). For h(s)=f(u(s),v(s)), the two objects are connected by h_s=f_u(u,v)u_s+f_v(u,v)v_s. Two formal arguments do not create two independently varying original sources. Fixed parameters, including uncertain numerical representations of exact constants, have zero s derivative only through their source-free binding; their values and representation errors still affect f and its partials.

**Argument (A point sensitivity cannot enclose a box)** · `arg:nrz:scalar-derivative-point-boundary`

The operating-point J(c) with certified numerical error in (`rule:nrz:matrix-core-jacobian-contract`) encloses the derivative at c. Its deterministic full-box value theorem additionally needs a remainder enclosure or a direct enclosure; its nonlinear covariance is the covariance of a linearization. Likewise (`alg:nrz:matrix-core-sensitivity-lowering`) authenticates original derivative laws and numerical operating points, and (`dec:nrz:matrix-loans-statistical-blocks`) retains those points and source maps for managed blocks. None of those point readings alone is D over S. For h(s)=s² on [−1,1], h_s(0)=0 whereas the derivative range is [−2,2]. Whole-box derivative inclusion already exists as an exact CAS reading (`alg:nrz:enclosures-design-derivatives`); on the native numerical surface it is a new coverage claim, not a change of name for the operating-point channel, and it does not upgrade LinearizedMoments to nonlinear covariance or deterministic support. Conversely, by the mean-value theorem a whole-box reading D over a convex input box gives h(x;p)−h(c;p)∈D(x−c) for each admitted p; where s is the only varying input, that is one form of the direct enclosure that (`rule:nrz:matrix-core-jacobian-contract`) admits; any use of that relation by another owner is a later decision.

**Example (A scalar gain consumer)** · `ex:nrz:scalar-derivative-gain`

The [Peer Network derivative concept at 8bee1ef33291ec43b48e5ff02a40e74925161d0e](https://github.com/siedelweber/pn-numerics/blob/8bee1ef33291ec43b48e5ff02a40e74925161d0e/docs/concepts/numerics/derivatives.md), particularly its gain formula and wall-cap argument, motivates bounding a′(s)/a(s) over a responsive branch. Existing exact scalar evidence (`alg:nrz:enclosures-design-derivatives`) is separate from native execution and checked composition. A chain through several scalar laws and fixed constants still has one differentiated coordinate. If value evidence proves a positive lower bound for a, whole-box derivative and value inclusion support interval division to bound the gain on that box. Covering a whole branch, proving a wall supremum, treating an unbounded tail and selecting a consumer's final target remain additional arguments. This motivation supplies no nrz theorem or execution evidence.

## Authority and the derivative channel · `sec:nrz:scalar-derivative-authority`

**Proposal (A member law realized through declared companions)** · `proposal:nrz:scalar-derivative-channel`

Make derivative capability an explicit extension of the closed member contract in (`rule:nrz:matrix-loans-kernel-family-contract`), and realize its numerical evidence through the existing declared companion and publication mechanisms in (`dec:nrz:matrix-loans-companion-inventory`). These mechanisms answer different questions: the member authenticates which derivative law, domain, target and reading are valid; the declaration binds its numerical channels to original differentiated targets, sources and versions. Neither a generic companion role nor a supported value member alone admits a derivative. A checked derivative result has its own mathematical target and coverage; when exposed beside a value it is related to that value's original expression, not interpreted as its uncertainty radius or a statistical parameter.

**Argument (Why both mechanisms are needed)** · `arg:nrz:scalar-derivative-channel-choice`

A companion-only extension could store slopes but would lack the native law, represented domain and finite execution theorem that authorize them. A member-only opaque result could compute a bound but bypass the source, version, coverage and lifetime relations already required of numerical publication. A separate derivative evaluator or parallel companion registry would duplicate those authorities. The relationship in (`proposal:nrz:scalar-derivative-channel`) instead makes member admission and declared numerical reading necessary together. Whether derivative evidence uses several channels, a derived quantity with its own companions, or a particular internal role encoding is a design choice; this concept chooses the relationship, not those representations.

**Proposal (Exact meaning and native evidence retain their owners)** · `proposal:nrz:scalar-derivative-owners`

Keep exact expressions, derivative identities and replayed judgments with CAS; keep original coordinate order, physical quotient units, parameter bindings and checked lowering correspondence with bindings; keep finite numerical primitives and their rounding arguments with scalar and the admitted native schedule; keep numerical regions, versions, masks, retention and publication with matrix. This follows (`prin:nrz:descriptor-binding-float-heap`) rather than placing matrix data into CAS. The exact procedures (`alg:nrz:enclosures-design-derivatives`) and (`alg:nrz:enclosures-design-clamp`) are reference and evidence routes with their own domain and resource checks. A closed operation-specific analytic proof, such as the positive-root implication in (`alg:nrz:matrix-core-sensitivity-lowering`), can supply derivative authority where applicable; no per-cell CAS reconstruction or new CAS theorem schema is implied. Symbolic identity and a native finite-schedule enclosure theorem are separate obligations.

**Proposal (Return related value and derivative evidence)** · `proposal:nrz:scalar-derivative-result`

An admitted derivative-capable application supplies a value enclosure and the requested derivative enclosure with their common original law and explicitly identified input family. Each result retains its own target, coverage and assurance. A derivative domain can be stricter than the value domain, so successful value evaluation never manufactures derivative success. Consumers of the pair require both qualified results on the relevant cells; absent derivative evidence is explicit, never a filled zero. Separate value-only requests may remain valid. The design must choose publication/failure granularity and retained closure without exposing partially qualified pairs, and must preserve the existing checked application and publisher rather than inventing a second authority path (`dec:nrz:matrix-loans-companion-inventory`).

## Whole-box composition · `sec:nrz:scalar-derivative-composition`

**Lemma (One-coordinate enclosure induction)** · `lem:nrz:scalar-derivative-chain`

Suppose u and v are C1 on the admitted original family, with u(S;P)⊆U, v(S;P)⊆V and u_s(S;P)⊆D_u, v_s(S;P)⊆D_v. Suppose f is C1 on a neighbourhood of U×V and its partials there are enclosed by F_u,F_v. Then h=f(u,v) has h_s(S;P)⊆F_u D_u+F_v D_v, with interval multiplication and addition evaluated outward. At each original (s,p), the ordinary chain rule selects one member of each of these four enclosing intervals; the corresponding products and sum lie in their interval operations. Taking the union over the original family proves containment. The unary case is F′D_u. Induction over a finite topological order proves the result for a finite acyclic composition, including shared subexpressions, starting with derivative 1 for the original s coordinate and 0 for parameters proved fixed with respect to s. Finiteness and domain checks are hypotheses, not consequences of the formula.

**Proposal (Preserve original sources through the induction)** · `proposal:nrz:scalar-derivative-sources`

Apply (`lem:nrz:scalar-derivative-chain`) with the original coordinate and parameter bindings carried through every value and derivative edge. Include import, conversion, prior evaluation and restoration errors once through their declared coverage under (`rule:nrz:descriptor-binding-error-composition`). An interval product may relax shared dependence, but does not assert independent inputs or justify cancellation. A copied region retains its original source/map lineage and copy discrepancy; equal dimensions, equal bits or disjoint storage establish neither independence nor identity. Missing original correspondence refuses composition even if the arithmetic bounds happen to overlap. Derivative inputs come only from the original coordinate's seed 1, the zero seed of a source-free fixed parameter, or a published derivative-capable result whose original correspondence is checked; a host-supplied derivative array, a caller callback or a midpoint derivative is not derivative evidence (`alg:nrz:enclosures-design-derivatives`), (`rule:nrz:matrix-core-mathematical-refusals`). Unary continuation follows (`dec:nrz:matrix-loans-chained-applications`); composing through Product or Quotient with a published operand needs the chained-operand extension of (`rule:nrz:matrix-loans-chain-outstanding`), and a repeated-source operand such as the one in (`ex:nrz:scalar-derivative-shared-source`) needs the separate alias contract of (`rule:nrz:matrix-loans-kernel-family-outstanding`).

**Example (Shared-source overestimation is safe; lost identity is not)** · `ex:nrz:scalar-derivative-shared-source`

For h(s)=s/s on S=[1,2], the exact derivative is zero. Applying the quotient partials independently to U=V=[1,2] and D_u=D_v=[1,1] can give a nonzero-width interval containing zero. That is a conservative reading of (`lem:nrz:scalar-derivative-chain`), not evidence of two independent sources. A checked exact cancellation may yield a tighter result only while retaining the original nonzero-denominator premise and numerical representation discrepancies. Replacing the result by zero solely because two rounded centers coincide is unsound for distinct original operands.

**Proposal (First scalar laws)** · `proposal:nrz:scalar-derivative-first-members`

The first design covers Square, Reciprocal, strictly positive SquareRoot, Product and ordered Quotient, with constant and fixed-affine transport where needed; Square is the first separately examinable delivery. The laws in (`tab:nrz:scalar-derivative-laws`) fix mathematical meaning, not implemented membership or a numerical schedule. A binary law joins two scalar paths differentiated with respect to the same original s and therefore stays within one-coordinate composition. Later derivative profiles for exp, sigmoid, tanh, expm1 and power would each earn their own domains, schedules and resource evidence, as (`rule:nrz:matrix-loans-kernel-family-outstanding`) requires of value members; value capability does not automatically admit its derivative. Where a derivative law is itself a composition of admitted value laws over the member's own nodes, as −1/x² reuses the reciprocal value and 1/(2√x) the root value, the design may express it as graph structure over those shared nodes rather than as a separate per-member formula.

**Table (Initial derivative laws and their premises)** · `tab:nrz:scalar-derivative-laws`

|Law|Derivative or partials|Whole-box premise and composition|
|---|----------------------|---------------------------------|
|Square f(x)=x²|f′(x)=2x|For X=[l,u], the exact derivative range is [2l,2u]; native endpoints must be outward.|
|Reciprocal f(x)=1/x|f′(x)=−1/x²|X must be separated from zero. Evaluate the derivative law over all X, including its rounding error.|
|Positive SquareRoot f(x)=√x|f′(x)=1/(2√x)|A certified lower bound l>0 is required. The exact derivative range is [1/(2√u),1/(2√l)].|
|Product f(u,v)=uv|f_u=v, f_v=u|Use the full U,V and D_u,D_v in V D_u+U D_v. Shared sources stay shared.|
|Quotient f(u,v)=u/v|f_u=1/v, f_v=−u/v²|The whole V is separated from zero; use (1/V)D_u+(−U/V²)D_v with outward operations and explicit ordered operands.|
|Constant c; fixed affine αx+β|0; α|c,α,β are proved fixed with respect to s. Their admitted value/conversion uncertainty remains; compose with D_x and the checked coefficient enclosure.|

**Argument (These laws do not differentiate a floating approximation)** · `arg:nrz:scalar-derivative-law-proof`

The table follows the polynomial, reciprocal and ordered product/quotient rules. For x>0, √x is differentiable because t↦t² has nonzero derivative 2t at t=√x; differentiating (√x)²=x then gives 2√x (√x)′=1, as in the positive-root theorem of (`alg:nrz:matrix-core-sensitivity-lowering`). The derivative target is that exact law, not the derivative of a rounded polynomial, a finite-difference sample or a discontinuous float program. Each native implementation needs a theorem that its actual finite schedule encloses the law on its represented domain. A good value approximation alone has no derivative-error implication: adding ε sin(Nx) changes values by at most ε while changing derivatives by as much as εN. Existing value schedules therefore supply neither derivative targets nor derivative allowances.

## Readings, errors and targets · `sec:nrz:scalar-derivative-targets`

**Definition (Three different widths)** · `def:nrz:scalar-derivative-errors`

Let m=inf h_s(S;P) and M=sup h_s(S;P), finite under the admitted premises. The mathematical range width is M−m. A published enclosure [d_l,d_u] asserts d_l≤m≤M≤d_u; it need not assert proximity to m or M. Numerical endpoint slack instead bounds the displacement of stored endpoints from their declared exact endpoint targets L_D,U_D, which may themselves be conservative range bounds rather than m,M. A nominal derivative error bounds |d_hat−h_s(c;p₀)| at a separately declared original nominal input and parameter target, including the error scope promised for that target. It is not the range width or the slack of arbitrary interval endpoints. If a centered total radius is exposed, it must cover the entire claimed derivative family about d_hat; any claimed nominal target must have its own inclusion argument.

**Proposal (Inclusion before accuracy promises)** · `proposal:nrz:scalar-derivative-target`

The first profile promises outward whole-box inclusion, with finite explicit refusal when its domain, representation or resources cannot support it. It inherits no relative target, absolute width promise or default derivative target from a value member. An interval containing zero is valid evidence, even when wide. A relative endpoint or nominal target must name the quantity it bounds and supply either an explicit exact-zero rule or certified nonzero magnitude sufficient to prove the requested bound. Positive-root derivatives require a certified positive lower bound, even though the value at zero is defined. Consumer target allocation and final checks remain governed by (`rule:nrz:transcendental-target-budget`); arithmetic refinement cannot remove intrinsic range width.

**Proposal (Input representations retain their exact readings)** · `proposal:nrz:scalar-derivative-inputs`

Admit only input forms whose meanings and conversions the derivative profile explicitly supports. Center/total/error inputs retain their original nominal target and total coverage. Stored endpoints follow (`dec:nrz:matrix-loans-stored-endpoints`): ordered finite l,u enclose exact declared L,U, and their endpoint-error companions target L,U separately. Missing error storage is not implicit zero. An endpoint-only reading has no nominal arithmetic target. Where the design uses the existing centered arithmetic adapter, it must require the declared nominal c,e_c and apply (`dec:nrz:matrix-loans-endpoint-consumption`): outward d≥max(|l−c|,|u−c|), r=max(d,e_c). Do not add endpoint errors again when l,u already enclose their targets. Keep each error's target and incoming scope, including locally scoped ancestors.

**Caveat (A larger converted box may lose a derivative domain)** · `cav:nrz:scalar-derivative-conversion`

The centered box in (`proposal:nrz:scalar-derivative-inputs`) can be wider than [l,u], so it can lose positive-root or separated-denominator admission. Such a refusal says that the selected representation and law cannot certify this request, not that the original physical input is invalid. No automatic midpoint substitutes for the original nominal target. A direct endpoint derivative kernel or an endpoint-only result without nominal error is a possible later design choice, but requires its own original-target, rounding and composition proof; merely relabelling a prepared endpoint pair as a host import supplies none.

**Proposal (Nominal propagation is a separate proof)** · `proposal:nrz:scalar-derivative-nominal`

When a derivative result also promises nominal numerical error, prove it against the original composite derivative at the original nominal inputs, not merely against the derivative at rounded intermediate centers. This can use a separate enclosure evaluation of the derivative expression over the declared nominal-error boxes and outward displacement from the published derivative center, retaining the original source relations. The whole-box derivative interval supports total coverage; it does not by itself promise a useful nominal error. Require every involved domain check for both evaluations and account shared contributions once under (`rule:nrz:descriptor-binding-error-composition`). The first design must state which nominal readings it actually supplies instead of giving anonymous endpoint slack that meaning.

## Generalized scope and evidence · `sec:nrz:scalar-derivative-evidence`

**Definition (A generalized clamp reading)** · `def:nrz:scalar-derivative-clamp`

For k(s)=max(s,a) with a fixed exact wall, the derivative is 0 below a and 1 above a; at a the generalized slope hull is [0,1]. For h(s)=g(k(s)), require continuity at a, C1 regularity on the responsive side and a finite derivative bound there. The generalized hull at the wall is conv{0,g′(a)}, and a crossing box is enclosed by conv({0}∪g′(responsive segment)). These are set-valued readings justified by local Lipschitz regularity, as in (`alg:nrz:enclosures-design-clamp`), not classical smooth derivatives at a. An uncertain wall needs its own declared family and fixed-wall differentiation scope; differentiating with respect to that wall is another question.

**Proposal (Keep the generalized profile distinct)** · `proposal:nrz:scalar-derivative-generalized`

Scope the native generalized clamp separately from the smooth first members. Its design must supply a set-valued enclosure theorem, original wall binding, branch coverage and generalized composition rule; it cannot reuse (`lem:nrz:scalar-derivative-chain`) across a kink without a new regularity argument. The specified clamp value contract and its delivered goldens concern values under (`rule:nrz:matrix-loans-clamp-floor-outstanding`). Value success, a hull containing zero and a bound on generalized slopes each fail to establish the C1 neighbourhood owed by a smooth Krawczyk theorem.

**Proposal (Separate derivative range goldens)** · `proposal:nrz:scalar-derivative-goldens`

Use a separate versioned derivative dataset within the existing data ownership and admission machinery. It identifies the original law, differentiated coordinate or ordered partial, fixed parameters, complete box, regularity/domain premises, assurance kind and target of each certified interval. Keep the two route intervals and their bindings, with whole-golden containment by the native result rather than overlap. The data owner chooses placement, version and exact fields in the design; this concept creates neither a schema nor fixtures. The existing endpoint association in (`rule:nrz:golden-association`) binds value samples to input endpoints, which does not encode complete derivative range evidence.

**Counterexample (Endpoint samples miss a derivative extremum)** · `cex:nrz:scalar-derivative-endpoints`

For h(s)=s−s³ on [−1,1], h_s=1−3s² is −2 at both endpoints and 1 at the interior point 0; its complete range is [−2,1]. Two arbitrarily precise endpoint samples would miss the maximum. Derivative goldens therefore need certified complete-range coverage, by monotonicity, critical-point analysis or a justified covering subdivision with bounded remainders. Sampling alone is not that argument, even when two independent implementations agree.

**Proposal (Independent routes and endpoint precision)** · `proposal:nrz:scalar-derivative-routes`

Use an original exact CAS derivative with independent replay as one route and a separately derived directed-interval evaluation of the mathematical derivative as the other. The second route must not share the candidate's numerical construction or merely replay the first route's producer output. Each certifies the complete claimed range and its binding; retain their nonempty intersection as joint range evidence. If golden endpoints purport to enclose the true infimum and supremum, both routes must certify those extrema separately; an arbitrary conservative range endpoint is not an extremum witness. The 2^(-120) endpoint-golden width ceiling in (`crit:nrz:transcendental-golden-acceptance`) applies to intervals enclosing a declared endpoint target, not to the intrinsically wide derivative image. Whole-range containment and endpoint-accuracy checks remain distinct. A design may need tighter range fixtures to avoid rejecting a sound tighter native enclosure simply because a conservative golden range is wider; it must not replace the chosen containment bar with overlap.

**Proposal (Coverage and proofs have different jobs)** · `proposal:nrz:scalar-derivative-controls`

Golden cases exercise broad and narrow boxes, exact-zero and sign-changing derivatives, separated denominators, approach to positive-root boundaries, shared-source binary composition, incoming-error propagation and conversion refusals. A later generalized dataset additionally covers each clamp branch and the wall hull. Mutation controls reject a substituted coordinate, parameter, derivative law, inward endpoint, stale version or missing error contribution. Independently derived goldens test numerical implementations; the native schedule theorem establishes domain-wide soundness. Neither substitutes for the other or for complete resource/lifecycle evidence (`rule:nrz:matrix-loans-kernel-family-contract`), (`req:nrz:transcendental-measurements`).

## Design obligations and stopping point · `sec:nrz:scalar-derivative-next`

**Caveat (Current member boundaries)** · `cav:nrz:scalar-derivative-current-members`

Value-only clamp evidence does not deliver a generalized derivative member (`rule:nrz:matrix-loans-clamp-floor-outstanding`). Retained dyadic-power application remains center-only and adds neither bounded-input nor prepared chaining (`def:nrz:matrix-loans-dyadic-application-scope`). The adopted sine/cosine profile remains outside the executable member inventory until its own correspondence, numerical proofs, resource inventory and cross-member controls are delivered (`dec:nrz:matrix-loans-sincos-member`). None of these standings supplies a derivative capability by analogy. This concept changes no implementation standing.

**Proposal (Expose the complete design commitment)** · `proposal:nrz:scalar-derivative-design`

After concept review, propose the first-member design beside this concept. For each admitted law and composition route expose original authority and lowering correspondence; coordinate, parameter and source identity; supported formats and input/output representations; total, endpoint and nominal readings; domain and target checks; the complete native theorem and finite schedule; derivative dataset and checker acceptance; declared companion closure and masks; retained authority and numerical lifetimes; reuse, invalidation, refusal, cancellation, release and publication. Bind these choices together rather than letting callers assemble inconsistent contract fields (`rule:nrz:matrix-loans-kernel-family-contract`). No API, allocation layout, byte figure or exact version number is selected here.

**Proposal (Resource evidence follows the actual derivative route)** · `proposal:nrz:scalar-derivative-resources`

Inventory and verify preparation, conversion, derivative evaluation, composition, checking, retained bytes, scratch peaks and cleanup on the actual route before naming its allowances. Preserve consumed Work on every outcome and give finite request-derived effort envelopes under (`rule:nrz:work-independent-of-global-state`), (`rule:nrz:work-bounded-effort`). New companions and error propagation are not free additions to a value tariff. Measurements distinguish cold preparation, warm reuse, successful execution and refusals under (`req:nrz:transcendental-measurements`); neither a borrowed value schedule nor a symbolic derivative identity establishes a consumer speedup. Separately examinable contributions follow the reviewed design, each with its own evidence under (`rule:nrz:coherent-main-commits`).

**Caveat (The matrix conceptual boundary)** · `cav:nrz:scalar-derivative-matrix-boundary`

One scalar output differentiated along one original coordinate can pass through several scalar argument slots; retaining two partial bounds for a binary law is not a network Jacobian contract. The stopping point is the proposal to assemble several independently varying input coordinates or outputs into matrix-form derivative evidence, use norms of those matrices, validate matrix contractions, or certify Krawczyk/network conclusions. Those operations follow LC resonance and require a design proposal with an additional conceptual review under (`rule:nrz:cas-enclosures-matrix-boundary`). Existing operating-point Jacobian and covariance owners remain valid in their current scope; they do not supply this new whole-box matrix interface. Do not fix a CAS matrix producer, checker-only certificate schema or interval-matrix storage boundary as a side effect of the scalar concept.

**Open Question (Representation and acceptance in the first design)** · `open:nrz:scalar-derivative-design-choices`

Which derivative channel roles, supported representations, nominal-error promises and paired-result failure semantics realize (`proposal:nrz:scalar-derivative-channel`) and (`proposal:nrz:scalar-derivative-result`)? How do derivative seeds enter at host inputs, and does composition through Product and Quotient share or wait for the chained-operand extension of (`rule:nrz:matrix-loans-chain-outstanding`)? Which version, range/extremum evidence association and checker serve (`proposal:nrz:scalar-derivative-goldens`)? Which publication closure, lifetimes and finite resource inventories apply? Each answer belongs to the owner of that mechanism in the first-member design.

**Proposal (Independent ordering outside LC closing)** · `proposal:nrz:scalar-derivative-order`

Keep concept review before the first-member design and its separately examinable contributions, with Square first and other members ordered by their actual evidence dependencies. This work adds no LC prerequisite under (`rule:nrz:backlog-lc-order`) and does not claim that LC is closed. Later transcendental derivative profiles and the generalized clamp have their own acceptance obligations; the advanced matrix boundary in (`cav:nrz:scalar-derivative-matrix-boundary`) requires the subsequent shared conceptual review rather than an extension hidden inside scalar delivery. Scheduling remains with the owning plan, recorded in (`step:nrz:backlog-scalar-derivative-design`).
