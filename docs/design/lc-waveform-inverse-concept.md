<!-- SPDX-License-Identifier: CC0-1.0 -->

# General nonlinear waveform elimination · `spec:nrz:lc-waveform-inverse-concept`

**Principle (A deferred producer within the checked recipe interface)** · `prin:nrz:lc-waveform-general-scope`

This concept explores general nonlinear elimination for inverse waveform inference beyond the initial alias, bounded arrangement and conditional linear mechanisms of (`dec:nrz:lc-evaluation-waveform-inverse-grammar`). Its design and implementation are deferred outside LC closing; the checked recipes remain the route on which LC closing is built. The broader route would supply separately checked producers through that interface, not a second meaning of completeness or a replacement for the original relation. This concept selects no solver, certificate representation or terminating grammar and changes neither (`req:nrz:lc-evaluation-waveform-fibres`) nor the standing or scope of (`claim:nrz:lc-closing-waveform-inference`).

## Problem and certificate boundary · `sec:nrz:lc-waveform-general-problem`

**Problem (Mixed nonlinear fibres beyond the initial mechanisms)** · `prob:nrz:lc-waveform-general-elimination`

The initial mechanisms exploit exact alias identities, affine phase-data domains or linear coefficients conditional on a checked fixed rate. General supplied/query combinations can instead couple unknown rate, initial state, element scale, shared channel calibration and sample times through trigonometric products. Unknown coefficients cannot be frozen to recover a linear problem, and arbitrary original source correlations do not inherit the two-dimensional timing elimination of (`arg:nrz:lc-waveform-inverse-time-elimination`). The desired extension would derive reusable conditional projection and lifting proofs for such residual mixed constraints, including singular and positive-dimensional fibres, rather than merely find a good numerical fit (`req:nrz:lc-waveform-inference`), (`arg:nrz:lc-waveform-inverse-general`).

**Definition (Original target for a producer)** · `def:nrz:lc-waveform-general-target`

The target is the original conjunction of one positive-L,C oscillator law, every supplied signed sample and time equation, the declared joint source and calibration domains, and the requested projection with its quantifier order. An auxiliary-variable system is an intermediate representation with a correspondence obligation, not a new problem. Free element or gain scale remains in the physical fibre; only the declared phase gauge is quotiented. Rest retains undefined phase rather than borrowing a nonzero-state chart. Open and closed faces, repeated observations and shared sources retain their original meaning under (`req:nrz:lc-evaluation-waveform-fibres`). A solver bound limits an attempt; it cannot add an absent physical frequency or timing bound.

**Argument (Four different proof conclusions)** · `arg:nrz:lc-waveform-general-verdicts`

An outer projection covers possible answers but does not establish that each enclosed value lifts to an oscillator. A feasible witness establishes one common original oscillator and all calibration/time witnesses; a complete feasible projected family additionally needs a lifting proof for its asserted members. Emptiness needs exclusion of the whole original candidate domain, including unbounded aliases and singular strata. Determinacy concerns the entire requested projection with free scale retained, modulo only the declared phase gauge. These are the existing distinctions in (`req:nrz:lc-evaluation-waveform-fibres`), not stronger deliverables imposed on every attempt. Unsupported grammar or invalid evidence receives its typed refusal; unfinished admitted proof retains original constraints, valid prior coverage and explicitly unresolved obligations.

## Candidate mathematical producers · `sec:nrz:lc-waveform-general-candidates`

**Argument (Algebraic elimination and transcendental correspondence)** · `arg:nrz:lc-waveform-general-algebraic`

Resultants and Gröbner-style elimination are candidates where a finite polynomial system over an effective exact coefficient domain has been obtained with proved correspondence. In the ordinary polynomial setting, suitable algorithms terminate algebraically, although degree, coefficient and intermediate-expression growth can be severe. An elimination ideal describes algebraic consequences and can describe the algebraic closure of a projection rather than its exact real feasible image. A vanishing resultant alone is not a real-domain existence proof. Real-root selection, inequalities, denominator-zero strata and original lifting remain necessary; real quantifier elimination on an admitted semialgebraic specialization can supply that stronger projection authority, with its own certificates and cost (`arg:nrz:lc-waveform-inverse-algebraic`).

Trigonometric samples can be expressed using exponential terms, for example z_j=exp(i*(a*t_j+alpha)), or separate sine/cosine coordinates. Polynomial elimination in independent z_j or c_j,s_j does not preserve the relations linking those coordinates to one real rate, phase and set of times. Even c_j^2+s_j^2=1 only constrains each point to a circle; it does not prove common-oscillator incidence or complete cycle coverage. Commensurate phases can admit finite polynomial identities after a checked reduction, but variable times and incommensurate phases generally retain transcendental relations. A proposed exponential-polynomial or transcendental resultant/Gröbner-style grammar therefore needs its own coefficient theory, legal rewrites, elimination theorem and original-domain lifting argument. Termination of a finite polynomial surrogate does not establish termination or completeness for that grammar. This concept assumes no general effective equality test or terminating elimination procedure for arbitrary transcendental expressions.

**Argument (Interval and branch-and-bound producers)** · `arg:nrz:lc-waveform-general-interval`

On a declared compact domain, outward function and derivative enclosures can prove exclusions and support interval Newton, Krawczyk-style or other checked local existence/uniqueness arguments when their hypotheses hold. A subdivision producer can certify coverage by retaining its complete partition, verified exclusions and unresolved boxes. Finite resource termination is available by bounding subdivisions, precision and proof attempts; successful complete classification is a different property. Tangency, singular Jacobians, equality manifolds, correlated sources and boxes meeting a boundary can prevent the local tests from settling every box. A nonempty terminal box is not a feasible witness, and local uniqueness says nothing about unsearched boxes or aliases (`arg:nrz:lc-waveform-inverse-interval`).

Unbounded physical domains need a separately checked reduction, symbolic tail or family theorem, or must retain the unsearched complement. An exhaustion limit cannot silently turn them into compact domains. Branching on integer indices, phase charts or continuous boxes must preserve their shared source constraints. Approximation or contractor strength changes search effectiveness, not the authority of the retained coverage. A later design could combine exact elimination with interval residual proofs without asserting that such a combination always finishes.

**Argument (Certified homotopy continuation)** · `arg:nrz:lc-waveform-general-homotopy`

Homotopy continuation can propose roots and, with checked tracking and endpoint arguments, certify isolated solutions of admitted systems. For polynomial specializations, a completeness argument needs a valid start-system root count or equivalent global coverage, coverage of every required path, and treatment of singular, divergent and infinite endpoints before real-domain filtering and original reconstruction. Numerical tracking of selected paths, small residuals or a local convergence certificate do not establish that all roots were found (`arg:nrz:lc-waveform-inverse-algebraic`).

An analytic or exponential-polynomial homotopy needs an independently justified domain-specific continuation and root-count or boundary theorem; polynomial degree counts do not transfer merely because analytic evaluations are available. Positive-dimensional calibration or scale fibres need a component/parameterization argument rather than an isolated-root list. Singular and boundary branches may require other producers or remain unresolved. Finite path-step and precision budgets bound an attempt but guarantee neither arrival nor complete coverage. Certification of a finite set of endpoints does not cover an unbounded oscillatory tail.

**Table (Completeness and termination distinctions)** · `tab:nrz:lc-waveform-general-producers`

|Candidate|Possible checked conclusion|What termination does not imply|
|---------|---------------------------|-------------------------------|
|Finite polynomial elimination|Algebraic consequences; exact real projection only with domain filtering, lifting and the requisite real elimination proof.|Polynomial-algorithm termination does not solve a transcendental lifting problem or establish that a projected algebraic point has an original witness.|
|Exponential-polynomial or transcendental elimination|Conditional equivalences and projections within a separately admitted effective grammar.|No general completeness or termination theorem is selected; an auxiliary polynomial calculation does not supply one.|
|Interval subdivision and branch-and-bound|Exclusion, local existence/uniqueness under checked hypotheses, and a covering partition with unresolved cells.|Stopping on a budget or resolution leaves unresolved cells; compact coverage says nothing about omitted unbounded aliases.|
|Certified homotopy|Checked endpoints and, with all-path/global evidence, complete isolated-root coverage on its admitted domain.|A finite tracked path list is not a root-count proof; singular components, positive-dimensional fibres and unbounded tails need separate authority.|

## Composition, Work and evidence · `sec:nrz:lc-waveform-general-composition`

**Argument (A producer supplies evidence to existing owners)** · `arg:nrz:lc-waveform-general-replay`

Each candidate would enter through (`dec:nrz:lc-evaluation-waveform-inverse-grammar`): declare its admitted original forms, exact domains, source restrictions, phase conventions, target projection and proof dependencies, then provide evidence checked independently of its search choices. CAS checks mathematical transformation, coverage and lifting laws; bindings retains the original physical/sample/source correspondence; numerical publication uses the existing matrix and plan obligations (`req:nrz:lc-evaluation-cas-owner`), (`req:nrz:lc-evaluation-bindings-owner`), (`req:nrz:lc-evaluation-matrix-owner`), (`req:nrz:lc-evaluation-plan-owner`). This concept proposes no duplicate checker, relation owner or scheduler.

Composed producers may discharge different strata only with evidence that their union covers the admitted original domain. A polynomial branch cannot drop its zero denominator, an interval cover cannot discard its undecided boundary, and a homotopy list cannot omit an unproved component. Lower-dimensional faces and shared-domain conditions survive composition. Original equations remain available for reconstruction and replay, and unsupported or exhausted residuals remain attached to their candidate family. Existing exact alias or linear recipes can simplify or certify parts of the problem without lending completeness to an unproved remainder (`arg:nrz:lc-evaluation-waveform-inverse-checks`).

**Argument (Request-derived Work and bounded attempts)** · `arg:nrz:lc-waveform-general-work`

At concept level the cost inputs are the requested expression and constraint graph, exact coefficient/proof bytes, selected variables and projection, declared domains, created intermediate terms or cells, requested members and output. A later tariff derives charges and any prepayment from that request scope under (`rule:nrz:work-independent-of-global-state`); registry size, cache occupancy, unrelated retained proofs and unrelated execution history cannot set the charge. Reusing the request's retained exact evidence can change which operations execute without introducing a global-state-dependent price.

The finite effort envelope under (`rule:nrz:work-bounded-effort`) covers producer search and checker replay separately and their composition, including nested arithmetic, retries, rollback and disposal. Elimination needs bounded degree/term growth, operand size and reduction attempts; interval methods need bounded cells, precision and contractor/refinement work; continuation needs bounded paths, tracking steps, precision and endpoint proofs. One sufficient form bounds the number of admitted transitions by Q and their operand/live-object sizes by B, with finite per-transition effort e(B), giving Q*e(B) plus bounded admission and cleanup. The implementation must derive those bounds from request scope, charged Work and configured finite limits; naming a budget alone does not bound an unmetered inner procedure (`arg:nrz:lc-evaluation-waveform-inverse-work`).

A resource-bounded attempt may end unresolved even when its mathematical algorithm terminates in an unbounded-resource model. Spent Work on a cumulative caller ledger survives every nested success or failure; unsupported input after substantive work is not a free retry. A finite symbolic family certificate is distinct from infinitely many materialized members. Explicit output expansion has its own request-derived cost and finite bound, and cannot be hidden behind a compact descriptor. No numeric tariff, pin or finer-grained accounting obligation is selected here.

**Argument (Evidence that distinguishes stronger capability)** · `arg:nrz:lc-waveform-general-evidence`

Later design can use the existing exact alias and free-scale controls as overlap tests, but demonstrating an extension needs independently derived mixed cases beyond those mechanisms. Useful controls include correlated calibration/time constraints, singular rest and positive-dimensional fibres, eliminated denominator-zero branches, false real roots introduced by algebraic relaxation, and compact domains whose boundary defeats an interior-only proof. Pair successful specializations with unsupported grammar, unresolved complements and exhausted-resource outcomes. Replay mutations should break the original target, source sharing, endpoint ownership, lifting map or claimed path/partition coverage. Resource evidence includes consumed-prefix receipts and nested-failure preservation. Numerical outputs retain the existing both-format and lifecycle acceptance of (`req:nrz:lc-evaluation-waveform-acceptance`); a symbolic concept supplies none of that delivery evidence.

## Questions for a later design · `sec:nrz:lc-waveform-general-open`

**Open Question (Admitted expression and coefficient grammar)** · `open:nrz:lc-waveform-general-grammar`

Which polynomial, exponential-polynomial or other analytic forms have effective exact coefficient operations, identity/order proofs and checked transformations? Which source correlations, quantifier patterns and unbounded domains can each producer admit? Distinguish a useful finite specialization from a promise to solve arbitrary transcendental systems.

**Open Question (Coverage and lifting certificates)** · `open:nrz:lc-waveform-general-certificates`

Which finite evidence constructors express exact projection, existential lifting, exclusion, component coverage and unresolved residuals? How do they compose across integer aliases, phase charts, rest, zero denominators and shared continuous fibres without confusing a Cartesian outer hull with feasible products? What independent checker additions belong to the existing CAS and bindings owners?

**Open Question (Termination and global domain authority)** · `open:nrz:lc-waveform-general-termination`

For each admitted grammar, what proves mathematical termination or complete classification, and where is only bounded-attempt termination available? Which symbolic reductions or tail theorems cover unbounded oscillation? What exact endpoint, component and root-count evidence closes a bounded partition or homotopy argument?

**Open Question (Resource and delivery design)** · `open:nrz:lc-waveform-general-delivery`

What request-derived tariffs, intermediate-size bounds and finite limits cover producer and checker work through failure, and how is useful evidence retained after interruption? Which independent mixed fixtures demonstrate new capability without weakening the original relation, and which numerical and lifecycle integrations are needed? The deferred design and implementation entries are (`step:nrz:backlog-waveform-general-design`) and (`step:nrz:backlog-waveform-general-implementation`). These questions settle means; no new or changed requirement is proposed by this concept.
