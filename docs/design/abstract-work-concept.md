<!-- SPDX-License-Identifier: CC0-1.0 -->

# Work independent of realization layout · `spec:nrz:abstract-work-concept`

**Decision (Adopted prospective policy and pilot design)** · `dec:nrz:abstract-work-adoption`

The prospective recommendation in (`proposal:nrz:abstract-work-new-routes`) is settled by (`rule:nrz:new-route-work-choice`), refined to allow whichever system is cheaper to implement while keeping the route bounded and metered. The complete native admission design is (`sec:nrz:work-observation-native`); it settles (`proposal:nrz:abstract-work-native-pilot`) and the native structural-ceiling question in (`proposal:nrz:abstract-work-limits`). The order in (`proposal:nrz:abstract-work-order`) is adopted, with root and cache details still open as stated in (`dec:nrz:work-observation-later-pilots`). The engineering direction is (`prin:nrz:work-symbolic-abstraction`): progressively price symbolic request structure while retaining concrete bounds and observable realization. Existing storage, bit, shape and cumulative safeguards remain. The discussion below records the concept's alternatives and source census; its statements that no tariff is adopted describe this concept alone, not (`spec:nrz:work-observation-design`). Implementation and migration proceed continuously in parallel with LC closing under (`dec:nrz:backlog-work-observation-order`); the new-route choice applies prospectively.

**Open Question (A mathematical tariff)** · `open:nrz:abstract-work-question`

Could Work price an admitted mathematical request, rather than the visits, copies, checks and ownership records used to realize it? This concept examines that change; it adopts no tariff and changes no conformance standing. The existing contract is request independence, not representation independence: (`def:nrz:work-request-scope`) includes created nodes and edges and produced output, while (`rule:nrz:work-bounded-effort`) permits an envelope from request scope, charged Work and configured finite limits. Coarse bounded units are already permitted by (`goal:nrz:work-accounting-accuracy`). Removing all realization determinants would be an additional choice.

**Argument (Relation to the Work mechanisms concept)** · `arg:nrz:abstract-work-mechanisms-relation`

(`spec:nrz:work-mechanisms-concept`) repairs request dependence through authority, ownership, dependency and phase mechanisms while keeping today's realization-level tariffs. This concept asks a different question: whether a tariff can omit realization detail altogether. Its entry tariff and nested borrowing reuse the phase contract of (`def:nrz:work-mechanisms-phase`); its envelope obligation follows (`arg:nrz:work-mechanisms-representation`); and its limit options extend (`cav:nrz:work-mechanisms-installed-limits`) rather than replace it. Adopting an abstract tariff would not by itself supersede those repairs.

**Caveat (Counted coverage and bounded remainder)** · `cav:nrz:abstract-work-evidence`

Source observations refer to `f80a1597eed1e0a4020bd2e3ffbecf15f0016e73`. The census classifies 91 authored charge sites, counts 54 tariff boundary pairs and two additional generic ledger boundary pins, and inventories 58 fixture ledger entries plus 33 documentary figure rows. These are not repository-wide exact totals. The unclassified CAS, bindings and matrix source sites have explicit conservative upper bounds; the remaining fixture-expanded pins and ledger entries have lower bounds only. No person-day estimate or calibrated replacement tariff is inferred from those bounds.

**Definition (Three different counting units)** · `def:nrz:abstract-work-count-units`

A source site is an authored invocation that chooses a charge amount or charge event, counted once irrespective of runtime iterations, generic instantiations or macro expansions. A forwarding sink is excluded when its caller supplies the amount; a helper that computes another amount remains a separate site. A boundary pin is one fixture/ledger case with a specified successful Work amount; its one-below control is counted separately. Literal and dynamically measured boundaries both qualify. Repeated formats or modes count separately only when explicitly expanded in the inventory; repeated assertions of the same case do not. A fixture ledger entry is an explicit Work component, field or additive term in its recorded decomposition, including each enumerated format. A documentary ledger row is a physical data row in a named figure table, even when it contains several figures. Neither unit is a count of distinct debit sites. Prior-spend setup, byte boundaries, refusal-prefix assertions and zero snapshots are not additional successful boundary pins.

## Taxonomy and discovery · `sec:nrz:abstract-work-taxonomy`

**Definition (Request, realization and mixed charges)** · `def:nrz:abstract-work-charge-kinds`

Request measures describe the supplied problem: original cells, symbols and ordered operand uses, exact-number bit lengths, declared degree and mathematical certificate structure. Realization measures describe its implementation: visits, comparisons, contract checks, allocation or slot events, retained representation edges, encoded bytes and actual retry schedules. A mixed expression combines those classes. A unit event is classified by its operation boundary, not by the numeral one: a complete supplied operation and an internal table probe are different things. All three classes can conform to today's rules; this taxonomy supplies no new defect classification.

**Table (Kinds and their abstraction cost)** · `tab:nrz:abstract-work-kinds`

|Kind|Current examples|Question raised by abstraction|
|----|----------------|------------------------------|
|Request measure|H supplied channels, original entries, incidences, explicit draft count, supplied rational bit length.|Specify whether repeated uses, distinct original identities or expanded occurrences are counted.|
|Visit or check|Root Original/Compare/Quantifier events; native resource preflight; retained-key authentication.|Replace the realized schedule with a tariff for the complete semantic operation and prove the schedule's envelope.|
|Representation edge or slot|Native reservation/debit/allocation entitlements; retained-kind update; graph and owner edges.|Distinguish mathematical dependency incidences from pointer slots and lifetime bookkeeping.|
|Encoding byte|Scope keys, canonical witnesses, copies and the supplied-replay byte entry.|An abstract size must include scalar payload complexity and its measurement must itself be bounded.|
|Retry or refinement|Actual pi steps, search attempts, recovery attempts and failed numerical candidates.|Decide whether an explicit requested refinement allowance is priced once or each semantically distinct attempt is a phase.|
|Mixed|Original component count plus bitmap-word initialization; supplied goal counts plus copied ABI payload; arithmetic charges on algorithm-created intermediate values.|Separate the mathematical measure from the current representation before proposing coefficients.|

**Procedure (Repeatable discovery searches)** · `alg:nrz:abstract-work-discovery`

Start at the sinks and aliases in (`alg:nrz:lc-work-charge-discovery`). For each crate C, run `rg --stats -c '\.(work|arithmetic|condition|solving|specialized)\s*\(' crates/C/src --glob '*.rs' --glob '!**/tests/**' --glob '!**/testing/**' --glob '!tests.rs' --glob '!**/*_tests.rs'`; independently replace the pattern with `\b(charge|reserve_attempt|prepay|credit|allowance|reserve_enclosure_checking|restrict_replay)\b`. Use matched lines and files, not the number of word occurrences, for the following table. These exclusions intentionally reproduce the existing discovery procedure: inline tests and comments remain. Follow wrapper callers, prepaid scopes, direct Work checks, local-ledger transfers and failure paths before declaring a production site. The searches alone do not accomplish that classification.

**Table (Counted discovery surface)** · `tab:nrz:abstract-work-search-counts`

|Crate|Direct-pattern lines/files|Independent word-pattern lines/files|Interpretation|
|-----|--------------------------|------------------------------------|--------------|
|cas|1,221 / 382|206 / 70|Includes forwarding resource wrappers and inline controls; misses event aliases.|
|bindings|509 / 173|79 / 44|Includes physical admission, proof construction and inherited CAS charges.|
|matrix|268 / 120|776 / 223|The second search exposes native charge helpers, credits and lifecycle obligations.|
|scalar|12 / 4|33 / 7|Pi, prepared sine/cosine, kernel and literal ledgers need separate treatment.|
|accuracy|2 / 2|11 / 3|The two direct matches are a usage getter and an inline assertion, not debit sites.|
|engine|0 / 0|0 / 0|No match for either discovery pattern in its source.|
|bench|0 / 0|0 / 0|No match for either discovery pattern in its source.|
|compute|0 / 0|48 / 17|Byte-accounting calls and observational prose require exclusion from Work.|

**Observation (The published mechanism count is historical)** · `obs:nrz:abstract-work-mechanism-count`

The current body of (`tab:nrz:lc-work-conforming-sites`) has 65 data rows: count the pipe-prefixed data lines between that table's header and the next labelled table, excluding the header and separator. Its historical 56/0/0 statement in (`obs:nrz:lc-work-verified-charge-coverage`) names an earlier source and cannot serve as the counted source's site count. The seven conditional waveform tables at the end of (`spec:nrz:lc-work-charges`) each contain one further data row and are explicitly outside that historical census. Neither 65 nor 72 is a count of distinct production debits; some rows describe envelopes or zero new Work.

**Procedure (Delimiting the pilot-site count)** · `alg:nrz:abstract-work-pilot-count`

For the following source-site table, inspect `cas/src/enclosure/lc_root/{claim,check,wire,service}.rs`, `cas/src/graph/lemmas/lc_root.rs`, `cas/src/exact_cache.rs` and `matrix/src/loan/lifecycle/admission/general.rs`. Paths are relative to `crates/`. Count direct `.work(` and native `charge(` invocations in production bodies, plus each `event(budget, events, Event::...)` invocation in root claim/check. Exclude the root event forwarding sink, test bodies and descendant helper sites outside those files. This is a complete count for that explicit file-and-invocation set, not the transitive routes. Root event helpers are deliberately expanded so one forwarding sink cannot conceal 26 source sites.

**Table (Counted pilot sites by crate and kind)** · `tab:nrz:abstract-work-pilot-sites`

|Crate and scope|Request measure|Realization event|Mixed|Total|
|---------------|---------------|-----------------|-----|-----|
|cas, root claim/check/wire/service and root retention|0|32|0|32|
|cas, exact-cache session and warm index|0|6|0|6|
|cas subtotal|0|38|0|38|
|matrix, general native admission file|1|5|1|7|
|Delimited total|1|43|1|45|

**Observation (Site arithmetic and exclusions)** · `obs:nrz:abstract-work-pilot-site-arithmetic`

Root claim/check contain four Original, eight Compare, five Quantifier, three Copy, four Relation and two Expansion invocations, totaling 26 realization-event sites. Wire contributes two visit debits, service two encoded-byte debits, and retained-root code one original-handle dependency visit and one representation-byte publication amount. Exact cache has four encoded-key/proof charges and two reservations combining encoded length with inline object size; both parts of those reservations are realization measures, so they are not classified as mathematical/realization mixtures. General admission has one metadata-count charge, an entry and four planning/resource charges, and one mixed component/bitmap initialization charge. No bindings, scalar or accuracy descendant is counted in this 45-site subtotal; their absence from this table is not zero migration work.

**Observation (Bindings sites and forwarded amounts)** · `obs:nrz:abstract-work-bindings-count`

In `bindings/src/admission/inventory.rs`, the entry invocation at line 133 is a realization entry event and the H+V+E amount at line 153 is a mathematical channel/entry/incidence measure. In `bindings/src/trig_lowering.rs`, eight direct fixed entry/record/edge invocations at lines 188, 190, 262, 265, 352, 353, 360 and 377 are realization events. The two `wrapper_charge` callers at 273 and 378 choose record/edge/allocation counts; the helper's computed byte/edge/allocation debit at 488 is another realization site. Its `work(records)` at 479 only forwards a caller's amount and is excluded. Thus these two files contribute exactly 13 normalized sites: one request measure and twelve realization events. The helper-call normalization matters: counting only the twelve direct `.work` spellings in the two files would both omit two choices and count one forwarding sink.

**Table (Exact classified subsets and source-site bounds)** · `tab:nrz:abstract-work-crate-bounds`

|Crate|Classified request / realization / mixed|Classified sites|Unclassified remainder bound|Total site bound|
|-----|----------------------------------------|----------------|----------------------------|----------------|
|cas|0 / 38 / 0|38|0 to 165,368|38 to 165,406|
|bindings|1 / 12 / 0|13|0 to 30,840|13 to 30,853|
|matrix|1 / 5 / 1|7|0 to 124,463|7 to 124,470|
|scalar|0 / 31 / 2|33, complete|0|33, exact|
|accuracy|0 / 0 / 0|0, complete for amount choices|0|0, exact|
|engine|0 / 0 / 0|0, complete|0|0, exact|
|bench|0 / 0 / 0|0, complete|0|0, exact|
|compute|0 / 0 / 0|0, complete for engine Work|0|0, exact|
|Total|2 / 86 / 3|91|0 to 320,671|91 to 320,762|

**Procedure (Reproducing the conservative source bound)** · `alg:nrz:abstract-work-source-bound`

At the counted source, run `rg --stats --count-matches '[(!]' crates/C/src --glob '*.rs'` for each crate. Read the matches total, not matched lines: CAS 165,406, bindings 30,853, matrix 124,470, scalar 3,125, accuracy 372, engine 7, bench 3 and compute 8,600. Every authored function invocation has an opening parenthesis; a macro invocation without one has an exclamation mark. Therefore their combined occurrence count bounds the defined source-site population, including aliases missed by the Work searches. Comments, tests, attributes, non-Work calls and negations deliberately remain, making this a loose upper bound rather than a candidate classification or a migration workload estimate. Subtract the distinct classified subset only to bound the unclassified remainder. For each unfinished crate its unknown request, realization and mixed counts are nonnegative and their sum is at most that remainder bound; adding the classified columns gives the corresponding per-kind bounds. Do not treat each kind's possible maximum as three simultaneous populations.

**Observation (Completed zero-site categories)** · `obs:nrz:abstract-work-zero-sites`

Accuracy's `WorkBudget::{reserve_attempt,charge}` and `Recovery::{begin_attempt,charge}` forward amounts chosen by their callers; neither defines a domain tariff. Its counter and recovery controls still need preservation, but there are zero local amount-choice sites under this census's normalization. Engine's entry point is empty and its library and bench's library contain documentation includes only. Compute's `memory::Budget` charges bytes, while its sampling adapter explicitly uses `NoEngineWork`; these are zero engine-Work amount-choice sites, not a claim that the programs consume no resources. Reproduce the exclusions by searching these crates for `Budget`, `Work`, `charge`, `reserve_attempt` and `work`, then reading `accuracy/src/{work,recovery}.rs`, `engine/src/{lib,main}.rs`, `bench/src/lib.rs` and `compute/src/{adapter,memory/owned}.rs`.

## Abstract cost model · `sec:nrz:abstract-work-model`

**Proposal (Price named mathematical operations)** · `proposal:nrz:abstract-work-tariff`

Define a tariff T_o(m) for a named operation o and an authenticated vector m of mathematical request measures. A simple candidate is a positive entry constant plus nonnegative weighted counts and explicitly stated products, such as cells times channels or original nodes plus mathematical incidences. Use checked tariff arithmetic. Charge once before the operation's variable effort, with later paid phases only at independently specified mathematical boundaries. A helper split, extra validation pass, new pointer edge or changed wire format would not create a new paid phase. The existing guarded exact-phase boundary in (`dec:nrz:lc-work-exact-phase-budget`) is a precedent for payment ownership, not authority to suppress arbitrary helpers. This proposes a stricter meaning than today's request-derived detail; the owner would decide the operation catalogue, coefficients, versions and compatibility policy.

**Proposal (Keep the original question as the measure)** · `proposal:nrz:abstract-work-original-measure`

Use the supplied original mathematical structure, with its ordered uses and explicit limits, rather than a normalized expression or the optimized realization graph. Equal Work under a layout refactor would not promise equal Work for every algebraically equivalent presentation. Solving that equivalence question would add proof and canonicalization work of its own. Distinct original symbols remain distinct when their physical meaning differs; a common numeric value is not a substitute for their authority. Certificate steps are mathematical proof steps, not decoder records or the number of internal checker calls.

**Proposal (Separate measurement from execution)** · `proposal:nrz:abstract-work-measurement`

Admitted immutable requests could carry checked mathematical extents computed at their existing admission boundary. For raw requests whose extent requires a walk, propose a positive bounded intake phase followed by the mathematical operation's tariff, or an explicitly paid sequence of bounded abstract input fragments. Do not trust a caller's count before authenticating it. The intake phase needs its own finite input and traversal envelope, including malformed input and a false declared count. Its charge is part of the call, never hidden setup. A design must choose between these forms before claiming a single entry tariff for arbitrary untrusted input.

**Proposal (State an envelope with each tariff)** · `proposal:nrz:abstract-work-envelope`

For a realization r, provide a finite bound E_r(m,T_o(m),L) on its complete effort, where L names the effective configured limits actually enforced. This retains the ingredients of (`rule:nrz:work-bounded-effort`); it does not replace that rule by an unsupported promise that time is proportional to T. Include measurement, nested calls, failed prefixes, retries, rollback and disposal. A change of layout would revise the envelope argument while leaving the abstract tariff unchanged. Request independence prohibits making retained occupancy or capacity a tariff factor even when those quantities legitimately bound the realization.

**Proposal (Review envelope tightness explicitly)** · `proposal:nrz:abstract-work-envelope-tightness`

Finiteness alone permits a very generous implementation envelope. A uniform relation `E<=K*T` would be stronger, but K needs a declared effort model, supported limit profile and treatment of operand sizes; it cannot mean the same wall time on every machine. Permitting an arbitrary new K after every regression would make that stronger condition empty. The concept proposes review of the explicit envelope and separate performance evidence, leaving any quantitative tightness threshold and supported-profile policy to design. Neither is already implied by (`goal:nrz:work-accounting-accuracy`).

**Table (Options for limits and internal meters)** · `tab:nrz:abstract-work-limit-options`

|Option|Benefit|Cost and proof obligation|
|------|-------|-------------------------|
|Retain a refusal ceiling|Finite retries and operand growth remain bounded even when Work is prepaid.|Different realizations may reach that ceiling differently; Work invariance does not imply refusal invariance.|
|Use an existing limit in the envelope|Bounded store scans can remain undebited, as today's rule permits.|A proof must identify installation, payload size and traversal multiplicity, not merely a field in a policy struct.|
|Replace a meter with a structural bound|Can remove bookkeeping where a finite schedule or strict descent already suffices.|Reprove all reachable paths, including zero-work leaves, saturation, failure and disposal; review changed refusals.|
|Remove a redundant ceiling|Simplifies an API when another independently enforced bound dominates it for every supported configuration.|Default redundancy is insufficient: overrides, child intersections and error classification may make it observable.|

**Proposal (Retain necessary bounds and remove only proved redundancy)** · `proposal:nrz:abstract-work-limits`

The native choice is settled by (`dec:nrz:work-observation-native-envelope`): retain the existing exact-owner structural coupling and use the native finite capacity envelope for prepaid native leaves. Root and cache coupling remain part of their later designs. Initially retain storage, bit, shape and cumulative semantic safeguards and use them explicitly in the envelope. Investigate removal separately, operation by operation, when a structural proof covers the same paths and the resulting admission change is acceptable. A prepaid numeral alone does not stop a loop. The saturated replacement-cycle example in (`dec:nrz:lc-work-ordered-owner-ceiling`) shows why simply deleting internal meters is unsound; that adopted safeguard currently derives its ceiling from configured Work. A design would decide whether to retain that coupling or give the structural ceiling a separately named policy. Calling it abstract Work without changing its role would conceal the distinction rather than resolve it.

**Definition (Mathematical and algorithmic bit lengths)** · `def:nrz:abstract-work-bits`

The bit lengths of the supplied exact integer or canonical numerator and denominator measure mathematical input. The number of limbs, sign padding and serialized magnitude bytes measure a representation. Bit lengths of intermediate sums, products and reduction coefficients are exact quantities, but the choice and order of those intermediate values belong to the algorithm. They are suitable for an envelope or surviving arithmetic observation; they are not automatically invariants of the original request. A tariff based only on input bits may require a degree, exponent or coefficient-growth bound to cover those intermediates.

**Proposal (Measure proofs by structure and exact payload)** · `proposal:nrz:abstract-work-proof-measure`

For an admitted certificate, propose a measure vector of mathematical steps or nodes, ordered premise incidences and exact scalar payload bits, together with the original question's measure. A node count alone cannot cover one node carrying an arbitrarily large integer, substitution list or original expression. The design must choose shared-node versus occurrence counting and a bounded way to obtain the measure. Existing wire-size and allocation ceilings may bound intake without becoming Work. Arbitrarily padded encodings of one small certificate need a canonical or bounded encoding contract, or a separately specified intake phase; abstract certificate size alone does not bound reading them.

**Proposal (Spent Work records admitted obligations)** · `proposal:nrz:abstract-work-refusal`

After an entry payment, retain that payment on success, malformed input, semantic refusal, allocation failure and rollback; a refusal before payment keeps prior spend. With phases, spent Work is the sum of phases actually entered, not internal instructions executed or an elapsed-time estimate. Include failed measurement phases. Nested phases borrow their paid owner and do not silently discard a child balance. This follows the preservation obligation of (`rule:nrz:work-bounded-effort`) while proposing different amounts and entry positions. A cheap fixed-check refusal can retain the existing uncharged exception; the concept does not require charging every rejected call.

**Proposal (Expose the cost of obtaining and executing a tariff)** · `proposal:nrz:abstract-work-cost-exposure`

For each adopted tariff, show measurement and execution separately. A one-unit intake phase bounded by a maximum input length L may scan nearly L symbols before rejecting a false count; calling that bounded does not make it cheap. A lookup with n installed entries and key extent q may compare order `n*q` content, and oldest-eligible planning may perform order `n*n` visits even when the abstract query tariff is unchanged. Original-node sharing can likewise make occurrence traversal much larger than distinct-node count. Publish those dominant terms with the actual enforced limits and ordinary-path observations; do not hide them inside an unspecified finite constant. Before choosing coefficients, compare small, typical and limit-sized requests and the refusal prefixes, including equal-tariff requests with very different effort. This is a proposed calibration review, not a stronger interpretation of (`goal:nrz:work-accounting-accuracy`).

## Three source pilots · `sec:nrz:abstract-work-pilots`

**Observation (General native admission today)** · `obs:nrz:abstract-work-native-today`

The implemented general route is `loan/lifecycle/admission/general.rs::request`, not restricted binary admission. It pays metadata 1+H+M+V+E+P, with channels H, original entries M, vertices V, mathematical incidences E and external occurrences P. Its plan adds 1+2A+2+1, where A is the sum of reservations 3H+1, debits 6H+17, allocations 7H+23+I(H>0)+I(U>0), and retained edges 3H+U+2 for U supplied external uses. Row expansion, symbol authentication, per-channel initialization and binding-cover preparation have additional tariffs. Cover preparation pays 5+5H+M. These are source formulas, not a claim that the displayed subtotal is the whole call; (`tab:nrz:lc-work-conforming-sites`) describes the distinct owners.

**Proposal (General native admission pilot)** · `proposal:nrz:abstract-work-native-pilot`

Settled by (`dec:nrz:work-observation-native-measure`), (`dec:nrz:work-observation-native-tariff`) and (`dec:nrz:work-observation-native-envelope`), with implementation on the parallel track in (`step:nrz:backlog-work-native-pilot`). That design adds supplied external uses U to the measure and keeps membership preparation separate; the following formula records the earlier proposal. Propose T_native=1+H+M+V+E+P+C for the native admission phase, where C is the sum of declared original component extents. Membership preparation remains an explicitly separate original-authority operation until a design chooses to combine the public boundaries. The native tariff would cover validation, row expansion, native occupation planning, initialization, cover preparation, construction failure and terminal disposal. It contains neither bitmap word size nor a count of debit records, pointer edges or allocations. The unit coefficients are illustrative, uncalibrated proposal coefficients, not new pinned figures. The root and lookup pilot formulas below have the same standing: their coefficients neither predict time nor establish a safe caller allowance.

**Argument (Native pilot envelope and moving figures)** · `arg:nrz:abstract-work-native-envelope`

Finite supplied inventories bound row expansion and per-channel scalar/flag initialization. For the present representation, component bitmap words are bounded by C and channel overhead; installed descriptor and inventory limits bound each vacancy/resource scan; the source has a finite request-derived allocation schedule. Disposal follows the acquired prefix and its existing ownership receipts. Include symbol-geometry authentication and external-use checks in that composition; a linear tariff is not a claim that all those checks are linear. The empty admission fixture `loan/declaration.rs::loan_general_empty_admission_work_boundary` currently admits at 113 and refuses at 112 after 107 spent, including membership preparation. A native tariff change would move that whole-call pin and refusal prefix, but cannot be projected as 113→1 without separately accounting for membership. Actual byte inventories remain governed by (`rule:nrz:matrix-loans-direct-owner-inventory`).

**Observation (Specialized LC root construction and replay today)** · `obs:nrz:abstract-work-root-today`

The specialized `construct_lc_root` and `check_lc_root` services validate originals, construct a scope key, build or decode a candidate, encode it, independently check it and publish retained authority. Their local fixture pins construction 163 with event vector (22,39,48,27,22,5), and rechecking 135 with (22,71,15,0,22,5), ordered Original, Compare, Quantifier, Copy, Relation, Expansion. Their full registered fixture pins 173,210 and 187,385. The registered trace contains 12 construction and 13 replay contribution rows. These specialized services do not acquire the generic supplied-proof replay tariff merely because both APIs replay evidence; (`dec:nrz:lc-work-supplied-replay`) explicitly distinguishes them.

**Proposal (LC root construction and replay pilot)** · `proposal:nrz:abstract-work-root-pilot`

The outline and remaining questions are (`dec:nrz:work-observation-later-pilots`); design and implementation follow the native pilot on the parallel track in (`step:nrz:backlog-work-root-pilot`). The following coefficients remain illustrative. Propose T_root=1+N+I+B for construction, with N original question nodes, I ordered original mathematical incidences and B supplied exact scalar bits. For replay propose T_root_check=1+N+I+B+S+J+B_c, adding supplied certificate steps S, premise incidences J and exact certificate payload bits B_c. Charge after a bounded intake or use admitted immutable measures. Construction's generated certificate cannot define its own entry price: its size and production schedule need an envelope from the original question and effective limits. Retain independent checking and full original identity; a smaller encoding or faster proof lookup supplies no authority by itself.

**Argument (Root pilot envelope and evidence changes)** · `arg:nrz:abstract-work-root-envelope`

The present local claim/check schedule has finite input and binder loops, endpoint duplicate comparisons, fixed relation/expansion grammar and bounded graph reads. Scope construction and witness traversal require their separate admitted graph, depth and payload bounds; count repeated syntax-key constructions rather than assuming one global walk. Encoding, comparison, publication, retained-map movement and rollback belong in the complete envelope. The 163/135 local event pins would become observations of this realization or be superseded as Work acceptance pins; the 173,210/187,385 caller boundaries and their one-below controls would move. The 25 trace rows need reconciliation with the new entry owner, not arithmetic subtraction from independently measured totals. No replacement whole-call number is measured here.

**Observation (Exact-cache lookup today)** · `obs:nrz:abstract-work-cache-today`

Both `ExactCacheSession::lookup` and `ExactWarmIndex::lookup` prepay q+p, where q is statement byte length and p is supplied proof length or zero. Every complete match pays q again and, for substitution, p+2 framing bytes, before `cas.checked` authenticates the retained judgment. Failed authentication can continue searching. Session reservation pays sizeof(Entry)+q+1; warm reservation pays sizeof(WarmEntry)+q+1 after bounded victim planning and byte/history checks. The current source therefore already avoids unrelated-population Work, but still prices encodings and object layout. Its identity checks and lifecycle differ from a proposed native-key cache.

**Proposal (Exact-cache lookup pilot)** · `proposal:nrz:abstract-work-cache-pilot`

The outline and remaining questions are (`dec:nrz:work-observation-later-pilots`); design and implementation follow the root pilot on the parallel track in (`step:nrz:backlog-work-cache-pilot`). The following coefficients remain illustrative. Propose a complete discovery tariff T_lookup=1+N+I+B+S+J+B_c for the supplied semantic query, with certificate terms zero when no proof is supplied. Include complete-key comparison and selected authentication within that one paid discovery owner, including a rejected matching candidate followed by another candidate. A miss may enter a separately specified construction/replay operation; an explicit retention operation may have its own abstract tariff. Reuse can still avoid a later operation as today's independence rule permits. If the owner instead wants equal whole-call Work for hit and miss, that stronger policy requires a separate proposal; it does not follow from representation independence.

**Argument (Cache pilot envelope and moving figures)** · `arg:nrz:abstract-work-cache-envelope`

Session admission follows bounded graph vertices and positive retained Entry/key storage; warm storage has max_bytes and max_history. These bound one scan and each compared payload, while the public indexed request schedules at most one lookup per index and one reserve/admit on a miss. Warm oldest-eligible planning may be quadratic in retained entries, and cleanup/epoch reset must be included. None of those capacities enters the proposed tariff. Selected authentication remains mandatory. Current indexed-root and substitution success pins are 163,995 and 237,564; with prior spend seven, their one-below controls retain 157,157 and 223,760 respectively. The warm reserve control pins 6,306 with 6,305 refusing. These whole-call and local figures have different scopes and cannot be summed into a lookup price.

## Gains, losses and migration · `sec:nrz:abstract-work-migration`

**Argument (What abstraction gains and loses)** · `arg:nrz:abstract-work-tradeoffs`

A stable mathematical tariff would let callers compare budgets across layout refactors and remove pin churn caused only by pointer records, word packing or wire framing. It would also stop Work from revealing that an implementation added scans, copied more data or became slower. Work would remain an admission account, not a benchmark. Coarse tariffs can overcharge trivial instances, permit very expensive instances at a small price, and make a tight caller allowance less predictive of runtime. Abstraction does not solve those calibration problems; it makes their separation explicit.

**Proposal (Use the established performance framework for regression detection)** · `proposal:nrz:abstract-work-performance`

Use the component-observation and matched-timing framework specified under (`rule:nrz:lc-overhead-scopes`) to carry the lost signal: cold setup, warm use, execution, refusal, cleanup and their complete sum, together with numerical/semantic counters and actual byte traffic. Its adopted scope is not proof that every required receipt is implemented: (`req:nrz:lc-overhead-additions`) explicitly requires further coverage. Before migrating an owner, establish which ordinary-path observations exist and which remain missing. Preserve useful realization traces without treating every observed event as a Work debit. Compare equal mathematical requests across layouts and sizes, dominant envelope terms and worst supported limits, and investigate large measured changes even when Work is identical. This proposes no new tracker or benchmark subsystem and claims no performance measurement.

**Proposal (Review generosity explicitly)** · `proposal:nrz:abstract-work-generosity`

Review a tariff's practical discrimination as well as its finite envelope: show small, typical and limit-sized inputs; expose differences between supplied size, intermediate growth and capacity-bound scans; state which expensive requests share one price. Compare measured component costs and the declared envelope rather than increasing a coefficient solely to reproduce an old pin. A tariff that hides a large permitted scan is not automatically nonconforming today, but its usefulness and resource policy deserve an explicit owner decision. Any tighter quantitative acceptance rule would be a further proposal.

**Table (Counted pilot pin pairs and ledger rows)** · `tab:nrz:abstract-work-pilot-pins`

|Crate and fixtures|Successful Work boundary cases|One-below Work cases|Recorded contribution rows|
|------------------|------------------------------|--------------------|--------------------------|
|cas, root local boundaries|2|2|12 event-component entries: 6 construction and 6 recheck|
|cas, root registered boundaries|2|2|25: 12 construction and 13 replay|
|cas, indexed root/substitution boundaries|2|2|Not enumerated|
|cas, warm reserve victim control|1|1|Not enumerated|
|matrix, empty general admission|1|1|Not enumerated|
|Delimited total|8|8|37 entries: 12 event components and 25 trace rows|

**Procedure (Repeat the pin count)** · `alg:nrz:abstract-work-pin-count`

Read `cas/src/enclosure/lc_root/tests.rs::lc_root_family_local_boundaries`, `tests/registered.rs::lc_root_registered_boundaries` and its boundaries helper, `cas/src/enclosure/lc_source_substitution/tests.rs::exact_cache_root_substitution_boundaries` and `check_crowded_warm_history` for the warm-reserve 6,306/6,305 control, and `matrix/src/loan/declaration.rs::loan_general_empty_admission_work_boundary`. Count the successful fixture cases and their adjacent failing Work cases once, not every repeated assertion of the same numeral. Count the two local six-component vectors separately from the registered trace arrays of 12 and 13 tuples. Byte-boundary variants, refusal-prefix values and history-equality assertions are separate evidence and are not added as successful Work pins.

**Observation (Complete scalar charge classification)** · `obs:nrz:abstract-work-scalar-count`

Scalar has exactly 33 normalized production sites: four pi sites (the paired-step call and three direct debits), eight prepared sine/cosine debits, fourteen kernel debits, six literal evaluation debits and one literal intake prepayment. Pi's four sites count initialization, actual refinement and conversion/check schedules; the kernel's fourteen count endpoint operations, record conversion/copy and a prepaid legacy literal-Work allowance. Literal's seven count supplied spelling bytes and the chosen digit/exponent/enclosure schedule, not the value's mathematical bit length. These 25 sites are realization charges. Of the eight sine/cosine sites, six count entry, attempted degree, provisional/frozen stages and retained edges; two mix original stratum/goal counts with fixed metadata checks or ABI-sized payload. Thus the exact classification is 0 request, 31 realization and 2 mixed. A caller-supplied spelling is not an encoding generated by the library, but both can vary for the same mathematical number.

**Procedure (Scalar site identity and completion)** · `alg:nrz:abstract-work-scalar-sites`

Search all scalar source, including inline tests, for `work(`, `.charge(`, `Work::new` and `.step(` and inspect the production bodies. The 33 identities are `pi/mod.rs:130,134`, `pi/binary.rs:27`, `pi/series.rs:80`; `prepared_sincos.rs:263,270,305,310,327,380,382,395`; `kernel/mod.rs:113,117,118,142,144,161,163,179,181,199,203,205,225,236`; `literal/mod.rs:75,154,164`, `literal/evaluate.rs:16,21` and `literal/exact.rs:44,86`. Paths are under `crates/scalar/src`. The mixed sites are prepared_sincos lines 382 and 395; all other listed sites are realization. Count `PiBudget::step` at its call, not again at its `work(26)` forwarding implementation; count the single literal intake, not getters or forwarding decode methods. The generic `KernelBudget::charge` amount belongs to its caller, including test-only prior-spend calls. No other production debit alias is present in this crate at the counted source.

**Table (Scalar Work boundary pairs)** · `tab:nrz:abstract-work-scalar-pins`

|Fixture under crates/scalar|Success pins|One-below controls|Expanded cases|
|---------------------------|------------|------------------|--------------|
|`tests/conformance/pi.rs::pi_resource_boundaries`|7|7|Two seed formats, two f32 tolerances, three f64 tolerances.|
|`tests/conformance/pi.rs::pi_cumulative_resource_boundaries`|2|2|Two complete two-request ledgers: 1,336 and 4,108.|
|`tests/conformance/kernel.rs::kernel_certificate_work_boundaries`|10|10|Five construction kinds and five separate exports, each with prior spend 17.|
|`tests/conformance/kernel.rs::kernel_certificate_quotient_boundary`|1|1|Complete reciprocal/product/export ledger: 377.|
|`tests/conformance/kernel/input_coverage.rs`|2|2|Family and affine schedules: 749 and 1,813.|
|`tests/conformance/literals.rs::literal_exact_fraction_work_boundaries`|8|8|Three strings in both formats, then one further string for each format.|
|`tests/conformance/literals.rs::literal_resource_boundaries`|1|1|Successful cost 11 and limit 10; limit 12 repeats the same case.|
|`tests/conformance/primitives.rs::kernel_endpoint_baseline`|1|1|Literal cost 40 versus limit 39.|
|`src/prepared_sincos.rs::sincos_conditional_allocation_selection`|2|2|f32 987 and f64 2,810; output-byte and degree controls excluded.|
|Paired-boundary category total|34|34|Exact for the enumerated category; unpaired success/refusal observations are separate.|

**Procedure (Boundary discovery and the limit of pin counts)** · `alg:nrz:abstract-work-boundary-discovery`

Search both `crates/C/src` and `crates/C/tests`, including inline tests, for `one.below`, `boundary`, `work.*- 1`, `work:`, `work_used(`, `usage().work`, `KernelBudget::new` and `LiteralLimits::new`; inspect helpers and expand their explicit case tables. For scalar these reach the complete paired-boundary category above. Success at a measured amount paired with limit amount-minus-one counts even when the successful execution has a larger allowance, as in sine/cosine. Dynamically measured required Work is a boundary pin too; a search for numeric literals alone misses it. A repeated refusal, retained-spend assertion, extra byte control or larger allowance for the same case is not another Work twin. Number of assertions does not bound expanded cases: loops and shared helpers generate several cases. The unfinished repository-wide pin categories therefore carry the explicit lower bounds below, with no claimed finite upper count.

**Table (Additional completed fixture categories)** · `tab:nrz:abstract-work-additional-pins`

|Crate and scoped fixture category|Success pins|One-below Work controls|Identity and exclusion|
|---------------------------------|------------|-----------------------|----------------------|
|bindings, managed inventory|1|1|`tests/conformance/admission.rs::managed_companion_inventory_literal_work_neighbours`: 11 including prior 7, versus 10.|
|bindings, root conformance|3|3|`tests/conformance/lc_roots.rs`: replay 6,141, repeated replay 12,299 and generation 533,865.|
|bindings, original admission and export|2|2|`tests/conformance/lc_root_limits.rs::lc_root_original_admission_cumulative_boundary`: one measured admission and one 16,774 cumulative case.|
|bindings, spectral law|1|1|`tests/conformance/spectral.rs::lc_spectral_exact_work_boundary`: measured law Work plus prior 17.|
|matrix, integrated root work|5|5|All Work boundary cases in `tests/integration/lc_acceptance/root_work.rs`: preparation 2,990,863; adapter 3,057; numerical admission 3,073; execution 430; publication 3,115,173.|
|accuracy, generic ledger controls|2|0|`tests/conformance/work.rs`: successful caps 10 and u64::MAX; these caller-chosen units do not calibrate a domain tariff.|

**Observation (Separate currencies and repeated controls)** · `obs:nrz:abstract-work-boundary-exclusions`

Bindings root conformance also contains one exact/one-below ReplayWork control at 6,140/6,139. It is recorded separately, not added to the Work column. Matrix's integrated root fixtures additionally refuse after consuming one prior unit at the unchanged cap; those are prior-spend variants of the same boundary. Accuracy's zero/overflow and recovery controls preserve generic accounting independently of any tariff migration. Their two counted successful caps do not claim a complete accuracy assertion census; remaining generic controls have lower bound zero. The selected tariff-boundary population is exactly 54 pins and 54 twins: CAS 7, bindings 7, matrix 6 and scalar 34. All-repository tariff pins and twins are each at least 54; all successful Work pins including the two generic caps are at least 56.

**Table (Counted owning fixture ledger entries)** · `tab:nrz:abstract-work-ledger-entries`

|Owning fixture ledger|Entries|What is counted|
|---------------------|-------|---------------|
|CAS local root construction and recheck|12|The two six-component event vectors in `enclosure/lc_root/tests.rs`.|
|CAS registered root construction|12|The literal expected trace tuples in `enclosure/lc_root/tests/registered.rs`.|
|CAS registered root replay|13|The separate replay trace tuples in that file.|
|Bindings original RootCoverage|6|`tests/integration/lc_roots.rs::lc_original_root_coverage_replays`: expected claim 1, replay 6,140, cumulative export 12,281, repeated replay 6,140, construction 824,775 and original admission 4,474. Zero snapshots and retained bytes excluded.|
|Matrix root preparation|5|`tests/integration/lc_acceptance/root_work.rs::preparation`: key, derivation, hit, native contract and root-adapter usage fields.|
|Scalar conditional allocation|10|Five top-level additive terms in `expected` for each of the two formats in `src/prepared_sincos.rs::sincos_conditional_allocation_selection`; preflight's nested expansion is not another row.|
|Delimited fixture total|58|CAS 37, bindings 6, matrix 5, scalar 10.|

**Observation (Ledger entries do not imply additive whole-call totals)** · `obs:nrz:abstract-work-ledger-reconciliation`

The five matrix preparation fields are 295,398, 2,675,740, 5,604, 5,460 and 3,057. Their sum is 2,985,259 against the enclosing boundary 2,990,863. The 5,604 remainder is the miss's lookup prefix: `ReciprocalJacobianCache::get_or_derive` (`bindings/src/readings/reciprocal/jacobian/cache.rs`) authenticates the context header and pays the key-byte lookup before calling `derive`, and the displayed 2,675,740 field is only the derivation's own usage window. The authenticated hit pays the same prefix and returns, so its field is also 5,604. Bindings' export entry is cumulative and overlaps replay, while construction and admission use different ledgers. Scalar's five terms are preflight, pi child, fixed attempted stages, degree-dependent stages and retained edges; they reconcile separately in each format. A migration would need to preserve those scopes and resolve remainders rather than add all table entries into a supposed total. The unenumerated fixture ledger entries have lower bound zero; the complete fixture-entry inventory has lower bound 58 and no asserted upper bound.

**Table (Published figure-ledger rows)** · `tab:nrz:abstract-work-documentary-ledgers`

|Ledger in docs/design/lc-work-charges.md|Data rows|Owner and migration treatment|
|----------------------------------------|---------|-----------------------------|
|Backing-replacement old/new fixtures after (`dec:nrz:lc-work-backing-tariff`)|11|Matrix historical comparison; retain its source-bound observations rather than overwrite them with a new tariff.|
|(`obs:nrz:lc-work-heap-event-ledger`)|9|Matrix heap/native fixture totals and event explanations.|
|(`obs:nrz:lc-work-cleanup-phase-ledger`)|7|Matrix cleanup/residence phases.|
|(`tab:nrz:lc-work-replay-figures`)|6|Shared CAS/bindings replay and lattice documentary figures; a row mentioning both owners counts once.|
|Completed named-table total|33|27 matrix rows and 6 shared CAS/bindings rows; 11 of the 33 are historical.|

**Procedure (Repeat the owning-row inventory)** · `alg:nrz:abstract-work-ledger-count`

For fixture entries, read the named arrays, vectors, tuple fields and `expected` expression above, counting the named Work components only and expanding the explicitly enumerated formats. For documentary rows, count pipe-prefixed data lines under the stated mint up to the following paragraph or head, excluding header and separator; the backing figure table is the one headed Complete call or charged phase, not its preceding seven-row tariff-change table or ten-row backing-route census. The 65 mechanism rows and seven conditional-route rows recorded earlier are a separate charge catalogue, not figure-ledger rows. No other documentary ledger is declared absent: its uncounted rows have lower bound zero, so the repository-wide documentary figure-row total is at least 33. Fixture entries and documentary rows are separate editing inventories and must not be deduplicated into a claimed number of unique mathematical charges.

**Table (Repository-wide pin and ledger lower bounds)** · `tab:nrz:abstract-work-evidence-bounds`

|Crate or corpus|Successful tariff pins|One-below Work controls|Fixture ledger entries|Standing|
|---------------|----------------------|-----------------------|----------------------|--------|
|cas|at least 7|at least 7|at least 37|Exact selected root/cache categories; other categories uncounted.|
|bindings|at least 7|at least 7|at least 6|Exact named inventory/root/spectral categories; other categories uncounted.|
|matrix|at least 6|at least 6|at least 5|Empty general admission plus all five integrated root boundaries; other categories uncounted.|
|scalar|at least 34|34 in the paired-boundary category|at least 10|Paired boundary census complete; unpaired receipt and refusal-prefix assertions not counted.|
|accuracy|0 domain-tariff pins; at least 2 generic pins|at least 0|at least 0|Generic accounting controls remain; no domain amount is defined locally.|
|engine, bench, compute|0 engine-Work tariff pins|0 engine-Work tariff twins|0 engine-Work ledger entries|No local engine-Work tariff; compute byte and timing controls are outside this population.|
|Documentary corpus|not added to fixture pins|not inferred from prose|at least 33 documentary rows|Physical document rows are distinct from source fixture entries.|

**Table (Migration ownership and measured bounds)** · `tab:nrz:abstract-work-migration-owners`

|Owner|Work to evaluate|Measured migration surface|
|-----|----------------|--------------------------|
|cas|Operation entry owners, raw-proof intake, graph/wire helpers, exact-cache discovery, arithmetic and active-phase nesting.|38 classified sites; at least 7 boundary pairs and 37 ledger entries. The source remainder is bounded above by 165,368 authored sites, not classified by that bound.|
|bindings|Original semantic admission, expected-claim construction, physical identity and caller-ledger transfer.|13 classified sites; at least 7 boundary pairs and 6 ledger entries. Source remainder at most 30,840. Generic RootCoverage and specialized LC root remain distinct.|
|matrix|Native admission/publication/disposal, ownership receipts, numerical preparation, invalidation and recovery.|7 classified sites; at least 6 boundary pairs and 5 ledger entries, plus 27 named documentary rows. Source remainder at most 124,463.|
|scalar|Pi refinement, literal intake, numerical kernel schedules and prepared trigonometric selection.|All 33 sites classified; 34 paired boundaries and at least 10 ledger entries. Caller transfer sites belong to matrix or other callers, not another scalar debit.|
|accuracy|Attempt reservation, caller-defined units and recovery state transitions.|Zero local amount choices; at least two generic boundary pins need preservation, not numerical recalibration.|
|engine, bench, compute|Facade exposure and observation/report meanings.|Zero local engine-Work sites; byte accounting and NoEngineWork receipts remain distinct from abstract Work.|
|Shared documentary ledgers|Reconcile the same source observations in their rendered owners.|Six named replay rows span CAS/bindings; retain historical-source figures and update only claims about the adopted current tariff.|

**Caveat (What the bounds can and cannot price)** · `cav:nrz:abstract-work-migration-bound-use`

The classified sites and named fixtures measure concrete editing and review obligations. The lexical ceilings are deliberately too loose to estimate engineering time or promise a full migration size; the pin and ledger bounds have no finite upper estimate here. A prospective pilot can use its complete named evidence while the wider migration remains bounded rather than fully enumerated. Shared helpers, caller transfers and phase suppression make site counts nonadditive as effort: changing one owner can replace many internal debits, but every affected caller boundary and ledger still needs reconciliation. No claim that all 91 classified sites necessarily change follows; two already use request measures and the adopting owner may keep compatible constants.

**Proposal (Stage by complete public owners)** · `proposal:nrz:abstract-work-order`

The native, root, cache order is adopted in (`dec:nrz:backlog-work-observation-order`), with the native design complete and later pilot questions explicitly retained. First decide mathematical measures, raw-input admission and envelope policy with the completed categories and explicit remainder bounds attached; tighten the affected owner's inventory before implementing that owner. Next pilot one complete native admission and one specialized root construction/replay boundary, then exact-cache discovery with their shared pin dependencies serialized. Preserve ordinary shared-helper tariffs outside each adopted owner. Extend to bindings and numerical/recovery callers only with their complete composition and failure evidence. Finally reconcile repository-wide public documentation and aggregate fixtures. Each implementing change would carry its actual-parent old/new figures under (`rule:nrz:reviewed-figure-changes`); a later aggregate refresh cannot substitute for a coherent individual change.

**Observation (Conflicts with developing routes)** · `obs:nrz:abstract-work-conflicts`

The current conditional sine/cosine routes add record, copied-byte, edge and attempted-degree tariffs after the historical charge census. General native admission, cover preparation and qualified uses also extend the native lifecycle. The checked numerical-input-map design at this source introduces further preparation and retained-graph ownership questions without establishing every waveform execution path. These areas overlap Budget/encoding helpers, root/substitution fixtures, scalar-pi transfers and matrix admission/publication figures even when their files differ. A migration would need to rebase its counted inventory on each landed implementation rather than assigning a tariff to an absent route or treating proposed work as measured. Exact-cache discovery is also being restructured around ordered probe receipts and candidate eligibility; the cache pilot must be re-read against that landed lookup.

**Proposal (Allow a prospective rule before full migration)** · `proposal:nrz:abstract-work-new-routes`

Adopted with the cheaper-to-implement refinement by (`rule:nrz:new-route-work-choice`). A new public route chooses abstract or existing request-derived Work while remaining bounded and metered, with its classification, tariff and finite envelope visible to review under (`dec:nrz:work-observation-choice-record`). Shared helpers, paid legacy children and mixed totals follow (`dec:nrz:work-observation-composition`); a new route never suppresses a legacy child. The prospective choice applies from adoption while implementation of the designated pilots and existing-route migration proceed continuously in parallel with LC closing under (`dec:nrz:backlog-work-observation-order`).

**Open Question (Decisions and evidence required before design)** · `open:nrz:abstract-work-design-boundary`

The shared policy and native operation identity, measures, checked tariff, versioning, intake, finite envelope, retained safeguards and refusal behavior are settled in (`spec:nrz:work-observation-design`). Root/cache identity, hit/miss policy, proof sharing and scalar-size details remain their later design questions under (`dec:nrz:work-observation-later-pilots`). Before authorizing a complete migration it would need to replace the wide source bounds and one-sided evidence bounds with the affected per-crate/per-kind sites, literal and dynamically measured boundaries, and owning-ledger entries. The counted and bounded inventory is sufficient to expose the scale of the unresolved audit, not to establish that a repository-wide migration is worthwhile.
