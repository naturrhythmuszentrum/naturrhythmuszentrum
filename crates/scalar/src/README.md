<!-- SPDX-License-Identifier: CC0-1.0 -->

# Scalar src evidence · `guide:scalar:src-evidence`

**Rule (Sealed format identities)** · `rule:scalar:format-identities`

A sealed scalar implementation identifies its own primitive representation; widening, narrowing and arithmetic-context admission must retain that distinction rather than accepting a caller-selected tag.

**Rule (Exact finite identities)** · `rule:scalar:finite-identities`

The scalar and finite wrappers preserve canonical positive zero as the additive identity and exact unity as the multiplicative identity; only proved identities authorize the arithmetic shortcuts that retain singleton enclosures.

## Unit test matrix · `tab:scalar:unit-test-matrix`

**Table (Unit test matrix)**

|Test|Area|Claim|
|----|----|-----|
|(`test:unit:environment-admission-refuses`)|scalar|Private admission cannot bypass either target or environment refusal.|
|(`test:unit:dyadic-power-admission`)|scalar|Exact reduction and isolated refusals precede the validated one shortcut.|
|(`test:unit:dyadic-power-inventory`)|scalar|Each independent inclusive inventory is enforced, even for exact one.|
|(`test:unit:prepared-exp-validation-order`)|scalar|Operand checks keep their typed order, including zero and subnormal nominal interiors.|
|(`test:unit:prepared-exp-basis-readings`)|scalar|Structural admission alone does not establish monotonicity or finite nominal exports.|
|(`test:unit:prepared-exp-competing-failures`)|scalar|Basis inversion takes precedence over a competing nonfinite composition.|
|(`test:unit:prepared-exp-final-target`)|scalar|Final target checks apply to exp's addition, independently of auxiliary bits. A conditional degree-one program is enough to expose addition spacing: near one the checked addition has nonzero width even when expm1 is tiny.|
|(`test:unit:prepared-expm1-program-admission`)|scalar|Structural admission, coefficient capacity and environment checks precede any zero result.|
|(`test:unit:phase-chart-f32`)|scalar|Two reductions, chart shifts, exact axes and rectangle corners in binary32.|
|(`test:unit:phase-chart-f64`)|scalar|Two reductions, chart shifts, exact axes and rectangle corners in binary64.|
|(`test:unit:prepared-sigmoid-admission`)|scalar|Original admission precedes transformation and exact zero; correspondence binds the domain and policy.|
|(`test:unit:prepared-sigmoid-basis-failure`)|scalar|Basis validation preserves its cause and actual transformed numerical request.|
|(`test:unit:prepared-sigmoid-positive-denominator`)|scalar|Conditional malformed images require a nonnegative exponential and a strictly positive denominator.|
|(`test:unit:sincos-conditional-allocation-selection`)|scalar|Full native width selection retains one schedule and charges failed attempts.|
|(`test:unit:sincos-allocation-strata-targets`)|scalar|One frozen degree covers every admitted stratum and the two distinct targets.|
|(`test:unit:sincos-full-width-refuses-tail-fit`)|scalar|Analytic tails can fit while the complete pointwise native width cannot.|
|(`test:unit:sincos-allocation-adjacent-quadrants`)|scalar|A frozen schedule preserves both adjacent quadrant alternatives at the boundary.|
|(`test:unit:sincos-guarded-both-formats`)|scalar|Both formats enclose their ordinary finite point references on the guarded stratum.|
|(`test:unit:sincos-refusal-boundaries`)|scalar|Structural, range and target failures remain distinct from zero's exact result.|
|(`test:unit:sincos-critical-native-guards`)|scalar|Native critical-row inclusion, exclusion, ambiguity and face ownership in both formats.|
|(`test:unit:prepared-tanh-admission`)|scalar|Original magnitude and nominal inclusion precede scaling and zero; the transformed request is bound exactly.|
|(`test:unit:prepared-tanh-basis-failure`)|scalar|Conditional basis reading failures preserve their actual request and cause.|
|(`test:unit:prepared-tanh-range-denominator`)|scalar|A conditional range crossing zero keeps its negative part; rounded denominator admission precedes division.|
