# Approved FP32 MMA model validation

The shared target model implements the approved FP32-accumulator MMA envelope ([A100 FP32 MMA envelope](../../A100_FP32_MMA_NUMERICAL_ENVELOPE_PROPOSAL.md)).
Its parameters support other GPU instances with explicit native conformance premises.
The A100 instance uses the approved dimension, denominator, underflow noise, and allowance count.
The original caller contract and default FP16 output policy are unchanged.
Native MMA pass registration and complete program refinement remain further work.

Universal theorems establish that the production guard and output checker equal the approved review definitions.
Fourteen new finite examples check boundary and exceptional cases.
The existing FP16 MMA profile reuses a generic budget-composition law with the same statement and constants.
Both sealed compiler backends are rebuilt with the new source identity.
The full audit closes 9,526 strict declarations with zero axioms, including 40 new declarations.
All 410 numerical dependency sets are unchanged.
Four formal modules pass 58 finite examples, including the eight original review examples.
The three universal review-equivalence laws also pass.
The diagnostic suites pass 24 model tests and 14 existing numerical-contract tests.
Fourteen public API tests and 199 local tests pass.

One API test initially lacked `ocamlc` on PATH.
It passed when rerun with the pinned toolchain PATH.
The initial log and the environment rerun log retain both outcomes.

The native probe passes 68,736 scalar outputs across 537 accepted tiles.
It checks 2,816 exact fragment-layout outputs and rejects seven unsupported tiles before execution.
SASS inspection confirms actual FP32 MMA instructions.
The worst observed error uses about 16.4 percent of the allowed bound.
This finite evidence retains the explicit universal hardware-conformance premise.

The [complete record](validation.json), [native probe](native-probe.json), and saved logs bind the source and toolchain to these results.
No kernel latency is claimed at this model-only checkpoint.
The retained AWQ comparison remains 36.812 us against matched Marlin at 12.288 us from the previous study.
