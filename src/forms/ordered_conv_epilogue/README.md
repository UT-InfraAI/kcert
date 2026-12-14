# Ordered FP32 convolution with a scalar epilogue

`contraction.ordered_fp32_conv_epilogue/v1` accepts the seven integers
`[BM, BN, BK, WM, WN, LM, blocks]`, with empty sites and strings. Use the exact
policy and request `contract-facts` native emission.

The source has the strict ordered 2D or 3D convolution fold and one output
store. Its tail adds the bias word of channel `r % OC`, then matches one of
four ordered FP32 recipes.

- Divide by a positive finite literal, compare the scaled result with `+0`
  using `ogt`, and select the scaled result or its product with a positive
  finite slope literal.
- Apply ReLU, add 3, multiply by the Binary32 reciprocal of 6 (`0x3e2aaaab`),
  clamp to `[0,1]`, then multiply by the ReLU result.
- Add 3 to the biased result, clamp to `[0,6]`, multiply by the biased result,
  multiply by the reciprocal of 6, then apply ReLU.
- Subtract two positive finite literals in order, giving `v`. Then compute the
  guarded rational Mish `v * (e*e + e*2) / ((e*e + e*2) + 2)`. Here `e` is the
  declared `fp32-exp-approx/v1` exponential of `v`, clamped above at 20 (`ogt`
  selects 20). Words above 20 pass through as `v`.

The two HardSwish recipes use ordered comparisons, with ReLU selecting `+0`
when its input is at most `+0`. They check the exact literal words and each
use of the intermediate results. Each arithmetic operation rounds separately
to nearest even. The source checker and native printer use the same fixed
HardSwish and Mish graphs. The Mish recipe checks the words of 20 and 2 and the
declared exponential profile. Its printer emits the native printer's fixed
`fp32-exp-approx/v1` expansion in the same always-taken `scf.if` and auxiliary
namespace that the normalized printer uses for a declared `math.exp`. [Source recipe](../../analyses/ordered_conv/ConvEpilogueRecipe.v)

The bias view is a rank-one, unit-stride caller parameter with at least `OC`
words. The contract declares it read-only and requires initialized channel
words. The output must be separated from every input view. Selection
matches the full mapped source reference against its immutable origin and uses
the existing ordered tile geometry, launch and view extent checks. The proved
emitter loads each row's bias inside the active-row guard and applies the
epilogue in the final column guard; a handle it does not cover (the Mish
epilogue among them) is refused, since the legacy printer was deleted.
[Native selection](ConvEpiloguePlan.v), [proved emitter](../../core/OrderedTileConvEpilogueSyncEmission.v)

The pass uses the proved independent output-fold mapping for complete memory
refinement. The source event proof reuses the ordered dot execution, evaluates
the checked tail on the resulting word, and applies the shared indexed store
lemma. The declared exponential is evaluated through its software semantics.
The publication proof reuses the finished ordered tile run and shows
that the epilogue preserves the active output indices and their uniqueness.
Generated MLIR and PTX use the repository's native printer and backend
correspondence boundary. [Pass](Extension.v) · [Source event](../../analyses/ordered_conv/ConvEpilogueSource.v) ·
[Publication](../../analyses/ordered_conv/ConvEpiloguePublication.v)

The regression runner compares historical ordered convolution, LeakyReLU and
HardSwish emission bytes against an independently built base compiler. Level 2
#71 exercises literal division by `2.0` and LeakyReLU slope `0x3C23D70A`.
Level 2 #57 and #69 exercise the two HardSwish recipes. Level 2 #87 exercises
the Mish recipe with subtractions of `0.5` and `0.2`.
Regression runner ·
[Level 2 #71](../../../bench/kernelbench/l2/l2_71/README.md) ·
[Level 2 #57 and #69](../../../bench/kernelbench/l2/l2_57_69/README.md) ·
[Level 2 #87](../../../bench/kernelbench/l2/l2_25_87/README.md)
