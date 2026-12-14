# The row-run TF32 convolution with a general scalar epilogue

`contraction.tf32_row_conv_epilogue/v1` accepts `[grid]` (1 to 65535), with empty sites and strings, as
`contraction.tf32_mma` does for the convolution template. Use the `a100-tf32-mma/v1` policy, a v2 contract whose
value premises cover the input and the weight (as the plain row-run stage needs), and request `contract-facts` native
emission.

## Accepted source

The bias-free generalized TF32 convolution of [Tf32ConvTemplate.v](../../analyses/tf32conv/Tf32ConvTemplate.v) with a
straight-line epilogue between the fold and the single store
([Tf32ConvEpilogueTemplate.v](../../analyses/tf32conv/Tf32ConvEpilogueTemplate.v)):

```
sum = for t < TERMS iter_args(acc = +0.0) { ... }
E                                   (the epilogue)
outidx = obase + p; output[outidx] = value
```

The epilogue language is that of [ScalarEpilogue.v](../../analyses/epilogue/ScalarEpilogue.v), shared with the phase
and GEMM epilogues: strict Binary32 `arith.addf`, `subf`, `mulf`, `divf` (nearest even), `math.fma`, `arith.cmpf` and
`arith.select` over `sum`, earlier results and Binary32 root literals, and loads of read-only FP32 caller views
(separated from the output) at the position `p`, the row `r`, the channel `r mod OC` of the row prefix, or an output
index `obase + p`; and the declared software unary words (`math.exp` with `fp32-exp-approx/v1` or
`fp32-exp-software/v2`, `math.log` with `fp32-log-approx/v1`, `math.log1p` with `fp32-log1p-approx/v1`, `math.erf`
with `fp32-erf-approx/v1`); and the declared hardware words `math.exp` with `fp32-exp-hw/v1` and `arith.divf` with
`fp32-div-hw/v1`. The stored value is the last result of `E`. The check includes the convolution template check of the
*projection* (the source with `E` removed, storing `sum`), which must be bias-free: a bias is an epilogue load and
addition.

## Native kernel

The guard-free row-run kernel of Tf32RowConvPrinter.v, rectangle tiles, selected as
for the plain stage: the row-run class, the original's checked recipe, and value premises that discharge the operand
guard (`tge_premises_dischargeb`). The printer now takes an optional store hook (`tr_hook`); without one it prints
the hook-free body character for character (`tr_native_body_with_none`). With the hook of
Tf32RowConvEpiloguePrinter.v, every word the kernel publishes is prepared
before its guard (the guarded row, position and output index, the channel, the root literals and the epilogue on the
word), and the guarded store publishes the epilogue words: one vector store per lane on the aligned path, a single
store otherwise. Every loaded view must hold the extent its loads need. The epilogue text is parameterized by the
kernel's value names (`kname`), so the same printer serves any convolution kernel whose printer exposes its
accumulator store, the wgmma convolution stage included. A declared software word prints as its profile's expansion,
the text every other stage using the word prints (`tre_software_text_normalized`), inside an `scf.if` on the
function's software flag. MLIR and backend correspondence use the repository's native printer boundary.

The direct NCHW printer also accepts the unpadded 8→64 direct-store class and padded unit-stride 3×3
convolutions whose normal geometry has one output row per tile. The latter use the normal static or
opt-in shared-memory geometry and its runtime pointer-alignment checks. Each staged epilogue view must
be indexed by channel. The printer loads each such operand once per accumulator row, computes the
source's scalar epilogue on each word, then stages the resulting pair. Inactive rows read channel zero. The direct-store copy for
unaligned pointers computes the same words inside its active-output guard. The existing refinement
applies to the selected geometry. `tre_staged_pair_channel` relates both words of a staged pair to
the PTX D registers and the caller's channel index. Staging, MLIR and backend correspondence use
the existing native printer boundary.

The one-row kernel rounds the convolution operands in registers. Its public stage contract requires
finite magnitude below the admitted power and no subnormals on the input and weight words read by
the launch. Standalone VGG16 s2, s5 and s7 stages expose those views and the original bias to the caller. A full-model use must establish the same
operand facts on the activations written by earlier stages. The current public exporter derives
value clauses for public operands and their subviews. [Caller and partial-row tests](../../../test/session/test_tf32_staged_epilogue.py)

## Proof

- The pass is the proved output-fold mapping: complete-memory refinement (`tf32_row_conv_epilogue_complete_memory`).
- [Tf32ConvEpilogueEvent.v](../../analyses/tf32conv/Tf32ConvEpilogueEvent.v) proves one source event (the fold, the
  epilogue through `ep_tail_agree`, and the store of `ep_word`), and
  [Tf32ConvEpilogueKernel.v](../../analyses/tf32conv/Tf32ConvEpilogueKernel.v) the whole source run
  (`tge_source_kernel_bytes`).
- [Tf32RowConvEpilogueRefinement.v](../../numerics/output/Tf32RowConvEpilogueRefinement.v):
  `source_api_tf32_row_conv_epilogue_refinement_views_at` (and the A100 instance by conversion). For every caller the
  original contract accepts, the source writes at every active output the epilogue's word of the TF32 source chain and
  nothing else; the generalized convolution machine on the row-run tiles has a finished run; every maximal run is
  finished and logs, for every output, a word within `tg_output_budget_at` of the chain. The device premises
  (`mma_tf32_numerical_conformance`, `mma_tf32_native_responds_at`) are hypotheses, never axioms; no new hardware
  premise is introduced.
- [Tf32PipelineStage.v](../../numerics/output/Tf32PipelineStage.v): in a mixed pipeline the stage is the premised
  policy's last branch (`tre_pipeline_plan`, relation `tf32-row-conv-epilogue-output-budget/v1`). `tre_mixed_stage_sound`
  and `_at`: when the premises hold on the memory the stage reads, there are words, each within the budget of its chain,
  whose epilogue the stage writes, while the source writes the epilogue of the chain. The guard-free run is the
  machine's run under the premises (`tg_run_discharged`), as for `tr`. `source_mixed_pipeline_bound_check_sound`, its
  profile form and `_h100` cover the branch.

The relation is the composition of the unfused pipeline's: the row-run stage within `tg_output_budget`, then the exact
epilogue. A certificate proved for the unfused pipeline (L2 #1 and #31,
ChainPolicy.v) therefore bounds the fused output too.

### Declared software words

A declared software word is a fixed graph of strict FP32 operations that the IR evaluates exactly
([FloatingSoftware.v](../../spec/ir/FloatingSoftware.v)), so `ep_word` remains a function of the epilogue's inputs and
the relation keeps its statement and its name: the stage writes the epilogue word, software words included, of words
within the budget of the chain. Each word's distance to the real function it approximates is its declared
per-operation contract (`declared_software_scalar_contract`: `fp32-exp-approx/v1` relative 2^-20 plus 2^-125,
`fp32-log1p-approx/v1` relative 2^-20, `fp32-erf-approx/v1` relative 2^-22 plus its additive term), proved for every
finite operand (`declared_software_scalar_contract_sound`, spec/numerics/FloatingSoftwareContract.v): no premise.
[ScalarEpilogueSoftware.v](../../analyses/epilogue/ScalarEpilogueSoftware.v) states it along the epilogue's run
(`ep_run_software_contract`), and the stage declaration lists the profiles (`epilogue_software`). Carrying the
per-operation envelopes through a chain is the problem's chain policy: L2 #4's `l2ac4_original` and #52's
`l2cn52_activation_error`, proved for the unfused activation stages whose instructions the fused epilogues repeat.

### Declared hardware words

`fp32-exp-hw/v1` (`mul.rn` by log2 e, then `ex2.approx.f32`) and `fp32-div-hw/v1` (`rcp.approx.f32`, then `mul.rn`)
are evaluated by the source with the hardware model of its memory configuration (`config_hardware`, through `ep_eval`
in [ScalarEpilogueWord.v](../../analyses/epilogue/ScalarEpilogueWord.v)), so the relation and the stage theorems keep
their statements and state no hardware hypothesis. They print as the normalized printer's lines
(`tre_hardware_text_normalized`). Their distance to `exp` and `/` rests on the hypothesis `fp32_hardware_documented`
(the documented PTX result sets), stated only by their per-operation contracts
([ScalarEpilogueHardware.v](../../analyses/epilogue/ScalarEpilogueHardware.v)) and the chains that use them (#47's
`l47_mish_local`, #4's `l2ac4hw_chain`). The stage declaration lists the profiles (`epilogue_hardware`) and names the
hypothesis (`hardware_hypothesis`) only when the epilogue has a hardware word.

## Evidence

study/compiler_requests/h100-l2-conv-epilogue;
declared software words:
study/compiler_requests/h100-l2-epilogue-transcendental;
declared hardware words:
study/compiler_requests/h100-l2-epilogue-hw-exp.
