# TF32 phase convolution with a general scalar epilogue

`contraction.tf32_phase_epilogue/v1` accepts `[grid]`, with empty sites and
strings, as `contraction.tf32_mma` does for the phase template. Use the
`a100-tf32-mma/v1` policy and request `contract-facts` native emission.

## Accepted source

The source is the TF32 strided transposed convolution of
[Tf32PhaseTemplate.v](../../analyses/tf32phase/Tf32PhaseTemplate.v) with a
straight-line epilogue between the fold and the single store
([Tf32PhaseEpilogueTemplate.v](../../analyses/tf32phase/Tf32PhaseEpilogueTemplate.v)):

```
sum = for t < TERMS iter_args(acc = +0.0) { ... }
E                                   (the epilogue)
outidx = obase + p; output[outidx] = value
```

The epilogue language is the one of the ordered GEMM epilogue
([ScalarEpilogue.v](../../analyses/epilogue/ScalarEpilogue.v)): strict Binary32
`arith.addf`, `subf`, `mulf`, `divf` (nearest even), `math.fma`, `arith.cmpf` and
`arith.select` over `sum`, earlier results and Binary32 root literals, and loads
of FP32 caller views at the position `p`, the row `r`, the channel `r mod OC`
of the row prefix, or an output index `obase + p` computed in `E`. Loaded views
are read-only caller views separated from the output. The stored value is the
last result of `E`.

The check includes the phase template check of the *projection*: the same source
with the epilogue removed and `sum` stored. The phase ids name the output index
after the tail's last instruction ([tqe_propose]).

## Native kernel

The persistent phase kernel of Tf32PhaseConvPrinter.v
is unchanged up to its two output stores (tensor-core path and exact fallback).
Through the store hook, each output prints, before its guard, the source's
epilogue on its word with indices guarded to `0` when the output is inactive,
and under the guard the store of the epilogue's word
(Tf32PhaseEpiloguePrinter.v). The loads
of a thread's outputs are thereby independent of its earlier stores. Every
loaded view must hold the extent its loads need and at least one word. MLIR and
backend correspondence use the repository's native printer boundary.

## Proof

- The pass is the proved output-fold mapping: complete-memory refinement
  (`tf32_phase_epilogue_complete_memory`).
- [ScalarEpilogueWord.v](../../analyses/epilogue/ScalarEpilogueWord.v) defines the
  epilogue word `ep_word` with the IR's own instruction semantics;
  [ScalarEpilogueSource.v](../../analyses/epilogue/ScalarEpilogueSource.v) proves
  that the source's runtime bindings agree with it at every step.
- [Tf32PhaseEpilogueEvent.v](../../analyses/tf32phase/Tf32PhaseEpilogueEvent.v)
  proves one source event (the fold, the epilogue and the store of its word), and
  [Tf32PhaseEpilogueKernel.v](../../analyses/tf32phase/Tf32PhaseEpilogueKernel.v)
  the whole source run over the caller's initial words (`tqe_source_kernel_bytes`).
- [Tf32PhaseEpilogueNativeRefinement.v](../../numerics/output/Tf32PhaseEpilogueNativeRefinement.v):
  `source_api_tf32_phase_epilogue_refinement_views`. For every caller accepted by
  the original contract, the source writes at every active output the epilogue's
  word of the TF32 source chain and nothing else; the phase machine has a finished
  run; and every maximal run is finished and logs, for every output, a word within
  `tq_output_budget` of the chain. Under the device premises
  `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds`
  (hypotheses, never axioms).
- [Tf32PipelineStage.v](../../numerics/output/Tf32PipelineStage.v): in a mixed
  pipeline the stage (`tqe_pipeline_plan`, relation
  `tf32-phase-epilogue-output-budget/v1`) publishes the epilogue of the machine's
  words; `tqe_mixed_stage_sound` relates it to the source: there are words, each
  within `tq_output_budget` of its chain, whose epilogue the stage writes, while
  the source writes the epilogue of the chain. `source_mixed_pipeline_bound_check_sound`
  covers the new branch.

The stage relation is the composition of the unfused pipeline's: a TF32 phase
stage within `tq_output_budget`, then the exact epilogue. A certificate proved for
the unfused pipeline (for #26, ChainPolicy.v)
therefore bounds the fused output too.

## Validation

check_tf32_phase_epilogue_api.py
builds the fused and the unfused phase kernels for the epilogues of Level 2 #2,
#20, #26 and #100 on two small shapes and two grids, and checks at full, one
batch plus one row, and zero activity that every active fused word equals, bit
for bit, the epilogue applied to the unfused kernel's word, and that inactive
words, inputs and guards are unchanged.

## Performance

Level 2 #26 (`ConvTranspose3d` 32→64, 16³ → 32³, batch 128, then `+ bias`, `+ add`, `x * hardswish(x)`) on an
A100 80GB PCIe: the fused kernel takes 4.68 ms against 5.16 ms for the staged phase kernel plus the separate
epilogue, and the complete operator becomes a win over `torch.compile` (1.05× on CUDA graphs, 1.12× on device
events; [kernelbench_l2_tconv](../../../bench/kernelbench/l2/l2_tconv/README.md#26-with-the-epilogue-fused-into-the-phase-kernel)).
The preparation of a whole store pass before its guarded stores matters: with each output's epilogue under its
own guard the same kernel takes 8.5 ms, because every epilogue load sits alone in its basic block.
