# Single-pass TF32 GEMM with a general scalar epilogue

`contraction.tf32_mma_gemm_epilogue/v1` accepts `[grid]` (1 to 65535), with empty sites and strings, as
`contraction.tf32_mma_gemm` does. Use the `a100-tf32-mma/v1` policy and request `contract-facts` native emission.

## Accepted source

The single-TF32 GEMM of `contraction.tf32_mma_gemm` (row-major A, possibly batched; row-major or transposed B;
`ar = rna(a)`, `br = rna(b)`, `acc = fma(ar, br, acc)` from `+0`, k ascending) with a straight-line epilogue between
the fold and the single store ([Tf32MmaGemmEpilogueRecipe.v](../../analyses/split_tf32/Tf32MmaGemmEpilogueRecipe.v)):

```
dot = for k < kact iter_args(acc = +0.0) { ... }
E                                   (the epilogue)
cidx = cbase + c; C[cidx] = value
```

The epilogue language and its check are those of `contraction.ordered_fp32_tiles_epilogue`
([GemmEpilogueTemplate.v](../../analyses/ordered_gemm/GemmEpilogueTemplate.v)): strict Binary32 `arith.addf`,
`subf`, `mulf`, `divf` (nearest even), `math.fma`, `arith.cmpf` and `arith.select` over `dot`, earlier results and
Binary32 root literals, and loads of read-only FP32 caller views (separated from C) at the column `c`, the row `r`,
or an output index `cbase + c`. The stored value is the last result of `E`. `te_source_checkb` is
`ge_source_checkb` with the single-TF32 body in place of the exact FP32 bodies; the check of the *projection* (the
source with `E` removed, storing `dot`) is the ordered GEMM template check.

The pass refuses what `contraction.tf32_mma_gemm` refuses (a transposed A, fewer than 128 rows or columns, K above
16384, batches that are not multiples of 128 rows, a malformed request, another body) and a source without an epilogue
(that source belongs to `contraction.tf32_mma_gemm`).

## Native kernel

The persistent kernel of Tf32MmaGemmPrinter.v, whose file is unchanged, with its two
output stores replaced (Tf32MmaGemmEpiloguePrinter.v):

- tensor-core path: every owned output of the thread is prepared first (row, column, output index and the epilogue on
  its accumulator), then the epilogue words are stored with the pair and single stores of the plain kernel. Every
  index a prepared epilogue reads lies inside the checked extent of its view for any output of a staged tile (a column
  below `N`, a row below the row capacity, an output index below `CAP * N`), so the loads need no guard, and the loads
  of a column are shared by the outputs of that column;
- exact fallback: the declared chain, then the epilogue, then the store.
- guard-free kernel (tf32-input-precondition): the windows feed the lean words `w + 0x1000` of the plain guard-free
  kernel instead of `(w + 0x1000) & 0xffffe000` (`a100_mma_tf32_operand_bits_conformance`, the transfer
  `tm_printed_chain_transfer_in_range`). The full mask cost 32 instructions per 64 `mma.sync` and about 0.07 ms at
  1024×8192×8192; the guarded kernel keeps it.

Each view must hold the extent its loads need (`ge_view_extents`). MLIR and backend correspondence use the repository's
native printer boundary. In a strict session the stage stays the exact scalar mapping.

## Proof

- The pass is the proved output-fold mapping: complete-memory refinement (`tf32_mma_gemm_epilogue_complete_memory`).
- `te_source_checkb_sound` gives the facts of [GemmEpilogueEvent.v](../../analyses/ordered_gemm/GemmEpilogueEvent.v),
  which are arithmetic-generic; `ge_source_kernel_bytes` then gives the source run: at every active output the
  epilogue word `ge_word` of the declared chain.
- [Tf32MmaGemmEpilogueNativeRefinement.v](../../numerics/output/Tf32MmaGemmEpilogueNativeRefinement.v):
  `source_api_tf32_mma_gemm_epilogue_refinement` (and `_views`, `_views_at` for every admissible profile). For every
  caller accepted by the original contract, the source writes the epilogue word of the chain and nothing else; the
  machine of [spec/machine/Tf32MmaGemm.v](../../spec/machine/Tf32MmaGemm.v), unchanged, has a finished run; every
  maximal run is finished and logs one word per active output, the chain or within `tm_output_budget` of it, and
  publishing the log through the epilogue (`ge_publish_log`) gives the epilogue's word of that logged word.
- The device premises `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds` are hypotheses.

## Evidence

[kernelbench_tf32_mma_gemm](../../../bench/kernelbench/l1/gemm/tf32_mma_gemm/README.md#fused-epilogue).

## GroupNorm moment partials (`[grid, W]`)

The request `[grid, W]` (W in 16, 32, 64; no sites or strings) admits a two-nest source
([Tf32MmaGemmPartialsRecipe.v](../../analyses/split_tf32/Tf32MmaGemmPartialsRecipe.v)): the GEMM epilogue nest above
(checked by `te_source_recipe` on the root without the second nest), then a second nest over the stored words that
computes, for every active row `r` and group `g < G = N/W`, the shifted moments of
[Tf32MmaGemmPartials.v](../../spec/machine/Tf32MmaGemmPartials.v) (`tgp_moments`) into `P[2*(r*G + g)]` and the next
word. The second nest is matched structurally against its template over its own fresh identifiers; its constants
(2G, G, W, W/8, 8, 2, the lane offsets 0, 2, 4, 6, N and +0.0) sit at the head of its outer loop. The generator is
`Tf32PartialsShape` in [epilogue_workload.py](../../../bench/kernelbench/l1/gemm/tf32_mma_gemm/epilogue_workload.py).

P must be a Binary32 caller view at its own position (not A, B, C or an epilogue view), and the contract must separate
it from every other pointer argument (`native_argument_noaliasb`), so P is disjoint from C, A, B and every view the
epilogue reads. No output-fold mapping admits the second nest, so the step keeps the serial source (complete-memory
refinement by reflexivity). In an `a100-tf32-mma/v1` session whose premises cover A and B (power at most 54), native
emission prints the guard-free epilogue kernel with the partials from registers
(Tf32MmaGemmPartialsPrinter.v,
Tf32MmaGemmPartialsSelection.v) at `grid` blocks of 128 threads; the
plan also requires N a multiple of 128 and P holding two words per (row, group) of the row capacity. Without the plan
the request is refused in that session. Every `[grid]` request is decided as before.

Status: the selection and the printer are in place; the refinement of the native partials (P = `tgp_row_group_moments`
over the published C, C as the guard-free epilogue machine) and the multi-output pipeline stage are not yet proved.
