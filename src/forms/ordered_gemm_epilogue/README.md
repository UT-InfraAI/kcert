# Ordered FP32 GEMM with a general scalar epilogue

`contraction.ordered_fp32_tiles_epilogue/v1` accepts the seven integers
`[BM, BN, BK, WM, WN, LM, blocks]`, with empty sites and strings, as
`contraction.ordered_fp32_tiles` does. Use the exact policy and request
`contract-facts` native emission.

## Accepted source

The source is the ordered FP32 GEMM of
[GemmSourceTemplate.v](../../analyses/ordered_gemm/GemmSourceTemplate.v) with an
FMA or strict multiply/add body and no mask, with a straight-line epilogue
between the fold and the single store
([GemmEpilogueTemplate.v](../../analyses/ordered_gemm/GemmEpilogueTemplate.v)):

```
dot = for k < kact iter_args(acc = +0.0) { ... }
E                                   (the epilogue)
cidx = cbase + c; C[cidx] = value
```

Each instruction of `E` is one of:

- a strict Binary32 `arith.addf`, `subf`, `mulf` or `divf` (nearest even),
  `math.fma`, `arith.cmpf` or `arith.select`;
- a load of an FP32 caller view at the column `c`, the row `r`, or an output
  index `cbase + c` computed earlier in `E`;
- such an output index.

Floating operands are `dot`, earlier floating results, or Binary32 root
literals; a select's condition is an earlier comparison. The stored value is
the last result of `E`. Loaded views are FP32 caller views separated from `C`.
Bias by column, per-row scales, residual inputs, ReLU and clamps written with
the admitted `ogt`, `ole` and `uno` predicates, scaling and division all fit;
there is no per-activation recipe.

The check includes the ordered GEMM template check of the *projection*: the
same source with the epilogue removed and the fold result stored. Root literals
must differ from the row, column and fold-result identities, and the
epilogue's results must be distinct from every identity the GEMM checks.

## Native kernel

The tiled kernel of OrderedTileGemmPrinter.v
is unchanged up to the guarded store. Each output prints the source's own
epilogue instructions on its accumulator with names of its own, root literals
once, and loads at the store's own row, column and index
(OrderedGemmEpiloguePrinter.v).
MLIR and backend correspondence use the repository's native printer boundary.

## Proof

- The pass is the proved output-fold mapping: complete-memory refinement
  (`ordered_gemm_epilogue_complete_memory`).
- [GemmEpilogueWord.v](../../analyses/ordered_gemm/GemmEpilogueWord.v) defines
  the published word `ge_word` by evaluating the epilogue with the IR's own
  instruction semantics (`eval_floating_payload`), and proves that a finished
  tiled run publishes, at every active output, the epilogue's word of its chain
  (`ge_finished_publication_exact`, `ge_epilogue_publication`).
- [GemmEpilogueSource.v](../../analyses/ordered_gemm/GemmEpilogueSource.v)
  proves, for every checked epilogue, that the source's runtime bindings agree
  with `ge_word`'s at every step (`ge_tail_agree`).
- [GemmEpilogueEvent.v](../../analyses/ordered_gemm/GemmEpilogueEvent.v) proves
  one source event: the fold, the epilogue and the store of its word
  (`ge_event_store`).
  [GemmEpilogueKernel.v](../../analyses/ordered_gemm/GemmEpilogueKernel.v) lifts
  it to the whole source run over the caller's initial words
  (`ge_source_kernel_bytes`).
- [OrderedGemmEpilogueRefinement.v](../../core/OrderedGemmEpilogueRefinement.v)
  composes them: `source_api_ordered_gemm_epilogue_refinement`. For every caller
  accepted by the original contract, the source writes the epilogue's word of the
  ordered chain at every active output and nothing else; the tiled machine has a
  finished run; and every maximal run, publishing through the same epilogue,
  publishes exactly the source's word. It is closed under the global context; no
  device premise is involved.

## Validation

check_ordered_gemm_epilogue_api.py
builds bias and ReLU, bias/scale/residual and clamp/divide epilogues on two
shapes and both bodies, and compares every caller byte of the native kernel
with the extracted model of the serial source, at full, partial and zero
activity, three value families and pointer residue 4.

## Performance

At Level 2 GEMM sizes (K = 8192) the separate epilogue stage costs under 0.5%;
fusion pays off when the output is large relative to the contraction. On an
A100 80GB PCIe, CUDA-graph medians of GEMM, bias and ReLU, fused versus
unfused, both bitwise equal:

| M × N × K | Unfused | Fused | Gain |
|---|---:|---:|---:|
| 1024 × 8192 × 8192 | 7.936 ms | 7.901 ms | 0.4% |
| 4096 × 4096 × 256 | 0.599 ms | 0.535 ms | 11% |
| 16384 × 4096 × 64 | 0.889 ms | 0.631 ms | 29% |
| 16 × 1024 × 384 | 0.031 ms | 0.031 ms | 0% |

The Level 2 GEMM runner accepts `--fused` for the elementwise problems #9, #12,
#63 and #76 (fused.py).
