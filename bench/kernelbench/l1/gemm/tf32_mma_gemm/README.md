# Pipelined single-pass TF32 GEMM on the A100 (`contraction.tf32_mma_gemm`)

This package holds the native checks and timings of the pass `contraction.tf32_mma_gemm` (v1).
The pass takes the single-TF32 GEMM source of [kernelbench_tf32_wgmma](../tf32_wgmma/workload.py)
(`Tf32Shape`). That source has a row-major A, a row-major (NN) or transposed (TN) B, no batch and no mask.
The pass also takes the batched split-K partials source of [splitk_workload.py](splitk_workload.py)
(`Tf32SplitK`): workspace row `r = q*M + i` is the chain of slice `q`, reading `A[q*KS + i*K + k]` and
`B[q*KS + c*K + k]`, a batched A and B with one batch of `M` rows per slice.
Every K step computes `ar = rna(a)`, `br = rna(b)`, `acc = fma(ar, br, acc)` from `+0`, with K ascending.

Before this pass, an A100 session had no tensor-core kernel for this body.
`contraction.tf32_wgmma` needs the H100 `wgmma` capability, and `contraction.split_tf32_mma` takes only the 3xTF32 body.

## The pass

`contraction.tf32_mma_gemm [grid]` maps the source exactly by `loop.map_output_folds`.
The launch has `grid` persistent blocks (1 to 65535) of 128 threads.
The default grid of the package's runners is one block per printed tile, and at most 432 blocks for a split-K
partials source (launch_policy.py).

The pass refuses:
- a transposed A;
- batches of rows that are not a multiple of 128 (a tile must not cross a batch);
- a masked epilogue;
- another body (truncation, swapped operands, the strict FMA body, the split body);
- fewer than 128 rows, or fewer than 64 columns;
- K above 16384 per chain (for a split-K source, per slice: `K/S <= 16384`);
- a malformed request.

In an `a100-tf32-mma/v1` session, native emission selects the kernel of
emit/Tf32MmaGemmPrinter.v. In a strict session the stage stays the exact scalar kernel.

## The kernel

Each block of 4 warps computes a 128 × 128 tile. Each warp computes 64 × 64 outputs.
A source with fewer than 128 columns (64 to 127, such as attention `attn·v` with head dimension 64 or 96) gets the
narrow tile instead: 128 × 64 per block, each warp 64 × 32 (`tm_tile_of`, analyses/split_tf32/Tf32MmaGemmRecipe.v).
Its B stages hold 64 columns (a row-major B in rows of 72 words); everything else below is the same.
A source the wide tile accepts always keeps it (`tm_tile_of_wide`), so its kernel text is unchanged.

- **Tile order.** Block `bid` runs the slots `bid, bid+grid, ...`. Slot `slot` is tile `tm_order_tile slot`, the
  group-M order: groups of 8 tile rows, and inside a group the tile rows vary fastest. Concurrent blocks share A
  rows and B columns in L2.
- **Batches.** A batched tile lies inside one batch `q = row_base / RB`. Its A rows start `q*SA` words on, and its
  B words `q*SB` words on.
- **Staging.** K windows of `BK` positions go through a 4-stage `cp.async` pipeline.
  - `BK` is 16 (65.6–67.6 KB of dynamic shared memory). When the A rows are at least 16384 words apart, `BK` is 32
    (131–135 KB, one block per SM): copies of 64 bytes per row and window lose DRAM efficiency at that pitch.
  - A, and a transposed B, are staged `[row][k]`, with the 16-byte chunks of each row swizzled by `(row/2) mod 4`
    (`BK` = 16) or `row mod 8` (`BK` = 32).
  - A row-major B is staged `[k][n]` with a pitch of 136 words.
  - A window whose K positions all lie below `kact` is copied without predicates. Positions from `kact` on are zero-filled.
- **Fragments.** `ldmatrix.x4` loads A and the transposed B. A row-major B uses 32-bit shared loads.
  Every fragment word is rounded in registers with `w + 0x1000`. The instruction reads only bits [31:13] of its
  operand registers (the A100 device premise `a100_mma_tf32_operand_bits_conformance`, approved 2026-11-24,
  [spec/target/MmaTf32OperandBits.v](../../../../../src/spec/target/MmaTf32OperandBits.v)), so on every word the guard
  admits this is `(w + 0x1000) & 0xffffe000`, the declared rounding (`tm_printed_word_keep`,
  [Tf32MmaGemmOperandBits.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmOperandBits.v)). The guard-free kernel
  (tf32-input-precondition) and the epilogue pass keep the mask.
  The fragments of step `ks+1` are loaded before the instructions of step `ks`. At the last step of a window, the
  next window lands, a block barrier runs, the copy of window `w+3` is issued, and step 0 of window `w+1` is loaded.
- **Instructions.** One `mma.sync.m16n8k8 tf32` per m16 × n8 tile and K step. The last window issues only its K
  steps below `kact`, so every chain has exactly `ceil(kact/8)` instructions.
- **Guard.** The magnitudes of the raw fragment words fold into a NaN-propagating maximum, one balanced tree
  per step. Each staged word is read by two or more warps, and only one of them folds it: warp `(wq, wr)` folds
  its A words when `wr = wq` and its B words otherwise, with one copy of the K windows per role
  (`tm_lean_guard_coverage`: every A row block and every B column block has a folding warp). A block vote then
  tests `max < 0x5B7FF000`.
  `|w| < 0x5B7FF000` holds exactly when `|rna w| < 2^56`, NaN excluded
  ([Tf32MmaGemmGuard.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmGuard.v), `tm_raw_guard_exact`).
  The instructions read every staged word of the tile, so this is exactly the machine guard.
  If the guard fails, every owned output of the tile is recomputed by the exact source chain.

## What is proved

**Machine.** [spec/machine/Tf32MmaGemm.v](../../../../../src/spec/machine/Tf32MmaGemm.v) defines it.
- It reuses the tiles, ownership and state of the split-TF32 machine, batched rows included.
- Block `bid` runs the slots `bid, bid+grid, ...`, and slot `slot` publishes tile `tm_order_tile slot`.
  `tm_order_tile` and `tm_order_slot` are inverse on the scheduled tiles
  ([Tf32MmaGemmOrder.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmOrder.v)). So the run proofs
  ([Tf32MmaGemmRuns.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmRuns.v)) still show that every active output is
  published exactly once.
- A guarded tile publishes `ceil(kact/8)` chained m16n8k8 instructions over the rounded words.
- The guard requires every staged word with `k < kact` to round to a word below `2^56`, which also excludes NaN.
- Any other tile publishes the exact source chain.

**Refinement.** `source_api_tf32_mma_gemm_refinement` is in
[numerics/output/Tf32MmaGemmNativeRefinement.v](../../../../../src/numerics/output/Tf32MmaGemmNativeRefinement.v).
For every caller that the immutable contract admits:
- the source writes the declared chain of every output;
- the machine has a finished run;
- every maximal run publishes each active output once, equal to the source word or within `tm_output_budget` of it.

`tm_output_budget` is the sequential source budget of `kact` FMAs plus 10 allowances per instruction over the same norm.
This is the budget of the conv TF32 machine, applied to a GEMM.

The device premises `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds` are hypotheses.
The numerical theorems depend only on the four reviewed Reals foundations.

**Proof files:**
- [Tf32MmaGemmOutput.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmOutput.v): the per-output chain;
- [Tf32MmaGemmRuns.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmRuns.v): runs;
- [Tf32MmaGemmNumerics.v](../../../../../src/analyses/numerics/Tf32MmaGemmNumerics.v): numerics.
- [Tf32MmaGemmOperandBits.v](../../../../../src/analyses/split_tf32/Tf32MmaGemmOperandBits.v): the lean kernel's words and guard.

**Lean rounding and guard (2026-11-24).** The guarded kernel feeds `w + 0x1000` and folds each staged word in one
warp only. What the machine says about an instruction's input still holds of the printed kernel:
- `tm_printed_word_keep`: on a non-NaN word, `w + 0x1000` (32-bit wrap) has the bits [31:13] of `tf32_rna_word w`;
- `tm_guard_a_not_nan`, `tm_guard_b_not_nan`: a tile the guard admits stages no NaN word;
- `tm_printed_chain_transfer`: under `mma_tf32_operand_bits_conformance` (the A100 instance
  `a100_mma_tf32_operand_bits_conformance`, [spec/target/MmaTf32OperandBits.v](../../../../../src/spec/target/MmaTf32OperandBits.v)),
  every chain of instructions on the printed words of an output of a guarded tile is the machine's chain
  `tm_native_chain`, so every machine theorem about guarded outputs applies;
- `tm_lean_guard_coverage`: with warp rows `2 <= WM <= WN` (every printed tile: 2 x 2, or 2 x 4 for the tail tile),
  if every warp's folded words are small then every A row block and every B column block is small, so the block vote
  still decides `tm_guardb`.
The premise's litmus ([test/native/check_a100_mma_tf32_operand_bits.py](../../../../../test/native/check_a100_mma_tf32_operand_bits.py))
found no mismatch in 34,359,738,368 outputs ([record](../../../../../docs/validation/a100_mma_tf32_operand_bits/operand_bits.json)).

**Narrow tile.** The machine and its run and numerical proofs take the tile as a parameter. The selection
(`tm_native_plan_of`, `tm_source_plan`) and the refinement name the printed tile `tm_tile_of s` of the shape
instead of the fixed 128 × 128 tile; `tm_tile_of_wide` shows that every shape the wide tile accepts keeps it.

**Emission.** The selector runs between the phase convolution and the split-TF32 GEMM selectors.
`tq_print_selected_other` and `tm_print_selected_other` show that every stage without a single-pass plan prints what it printed before.

## Evidence

**Loop restructuring (2026-11-25)**, records in evidence/loop-20261125/. Every kernel of the
pass (guarded, guard-free and epilogue) now runs the branch-free peeled main loop (full windows without a branch,
then a short drain with the partial and empty commits), issues each window's copies from one global and one shared
base pointer with constant offsets, and visits the n8 tiles of odd m16 rows in reverse (serpentine order). The
guard-free kernel also feeds the lean words `w + 0x1000` (`tm_printed_chain_transfer_in_range`). All checks pass:
`tm_small.py` 420/420, `tm_small.py --premise 54` 420/420, `tme_small.py` 252/252, `guard_nan.py` 96/96,
`tm_splitk.py` 80/80, `tm_batched.py` 168/168; the split-TF32, masked-GEMM and transposed-convolution corpora are
unchanged and every case of this pass changes (`corpus-*.json`).

**Lean kernel (2026-11-24)**, records in evidence/lean-20261124/:
- tm_small.py: all 420 launches pass; 10,099,424 guarded outputs within the budget (at most 0.24 of the
  envelope) and 2,835,136 fallback outputs bitwise equal to the source chain;
- guard_nan.py: all 96 runs pass (wrapping NaNs planted in A rows 5 and 69 and B columns 9 and 70 of tile
  column 1, so in both warp rows and in A-folding and B-folding warp columns); 0 of 2^32 words where the raw test and the
  machine guard disagree;
- tm_splitk.py: all 80 launches pass;
- emission corpora against the compiler of the parent commit: the epilogue pass and the guard-free kernel unchanged
  (`corpus-tm.json`), and the split-TF32, masked-GEMM and transposed-convolution corpora unchanged.

tm_small.py runs native small-caller checks on GPU 1 under the timing lock.
An independent nvcc oracle computes the declared source chain.

- **Coverage.** Five shapes, both B layouts, six value families and seven activity pairs: 210 launches.
  - Partial tiles, `K` not a multiple of 8 or 16, and `kact` of 0, 8 and 16 are included.
  - The `unguarded` family puts `0x5b7ff800` (below 2^56, but it rounds to 2^56), a NaN and an infinity into separate tiles.
  - The `nanwrap` family puts NaN words whose integer rounding wraps to a signed zero (`0x7ffff580`, `0x7fffffff`
    in A, `0xfffff001` in B) into separate tiles.
- **Result.** All 210 launches pass (evidence/small-native.json).
  - 7,628,544 guarded outputs lie within the declared budget and envelope, using at most 0.25 of the envelope.
  - 2,111,616 fallback outputs are bitwise equal to the source chain.
  - Every inactive output, input and 4096-byte guard is unchanged.
- **Resources.** 248 registers, no stack, 64–66 KB of dynamic shared memory (K windows of 16).

### The guard on raw words

The first printing (#834) folded the magnitudes of the rounded words `(w + 0x1000) & 0xffffe000`. For the 8192 NaN
words `0x7ffff000..0x7fffffff` and `0xfffff000..0xffffffff` the addition carries out of the magnitude, so the rounded
word is a signed zero (`tm_rounded_guard_admits_nan`). Such a tile passed the vote and published finite words where
the source and the machine publish NaN. The NaN of the earlier tests, `0x7fc00001`, rounds to a NaN, so they missed it.

guard_nan.py is the native regression check.
- **Exhaustive pass.** Over all 2^32 words, the printed test `|w| < 0x5B7FF000` and the machine guard disagree on
  0 words. The test on the rounded word admits 8192 words that the machine guard refuses.
- **Launches.** The 4096³ TN and NN kernels and a 256 × 256 × 64 TN kernel each get one planted word in A or in B:
  five wrapping NaNs, the canonical NaN, `0x5b7ff800` and `0x5b7fefff` (the largest admitted word). That makes 48 launches.
  - With this branch all 48 pass (evidence/guard-nan.json): every refused tile equals
    the oracle's source chain, and every output that reads a NaN is NaN.
  - With the #834 compiler the 30 launches with a wrapping NaN fail (evidence/guard-nan-834.json).

Only the guard of this kernel changes. Over the 4096³ TN and NN and 256 × 256 × 64 TN emissions, the 257 changed
lines are the guard limit and the 256 magnitudes, now taken from the raw word
(evidence/emission-diff-guard.json).
The TF32, split-TF32 and split-K emission corpora are identical to main (39, 19 and 8 cases, in
evidence/emission-corpus-guard.json).

timing.py gives device-event medians of 30 launches on GPU 0, against `torch.matmul` with
`allow_tf32=True` (cuBLAS TF32). Operands are uniform in [-0.5, 0.5). Errors are the maximum absolute error
against an FP64 product of the raw operands.

| M × N × K | layout | KDSL ms (TFLOPS) | cuBLAS TF32 ms (TFLOPS) | ratio | KDSL error | cuBLAS TF32 error |
|---|---|---|---|---|---|---|
| 4096 × 4096 × 4096 | TN | 1.420 (96.8) | 1.242 (110.6) | 0.87 | 7.72e-3 | 7.72e-3 |
| 4096 × 4096 × 4096 | NN | 1.373 (100.1) | 1.246 (110.3) | 0.91 | 7.52e-3 | 7.52e-3 |
| 8192 × 8192 × 8192 | TN | 12.29 (89.4) | 9.73 (113.0) | 0.79 | 1.26e-2 | 1.26e-2 |
| 1024 × 4096 × 4096 | TN | 0.460 (74.7) | 0.310 (110.7) | 0.67 | 7.20e-3 | 7.19e-3 |
| 128 × 16384 × 16384 | TN | 1.069 (64.3) | 0.848 (81.0) | 0.79 | 1.49e-2 | 1.46e-2 |

The error matches cuBLAS TF32's, which also rounds its operands to TF32.
The remaining gaps have three sources:
- the in-register rounding and guard: about 3 integer and float operations per fragment word, where cuBLAS
  issues none;
- wave quantization on 256 tiles (M = 1024), where cuBLAS uses split-K, which the fixed chain order of the
  machine does not admit;
- the row-major tile order on 8192 × 8192.

**Emission identity.** The branch was compared with a compiler built from its base (`1489ee99`), before the
merge with main. The emissions were identical:
- the TF32 emission corpus of `kernelbench_split_tf32/emission_corpus.py` (39 cases, 17 accepted):
  evidence/emission-corpus-tf32.json;
- the split-TF32 corpus of `split_corpus.py` (19 cases):
  evidence/emission-corpus-split.json.

### Split-K partials, the tile order and the wide window

tm_splitk.py runs the checks of tm_small on batched split-K partials sources (2, 4, 8, 256 and
512 slices), against an nvcc oracle of the batched chain.
- **Coverage.** Six shapes in 80 launches:
  - `K` windows of 16 and, at row pitches 16384 and 32768, of 32;
  - more than one group of the tile order (18 tile rows), and grids smaller than the tile count;
  - partial K windows and partial column tiles;
  - the families `uniform`, `wide`, `unguarded` and `nanwrap`.
- **Result.** All 80 launches pass (evidence/splitk-native.json).
  - 8,200,480 guarded outputs lie within the declared budget and envelope, using at most 0.24 of it.
  - 2,086,496 fallback outputs equal the source chain.
- The unbatched checks of tm_small and guard_nan also pass with the group-M order
  (evidence/small-native.json, evidence/guard-nan.json).

timing_splitk.py times each kernel alternately with cuBLAS TF32, which keeps both at the same
thermal state (GPU 1, 40 pairs). For `S > 1` the ordered reduce `((+0 + W0) + W1) + ...` is a stand-in of torch
adds. The L3 pipeline already runs its own exact reduce with the bias for `S = 1`, so the partials column is the
part that changes there. Ratios are cuBLAS / ours.

| M × N × K | before: S = 1 (#840) | this branch: S = 1 | best split | cuBLAS TF32 ms | error ours / cuBLAS |
|---|---|---|---|---|---|
| 1024 × 1024 × 1024 | 0.048 (0.72) | 0.046 (0.76) BK 16 | S=2: 0.046 + reduce 0.016 = 0.056 (0.64) | 0.035 | 0.00319 / 0.00319 |
| 1024 × 4096 × 4096 | 0.422 (0.71) | 0.415 (0.72) BK 16 | S=2: 0.354 + reduce 0.046 = 0.395 (0.77) | 0.300 | 0.00719 / 0.00719 |
| 1024 × 4096 × 9216 | 0.934 (0.68) | 0.901 (0.70) BK 16 | S=2: 0.780 + reduce 0.046 = 0.823 (0.78) | 0.632 | 0.0111 / 0.0111 |
| 1024 × 1000 × 4096 | 0.161 (0.61) | 0.163 (0.62) BK 16 | S=4: 0.117 + reduce 0.031 = 0.140 (0.71) | 0.100 | 0.00722 / 0.00723 |
| 128 × 16384 × 16384 | 1.068 (0.76) | 1.146 (0.71) BK 32 | S=4: 0.827 + reduce 0.051 = 0.876 (0.94) | 0.811 | 0.0146 / 0.0146 |
| 4096 × 4096 × 4096 | 1.349 (0.79) | 1.357 (0.79) BK 16 | — | 1.068 | 0.00772 / 0.00772 |
| 8192 × 8192 × 8192 | 23.326 (0.67) | 23.102 (0.80) BK 16 | — | 18.571 | 0.0126 / 0.0126 |
| 128 × 32768 × 32768 | refused (K > 16384) | — | S=2: 6.334 + reduce 0.044 = 6.088 (0.89) BK 32 | 5.404 | 0.0208 / 0.0208 |
| 128 × 32768 × 32768 | refused (K > 16384) | — | S=4: 5.942 + reduce 0.087 = 6.022 (0.89) BK 32 | 5.383 | 0.0207 / 0.0208 |

- At 8192³ the clock throttles, so cuBLAS ranges from 9.7 ms cold to 18.6 ms in these pairs. The kernel alone
  went from 23.3 to 20.0 ms.
- The unsplit 128 × 16384 × 16384 is 7% slower with `BK` = 32, which runs one block per SM. Split 4 ways, the same
  shape gains 23% over the unsplit kernel of #840. The L3 autotuner chooses the split.
- Records: evidence/timing-splitk.json.

Reproduce:

```sh
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_tf32_mma_gemm.tm_small --output OUT/small
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_tf32_mma_gemm.guard_nan --output OUT/guard
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_tf32_mma_gemm.tm_splitk --output OUT/splitk
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_tf32_mma_gemm.timing_splitk --m 128 --n 16384 --k 16384 --slices 4 --output OUT/t
CUDA_VISIBLE_DEVICES=0 python3 -m bench.problems.kernelbench_tf32_mma_gemm.timing --m 4096 --n 4096 --k 4096 --bt --output OUT/t
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_tf32_mma_gemm_source_api.py
```

### Narrow tile (fewer than 128 columns)

- **Native checks** (evidence/tm-narrow-native.json): `tm_small.py --narrow`
  (five shapes with 64, 72, 96 or 120 columns, both B layouts, 210 launches) and the batched checks of
  `tm_batched.py` (claude/l3-tf32-batched) on narrow batched sources, with and without per-batch tile rows
  (336 launches). All pass: 9,970,656 guarded outputs within the budget and envelope (at most 0.22 of it), 2,204,352
  fallback outputs bitwise equal to the source chain, inactive outputs, guards and inputs unchanged.
- **Unchanged text.** For wide NN/TN, a K window of 32, batched, per-batch-row, split-K and fused-epilogue sources,
  the emission of this compiler is byte-identical to the emission before the narrow tile.
- **attn·v timing** (evidence/timing-narrow-attn.json; A100, CUDA graphs, best grid):

| case | B × L × L · L × d | torch TF32 | narrow tile | wide tile on V padded to 128 (kernel + pad + crop) |
|---|---|---|---|---|
| L3 #50 | 192 × 1024 × 1024 · 1024 × 64 | 0.617 ms | 0.617 ms (grid 216) | 0.703 + 0.073 + 0.073 = 0.849 ms |
| L3 #43 | 1024 × 512 × 512 · 512 × 96 | 1.019 ms | 1.144 ms (grid 864) | 1.136 + 0.276 + 0.282 = 1.694 ms |

  The narrow output equals the first `d` columns of the padded kernel bit for bit. #50 reads 805 MB of A, so both
  kernels are near the DRAM floor (about 0.52 ms at 1.55 TB/s). For `d = 96` the narrow tile computes two 64-column tiles
  (128 columns, as padding does) without the copies.

## Fused epilogue

`contraction.tf32_mma_gemm_epilogue [grid]` takes the same source with a straight-line strict-FP32 epilogue between
the fold and the store ([forms/tf32_mma_gemm_epilogue](../../../../../src/forms/tf32_mma_gemm_epilogue/README.md)). The kernel is
the one above with its two stores replaced: the tensor-core path prepares every owned output of the thread (indices
and epilogue) and then stores the epilogue words; the fallback applies the epilogue to the exact chain.
[epilogue_workload.py](epilogue_workload.py) builds the sources (`Tf32EpilogueShape`, and `linear` for an L3 linear
layer).

**Bit identity with the unfused L3 layer.** At one K slice, the L3 plan `gemm_splitk` / `single` is the partials kernel
(`contraction.tf32_mma_gemm`) into a workspace, then the exact ordered reduce of `splitk.LinearSplit`, which computes
`total = +0 + w`, `total + bias[c]` and each ReLU as `cmpf ole` + `select`. `linear_steps` spells exactly that tail,
the leading `+0 + dot` included, so the fused source is the composition of the two kernels' sources operation for
operation, and its native kernel computes the same partials word `w` and then the same binary32 operations.
`+0 + w` is not an identity on words: it maps `-0` to `+0` (and quiets a NaN). The source chain never yields `-0`
(it starts at `+0`, and an exact zero sum of nearest-even FMAs is `+0`), but the tensor-core word is only known
within the budget, so the fused tail keeps the leading add. Without it, the outputs could differ only where the
instruction word is `-0`, the bias is `-0` and no ReLU follows.

**Checks.** tme_small.py (GPU 1, timing lock) launches, per case, the fused kernel and the plain
`contraction.tf32_mma_gemm` kernel on the same guarded buffers, and an nvcc oracle of the source chain:
- six cases (both B layouts, 130 to 384 rows, K 17 to 100, partial tiles) with six epilogues (bias; the reduce tail
  with 0, 1 and 2 ReLUs; bias, scale and an output-index residual load; a row-load, clamp and division), the six value
  families of tm_small (including `unguarded` and `nanwrap`, whose tiles take the fallback) and seven activity pairs;
- every active fused output equals, bit for bit (NaN class for NaN words), the epilogue evaluated in numpy binary32 on
  the plain kernel's word; every output of a refused tile equals the epilogue of the oracle's chain; inactive outputs,
  guards and inputs are unchanged.

All 252 launches pass (evidence/epilogue-small-native.json): 12,689,280
outputs, 2,800,000 of them on refused tiles. Resources: 248 registers, no stack (as the plain kernel).

**Emission identity.** The plain `contraction.tf32_mma_gemm` emission (eight shapes, split-K included) and the TF32,
split-TF32 and split-K corpora (39, 19 and 8 cases) are identical to a compiler of the base
(evidence/emission-corpus-epilogue.json); Tf32MmaGemmPrinter.v is not
modified.

**Timing.** timing_epilogue.py (GPU 0, timing lock, 40 alternating pairs with cuBLAS, device-event
medians, ms). Unfused is the L3 plan at S = 1 (partials kernel, then the reduce kernel with blocks of 256); cuBLAS is
`torch.addmm(bias, A, B^T)` with `allow_tf32` followed by `relu_`. The fused output equals the unfused output bit for
bit on every shape. Errors are maximum absolute errors against FP64.

| M × N × K | ReLU | fused | unfused (partials + reduce) | unfused / fused | cuBLAS TF32 + bias + ReLU | cuBLAS / fused | error fused / cuBLAS |
|---|---|---|---|---|---|---|---|
| 1024 × 1024 × 1024 | 1 | 0.048 | 0.055 (0.047 + 0.016) | 1.15 | 0.060 | 1.26 | 3.37e-3 / 3.37e-3 |
| 1024 × 4096 × 4096 | 1 | 0.415 | 0.469 (0.450 + 0.039) | 1.13 | 0.385 | 0.93 | 6.89e-3 / 6.89e-3 |
| 1024 × 4096 × 9216 | 1 | 0.983 | 1.058 (1.026 + 0.040) | 1.08 | 0.712 | 0.72 | 1.12e-2 / 1.11e-2 |
| 1024 × 1000 × 4096 | 0 | 0.163 | 0.170 (0.162 + 0.016) | 1.04 | 0.116 | 0.71 | 6.72e-3 / 6.76e-3 |
| 128 × 16384 × 16384 | 1 | 1.189 | 1.247 (1.249 + 0.049) | 1.05 | 0.756 | 0.64 | 1.48e-2 / 1.49e-2 |
| 4096 × 4096 × 4096 | 1 | 1.576 | 1.702 (1.504 + 0.151) | 1.08 | 1.343 | 0.85 | 8.46e-3 / 8.46e-3 |

The fused kernel costs about what the partials kernel alone costs; the saving is the reduce kernel (and its
workspace round trip). Partials and reduce were also timed alone, so their sum differs from the unfused column by the
clock drift between pairs. Records: evidence/timing-epilogue.json.

```sh
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_tf32_mma_gemm.tme_small --output OUT/epilogue
CUDA_VISIBLE_DEVICES=0 python3 -m bench.problems.kernelbench_tf32_mma_gemm.timing_epilogue --m 1024 --n 1024 --k 1024 --relus 1 --output OUT/t
KCERT_TEST_EXECUTABLE=outputs/public-native/source_core python3 test/compiler/test_tf32_mma_gemm_epilogue_source_api.py
```
