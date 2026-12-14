# KernelBench FP32 standard convolutions (shared tooling)

This directory is shared by the 11 standard-convolution packages (groups = 1) of KernelBench L1 at `423217d9`:

| L1 | Package | Module | Input | K = IC·∏K | `contraction.tf32_mma` blocked by (before #427) |
|---|---|---|---|---|---|
| 50 | [kernelbench_conv_50](../conv_50/README.md) | Conv2d 3→96, 11×11, s4, p2, bias | `[256,3,224,224]` | 363 | window-2d, padding, stride, KW > 5, IC % 8, bias |
| 54 | [kernelbench_conv_54](../conv_54/README.md) | Conv3d 3→64, 3×3×3 | `[16,3,64,64,64]` | 81 | window-3d, IC % 8 |
| 55 | [kernelbench_conv_55](../conv_55/README.md) | Conv2d 64→128, 3×3 | `[8,64,512,1024]` | 576 | window-2d |
| 56 | [kernelbench_conv_56](../conv_56/README.md) | Conv2d 64→128, 5×7 | `[8,64,512,256]` | 2240 | window-2d, KW > 5 |
| 59 | [kernelbench_conv_59](../conv_59/README.md) | Conv3d 3→64, 3×3×1 | `[16,3,256,256,10]` | 27 | window-3d, IC % 8 |
| 60 | [kernelbench_conv_60](../conv_60/README.md) | Conv3d 3→64, 3×5×7 | `[16,3,64,64,64]` | 315 | window-3d, KW > 5, IC % 8 |
| 62 | [kernelbench_conv_62](../conv_62/README.md) | Conv2d 32→64, 5×9 | `[8,32,512,512]` | 1440 | window-2d, KW > 5 |
| 63 | [kernelbench_conv_63](../conv_63/README.md) | Conv2d 16→128, 3×3 | `[16,16,1024,1024]` | 144 | window-2d |
| 66 | [kernelbench_conv_66](../conv_66/README.md) | Conv3d 3→64, 3×5×7 | `[8,3,16,128,128]` | 315 | window-3d, KW > 5, IC % 8 |
| 76 | [kernelbench_conv_76](../conv_76/README.md) | Conv1d 64→128, 3, s3, d4 | `[64,64,524280]` | 192 | stride, dilation |
| 80 | [kernelbench_conv_80](../conv_80/README.md) | Conv2d 32→64, 5×9, p(2,4), d(2,3) | `[8,32,512,512]` | 1440 | window-2d, padding, dilation, KW > 5 |

Problems with K ≥ 256 (#50, #55, #56, #60, #62, #66, #80) also hit a printer limit; see the generalization request.

**Status.** The TF32 convolution generalization (steps 1–3, #427) covers #54, #55, #56, #59, #60, #62, #63 and
#66; see [the TF32 contraction](../../../../../docs/TF32_MMA_CONTRACTION.md#2d-and-3d-windows-any-in-channel-count).
Steps 4–6 (stride, dilation, padding, bias; #430) cover #50, #76 and #80; see
[the TF32 contraction](../../../../../docs/TF32_MMA_CONTRACTION.md#stride-dilation-padding-and-bias-430) and
[the results below](#stride-dilation-padding-and-bias-430).

## TF32 original-shape results (A100, GPU 1)

experiment_tf32.py runs the registered plan `contraction.tf32_mma [216]` on the
unchanged original shapes:

- construction and fresh-process replay;
- a receipt-bound build;
- complete output checks at full, `OC+1` and 0 active rows;
- then timing in matched resident device-event scopes against the actual pinned model, eager and warmed
  `torch.compile(fullgraph=True)`, at the pinned defaults (cuDNN TF32 allowed).

Every output was within `tg_output_budget` of the TF32 source chain, and every input, weight, guard and
inactive-output byte was unchanged. The table gives device-event medians in ms, 2 rounds × 20 repetitions, for
seeds 20261026 / 20261027. Evidence is in evidence/tf32-original-shapes.json.

| L1 | KDSL TF32 | Eager (TF32 pinned) | Compile (TF32 pinned) | cuDNN eager kernel | Label |
|---|---|---|---|---|---|
| 62 | 4.52 / 4.59 | 13.00 / 13.14 | 11.26 / 11.40 | xmma implicit GEMM indexed, TF32 | **win** (2.49× / 2.48×) |
| 60 | 3.20 / 3.21 | 5.84 / 5.88 | 5.92 / 5.99 | xmma implicit GEMM indexed, TF32 | **win** (1.83×) |
| 66 | 1.72 / 1.75 | 2.86 / 2.89 | 2.93 / 2.96 | xmma implicit GEMM indexed, TF32 | **win** (1.65×) |
| 56 | 7.10 / 7.10 | 35.0 / 35.0 | 5.86 / 5.89 | xmma indexed, TF32 (compile: CUTLASS 128x128x16x4, TF32) | below (0.83× of compile) |
| 55 | 9.26 / 9.26 | 7.46 / 7.43 | 11.54 / 11.49 | xmma implicit GEMM 128x128x16 stage 4, TF32 | below (0.80×) |
| 63 | 11.31 / 11.26 (#469; was 13.28 / 13.17) | 10.93 / 10.98 | 22.13 / 22.16 | xmma implicit GEMM 128x128x16 stage 4, TF32 | parity (0.97× / 0.98×, #469) |
| 54 | 2.66 / 2.66 | 6.46 / 6.46 | 6.58 / 6.53 | `implicit_convolveNd_sgemm`, **FP32** | not accepted |
| 59 | 5.32 / 5.34 | 9.32 / 9.35 | 9.44 / 9.46 | `implicit_convolveNd_sgemm`, **FP32** | not accepted |

#55, #56, #62 and #63 were re-timed after the staged-epilogue alignment fix (`bf7a6845`). The re-emitted
kernels of #54, #59, #60 and #66 are byte-identical to the timed ones.

For #54 and #59, cuDNN picks an FP32 SIMT kernel even with TF32 allowed. The pinned reference is therefore
FP32, and the TF32 outputs fail the pinned `atol = rtol = 1e-4` check (44.8M and 111.7M elements). They are
still inside the declared TF32 budget. Those rows were timed with `--record-allclose-failure` and are not
accepted. A KDSL result for them would need an FP32 path.

The OC = 128 problems (#55, #56, #63) use 128×128 tiles with 16-index chunks and 3 static-shared-memory
stages. cuDNN and CUTLASS use the same tile with 4 stages. No ceiling was measured, so these are not labelled
parity.

Reproduce one problem and seed:

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_conv_standard/experiment_tf32.py --problem 62 --seed 20261026 --output OUT/62
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_standard/tf32_small.py --native --output OUT/small
```

## Stride, dilation, padding and bias (#430)

The same harness runs the registered `contraction.tf32_mma [216]` on #50, #76 and #80 at their unchanged original
shapes, with the same checks. With a bias (#50) every output is checked to lie within the budget of the chain
plus half a unit of the output around `chain + bias` (the published word is `round(n + bias)` for a native
chain `n` within the budget); the sampled exact checks test membership in
`[round(chain - budget + bias), round(chain + budget + bias)]`. Every output passed, at full, `OC+1` and 0 rows,
with 0 pinned-allclose violations against the TF32 eager reference, on both seeds. Device-event medians in ms
(seed 20261026 / 20261027), evidence/tf32-affine-original-shapes.json:

| L1 | KDSL TF32 | Eager (TF32 pinned) | Compile (TF32 pinned) | Label |
|---|---|---|---|---|
| 80 | 5.14 / 5.18 | 12.79 / 12.84 | 11.48 / 11.27 | **win** (2.23× / 2.18×) |
| 50 | 2.18 / 2.17 | 4.66 / 4.64 | 2.93 / 2.91 | **win** (1.35× / 1.34×) |
| 76 | 16.89 / 17.07 | 21.10 / 21.13 | 21.23 / 21.31 | **win** (1.25× / 1.24×) |

All three references run cuDNN TF32 tensor-core kernels (eager #50 adds the bias in a separate elementwise
kernel). For #76 the cuDNN kernel alone takes about 9.5 ms; the rest of the eager and compiled forward is outside
that kernel, so the KDSL kernel is slower than cuDNN's kernel but faster than the pinned model call it is
compared with.

Small native checks of six geometries with these features (1D, 2D and 3D; residues 0 and 4; five value families;
partial batches) and compute-sanitizer memcheck, racecheck and synccheck are in
evidence/tf32-affine-small-checks.json.

**Deeper pipelining for #55, #56 and #63.** Hand prototypes (evidence only) of 4 stages and BK=32 with dynamic
shared memory do not pay. The best exact prototypes reach 0.88× (#55), 0.90× (#56) and 0.92–0.95× (#63, not
repeatable) of the faster baseline. The kernel is issue- and latency-bound (255 registers, two warps per
scheduler); the in-place `tf32-rna/v1` rounding pass and, on #63, the 8.6 GB of output stores are the costs.
These three stay **below**. Data: evidence/tf32-pipelining-ceiling.json.

**Warp tiles, register rounding and the guard for #55, #56 and #63 (#458).** The OC = 128 kernel already has the
tile the request asked for: 128 slots per tile (the conv machine has no 64-position cap; that is the 1D machine),
2x2 warps with 64x64 warp tiles (128 accumulators per thread, 255 registers), and A fragments by `ldmatrix`. A
larger warp tile does not fit the register file. B fragments cannot use `ldmatrix`: a TF32 B fragment needs rows
contiguous in the contraction index, and the NCHW window rows are contiguous in the output column.
ceiling_tiles.py times hand-edited copies of the registered emission (evidence only) in one
resident scope. Ratios are against the faster of eager and warmed compile, for seeds 20261026 / 20261027.

| L1 | registered | best exact prototype | bound: free guard (`regbare`) | bound: free rounding and guard (`bare`) | diagnostic: conflict-free B reads |
|---|---|---|---|---|---|
| 55 | 0.805 / 0.810 | 0.870 / 0.877 (`regfreeafter`) | 0.948 / 0.953 | 1.032 / 1.035 | 1.133 / 1.134 |
| 56 | 0.823 / 0.811 | 0.849 / 0.832 (`regfreeafter`) | 0.923 / 0.912 | 0.964 / 0.955 | 1.120 / 1.101 |
| 63 | 0.900 / 0.889 | 0.947 / 0.937 (`regguard`) | 0.799 / 0.785 | 0.829 / 0.817 | 0.766 / 0.761 |

- Every exact prototype is bitwise equal to the registered kernel on the raw caller words. `regfreeafter` rounds the
  A and B fragments in registers and keeps a branch-free guard pass, in which each copying thread reads its own
  staged B vectors. `regguard` folds the guard over the B fragment words in registers.
- On #55 and #56, rounding in registers costs 0.6 ms / 0.3 ms over `bare`. The input guard costs another 0.6–0.9 ms
  wherever it is placed, because the 255-register kernel loses its schedule. Reading B without bank conflicts
  (wrong values; it only bounds a re-staged `[index][column]` B layout) would recover 0.6–0.9 ms. Adding the
  measured costs to that bound gives 0.92–0.95x for #55 and 0.91–0.95x for #56. That is before the cost of
  staging B per contraction index: a 2.3x larger stage, filled by 4-byte copies.
- #63 is bound by its 8.6 GB of output stores. Faster compute (`bare`) is slower, trimming the epilogue (`epifast`)
  does not help, and grids of 108 or 432 give 0.64x and 0.82x.

All three stay **below**, and the ceilings stop them (#458). Data:
evidence/tf32-tiles-ceiling.json.

**Epilogue restaging for #63 (#467).** The registered one-row-tile kernel already stages its output through
shared memory. Each warp stages a 16-row slab of its accumulators, then writes each channel row's 64 columns
with one warp-wide 8-byte store per lane: 256 contiguous bytes per instruction. Nsight Compute shows 8.7 GB of
DRAM writes for the 8.56 GB output, so the stores are not amplified. That is about 0.66 TB/s at 13.3 ms. Removing
every output store (`nostore`, wrong values) brings the kernel to 8.9–9.0 ms (1.29x), so the cost is that the
stores do not overlap the compute.

ceiling_epilogue.py times hand-edited copies of the registered emission in one resident
scope (evidence only). Every exact copy is bitwise equal to the registered kernel on every output. Ratios are
against the faster baseline (eager), for seeds 20261026 / 20261027:

| variant | ratio |
|---|---|
| registered | 0.865–0.889 / 0.865 |
| `v4`: 16-byte stores, two rows per instruction, residues 0 and 2 | 0.734 / 0.731 |
| `v4only`: 16-byte stores on residue-0 segments | 0.756–0.766 / 0.756 |
| `loop`: the registered read-out as an `scf.for` per slab | 0.838 / 0.832 |
| `cs`: registered, `st.global.cs` | 0.794 / 0.791 |
| `ef`: registered, L2 `evict_first` policy | 0.752 / – |
| `nostore` (diagnostic, wrong values) | 1.29 / 1.29 |

The 16-byte read-out is compact (8 `LDS.128` and 8 `STG.E.128` per slab), but it is 1.8–2.4 ms slower. Issuing
the stores faster, or with streaming or evict-first hints, slows the co-resident tiles. #63 stays **below** at
0.87x, and the issue stops before the printer change. Data:
evidence/tf32-epilogue-ceiling.json.

## Sector-aligned epilogue for #63 (#469)

**What bounds #63.** The #63 kernel is bound by its stores, not by missing overlap.
- `k1`, a copy that computes only the last chunk of every tile (wrong values), takes as long as the registered kernel: 13.2 ms against 13.2 ms.
- The cause is partially written 32-byte sectors. Output rows are 1022 words, so every 64-column warp segment starts at a varying sector offset. Each partially written sector misses in L2 and is filled from device memory (ECC on).
- store_pattern_bench.cu is a store-only kernel with the same pattern.
  - It takes 13.7 ms, and Nsight Compute shows 28M sector fills (0.9 GB of reads) and a 94% write hit rate.
  - With a 1024-word row pitch it takes 4.9 ms, with no fills.
  - Prefetching or loading the partial sectors first does not help.
- So warp-specialized store warps, smaller warp tiles and occupancy-based overlap, as the issue proposed, cannot remove the cost.

**Ceiling.** ceiling_overlap.py times hand-edited copies of the registered emission (evidence only). Ratios are against the faster baseline (eager), seeds 20261026 / 20261027:

| variant | ratio |
|---|---|
| registered | 0.869 / 0.874 |
| `stagger2`: half the grid starts half a tile late | 0.913 / 0.918 |
| `roword`: a block runs the 8 column tiles of a row in turn | 0.902 / 0.904 |
| `pair`: one warp writes each 512-byte row segment | 0.856 / 0.858 |
| `pf`: L2 prefetch of the partial sectors | 0.828 / 0.838 |
| `aledge`: `pair` with a sector-aligned interior and the head and tail in one instruction (exact) | 0.974 / 0.967 |
| `allean`: `aledge` without the head and tail words (wrong values; no partial sector) | 1.037 / 1.039 |
| `nostore` (wrong values) | 1.303 / 1.303 |

- Every exact copy is bitwise equal to the registered kernel.
- A `%globaltimer` timeline shows that the blocks' epilogues are already spread out: 30% of the blocks are in their epilogue at any time.
- `allean` bounds any epilogue that leaves the partial sectors to a neighbour. Removing them would need tile edges on sector boundaries, or carrying edge words to the next tile of the row. Both change the machine's tiles or publication.

Data: evidence/tf32-overlap-ceiling.json.

**Printer change.** `aledge` is now emitted by `emit/Tf32ConvPrinter.v` (`tg_aligned_epib`, `tg_epilogue_aligned`).
- **Which shapes.** One-row tiles of two warps per warp row (`er = 16`, `pr = 32`), an even OW, and a plane of a multiple of 4 words.
  - With 4 sector-shift classes (plane 2 mod 4, the #64 form), the kernel spills 112 bytes and runs slower, so those shapes are excluded.
- **What is printed.**
  - The vector tile loop with an 8-byte aligned output pointer gets the new read-out.
  - The other copy (scalar input copies, or an output pointer at residue 4) keeps the guarded scalar stores of the multi-row epilogue.
  - Staging is unchanged, and block barriers replace the warp syncs around the read-out.
  - Every output word is stored once with the same value. The machine and the proofs are unchanged: output staging is a printer detail inside the external correspondence boundary.
- **Which emissions change.** The emission corpus (v1, main `f51ab8af` against this branch) changes 7 of 96 cases:
  - #55, #56 and #63;
  - #69 and its pipeline stage 1;
  - the two new small geometries.

  #64 (win) and every other accepted result print byte-identically.

**#63 result.** The registered `contraction.tf32_mma [216]` kernel, run with experiment_tf32.py on the original shape with the complete checks:
- every output is within budget at full, OC+1 and 0 active rows;
- there are 0 pinned-allclose violations against TF32 eager, and sampled outputs are exact;
- inputs, weights, guards and inactive bytes are unchanged;
- fresh replay passes.

Device-event medians, ms. Evidence: evidence/tf32-sector-469.json.

| run | seed | KDSL | eager (TF32) | compile (TF32) | ratio |
|---|---|---|---|---|---|
| 1 | 20261026 | 11.20 | 10.93 | 22.07 | 0.976 |
| 1 | 20261027 | 11.26 | 10.85 | 22.05 | 0.963 |
| 2 | 20261026 | 11.59 | 10.88 | 22.00 | 0.939 |
| 2 | 20261027 | 11.14 | 10.92 | 22.16 | 0.980 |
| 3 | 20261026 | 11.31 | 10.93 | 22.13 | 0.966 |
| 3 | 20261027 | 11.26 | 10.98 | 22.16 | 0.975 |

- **Label: parity (within 4%)** of eager, against the 1.04x ceiling. The kernel was 13.28 / 13.17 ms (0.82x) before.
- Run 2 ran while 12 CPU test processes shared the host. It is the only run below 0.95x.
- **Premised kernel.** The guard-free kernel (#462, v2 contract) with this epilogue takes 12.9 ms in the ceiling scope (v1: 12.0 ms). On main it takes 14.7 ms, with 144 bytes of spills.
- **#55 and #56.** Measured in the ceiling scope, seed 20261026:
  - #55: 9.39 ms on main, 9.23 ms here (0.82x);
  - #56: 7.12 ms on main, 6.91 ms here (0.84x).

  Both stay below.
- **Small and sanitizer checks.** tf32_small.py adds two geometries of the new class:
  - OC 128, OW 132, plane 4 mod 8, a 4-column tile and a partial batch;
  - OC 96, a bias and plane 0 mod 8.

  Both pass natively at residues 0 and 4. compute-sanitizer memcheck, racecheck and synccheck report 0 errors on them.

## Value premises: the guard-free kernel for #55 and #56 (#462)

A `kcert.source-contract/v2` contract is the v1 contract plus per-argument value premises.
[`workload.premised_contract`](workload.py) states one premise, on exactly the two arguments the TF32 guard reads:

> **R:** every input and every weight word is a finite binary32 value with |x| < 2^56.

- **Why this premise.** R is the guard's own condition: `tc_smallb`, magnitude bits below `0x5b800000`.
  - `ValuePremise.value_premise_small` proves that R implies the guard.
  - `tc_small_value_premise` proves the converse, so R is the weakest premise of this form.
  - There is no sign condition. `torch.randn` activations and trained, signed weights are inside R.
- **Outside R.** NaN and infinity are outside R, and so is |x| >= 2^56.
  - `validate-caller` refuses such a caller (`value_premises: refused`) when its premised views hold at most 524288 words.
  - Larger callers are device-resident: their host bytes are not their data, so they are reported as `not-checked`. For those, experiment_tf32.py `--premised` checks R on the device, outside the timed region, and refuses to time a caller outside R.
- **What the theorem covers.** Under R, `Tf32ConvPremisedRefinement.source_api_tf32_conv_guard_free_refinement` gives the guard-free kernel the guarantees of the guarded one, so the results are **correct for inputs in R**.
  - The guard-free kernel has no weight guard pass, no per-tile input vote and no exact fallback.
  - It rounds both fragments in registers.
- **Which stages get it.** The premised selection prints the guard-free kernel only for the direct layout outside the split class. v1 sessions are unchanged: the TF32 conv emission corpus, run with v1 contracts, gives 94 of 94 byte-identical emissions against main `07ae767f`.

Original shape, one resident device-event scope per seed, medians in ms (seed 20261026 / 20261027).
evidence/tf32-premised-462.json:

| L1 | guard-free (v2, under R) | registered (v1) | eager (TF32 pinned) | compile (TF32 pinned) | ratio, guard-free / v1 | label |
|---|---|---|---|---|---|---|
| 55 | 8.16 / 8.18 | 9.21 / 9.24 | 7.44 / 7.46 | 11.49 / 11.48 | 0.912 / 0.912 vs 0.807 / 0.807 | **below** |
| 56 | 6.26 / 6.31 | 7.03 / 7.08 | 34.84 / 35.03 | 5.80 / 5.79 | 0.926 / 0.918 vs 0.824 / 0.817 | **below** |

- **Checks.** Both kernels pass the complete checks of every run: every output within `tg_output_budget` of the source chain, 0 pinned-allclose violations against the TF32 eager reference, and every input, weight, inactive-output and guard byte unchanged. These hold at 1024, 129 (OC+1) and 0 active rows, with 256 sampled exact contract checks at 1024 rows.
- **Resources.** The guard-free kernel uses 255 registers with a 120–128-byte stack.
- **What the premise is worth.** About 1.0 ms on #55 and 0.75 ms on #56. Both stay below 0.95x.
  - On #56 the result matches the #458 free-guard bound `regbare` (0.923 / 0.912).
  - On #55 it is below that bound (0.948 / 0.953), which was measured on pre-rounded words.
- **The guard itself, before register rounding** (hand-edited prototypes, before #454, in the #462 thread):
  - The guard alone is worth about 0.2 ms on #55 and nothing on #56.
  - The weight guard runs once per block, not per tile.
  - Most of the gain above comes from rounding in registers, which the premise makes exact on every word.
- **Small and sanitizer checks.** tf32_small.py `--native --premised` passes on all 12 small geometries, and every caller outside R is refused. compute-sanitizer memcheck, racecheck and synccheck report 0 errors on the premised OC 32 and OC 128 kernels.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_conv_standard/experiment_tf32.py --problem 55 --premised --with-v1 --seed 20261026 --output OUT/55
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_conv_standard/tf32_small.py --native --premised --skip-refusals --output OUT/small
```

## NHWC TF32 pipeline for #55, #56 and #69 (#470)

[nhwc.py](nhwc.py) builds a checked mixed `SourcePipeline` of three stages over the caller's unchanged NCHW
input and weight:

1. **Stage 0, exact.** The NCHW → NHWC transpose, in output-fold form, through `contraction.ordered_fp32_conv`
   with the 2-integer transpose launch `[TP, GRID]`.
   - Native emission is the tiled transpose kernel (emit/TransposeTilesPrinter.v):
     128 pixels × all channels per tile, channel rows read 32 words per warp load, four-channel 16-byte stores
     (word stores when the output pointer is not 16-byte aligned).
   - `source_api_transpose_refinement` ([core/TransposeRefinement.v](../../../../../src/core/TransposeRefinement.v)) is exact
     and has no premise. Every output word is the caller word at the transposed index, and every maximal run of the
     machine ([spec/machine/TransposeTiles.v](../../../../../src/spec/machine/TransposeTiles.v)) publishes each output once.
2. **Stage W, exact.** The KRSC weight gather, through `loop.parallelize`. For #69 it reads the transposed layout
   at the reversed tap.
3. **Stage 1, `a100-tf32-mma/v1`.** The NHWC convolution, read as the existing 2D template with one input channel
   and width `W*IC`, under the v2 value premises.
   - Native emission is the guard-free row-run kernel (emit/Tf32RowConvPrinter.v),
     which writes NCHW directly.
   - The stage relation is `Tf32PipelineStage.tr_mixed_stage_sound`. It applies when the premises hold on the words
     stage 1 reads.

Shared files changed, all additively:
- `forms/ordered_tile_conv/Extension.v`: the 2-integer request.
- `core/OrderedTileConvEmission.v`: the transpose selection first. `tt_print_contract_other_requests` proves that
  every other request prints exactly as before.
- `emit/Tf32PremisedPrinter.v` and `core/MixedSourcePipeline.v`: the premised row-run stage.

### Original shapes (A100, GPU 1)

experiment_nhwc.py runs the three verified stage cubins on resident buffers. After every
launch it checks:
- the NHWC and KRSC workspaces are bitwise correct;
- every workspace word is inside the stage-1 premise;
- every output is within `tg_output_budget` of the TF32 source chain;
- the pinned allclose against TF32 eager holds, with 0 violations;
- input, weight, guard and inactive bytes are unchanged;
- fresh-process replay passes.

Device-event medians in ms, seeds 20261026 / 20261027, timed interleaved with eager and warmed `torch.compile` of
the pinned Model. Evidence is in evidence/nhwc-pipeline-470.json.

| L1 | KDSL pipeline | stage 0 / stage 1 | eager | compile | ratio | label |
|---|---|---|---|---|---|---|
| 56 | 5.23 / 5.24 | 0.35 / 4.88 | 36.5 / 36.7 | 5.80 / 5.82 | 1.11× / 1.11× | **win** |
| 55 | 8.15 / 8.15 | 1.35 / 6.79 | 7.92 / 7.91 | 11.92 / 11.91 | 0.973× / 0.970× | parity (within 3%) |
| 69 | 7.42 / 7.46 | 0.67 / 6.74 | 6.92 / 6.96 | 7.70 / 7.73 | 0.932× / 0.932× | below 0.95× |

These are the #470 numbers. After #474 (below), the results are: #56 1.12× (win), #55 0.974× (parity) and #69 0.977× (parity).

- **Ceilings.** The hand-written NHWC prototype (ceiling_nhwc.cu,
  evidence/nhwc-ceiling-470.json) reaches ≈1.00× on #55, 1.25× on #56 and 1.21× on #69.
- **The direct NCHW TF32 kernel.** With the #469 sector-aligned epilogue it takes 9.23 ms on #55 (0.82×) and
  6.91 ms on #56 (0.84×) in the ceiling scope. The NHWC pipeline is faster on both.
- **#69 is below 0.95×.** Stage 1 alone takes 6.74 ms, about the whole eager time (6.92 ms). OW = 260 gives
  tiles of 5 rows × 24 columns, using 92% of the slots, and the transpose adds 0.67 ms.
- **Sector alignment (#469).** A measurement-only variant writes every output row at a multiple of 8 words. It
  gains 1.9% on #69, 1.8% on #55 and nothing on #56, and that is the upper bound. The machine's 2D tiles fix the
  segment ends: #69's 24-column segments start 4 words off on odd rows, and they already use 16-byte stores. So a
  #469-style read-out would not remove those partial sectors.
- **Transpose stage.** 1.35 ms on #55, against 1.29 ms for a device copy of the same bytes. The previous
  `loop.parallelize` gather took 3.49 ms.

### k1 fragment loads after the copy issue (#474)

`tr_tile_loop` in emit/Tf32RowConvPrinter.v now prints the k1 fragment loads
(`tr_frags "k1"`) after the `scf.if chlive` copy issue and its `cp.async.commit.group`, not before them.

- **Why it helps.** ptxas can now interleave the k1 `LDSM` and rounding with the k0 HMMAs. Before, the main loop
  stalled on the LDSM → round → HMMA latency (`wait`/`short_scoreboard`).
- **What changes.** The same lines are printed in a different order, and the stage-1 spill goes away (#69: 24 stack
  bytes before, 0 now). The machine and the proofs are unchanged; no proof unfolds `tr_tile_loop`.
- **Which emissions change.** Only the row-run emissions: #55, #56 and #69 stage 1, and the 7 `nhwc_small.py`
  geometries. Each has the same byte count as before.
  - The other 34 premised cases of premised_emission_corpus.py are byte-identical
    against main `f137d574`. These are the direct guard-free kernels, and the small shapes refused by both.
  - So are the 96 v1 TF32 conv/split cases and the 18 ordered conv/phase cases.
- **Prototype.** The #69 cubin is byte-identical to the hand-edited prototype measured in #474.

Original shape, complete checks, one fresh process per seed, medians in ms (seeds 20261026 / 20261027). Load
average 0.8–4.0 (other users). Evidence: evidence/nhwc-pipeline-474.json.

| L1 | KDSL pipeline | stage 0 / stage 1 | eager | compile | ratio | label |
|---|---|---|---|---|---|---|
| 56 | 5.16 / 5.16 | 0.35 / 4.81 | 36.8 / 36.7 | 5.80 / 5.79 | 1.124× / 1.123× | **win** (re-validated) |
| 55 | 8.15 / 8.12 | 1.35 / 6.80 | 7.94 / 7.91 | 11.94 / 11.92 | 0.974× / 0.973× | parity (within 3%, re-validated) |
| 69 | 7.13 / 7.15 | 0.67 / 6.47 | 6.96 / 6.98 | 7.74 / 7.75 | 0.977× / 0.976× | **parity (within 3%)** |
| 69, second run | 7.15 / 7.16 | 0.67 / 6.48 | 6.97 / 6.99 | 7.75 / 7.77 | 0.976× / 0.976× | |
| 69, main `f137d574` | 7.43 / 7.47 | 0.67 / 6.75 | 6.92 / 6.96 | 7.72 / 7.72 | 0.932× / 0.932× | (same window) |

- **#69 is now parity (within 3%).** The ceiling is 1.21× (the hand-written NHWC prototype above).
- **#55 and #56.** Unchanged within noise. Stage 1 of #56 is 1% faster.
- **Small checks.** All 7 `nhwc_small.py` geometries pass again: 126 native cases, 2,111,124 checked outputs and
  51 callers outside the premise refused.
- **Sanitizers.** memcheck, racecheck and synccheck report 0 errors on the `--smoke` subset. They ran after a plain
  run that compiles the cubins, with `--target-processes application-only --launch-timeout 0`.

### Small and sanitizer checks

- transpose_small.py, evidence evidence/transpose-small-470.json:
  - 6 geometries: C = 8 to 88, tiles of 32, 64 and 128 rows, persistent and one-tile-per-block grids.
  - Every bit pattern of input word, 7 active-row counts per geometry, and residues 0 and 4 natively.
  - 78 native cases, with every output, guard and input byte checked.
  - Model checks of the source, and fresh-session replay.
  - 5 refusals outside the printable class.
- nhwc_small.py, evidence evidence/nhwc-small-470.json: the row-run
  kernel natively at residues 0 and 4, with 4096-byte guards.
  - All 7 geometries pass: the #55, #56 and #69 forms, padding with interior tiles, odd OW, and strided, dilated and padded rows.
  - 126 native cases and 2,111,124 checked outputs, each within the chained envelope and `tg_output_budget`.
  - 51 callers outside the premise, all refused.
  - Modeled-source checks ran on geometries 0–2 only. On the others the interpreter exceeds the 30-minute request limit, so they ran with `--no-model`.
- compute-sanitizer memcheck, racecheck and synccheck report 0 errors on the `--smoke` subsets of both, with
  `--launch-timeout 0` (evidence/nhwc-sanitizer-470.json).
- API tests: test_transpose_tiles_source_api.py and
  test_tf32_row_conv_pipeline_api.py.

## Pipelined TF32 kernel for deep VGG/AlexNet layers

`emit/Tf32ConvPrinter.v` prints a pipelined kernel (`tg_pipeb`, `tg_prefetch_chunks`) for one class of shapes. The class is the padded unit-stride direct window (`tg_splitb`) without a bias, with channel blocks of more than 64 channels and at least 1024 contraction terms. That covers the VGG16 layers from 128 input channels on, and AlexNet conv2-conv5.
- **Changes.**
  - The pipeline has four cp.async stages instead of three.
  - The fragments of each mma step are loaded before the instructions of the previous step. This includes step 0 of the next chunk, which is loaded right after the chunk barrier.
  - Everything else is the earlier kernel: the machine, plan, geometry, guard, fallback, epilogue, and every instruction with its operands and its order per accumulator.
- **Selection by shape.** VGG 64→128 channels at 112×112 has 576 terms, so it stays outside the class. The fourth stage made it 10% slower; it keeps the earlier kernel byte for byte. A shape with a bias also keeps the earlier kernel: its geometry is selected under the static shared-memory limit, which four stages can exceed.
- **Emission corpus.** All 96 cases of `kernelbench_conv_transpose_common/emission_corpus.py` are byte-identical, because no corpus shape is in the class.
- **Outputs.** The new kernel's outputs are bitwise equal to the earlier kernel's on all 15 layers below.

A100 timing, GPU1 under the lock, guarded v1 contract. Times are device-event medians in ms of the receipt-built cubin. Errors are the maximum absolute error against FP64. Evidence: evidence/tf32-pipelined-timing.json.

Batch 10, grid 216:

| layer | before | after | cuDNN TF32 | KDSL err | cuDNN err |
|---|---|---|---|---|---|
| vgg512_28 | 0.818 | 0.781 | 0.384 | 8.286e-3 | 8.304e-3 |
| vgg512_14 | 0.393 | 0.336 | 0.160 | 6.925e-3 | 6.908e-3 |
| vgg256_56 | 0.693 | 0.572 | 0.377 | 6.094e-3 | 6.093e-3 |
| vgg256_28_in | 0.359 | 0.322 | 0.239 | 5.459e-3 | 5.465e-3 |
| vgg128_112 | 0.681 | 0.517 | 0.438 | 4.573e-3 | 4.575e-3 |
| vgg128_56_in | 0.377 | 0.304 | 0.217 | 3.880e-3 | 3.880e-3 |
| vgg64_112_in (outside the class) | 0.361 | 0.361 | 0.268 | 2.807e-3 | 2.807e-3 |
| alex2 | 0.270 | 0.237 | 0.160 | 5.099e-3 | 5.104e-3 |
| alex3 | 0.169 | 0.167 | 0.074 | 5.064e-3 | 5.064e-3 |
| alex4 | 0.244 | 0.242 | 0.093 | 7.332e-3 | 7.335e-3 |
| alex5 | 0.240 | 0.244 | 0.081 | 5.771e-3 | 5.769e-3 |

AlexNet at batch 1024, grid 432:

| layer | before | after | cuDNN TF32 |
|---|---|---|---|
| conv2 | 17.44 | 15.31 | 6.99 |
| conv3 | 6.50 | 6.44 | 2.70 |
| conv4 | 9.33 | 9.49 | 4.12 |
| conv5 | 7.09 | 6.08 | 3.03 |

In the conv2 batch-1024 run, cuDNN picked a non-TF32 kernel: its error is 6.8e-6. Its time is still listed.

Checks:
- tf32_pipelined_small.py runs the `tf32_small.py` checks over five one-block geometries of the class. These cover final chunks of two and of one step, a partial batch, and vector copies with a shifted origin. Run it with `--native`, and with an unlimited stack for the compiler's caller validation.
- `tf32_block_guard.py --in-channels 128` runs the multi-block guard check in the class: OC 256 in two blocks of 128, 1152 terms. All pass.

## Files

- [workload.py](workload.py): the problem table (`VARIANTS`) and the source, contract, witness and small-caller generator (`Conv`).
  - The source is the #366 TF32 Conv1d form, generalized to N-D windows, stride, dilation, padding (the #86 skip-select with a `remui`-wrapped address) and bias.
  - With one spatial dim and none of those features, it is byte-identical to the #366 source.
- [reference.py](reference.py): the integer-rational oracle. It uses the #82 FMA and `tf32-rna/v1`, and computes input coordinates from the PyTorch definition.
- run.py: the CPU checks.
  - Original-shape intake and the TF32 request.
  - At two small capacities per problem: intake, then 52 complete callers on the modeled source, then the same callers on the `loop.map_output_folds_tiled` candidate, then fresh replay.
  - The candidate's modeled execution is fuel-bounded at 10^6. Callers beyond that bound answer `caller-rejected` and are recorded as `beyond-model-fuel`.
- probe.py: the one-property-at-a-time refusal probes on the accepted Conv1d template, plus the printer size bound. Results are in evidence/refusals.json and evidence/refusals-unlimited-stack.json.
- reference_settings.py: run with CUDA hidden, it records the precision defaults and the module-initialized weight hashes (evidence/reference-settings.json).
- ceiling_overlap.py, store_pattern_bench.cu and sector_evidence.py: the #469 ceiling probe, the store-pattern microbenchmark and the evidence collector.
- [nhwc.py](nhwc.py), experiment_nhwc.py, transpose_small.py, nhwc_small.py and ceiling_nhwc.py / ceiling_nhwc.cu: the #470 NHWC pipeline, its original-shape harness, small checks and ceiling probe.
- premised_emission_corpus.py: the v2 (premised) TF32 conv emissions compared across compiler executables (#474).
- packages.py: regenerates each package's fixture, `problem.json`, evidence and README.
- upstream/eval.py and upstream/LICENSE: the pinned evaluator and license, shared by all 11 packages. Each package keeps its own model file and license copy.

## Reproduce (CPU only)

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES= <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_conv_standard/reference_settings.py --output bench/problems/kernelbench_conv_standard/evidence/reference-settings.json
python3 bench/problems/kernelbench_conv_standard/probe.py --output OUT/probe --dense76
python3 bench/problems/kernelbench_conv_standard/probe.py --output OUT/probe --unlimited-stack
python3 bench/problems/kernelbench_conv_standard/run.py --output OUT/checks
python3 bench/problems/kernelbench_conv_standard/packages.py --checks OUT/checks --readme
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv_standard_packages.py
```
