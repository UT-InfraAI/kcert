# KCert Pass Reference Guide (`a100@v0` & `h100@v0`)

Quick reference of applicability conditions, ordering constraints, and parameter shapes for KCert's verified passes.

---

## 1. Pass Ordering Rules

1. **Graph rewrites first (`serial` → `serial`):** `reorder`, `prune_dead`, `fuse`, `expand`.
2. **Inner-loop hints ONLY before `loop.map_output_folds*`:** `floating.ordered_max`, `index.narrow_readonly`, `loop.unroll_hint`. Never apply before `loop.parallelize` or `contraction.*`.
3. **Vectorize AFTER `loop.parallelize`:** `loop.vectorize` targets numeric site `initial_serial_site + 7` (not the original string label).
4. **Whole-stage passes use `at=[]`:** All `contraction.*`, `loop.warp_*`, and `loop.persistent_rnn` passes target unmodified serial stages at `at=[]`.

---

## 2. Elementwise & Pointwise Stages

- **`loop.parallelize`**: independent flat serial loop (no `iter_args` reduction).
  - `integers=[grid, block]` (`block` in `{64, 128, 256, 512, 1024}`).
  - Typical grids: `65535` (1D flat) or SM multiples (`108`/`216` on A100, `132`/`264`/`396`/`528` on H100/GH200).
- **`loop.vectorize`**: already-parallelized (`normalized-gpu`) 1D elementwise loop.
  - `at=[initial_site + 7]`, `integers=[4]` (`float4`) or `[8]`.
  - Refuses `math.sqrt`, `math.fma`, integer/float casts, nested `scf.for`, and general `scf.if` (accepts guarded software unary `scf.if` like `gelu`/`softplus`).

---

## 3. Reduction, Pooling, Norm, Scan & RNN Stages

- **`loop.map_output_folds`**: two independent outer loops over a readonly inner reduction fold; **row-major single-slot stores only** (`row * P + col`).
  - `at=outer_loop`, `integers=[groups, block]`.
- **`loop.map_output_folds_tiled`**: accepts BOTH row-major and strided/multi-slot stores `(S*P)*row + k*P + col` (softmax, norm, broadcast reductions).
  - `at=outer_loop`, `integers=[groups, block, column_tiles]`, optional `strings=["static_launch"]` / `["static_grid"]` / `["static_block"]`.
- **`loop.map_output_folds_lanes`**: `integers=[row_groups, column_tiles, row_lanes, column_lanes]` (row-major stores only).
- **Pre-lowering inner-loop hints** (before `loop.map_output_folds*` only):
  - `index.narrow_readonly`: `integers=[32]` (optional `strings=["wide_sums"]`).
  - `loop.unroll_hint`: `integers=[count]` (`2..64`).
  - `floating.ordered_max`: `integers=[]` on serial max-reduction loops.
- **`loop.stage_row_scans`**: carried row scan (`cumsum`, `masked_cumsum`).
  - `integers=[rows_per_wg, chunks_per_tile]` (`1 <= rows_per_wg <= 16`, `1 <= chunks_per_tile <= 8`, `rows_per_wg * chunks_per_tile <= 64`, `cols % (32 * chunks_per_tile) == 0`). For `masked_cumsum`, `chunks_per_tile` must be a multiple of 4 (`4` or `8`).
- **Warp-exchange passes (`at=[]`):**
  - `loop.warp_fold_tree`: `integers=[32, warps]` (`warps` `1..32`).
  - `loop.warp_row_softmax`: `integers=[lanes, warps]`, `strings=["tree"]` or `["single"]`.
  - `loop.warp_row_layernorm`: `integers=[lanes, warps]`.
- **`loop.persistent_rnn` (`at=[]`):** `integers=[units, groups, threads]` (`0 < units, groups <= threads <= 1024`).

---

## 4. Contraction Passes (`at=[]` on unmodified serial stage)

### Source-Form Check
- **Plain FP32 (`math.fma` / `mulf+addf`, no TF32 bitcast):** use `contraction.ordered_fp32_*` (`policy="exact"`), or expand with `expand(..., via="round_tf32_rna")` first when TF32 is permitted.
- **Single-TF32 (1 FMA/k-step with TF32 rounding):** use `contraction.tf32_mma_*` (`a100@v0`) or `contraction.tf32_wgmma` (`h100@v0`).
- **3-FMA Split-TF32 (`hi`/`lo` split, 3 FMAs/k-step):** use `contraction.split_tf32_mma` / `contraction.split_tf32_conv`.

### Strict FP32 (`policy="exact"`)
- **`contraction.ordered_fp32_tiles[_epilogue]`**: `integers=[BM, BN, BK, WM, WN, LM, blocks]`.
  - Large: `[128, 128, 16, 32, 64, 4, 2]` or `[128, 64, 16, 32, 32, 4, 2]`.
  - Medium: `[64, 64, 16, 32, 32, 4, 1]`.
  - Small/skinny: `[32, 64, 40, 16, 64, 2, 1]`, `[16, 64, 8, 16, 64, 2, 1]`, `[8, 64, 8, 8, 64, 2, 1]`.
- **`contraction.ordered_fp32_tiles_balanced`**: 13 ints `[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2]`.
- **`contraction.ordered_fp32_conv[_epilogue|_tail]`**: 7-int direct conv, 5-int transposed-conv phase `[MB, C, TR, NT, grid]`, 3-int Winograd `[TR, GROUPS, GRID]`, or 2-int transpose tiles `[TP, grid]`.

### A100 TF32 (`a100@v0`, `policy="a100-tf32-mma/v1"`)
- **`contraction.tf32_mma_gemm[_epilogue]`**: `integers=[grid]` (e.g., `108`, `216`, `432`); optional `strings`: `["steady-peel"]`, `["wide-128x256"]`, `["tail-128x128"]`, `["small-64x64w2"]`.
- **`contraction.tf32_mma_bmm`**: 3D batched contractions / BMM — supported on **both `a100@v0` and `h100@v0`** (`variant="guarded"|"premised"`, `schedule="auto"|"default"|"small-64x64w2"`, `grid=int`).
- **Specialized A100 TF32 convs** (prefer over generic `contraction.tf32_mma`):
  - `contraction.tf32_window_prerounded[_periodic]` / `contraction.tf32_window_narrow`
  - `contraction.tf32_row_conv_epilogue` / `contraction.tf32_row_conv_interleave` / `contraction.tf32_row_packed`
  - Transposed-conv phase: `expand(..., via="pack_phase_weights")` → `loop.parallelize` on pack stage + `contraction.tf32_phase_blocktap` (`grid=216` or `432`); fallback `contraction.tf32_phase_epilogue` / `contraction.tf32_phase_staged`.
- **`contraction.split_tf32_mma`** (`[grid]`) / **`contraction.split_tf32_conv`** (`[grid, slots]`, `slots` in `{128, 256}`).

### Hopper / GH200 TF32 (`h100@v0`, `policy="h100-wgmma-tf32/v1"`)
- **`contraction.tf32_wgmma`**: Hopper warpgroup MMA for GEMM, batched GEMM, and 2D/3D implicit-GEMM convolutions.
  - Typical grids: multiples of Hopper's 132 SMs (`132`, `264`, `396`, `528`).
  - Common schedule strings: `["tma"]`, `["conv"]`, `["conv-pingpong"]`, `["conv-premised"]`, `["presplit-inkernel"]` (gate `presplit-inkernel` on `N >= 128`).
  - Note: `direct_rne_epilogue` (with `tile_rows=64` or `128`) belongs under subgraph `contraction.strided_leaf` (not `contraction.tf32_wgmma`).
  - Always check modified `h100@v0` kernels with `ptxas -arch=sm_90a -O3 --fmad=false -v` (`0` `(C7515)` warnings).

---

## 5. Graph Rewrites & Certified Subgraphs

- **`fuse`**: `via="same_index"`, `"horizontal"`, or `"inline_producer"` (stages must be adjacent — call `reorder` first).
- **`expand`**: `via="round_tf32_rna"`, `"split_k"`, `"nhwc_layout"`, `"pack_phase_weights"`, `"bn_split_stats"`, `"winograd_f2x2"`, `"space_to_depth"`.
- **Certified subgraphs:**
  - `reduction.cta_row_reduce` (`a100@v0` + `h100@v0`, `fp32-reassociated-stats/v1`): wide-row reductions/norms/softmax across 1–8 contiguous stages.
  - `attention.online_softmax` (`a100@v0` + `h100@v0`, `fp32-online-softmax/v1`): contiguous `row_max → exp_sum → normalize` (`softmax`, `log_softmax`, `logsumexp`).
  - `cta.norm` (`a100@v0` + `h100@v0` for `nhwc_bn_stats`; other variants `h100@v0` only): normalized reduction/packing subgraphs.
  - `contraction.tf32_mma_bmm` (`a100@v0` + `h100@v0`, `a100-tf32-mma/v1`): 3D batched contractions / BMM (`variant="guarded"|"premised"`, `schedule="auto"|"default"|"small-64x64w2"`, `grid=int`).
  - `contraction.strided_leaf` (**`h100@v0` only**, `tf32-rne/v1`): Hopper TF32 strided-leaf and direct-RNE subgraphs, including `variant="direct_rne_epilogue"` (with `tile_rows=64` or `128`).
  - `cta.stable_row`: **`h100@v0` only**.

---

## 6. Low-Precision & Integer Passes

- **FP16:** `floating.pack_half2`, `floating.half-dot.fma`, `memory.fp16.*`.
- **INT4 / Ternary / I32:** `integer.pack_int4_*`, `integer.ternary_dot16`, `integer.packed_dot4`, `loop.reduce_i32_subgroup`.
