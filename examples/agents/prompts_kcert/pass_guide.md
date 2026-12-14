# KCert A100 Pass Reference Guide

Because you cannot browse external documentation during search, this guide summarizes the applicability conditions, ordering rules, parameter constraints, and minimal examples for every active A100 pass family in KCert.

---

## 1. Pass Ordering Rules (Critical)

1. **Graph rewrites first (serial → serial):** `reorder`, `prune_dead`, `fuse`, `expand` only operate on unlowered `serial` stages.
2. **Pre-lowering serial hints on INNER loops of `loop.map_output_folds*` ONLY:** `floating.ordered_max`, `index.narrow_readonly`, and `loop.unroll_hint` apply ONLY to **inner** serial loops of reduction/pooling/norm stages lowered by `loop.map_output_folds*`. **NEVER** apply `loop.unroll_hint` or `index.narrow_readonly` before `loop.parallelize` OR before any `contraction.*` pass — both refuse stages that were already modified by a hint pass.
3. **Post-lowering vectorization after mapping:** `loop.vectorize` MUST be applied **after** `loop.parallelize` (never at `action_index: 0` on a serial stage!). Because `loop.parallelize` prepends 7 thread/block index instructions, the mapped loop's numeric site shifts by `+7` (e.g., `[3]` → `[10]`, `[4]` → `[11]`).
4. **Whole-stage passes use `at: []` on an UNMODIFIED serial stage:** Every `contraction.*`, `loop.warp_*`, and `loop.persistent_rnn` pass targets the root stage (`"at": []`) with NO prior `index.narrow_readonly` or `loop.unroll_hint` on that stage.
5. **Every stage must be lowered:** Leaving any `serial` stage unlowered is refused at `Session.build()`.

---

## 2. Elementwise & Pointwise Stages

### `loop.parallelize`
- **Applies to:** Independent flat serial elementwise loop (NO inner `iter_args` reduction loop).
- **Refuses:** Stages with an inner reduction fold (`iter_args`) — use `loop.map_output_folds*` instead.
- **Params:** `at`: loop label (e.g. `"elem"`, `"row"`) or `[site]`; `params`: `{"grid": int, "block": int}` (`block` in `{64, 128, 256, 512, 1024}`, `grid` up to `2147483647` for 1D x-grid, e.g. `65535` or `458752` for large tensors).
- **Example:**
```json
{"op": "lower", "stage": "act", "pass": "loop.parallelize", "at": "elem", "params": {"grid": 65535, "block": 256}}
```

### `loop.vectorize`
- **Applies to:** An **already-parallelized** (`normalized-gpu`) 1D elementwise loop (including activations like `gelu`, `softplus`, `relu`, and pointwise epilogues). Vectorizing to `width=4` (`float4`) or `width=8` is the main bandwidth optimization for 1D elementwise stages!
- **Refuses:**
  - Unlowered serial stages (must come AFTER `loop.parallelize`).
  - Passing `"at": "elem"` (label) after `loop.parallelize` — you MUST pass the numeric site `[initial_serial_site + 7]` (e.g., if `elem` was `[3]` before `loop.parallelize`, pass `"at": [10]`; if `[4]`, pass `"at": [11]`).
  - Stages containing `math.sqrt`, `math.fma`, integer/float casts (`index_cast*`, `sitofp`, `uitofp`, `ext*`, `trunc*`), general `scf.if`, nested `scf.for`, or non-direct output stores. (Guarded software unary `scf.if` like `softplus`/`gelu` IS accepted.)
- **Params:** `at`: `[initial_serial_site + 7]`; `params`: `{"width": 4}` (or `8`).
- **Example (after `loop.parallelize` at `[4]`):**
```json
[
  {"op": "lower", "stage": "epilogue", "pass": "loop.parallelize", "at": [4], "params": {"grid": 65535, "block": 128}},
  {"op": "lower", "stage": "epilogue", "pass": "loop.vectorize", "at": [11], "params": {"width": 4}}
]
```

---

## 3. Reduction, Pooling, Norm, and Scan Stages

### `loop.map_output_folds` / `loop.map_output_folds_tiled` / `loop.map_output_folds_lanes`
- **Applies to:** Serial stages with two independent outer output loops enclosing a **readonly** inner serial reduction fold (`scf.for ... iter_args(...)`), e.g. `mean_partial`, `var_partial`, `mean_final`, `sum`, `pool`, `softmax`, `conv1d`.
- **CRITICAL (`loop.map_output_folds` vs `loop.map_output_folds_tiled`):**
  - Plain `loop.map_output_folds` ONLY accepts single-slot row-major stores (`row * P + col`) and **REFUSES** strided / multi-slot stores `(S*P)*row + k*P + col` (`S > 1`, common in `softmax` and norm-broadcast stages).
  - **`loop.map_output_folds_tiled`** accepts BOTH row-major (`S=1`) AND strided / multi-slot stores `(S*P)*row + k*P + col`, plus optional `"strings": ["static_launch"]`. **If `loop.map_output_folds` refuses a reduction/norm/softmax stage with `unproved-premise`, switch to `loop.map_output_folds_tiled`!**
- **Refuses:**
  - Targeting an inner loop label (`"col"`, `"k"`) — MUST target the **outermost output loop** (e.g. `"row"`, `"loop0"`, or `[6]`).
  - Carried row scans where stores happen *inside* the `iter_args` loop (`cumsum`, `masked_cumsum`) — use `loop.stage_row_scans` instead.
- **Params:**
  - `loop.map_output_folds`: `at`: outermost output loop label; `params`: `{"groups": int, "block": int}` (exact 2 ints, row-major stores only, e.g. `groups=1024, block=256` or `groups=32, block=32`).
  - `loop.map_output_folds_tiled`: `at`: outermost output loop label; `params`: `{"integers": [groups, block, column_tiles]}` (all 3 required) with optional `"strings": ["static_launch"]` / `["static_grid"]` / `["static_block"]` (e.g. `{"integers": [16, 128, 128], "strings": ["static_launch"]}`). **Important:** when passing `"strings"`, always use `"integers": [...]` (do not mix `strings` with `groups`/`block`/`tiles` kwargs).
  - `loop.map_output_folds_lanes`: `at`: outermost output loop label; `params`: `{"integers": [row_groups, column_tiles, row_lanes, column_lanes]}` (e.g. `[32, 32, 1, 256]`; row-major stores only).
- **Example:** Use `loop.map_output_folds` for simple row-major reductions, or `loop.map_output_folds_tiled` for strided/multi-slot stores (softmax/norm) or static-launch specialization. Optionally add `index.narrow_readonly` / `loop.unroll_hint` on an *inner* loop later as an optimization — and drop them if `loop.map_output_folds*` refuses afterward:
```json
[
  {"op": "lower", "stage": "moments", "pass": "loop.map_output_folds_tiled", "at": "row", "params": {"integers": [1024, 128, 16], "strings": ["static_launch"]}}
]
```
  With optional inner-loop pre-hints (only when accepted on that stage):
```json
[
  {"op": "lower", "stage": "moments", "pass": "index.narrow_readonly", "at": [17, 2, 7], "params": {"integers": [32]}},
  {"op": "lower", "stage": "moments", "pass": "loop.unroll_hint", "at": [17, 2, 7], "params": {"count": 2}},
  {"op": "lower", "stage": "moments", "pass": "loop.map_output_folds", "at": "row", "params": {"groups": 1024, "block": 256}}
]
```

### Pre-lowering Serial Hints (`index.narrow_readonly`, `loop.unroll_hint`, `floating.ordered_max`)
- **`index.narrow_readonly`:** Serial inner loop with straight readonly index arithmetic (before `loop.map_output_folds*` ONLY); `at`: inner loop path; `params`: `{"integers": [32]}` (optional `"strings": ["wide_sums"]`). Refuses if the loop has no narrowable 64-bit index arithmetic or contains `memref.store` / nested `scf.for` / `scf.if`.
- **`loop.unroll_hint`:** Serial inner loop with no existing unroll attribute (before `loop.map_output_folds*` ONLY); `at`: inner loop path; `params`: `{"count": 2..64}`.
- **`floating.ordered_max`:** Serial max-reduction loop (`max_pool`, `max_reduce`); `at`: inner max loop path; `params`: `{}`. Apply before `loop.unroll_hint` and `loop.map_output_folds`.

### Warp-Row, Row-Scan & Persistent-RNN Passes
- **`loop.stage_row_scans`:** Strict FP32 carried row scan (`cumsum`, `masked_cumsum`); `at`: outer row loop (`"row"` or `[4]`); `params: {"integers": [rows_per_wg, chunks_per_tile]}` with `1 <= rows_per_wg <= 16`, `1 <= chunks_per_tile <= 8`, `rows_per_wg * chunks_per_tile <= 64`, `columns % (32 * chunks_per_tile) == 0`, empty `strings`. **CRITICAL for `masked_cumsum`:** `chunks_per_tile` MUST be a multiple of 4 (`4` or `8`, e.g. `[8, 4]`, `[4, 8]`, `[16, 4]` — `[8, 2]` is refused!). For plain `cumsum`, `[8, 2]`, `[8, 4]`, `[4, 8]` all work.
- **`loop.warp_fold_tree`:** `at: []`, `params: {"integers": [32, warps]}` (`lanes=32` first, `warps` 1..32, e.g. `[32, 16]`).
- **`loop.warp_row_softmax`:** `at: []`, `params: {"integers": [lanes, warps], "strings": ["tree"]}` or `["single"]` (`lanes` 1..32, `warps` 1..32, e.g. `[32, 8]`).
- **`loop.warp_row_layernorm`:** `at: []`, `params: {"integers": [lanes, warps]}` (`lanes` 1..32, `warps` 1..32, empty `strings`).
- **`loop.persistent_rnn`:** Persistent GRU/LSTM recurrence stage (`*persistent_gru*`, `*persistent_lstm*`); `at: []`, `params: {"integers": [units, groups, threads]}` (`0 < units, groups <= threads <= 1024`, e.g. `[4, 2, 256]` for GRU, `[4, 5, 256]` for LSTM).

---

## 4. GEMM & Convolution Contraction Passes (ALL require `at: []` on an UNMODIFIED serial stage)

**Critical Source-Form Check (FP32 vs. Single-TF32 vs. 3-FMA Split-TF32):**
- Inspect the stage MLIR body:
  - **Plain FP32 `math.fma` or `arith.mulf`+`arith.addf` (NO `arith.bitcast` `4096`/`-8192`):** Strict FP32 stage → `contraction.tf32_*` will ALWAYS be refused (`template_refused`); use `contraction.ordered_fp32_*` with `policy: "exact"`.
  - **Single-TF32 (`arith.bitcast` `4096`/`-8192` with 1 `math.fma` per k-step):** Use `contraction.tf32_mma_gemm` / `contraction.tf32_mma*` with `policy: "a100-tf32-mma/v1"`.
  - **3-FMA Split-TF32 (`arith.bitcast` `4096`/`-8192` with `arith.subf` `hi`/`lo` split and 3 `math.fma` per k-step):** Use `contraction.split_tf32_mma` (GEMM) or `contraction.split_tf32_conv` (conv) with `policy: "a100-tf32-mma/v1"` (`tf32_mma_gemm` refuses split-TF32 and vice versa).
- **Never** run `index.narrow_readonly` or `loop.unroll_hint` before any `contraction.*` pass!

### Strict FP32 GEMM (`policy: "exact"`, `at: []`)
- **`contraction.ordered_fp32_tiles`:** Bare ordered FP32 GEMM (row-major/transposed A or B, no epilogue).
  - `integers`: `[BM, BN, BK, WM, WN, LM, blocks]` — valid A100 configs:
    - Large GEMMs: `[128, 128, 16, 32, 64, 4, 2]`, `[128, 128, 16, 32, 64, 4, 1]`, `[128, 64, 16, 32, 32, 4, 2]`
    - Medium GEMMs: `[64, 64, 16, 32, 32, 4, 1]`, `[64, 64, 8, 32, 32, 4, 1]`, `[64, 32, 16, 32, 32, 4, 1]`
    - Small/skinny `M` or `N` (`M < 64` or `N < 64`): `[32, 64, 40, 16, 64, 2, 1]`, `[16, 64, 8, 16, 64, 2, 1]`, `[8, 64, 8, 8, 64, 2, 1]`
- **`contraction.ordered_fp32_tiles_balanced`:** Balanced last-wave variant for row-major A (no mask, unbatched). Requires **13 integers** `[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2]` (NOT 7!), e.g. `[64, 128, 8, 32, 64, 4, 3, 31, 64, 64, 32, 32, 4]`.
- **`contraction.ordered_fp32_tiles_epilogue`:** Ordered FP32 GEMM with a straight-line scalar epilogue (bias/add/mul/div/fma/select) between the k-fold and the store. Refuses a bare GEMM with no epilogue. Same 7-int tuple.
- **Example:**
```json
{"op": "lower", "stage": "gemm", "pass": "contraction.ordered_fp32_tiles", "at": [], "policy": "exact",
 "params": {"integers": [128, 128, 16, 32, 64, 4, 2]}}
```

### TF32 Tensor-Core GEMM (`policy: "a100-tf32-mma/v1"`, `at: []`)
- **`contraction.tf32_mma_gemm`:** Single-TF32 bare GEMM (1 FMA/k-step; row-major A possibly batched, or unbatched transposed A; row-major/transposed B; optional triangular mask).
  - `integers`: `[grid]` (`1..65535`, e.g. `[108]`, `[216]`, `[432]` — multiples of A100's 108 SMs).
  - Optional `strings` (A100 `sm_80` schedule variants):
    - `["steady-peel"]`: long `BK=16` full-prefetch pipeline with guarded drain (good for large `K`).
    - `["wide-128x256"]`: wider `128×256` output tile (higher reuse on large `N`).
    - `["staged-cs"]`: stages owned `128×128` output tiles through shared memory with cache-streaming `st.global.cs.v4` stores (avoids L2 write-allocate on huge output-bandwidth-bound GEMMs).
    - `["tail-128x128"]`: 256-thread long-pitch TN split-partials `128×128` schedule.
    - `["small-64x64w2"]`: `64×64` 2-warp tile (allows smaller `M >= 64, N >= 64`).
- **`contraction.tf32_mma_gemm_epilogue`:** Single-TF32 GEMM with straight-line scalar epilogue between fold and store. Refuses bare GEMM without epilogue. `integers`: `[grid]` (optional `strings: ["steady-peel"]`), or `[grid, width]` (`width` in `{16, 32, 64}`) ONLY for two-nest GEMM+GroupNorm partials.
- **`contraction.split_tf32_mma`:** 3-FMA split-TF32 precision (`arith.subf` `hi`/`lo` decomposition, 3 FMAs/k-step, `K <= 10240`); `integers`: `[grid]`.
- **Example:**
```json
{"op": "lower", "stage": "gemm", "pass": "contraction.tf32_mma_gemm", "at": [], "policy": "a100-tf32-mma/v1",
 "params": {"integers": [216]}}
```

### Convolution Passes (`at: []`)
- **Strict FP32 (`policy: "exact"`):**
  - `contraction.ordered_fp32_conv`:
    - Direct 2D/3D conv (`7-int` `[BM, BN, BK, WM, WN, LM, blocks]`, e.g. `[64, 128, 4, 32, 64, 2, 1]` or `[64, 128, 16, 16, 64, 2, 1]`).
    - Transposed-conv phase gather (`5-int` `[MB, C, TR, NT, grid]`: `1<=MB<=64`, `NT%C==0`, `(C*TR)%NT==0`, `MB*(C*TR/NT)<=64`, e.g. `[8, 32, 8, 256, 216]` or `[16, 16, 16, 256, 216]`).
    - Winograd (`3-int` `[TR, GROUPS, GRID]`).
    - Transpose tiles (`2-int` `[TP, grid]`: `32<=TP<=256`, `TP%32==0`, e.g. `[128, 16384]` or `[128, 216]`).
  - `contraction.ordered_fp32_conv_epilogue` / `contraction.ordered_fp32_conv_tail`: strict FP32 Conv2d/3d with supported epilogue or checked affine scalar tail; 7-int tuple.
- **TF32 Tensor Core (`policy: "a100-tf32-mma/v1"`, requires TF32-rounded MLIR; `integers: [grid]`, e.g. `[108]`, `[216]`, `[432]`, `[864]`):**
  - **Prefer specialized conv passes BEFORE generic `contraction.tf32_mma`** — each specialized template checks its exact applicability and is often 2–5× faster than generic `tf32_mma` when it matches:
    - `contraction.tf32_window_prerounded` / `contraction.tf32_window_prerounded_periodic` / `contraction.tf32_window_narrow`: fast windowed Conv2d (NEVER for GEMM!). Try `integers: [216]` or `[432]`.
    - `contraction.tf32_row_conv_epilogue` / `contraction.tf32_row_conv_interleave` / `contraction.tf32_row_packed`: generalized row-run Conv2d / Conv+epilogue (NEVER for GEMM!).
    - **Strided transposed-conv phase (`ConvTranspose3d`, e.g. `L2_3`, `L2_26`, `L2_34`):** **ALWAYS try the 2-step `expand(..., via="pack_phase_weights")` + `contraction.tf32_phase_blocktap` FIRST** (3× faster than `tf32_phase_staged` — ~1 ms vs. 3.6 ms!):
      1. `session = session.expand(conv_id, via="pack_phase_weights")` (policy `"exact"`, replaces `conv_id` with `<conv_id>_pack_weights` and `<conv_id>_packed`).
      2. Lower `<conv_id>_pack_weights` with `loop.parallelize` (on its single flat loop, e.g. `grid=216, block=256`; runs in ~6 µs).
      3. Lower `<conv_id>_packed` with `contraction.tf32_phase_blocktap` (`at=[]`, `policy="a100-tf32-mma/v1"`, `grid=216` or `432`).
      - If `expand(..., via="pack_phase_weights")` or `tf32_phase_blocktap` is refused (e.g. `L2_38` where conv reads an internal buffer without caller premises), fall back to `contraction.tf32_phase_epilogue` / `contraction.tf32_phase_staged` (`grid=216` or `432`). **NEVER fall back to `loop.map_output_folds*` on a 3D conv** (it will time out on GPU!).
    - `contraction.tf32_mma`: general fallback for single-TF32 Conv1d, unit-stride unpadded Conv2d/3d, or strided transposed conv. Tune `grid` (`108`, `216`, `432`, `864`) for the hottest convs.
  - `contraction.split_tf32_conv`: 3-FMA split-TF32 conv (`form=3fma-split-tf32-contraction`); requires **2 ints** `integers: [grid, slots]` (`slots` in `{128, 256}`, e.g. `[216, 128]` or `[216, 256]`). Try before `contraction.split_tf32_mma`.
  - `contraction.tf32_wgmma`: **H100 only** — will always be refused on A100!
- **Small FP32 GEMM/BMM tip (`form=fp32-contraction-or-fold`):** When `[128,128,16,32,64,4,2]` or `[64,64,16,32,32,4,1]` is refused on small M/N/K shapes (e.g. ViT/attention `mm`/`bmm`), cascade to smaller configs (`[32,64,40,16,64,2,1]`, `[16,64,8,16,64,2,1]`) BEFORE falling back to `loop.map_output_folds_tiled`.

---

## 5. Graph Rewrites & Passes to Avoid on A100 FP32/TF32

- **`fuse` (`via: "same_index"` or `"horizontal"`):** Stages MUST be **adjacent** (call `reorder` first if not). `same_index` fuses a serial producer + consumer with identical loop nest depth, bounds, and output indexing (will be refused between a 2D GEMM and a 1D flat epilogue). `horizontal` fuses two adjacent independent serial stages with identical loop nests.
- **`expand` (`round_tf32_rna`, `split_k`, `nhwc_layout`, `bn_split_stats`, `winograd_f2x2`, `space_to_depth`):** Require their respective policies (`tf32-rna/v1`, `fp32-split-k/v1`, `fp32-reassociated-conv/v1`, `fp32-reassociated-stats/v1`, `fp32-winograd-f2x2/v1`) — **enabled in `tf32`**, unavailable in strict `fp32` (except `nhwc_layout` with `ic == 1` which is `exact`). Always check `Allowed policies` before calling `expand`.
  - **`round_tf32_rna`:** Rewrites a plain-FP32 contraction stage (`form=fp32-contraction-or-fold`) into TF32-RNA-rounded form (no params, auto-finds the FMA, returns a **new stage id**!) so you can immediately lower it with `contraction.tf32_mma_gemm` / `contraction.tf32_mma*` under `a100-tf32-mma/v1`. Note: if the stage is exact-FP32-only (e.g. `ConvTranspose3d` where cuDNN runs FP32), keep it exact FP32 instead!
- **Certified subgraphs:**
  - `cta.norm`, `cta.stable_row`, `contraction.strided_leaf` are **H100 (`h100@v0`) only** and are unconditionally refused on `a100@v0`.
  - **`reduction.cta_row_reduce`** (**A100+H100**, `policy="fp32-reassociated-stats/v1"`, enabled in `tf32`): **Prefer this over `loop.map_output_folds*` for wide-row reductions** (e.g. JSD, RMSNorm, LayerNorm, softmax, residual+RMSNorm, permute+bias+softmax). Lowers either a single row-fold stage (`[stage_id]`) or 2–8 contiguous elementwise/fold stages (`[s1, s2, ...]`) into one warp-shuffle + shared-memory CTA kernel. Optional params: `warps` (power of 2), `vector_width` (`1` or `4` when `C % 4 == 0`), `rows_per_block` (only with `warps=1`).
  - **`contraction.tf32_mma_bmm`** (**A100**, `policy="a100-tf32-mma/v1"`, plus `"tf32-rna/v1"` for FP32 sources): **Prefer this over `loop.map_output_folds*` for 3D batched contractions / BMM / Mamba-2 `chunk_state`** (supports grouped broadcast `g >= 1` on `B`). Params: `variant="guarded"|"premised"`, `schedule="auto"|"default"|"small-64x64w2"`, `grid=int`. Keep any elementwise producer (like `scale_x`) as a separate stage — do NOT `fuse(via="inline_producer")` into `tf32_mma_bmm`.
  - **`attention.online_softmax`** (**A100+H100**, `policy="fp32-online-softmax/v1"`, enabled in `tf32`): Lowers a contiguous 3-stage `row_max -> exp_sum -> normalize` (`softmax`/`log_softmax`) or 2-stage `logsumexp` slice into one warp-shuffle online-softmax kernel (`mode="row"`, optional `kind`/`rows`/`width`/`steps`/`lanes`/`rows2`).
- **Other passes to ignore on A100 FP32/TF32 KernelBench:** `floating.pack_half2`, `floating.half-dot.fma`, `memory.fp16.*` (FP16-only); `integer.pack_int4_*`, `integer.ternary_dot16`, `integer.packed_dot4`, `loop.reduce_i32_subgroup` (quantized/i32-only); `contraction.tf32_wgmma` (H100-only).
