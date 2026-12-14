---
name: contraction.strided_leaf
kind: subgraph
version: 1
category: subgraph
targets: [h100@v0]
policies: [tf32-rne/v1, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.strided_leaf` (v1)

```python
session.lower(
    stages, "contraction.strided_leaf", *, names=None, policy=None,
    variant=None,            # "direct_rne" | "direct_rne_epilogue" | "weight_stream_rne"
                             # | "wide_pointwise" | "wide_tma_rne" | "fused_leaf" | "compact_volume"
    grid=132, tile_rows=None, tile_columns=None, split_k=None, workspace=None,
    wide_store=False, k_unroll=1, raster=None, operand_stages=None,
    operand_path=None, local_publication=None, leaf_columns=128, step_order=(),
)
```

Lowers a Hopper contraction or contraction-plus-tail subgraph (1, 2, 9, or 14 stages) into TMA-fed `wgmma` `native_launch` kernel(s). Emits either TF32-RNE kernels under `tf32-rne/v1` (`tf32-rne-wgmma-wide-output-budget/v1`, `tf32-rne-split-k-partials/v1`) or RNA-based `wgmma` kernels under `a100-tf32-mma/v1` (`wide_pointwise`, `compact_volume`), dropping dead internal intermediates.

**Parameters**
- **`stages`** (`Sequence[str]`) — 1, 2, 9, or 14 contiguous unlowered stages (`direct_rne`, `direct_rne_epilogue`, `weight_stream_rne`: 1; `wide_pointwise`, `wide_tma_rne`, `fused_leaf`: 2; `compact_volume`: 9 or 14 phases + finish tail).
- **`variant`** (`str | None`) — Contraction template selector; inferred from arity and schedule keywords if omitted.
- **`grid`** (`int`) — Persistent CTA grid size (default `132`).
- **`tile_rows`**, **`tile_columns`** (`int | None`) — For `direct_rne` and `direct_rne_epilogue` without `tile_columns`, `tile_rows=64` selects 64-row single-warpgroup tiles (`64x128` or `64x256`, default `128`); with `tile_columns`, `(tile_rows, tile_columns)` must be `(64, 64)`, `(64, 128)`, or `(128, 64)` (small TN schedule).
- **`split_k`** (`int | None`) — Slice count (`2 <= split_k <= 1024`) for TN split-K (`direct_rne` or `direct_rne_epilogue`); requires `workspace` and forbids other schedule keys. Emits 2 stages (`tn_split_partials` with `grid_z=split_k` and `reduce` with `block=256`).
- **`workspace`** (`str | None`) — Name of a declared internal `f32` buffer disjoint from all live stage arguments; required by `split_k` and `weight_stream_rne`.
- **`wide_store`**, **`k_unroll`**, **`raster`**, **`operand_stages`**, **`local_publication`** — Schedule selectors for `direct_rne` / `wide_tma_rne`: `wide_store=True` enables wide output stores, `k_unroll=4` unrolls K by 4, `raster="column-first"` switches CTA rasterization, `operand_stages=6` selects a 6-stage operand ring, `local_publication="tma"` uses TMA store publication.
- **`operand_path`** (`str | None`) — For `direct_rne_epilogue`, `"register-a"` forces the register-A operand path.
- **`leaf_columns`**, **`step_order`** — Strided reduction leaf width and permutation for `fused_leaf`.

**Returns**
- `Session` with the slice replaced by 1 (`direct_rne`, `direct_rne_epilogue`, `wide_pointwise`, `wide_tma_rne`, `fused_leaf`), 2 (`split_k`, `weight_stream_rne`), or `N_phases + 1` (`compact_volume`) `native_launch` stages.

**Input -> Output IR**
```mlir
// Input (1-stage GEMM or 2-stage GEMM -> pointwise/strided-leaf tail)
//   gemm(%A, %B, %tmp, %M, %N, %K) [-> tail(%tmp, ..., %out)]

// Output (1 or 2 native_launch stages; TMA descriptors passed via grid-constant)
//   wide_tma_rne(%A, %B, %out, %M, %N, ..., %tma_a, %tma_b)  // wgmma TF32-RNE, smem=0
```

**Notes**
- Requires `h100@v0` and records device premise `h100_mma_tf32_numerical_conformance` on every `wgmma` stage.
- `weight_stream_rne` emits a bitwise-exact padding pre-pass (`stream_pad_weight`, `block=256`) into `workspace` followed by a weight-streaming `wgmma` GEMM with an image-dimension TMA map.
- `direct_rne` and `wide_tma_rne` require Hopper TF32-RNE value premises (`finite-magnitude` and `no-subnormal`) and 16-byte-aligned TMA strides; deployment callers are re-verified via the cached Coq `*_caller_check`.

**Raises**
- `Rejected(code="non_adjacent" | "already_lowered")` — Non-contiguous slice or already-lowered stage.
- `Rejected(code="policy_not_allowed")` — Required policy (`tf32-rne/v1` or `a100-tf32-mma/v1`) not in `Session.allowed_policies`.
- `Rejected(code="live_intermediate")` — Dropped intermediate or `workspace` overlaps a live stage argument.
- `Rejected(code="invalid_params" | "unsupported_variant")` — Invalid `split_k`, `(tile_rows, tile_columns)`, `operand_path`, missing internal `f32` `workspace`, or unsupported variant.
- `Rejected(code="template_refused")` — Non-H100 target, missing value premises, mismatched GEMM/tail AST, or Coq caller/emission check refusal.
