---
name: expand.split_k
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [fp32-split-k/v1]
dtypes: [fp32]
---

### `expand.split_k` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["split_k"] = "split_k",
    slices: int,
    names: Sequence[str] | None = None,
    policy: str | None = None,
    body: str = "fma",
    transposed: bool = False,
    b_transposed: bool | None = None,
    m: int | None = None,
    n: int | None = None,
    k: int | None = None,
) -> Session
```

Decomposes a serial FP32 GEMM stage `[M, K] x [K, N]` (or `[M, K] x [N, K]`) into 2 serial stages (`partials` + `reduce`) by partitioning the reduction dimension `K` into `slices` contiguous chunks of length `ks = K / slices` accumulated into an internal workspace `memref<(slices*M*N)xf32>`. Verified by `program_expand_split_k_check` under `fp32-split-k/v1` (reassociated FP32 K-slice summation).

**Parameters**
- **`stage`** (`str`) — ID of an unlowered serial GEMM stage with 3 memref parameters (`A`, `B`, `C`), no scalar parameters, and 3 nested `scf.for` loops with static constant bounds `(0..m, 0..n, 0..k, step 1)`.
- **`slices`** (`int`) — Number of K-dimension partitions; must satisfy `slices >= 2` and `k % slices == 0` (`ks = k // slices > 0`).
- **`m`, `n`, `k`** (`int | None`, default `None`) — GEMM dimensions (`> 0`); inferred from the 3 nested static `scf.for` upper bounds if omitted and checked against them if supplied. Buffer extents must equal `m*k`, `n*k`, and `m*n`.
- **`b_transposed`** (`bool | None`, default `None`) — Whether `B` is indexed as `B[col*K + kk]` (`True`) vs `B[kk*N + col]` (`False`); auto-detected from AST load-index products when `None`.
- **`body`** (`str`, default `"fma"`), **`transposed`** (`bool`, default `False`) — Recorded in `checked_params` for recipe replay.
- **`names`** (`Sequence[str] | None`, default `None`) — Optional 2-element list `[partials_id, reduce_id]`; defaults to `[f"{stage}_partials", f"{stage}_reduce"]`.
- **`policy`** (`str | None`, default `None`) — Defaults to `"fp32-split-k/v1"`; must be in `session.allowed_policies`.

**Returns**
- `Session` appending 1 fresh internal `f32` workspace (`extent = slices * m * n`) and replacing `stage` with 2 serial stages (`partials`, `reduce`) under `policy="fp32-split-k/v1"`.

**Input -> Output IR**
```mlir
// Input (1 serial GEMM stage)
func.call @gemm(%A, %B, %C) {kcert.stage = "gemm"}

// Output (2 serial stages + internal workspace %ws : memref<(slices*M*N)xf32>)
func.call @gemm_partials(%A, %B, %ws) {kcert.stage = "gemm_partials"} // row in 0..slices*M, col in 0..N, kk in 0..K/slices
func.call @gemm_reduce(%ws, %C)       {kcert.stage = "gemm_reduce"}   // row in 0..M, col in 0..N, q in 0..slices
```

**Notes**
- Increases exposed outer-loop parallelism from `M * N` to `slices * M * N` in `partials` (beneficial for small-`M`/`N`, large-`K` GEMMs) at the cost of `4 * slices * M * N` bytes of internal scratch memory and a bandwidth-bound reduction pass.
- `partials` encodes `(q, ar) = (row / M, row % M)` with `k_off = q * ks`, proven bijective over `0..K-1` by `split_k_index_bijection`.
- Both output stages remain serial and can be independently lowered (e.g. `partials` with tiled GEMM/MMA, `reduce` with `loop.map_output_folds` or fused with a downstream epilogue via `fuse.same_index`).

**Raises**
- `Rejected(code="unknown_stage" | "already_lowered" | "policy_not_allowed")` — Invalid stage state or disallowed policy.
- `Rejected(code="invalid_params")` — `slices < 2` or `k % slices != 0`.
- `Rejected(code="template_refused")` — Missing/uninferable `(m, n, k)`, memref extent mismatch, or Coq `program_expand_graph_check` / `program_expand_split_k_check` refusal.
