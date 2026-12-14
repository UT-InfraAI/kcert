---
name: cta.stable_row
kind: subgraph
version: 1
category: subgraph
targets: [h100@v0]
policies: [exact, tf32-rne/v1]
dtypes: [fp32, tf32]
---

### `cta.stable_row` (v1)

```python
session.lower(
    stages, "cta.stable_row", *, names=None, policy=None,
    variant=None,         # "tail" | "pipeline" | "ordered_tree" | "serial_residual" | "pooled_max"
    grid=132, warps=8, leaf_columns=256, row_tile=1, vector_width=1,
    exp_profile="fp32-exp-approx/v1", step_order=(), physical_warps=8, threads=128,
)
```

Lowers a contiguous 3- to 6-stage stable row-reduction subgraph (optionally preceded by a Hopper TF32-RNE GEMM) into one or two verified `native_launch` kernels. Row reduction tails preserve exact source-order FP32 words (`fp32-stable-source-order-word/v1`, `fp32-ordered-row-tree/v1`, `fp32-ordered-serial-row-residual/v1`, or `fp32-ordered-pooled-maximum-word/v1`); variants with a fused GEMM producer apply `tf32-rne/v1` under `tf32-rne-wgmma-wide-output-budget/v1`.

**Parameters**
- **`stages`** (`Sequence[str]`) — 3, 4, 5, or 6 contiguous unlowered stage IDs in `@pipeline` order (`tail`: 4 or 5; `pipeline`: 5 or 6; `ordered_tree` / `serial_residual`: 4; `pooled_max`: 3).
- **`variant`** (`str | None`) — Subgraph template selector; inferred from stage arity and ops if omitted.
- **`vector_width`** (`int`) — `1` or `4` for `tail`/`pipeline`; `4` requires row width divisible by 4 and a normalize finalization stage.
- **`exp_profile`** (`str`) — Declared exponential profile: `"fp32-exp-approx/v1"` or `"fp32-exp-software/v2"`.
- **`leaf_columns` / `warps`** (`int`) — Block thread count for the row kernel (`leaf_columns = 32 * warps` if only `warps` is given).
- **`row_tile`** (`int`) — Rows processed per CTA tile (1–32, dividing row capacity; inferred from the reduction loop if omitted).
- **`grid`** (`int`) — Persistent CTA grid size for the TF32-RNE `wgmma` GEMM producer (default `132`).
- **`step_order`**, **`physical_warps`**, **`threads`** — Reduction permutation (`list[int]`), warp count (`ordered_tree`), or block threads (`serial_residual`).
- **`capacity`**, **`width`**, **`matrix`** (`int`) — Optional explicit row capacity, row width, and matrix buffer index for `tail` (inferred from buffer extents if omitted).
- **`names`** (`Sequence[str] | None`) — Optional stage IDs for emitted `native_launch` stage(s).

**Returns**
- `Session` with the matched slice replaced by 1 (`tail`, `pooled_max`) or 2 (`pipeline`, `ordered_tree`, `serial_residual`) `native_launch` stages and dead internal intermediates dropped.

**Input -> Output IR**
```mlir
// Input (4- or 5-stage stable row tail, optionally preceded by a GEMM stage)
//   [gemm ->] max_partial -> max_final -> exp_partial -> exp_final [-> normalize]

// Output (1 or 2 native_launch stages; internal row scratch buffers dropped)
//   [stable_row_gemm (wgmma TF32-RNE, grid=grid, grid-constant TMA maps)]
//   stable_row       (exact FP32 CTA row kernel, grid=capacity, block=leaf_columns, smem=0)
```

**Notes**
- Requires `h100@v0`; variants that lower a GEMM producer record device premise `h100_mma_tf32_numerical_conformance`.
- `pooled_max` accepts 3 stages `[gemm, pool, maximum]` and replaces only the 2-stage tail (`replace_range = [start+1, start+3]`), leaving the producer intact.
- Coq `program_subgraph_liveness_check` verifies every dropped intermediate is internal and disjoint from all retained stages; `srb_*_caller_check` enforces 16-byte alignment and extent coverage.

**Raises**
- `Rejected(code="non_adjacent")` — `stages` is not a contiguous slice in `@pipeline`.
- `Rejected(code="already_lowered")` — Any stage in `stages` is already a `native_launch`.
- `Rejected(code="policy_not_allowed")` — Required policy (`exact` or `tf32-rne/v1`) is absent from `Session.allowed_policies`.
- `Rejected(code="live_intermediate")` — A dropped scratch buffer is public or read by a retained stage.
- `Rejected(code="template_refused")` — Non-H100 target, mismatched AST/dataflow, unsupported `vector_width=4` geometry, or witness alignment/extent failure.
- `Rejected(code="invalid_params" | "unsupported_variant")` — Unknown parameter, invalid arity, invalid `vector_width`/`exp_profile`, or unsupported variant.
