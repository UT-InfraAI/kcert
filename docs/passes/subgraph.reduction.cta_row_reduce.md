---
name: reduction.cta_row_reduce
kind: subgraph
version: 1
category: subgraph
targets: [a100@v0, h100@v0]
policies: [fp32-reassociated-stats/v1]
dtypes: [fp32]
---

### `reduction.cta_row_reduce` (v1)

```python
session.lower(
    stages,                  # one fold stage, or 2 to 8 adjacent elementwise/fold stages
    "reduction.cta_row_reduce",
    *,
    names=None,
    policy=None,             # fp32-reassociated-stats/v1 is the only accepted policy
    warps=None,              # warps per row
    vector_width=None,       # 1 or 4 words per load
    rows_per_block=None,     # rows per block, only with warps=1
)
```

Lowers row reductions over `[rows, C]` to one kernel. One warp (`warps=1`) or one block (`warps>1`) handles each row. Every thread folds its own columns in registers, `nvvm.shfl.sync bfly` combines a warp, and workgroup memory combines the warps of a block. A fused slice keeps row cells in registers and row statistics in every thread, so later stages never reload them.

**Source stages**
- A **fold** stage is the nest `row { col { prefix; k { body } ; suffix; store } }` with output index `row * cols + col`. The body adds one term to the carry (`arith.addf` or `math.fma`) from a `+0.0` seed, or keeps the larger or smaller value (`arith.cmpf` + `arith.select`) from any literal seed that is not NaN.
- A **map** stage is one loop over `rows * C` that stores `out[i]`.
- Bodies are straight-line FP32: `addf`, `subf`, `mulf`, `divf`, `math.fma`, `math.sqrt`, `cmpf`, `select`, and the software profiles (`fp32-exp-approx/v1`, `fp32-log-approx/v1`, ...). Write a reciprocal square root as `1 / sqrt(x)`: the only declared `math.rsqrt` is a hardware approximation, and those are refused.
- Loads may use any index made of the row, its `row`/`col` digits and the column with constants, `addi`, `muli`, `divui` and `remui`, provided Coq can bound it inside the buffer. This covers `[rows, C]` inputs, `[C]`, `[rows]` and scalar broadcasts, and permuted rows.

**Parameters**
- **`warps`** — Default: for one stage, the smallest power of two up to 8 that gives about 16384 warps in total; for a fused slice, enough to hold at most 16 columns per thread (at most 64 past 8 warps), while the threads still divide the row.
- **`vector_width`** — `4` issues 128-bit loads and needs `C % 4 == 0`; the default falls back to `1`. In a fused slice `C` must also be a multiple of `32 * warps * vector_width`, with at most 64 columns per thread.
- **`rows_per_block`** — Default `min(8, rows)` with one warp per row, else `1`. A block holds at most 1024 threads.
- **`names`** — Optional ID of the emitted stage (default: the ID of the last source stage).

**Returns**
- `Session` with `stages` replaced by one `native_launch` stage. An intermediate buffer is written only if it is live: a public output, or read by a retained stage. A dead one is dropped after `program_subgraph_liveness_check`.

**Input -> Output IR**
```mlir
// Input
//   add_res(%x, %residual, %h, %n) -> sq_sum(%h, %sq, %batches) -> norm(%h, %sq, %w, %out, %n)

// Output (%h private)
//   cta_row_reduce(%x, %residual, %w, %out, %rows)
// Output (%h public)
//   cta_row_reduce(%x, %residual, %w, %h, %out, %rows)
```

**Notes**
- The fold order changes, so `policy="exact"` is refused.
- The launch-time caller check fails closed: after a compiler worker restart, replay the recipe before validating a caller. It requires 16-byte-aligned whole views, written views in allocations separate from each other and from every read view, and a row count within the buffers.
- Proved ([CtaRowReduction.v](../../src/numerics/row_reduce/CtaRowReduction.v)): each accepted source stage writes exactly the decoded row program's values (`cta_row_reduce_stage_execution`); every complete interleaving of the block leaves each warp with the tree fold (`cta_row_reduce_block_folds`); for finite terms and no overflow, the tree sum and the source sum of the same terms have a proved difference bound; a maximum or minimum keeps its value from every accepted seed, infinities included, when no term is NaN (`cta_row_reduce_refinement`). The bound is per fold: it is not propagated through later operations or stages.
- Not proved: that running the source stages of a fused slice one after another in byte memory equals the word-level staged run (`rr_staged`) used by `cta_row_reduce_refinement`. Each stage on its own is covered by `cta_row_reduce_stage_execution`.
- Trusted: the printed MLIR implements that row program and schedule, as for the other native templates.

**Raises**
- `Rejected(code="template_refused")` — another policy (`reason="reassociated_order"`), a slice or schedule Coq refused (`rr_bind_refused`), or a refused witness (`rr_caller_check_refused`).
- `Rejected(code="policy_not_allowed")` — `fp32-reassociated-stats/v1` not in `Session.allowed_policies`.
- `Rejected(code="non_adjacent" | "already_lowered")` — Non-contiguous slice or already-lowered stage.
- `Rejected(code="invalid_params")` — Unknown parameter, wrong variant for the stage count, or a schedule value below 1.
