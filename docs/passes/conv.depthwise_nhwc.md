---
name: conv.depthwise_nhwc
kind: pass
version: 1
category: conv
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `conv.depthwise_nhwc` (v1)

```python
session.lower(
    stage,
    "conv.depthwise_nhwc",
    *,
    at=loop_site,
    integers=[grid, block],
)
```

Atomically lowers a flat NHWC depthwise 2D convolution loop containing two interleaved row-major FP32 FMA tap chains (3×3 or 5×5, sharing weights per tap) by composing `loop.parallelize([site], [grid, block])` with width-4 `loop.vectorize([site + 7], [4])`. Preserves complete caller memory and exact FP32 bit semantics (`exact`).

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID whose body is a flat serial elementwise `scf.for` loop over NHWC outputs.
- **`at`** (`Sequence[int] | str`) — Path `[site]` (or label) selecting the flat elementwise loop immediately after the scalar constant prefix (`site == len(prefix)`).
- **`integers`** (`list[int]`) — Two positive integers `[grid, block]` specifying the 1D launch dimensions (`grid_x`, `block_x`) within target limits.

**Returns**
- `Session` with `stage` transitioned to `state="lowered"` (complete-launch mapped and width-4 vectorized with scalar cleanup tail, `dynamic_smem = 0`, policy `exact`).

**Input -> Output IR**
```mlir
// Input (serial flat NHWC loop with 9 or 25 paired shared-weight FP32 FMA taps)
scf.for %i = %c0 to %N step %c1 {
  // tap 0..K-1: %a0 = math.fma %x0, %w, %a0; %a1 = math.fma %x1, %w, %a1
  // independent epilogues -> memref.store %y0, %out0[%i]; memref.store %y1, %out1[%i]
}

// Output (grid-stride mapped + width-4 grouped transport with 16B alignment guard + scalar tail)
//   for g = owner; g < N / 4; g += grid * block:  <4-lane vectorized paired tap chains>
//   for i = 4 * (N / 4) + owner; i < N; i += grid * block:  <scalar cleanup tail>
```

**Notes**
- Coq `dw_check_chains` verifies exactly `9` (3×3) or `25` (5×5) consecutive pairs of `FloatFMA Binary32 NearestEven` operations where each pair shares the same weight SSA operand (`w0 == w1`) and threads its own accumulator (`a0`, `a1`).
- `dw_check_outputs` traces SSA dependencies after the final tap pair and requires two stores to distinct output views at the loop induction variable `%i`, where each stored value depends exclusively on one accumulator (no cross-chain mixing).
- Inherits all admissibility rules of `loop.parallelize` and `loop.vectorize(width=4)`: iteration independence, rank-one direct indexing, contract upper bound allowing at least one 4-lane group, and guarded 16-byte vector loads/stores with 4-byte-aligned scalar fallback.
- Shared weight register values remain shared across both interleaved chains after mapping and vectorization, reducing weight bandwidth by 2×.

**Raises**
- `Rejected(code="invalid_params")` — Missing or unexpected parameters.
- `Rejected(code="ambiguous_target" | "unknown_target")` — `at=None` matches multiple loops or label does not exist.
- `Rejected(code="premise_missing")` — Loop does not have 9 or 25 paired shared-weight FMAs, outputs alias or mix accumulators, stage is already lowered, or `loop.parallelize`/`loop.vectorize(4)` admissibility fails.
- `Rejected(code="policy_not_allowed" | "unknown_stage")` — `"exact"` disallowed or unknown stage ID.
