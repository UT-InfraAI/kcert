---
name: contraction.ordered_fp32_tiles_balanced
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `contraction.ordered_fp32_tiles_balanced` (v1)

```python
session.lower(stage, "contraction.ordered_fp32_tiles_balanced", integers=[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2])
```

Lowers a serial ordered FP32 GEMM onto a two-region tiled launch that covers the first `r1 * BM` rows with the primary tile `(BM, BN)` and the remaining rows with a smaller secondary tile `(BM2, BN2)` of identical thread count in a single kernel launch. Preserves bitwise-exact Binary32 semantics with no device numerical premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of an unlaunched (`serial`) ordered FP32 GEMM stage with unbatched, unmasked, row-major `A` (row-major or transposed `B`; FMA or strict multiply/add body).
- **`integers`** (`Sequence[int]`, 13 ints `[BM, BN, BK, WM, WN, LM, blocks, r1, BM2, BN2, WM2, WN2, LM2]`) — Primary tile and occupancy hint (`1 <= blocks <= 32`), full-tile row split count (`1 <= r1 <= 1024`), and secondary tile sharing `BK` and `blocks`. Both tiles must individually satisfy `contraction.ordered_fp32_tiles` geometry and cooperative-load constraints for their respective row regions (`r1 * BM` and `rows_cap - r1 * BM`), have equal thread counts `NT1 == NT2`, and satisfy `BM2 <= BM` and `BN2 <= BN` (secondary shared buffers fit inside primary buffers). Also accepted via `tile=[...]`.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"exact"`, and launch shape `grid = (r1 * ceil(N / BN) + ceil((rows_cap - r1 * BM) / BM2) * ceil(N / BN2), 1, 1)`, `block = (NT1, 1, 1)`.

**Input -> Output IR**
```mlir
// Input (serial ordered FP32 GEMM, unbatched, unmasked, row-major A)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %N step %c1 {
    %acc = scf.for %k = %c0 to %kact step %c1 iter_args(%s = %f0) -> (f32) {
      %next = math.fma %a, %b, %s : f32   // or mulf + addf
      scf.yield %next : f32
    }
    memref.store %acc, %C[%cidx] : memref<?xf32>
  }
}

// Output (two-region tiled kernel in one launch)
// Blocks [0, G1): primary BM x BN tiles over rows [0, r1 * BM).
// Blocks [G1, G1 + G2): secondary BM2 x BN2 tiles over rows [r1 * BM, rows_cap).
```

**Notes**
- Eliminates tail-wave underutilization when the final wave of primary tiles is narrower than the GPU's SM count by subdividing the trailing rows into finer blocks without launching a second kernel.
- Shared memory is sized to the primary tile (`4 * 2 * BK * ((BM + 4) + (BN + b_pad)) <= 49152` bytes) and reused by secondary-region blocks; no `variant` or string parameters are accepted.
- Every active output is still computed by a single thread in exact ascending `k` order and stored once (`source_api_ordered_tile_gemm_balanced_refinement`).

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_params")` — Unknown keyword arguments or non-integer parameters.
- `Rejected(code="template_refused")` — Stage is already launched, `A` is transposed/batched or a mask is present, `integers` does not have 13 valid elements, `NT1 != NT2`, secondary scratch exceeds primary scratch, or either tile violates geometry/shared-memory/contract bounds.
