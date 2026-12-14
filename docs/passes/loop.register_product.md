---
name: loop.register_product
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `loop.register_product` (v1)

```python
session.lower(stage, "loop.register_product", *, at=None,
              integers=[member_rows, member_cols, max_rows, max_cols])
```

Transforms an admitted 2D mapped FP32 output-fold stage into a finite private register-product accumulator (`member_rows x member_cols` outputs per thread) driven by a single shared increasing-K loop. Preserves exact bitwise FP32 reduction traces and whole caller memory (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a 2D mapped FP32 output-fold stage (e.g., after `loop.map_output_folds_lanes`).
- **`at`** (`str | Sequence[int] | None`) — Target mapped outer output `scf.for` label or top-level path `[site]`.
- **`integers`** (`list[int]`) — Exactly four positive integers `[member_rows, member_cols, max_rows, max_cols]`: per-thread private tile counts with `1 <= member_rows * member_cols <= 64`, and checked upper bounds on total rows/columns.

**Returns**
- `Session` with `stage` remaining `lowered` under the identical physical `grid`/`block`/`dynamic_smem` launch plan and `exact` (`bitwise/v1`) policy.

**Input -> Output IR**
```mlir
// Input (2D mapped FP32 output loops with inner K reduction)
scf.for %r = %row_start to %rows step %row_stride {
  scf.for %c = %col_start to %cols step %col_stride {
    %acc = scf.for %k = %c0 to %K step %c1 iter_args(%v = %seed) -> (f32) { ... }
    memref.store %acc, %out[%idx] : memref<Nxf32>
  }
}

// Output (single shared increasing-K loop carrying MR*MC private FP32 accumulators)
%accs#0..#(MR*MC-1) = scf.for %k = %c0 to %K step %c1 iter_args(%v0 = %seed, ...) -> (f32, ...) {
  // 0/1 row and column guards isolate active (r, c) updates in exact source order
  scf.yield %next0, ... : f32, ...
}
// Guarded stores publish active private outputs in original order; inactive slots skip dot & store
```

**Notes**
- Eliminates redundant global loads by reusing each K-step's row/column operands across up to 64 private FP32 accumulators in registers, trading higher register pressure for lower memory traffic.
- Supports both FP32 `math.fma` and separate strict `arith.mulf` + `arith.addf` dot bodies while retaining exact rounding modes, operands, and increasing-K accumulation order.
- Active zero-K outputs publish the original seed; inactive slots execute neither dot arithmetic nor stores.
- Requires direct readonly input views, checked signed index capacity, fresh SSA identities, and output separation from all input views.

**Raises**
- `Rejected(code="invalid_params")` — Unexpected keyword arguments or non-integer values.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage is serial, `len(integers) != 4`, non-positive counts, `member_rows * member_cols > 64`, non-empty `strings`, missing separation/capacity, or unsupported dot/store structure.
