---
name: loop.map_output_folds_lanes
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.map_output_folds_lanes` (v1)

```python
session.lower(stage, "loop.map_output_folds_lanes", *, at=None,
              integers=[row_groups, column_tiles, row_lanes, column_lanes])
```

Maps two independent serial output loops onto 2D thread-lane tiles (`row_lanes x column_lanes` per block) over a 1D physical launch while preserving each output's exact ordered readonly fold (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target outer output `scf.for` label or top-level path `[site]`.
- **`integers`** (`list[int]`) — Exactly four positive integers `[G, T, R, C]`: `G` row groups, `T` column tiles, `R` row lanes per block, and `C` column lanes per block. Must satisfy target launch limits (`grid_x = G * T`, `1 <= R * C <= 1024`) and signed index capacity for `G * R` and `T * C`.

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`CompleteLaunchParticipants`, `grid=(G * T, 1, 1)`, `block=(R * C, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`).

**Input -> Output IR**
```mlir
// Input (serial 2D output loops with readonly inner fold)
scf.for %row = %c0 to %rows step %c1 {
  scf.for %col = %c0 to %cols step %c1 {
    %acc = scf.for %k = %k0 to %K step %c1 iter_args(%v = %seed) -> (f32) { ... }
    memref.store %acc, %out[arith.addi (arith.muli %row, %cols), %col] : memref<Nxf32>
  }
}

// Output (2D lane ownership linearized into 1D grid G*T, block R*C)
%row_start = arith.addi (arith.muli (arith.divui %bid_x, %T), %R), (arith.divui %tid_x, %C)
%col_start = arith.addi (arith.muli (arith.remui %bid_x, %T), %C), (arith.remui %tid_x, %C)
scf.for %row = %row_start to %rows step %G_times_R {
  scf.for %col = %col_start to %cols step %T_times_C { /* retained ordered fold and store */ }
}
```

**Notes**
- Physical `(block, thread)` coordinates map to `row = (block / T) * R + thread / C` (stride `G * R`) and `col = (block % T) * C + thread % C` (stride `T * C`) using checked unsigned index division/remainder.
- Consecutive threads within a `C`-wide lane group share the same `row` and access adjacent columns, improving L1/L2 reuse of row-indexed inputs while keeping coalesced column reads/writes.
- Retains original FMA or separate mul/add operations, carry seeds/results, readonly row setup, and bounded loop annotations (`loop.unroll_hint`). Readonly input aliases permitted by the contract remain valid.
- Can be followed by `loop.register_product` (for private multi-output accumulation) or `source.own_complete_launch` + `memory.readonly_cache`.

**Raises**
- `Rejected(code="invalid_params")` — Wrong parameter keys or non-integer values.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage already launched, non-empty `strings`, `len(integers) != 4`, non-positive dimensions, `R * C > 1024`, overlapping output ownership, or missing caller separation.
