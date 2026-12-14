---
name: loop.output-group
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.output-group` (v1)

```python
session.lower(stage, "loop.output-group", *, at=None, integers=[grid_x, block_x])
```

Maps a serial row loop whose body writes a fixed-width group of adjacent output cells per row onto a 1D GPU grid-stride launch. Preserves exact bitwise caller-memory semantics (`bitwise/v1`) and within-row store order.

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target top-level row `scf.for` label or instruction path `[site]`.
- **`integers`** (`list[int]`) — Exactly two positive signed 32-bit integers `[grid_x, block_x]` within target launch limits (`1 <= block_x <= 1024`, `grid_y = grid_z = block_y = block_z = 1`).

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`CompleteLaunchParticipants`, `grid=(grid_x, 1, 1)`, `block=(block_x, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`).

**Input -> Output IR**
```mlir
// Input (serial row loop writing affine slots row * width + lane, 0 <= lane < width)
scf.for %row = %c0 to %rows step %c1 {
  %base = arith.muli %row, %cW : index
  %v0 = /* readonly loads (e.g., at %row / %grp) and scalar/packet compute */
  memref.store %v0, %out[arith.addi %base, %c0] : memref<Nxf16>
  memref.store %v1, %out[arith.addi %base, %c1] : memref<Nxf16>
}

// Output (1D grid-stride launch; 7 mapping instructions inserted before loop)
%owner  = arith.addi (arith.muli (gpu.block_id x), (gpu.block_dim x)), (gpu.thread_id x) : index
%stride = arith.muli (gpu.grid_dim x), (gpu.block_dim x) : index
scf.for %row = %owner to %rows step %stride { /* retained row body and packet nodes */ }
```

**Notes**
- Requires one top-level zero-based unit-step row loop with a pure scalar prefix, no nested loops, and no carried values.
- Every store in the row body must target a rank-one caller view at checked affine index `row * width + lane`, where `1 <= width <= 1024` and `0 <= lane < width` are derived from source SSA constants.
- Read indices may use arbitrary admitted operations (such as integer division for shared group scales/zero-points); caller contract separation guarantees read/write independence across rows.
- Preserves checked 8-lane FP16 packet nodes (`memory.fp16.pack`) formed while the stage is serial. Inserts 7 instructions before the loop, shifting raw path `[s]` to `[s + 7]`.

**Raises**
- `Rejected(code="invalid_params")` — Unexpected keyword arguments or non-integer values.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage already launched, store index not of form `row * width + lane` with `1 <= width <= 1024`, missing row upper bound or read/write separation, nested control, or launch dimensions outside target limits.
