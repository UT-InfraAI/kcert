---
name: loop.vectorize
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, i32]
---

### `loop.vectorize` (v1)

```python
session.lower(stage, "loop.vectorize", *, at=None, width=4)
# or: session.lower(stage, "loop.vectorize", *, at=None, integers=[width])
```

Groups consecutive iterations of a 1D grid-stride mapped elementwise loop into width-4 or width-8 vectorized memory packets with per-view alignment/bounds guards and a scalar cleanup tail. Preserves exact bitwise lane semantics (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a stage previously lowered by `loop.parallelize`.
- **`at`** (`str | Sequence[int] | None`) — Target mapped top-level `scf.for` label or path (shifted by +7 after `loop.parallelize`).
- **`width`** (`int`) — Group width; must be `4` or `8`.

**Returns**
- `Session` with `stage` remaining `lowered` under the same `grid`/`block`/`dynamic_smem` launch plan and `exact` (`bitwise/v1`) policy, with `{kcert.id}` label `L` kept on the group loop and `L.tail` assigned to the scalar tail.

**Input -> Output IR**
```mlir
// Input (mapped 1D grid-stride loop on f32/i32 rank-one views)
scf.for %i = %owner to %n step %stride {
  %x = memref.load %in[%i] : memref<Nxf32>
  %y = arith.mulf %x, %s : f32
  memref.store %y, %out[%i] : memref<Nxf32>
}

// Output (full groups of W lanes + scalar tail; W=8 emits two 4-lane packets per view)
%q = arith.divui %n, %cW : index
%tail_start = arith.addi (arith.muli %q, %cW), %owner : index
scf.for %g = %owner to %q step %stride {
  // Per-view 16-byte alignment + bounds guard -> vector.load/store vector<4xf32> or scalar fallback
  // Operation-major W-lane scalar arithmetic
}
scf.for %i = %tail_start to %n step %stride { /* original scalar body */ }
```

**Notes**
- Each packet moves `vector<4xf32>` or `vector<4xi32>` (16 bytes); `width=8` emits two back-to-back 4-lane packets per view (loads before compute, stores after compute) rather than 32-byte accesses, increasing memory-level parallelism at higher register pressure.
- Per-view runtime guards check actual 16-byte pointer alignment and bounds with a scalar fallback, so the 4-byte caller alignment contract remains sufficient.
- Direct induction-indexed accesses vectorize; modular-consecutive readonly loads `v[i % D]` also vectorize when `D` is a prefix constant with `0 < D < 2^31` and `D % 4 == 0`; other readonly loads remain `W` scalar lane loads.
- Supports `f32`/`i32` arithmetic, `arith.bitcast`, `fp32-exp-software/v2` (and its lazy guarded `scf.if`), and integer binary index ops reading the induction variable.

**Raises**
- `Rejected(code="invalid_params")` — Missing `width` or unknown keyword arguments.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage is serial or already vectorized, `width` not in `{4, 8}`, unsupported body ops/dtypes, nested control, carried values, or body SSA IDs exceeding the mapped prefix bound.
