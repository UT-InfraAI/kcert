---
name: loop.tile_ordered
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact, fp16-rounded-dot/v1, fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.tile_ordered` (v1)

```python
session.lower(
    stage,
    "loop.tile_ordered",
    *,
    at=worker_loop_path,
    integers=[width, stride],
)
```

Tiles a strided worker `scf.for` loop inside an already-parallelized compiler-owned GPU stage into an ordered outer/inner full-tile nest followed by a scalar cleanup tail, preserving exact iteration order and bitwise semantics.

**Parameters**
- **`stage`** (`str`) — ID of a compiler-owned lowered stage in a tracked execution history.
- **`at`** (`Sequence[int] | str`) — Path to the strided worker `scf.for` loop inside the owned stage.
- **`integers`** (`list[int]`) — Two integers `[width, stride]`: tile width `2 <= width <= 64` and positive constant loop stride `stride`.

**Returns**
- `Session` with the selected worker loop rewritten into a full-tile nest plus cleanup tail on the owned stage, preserving exact semantics and launch geometry.

**Input -> Output IR**
```mlir
// Input (strided worker loop inside an owned GPU stage)
%res = scf.for %k = %lo to %hi step %stride iter_args(%acc = %init) -> (f32) {
  /* worker body */
}

// Output (ordered full tiles of width W + exact cleanup tail)
%main = scf.for %g = %c0 to %tiles step %c1 iter_args(%a0 = %init) -> (f32) {
  %inner = scf.for %off = %c0 to %cW step %c1 iter_args(%a1 = %a0) -> (f32) {
    %k = arith.addi %lo, (arith.muli (arith.addi (arith.muli %g, %cW), %off), %stride)
    /* identical worker body */
  }
  scf.yield %inner : f32
}
%res = scf.for %k = %tail_lo to %hi step %stride iter_args(%a2 = %main) -> (f32) {
  /* identical worker body */
}
```

**Notes**
- Counterpart to `loop.tile_serial` for already-launched compiler-owned stages (`OwnedExecutionStage`).
- Often followed by `index.factor_tiled_quotient` and `loop.unroll_hint` on the inner tile loop.

**Raises**
- `Rejected(code="invalid_params")` — Missing or malformed `integers` (`[width, stride]` required).
- `Rejected(code="premise_missing")` — Stage is not compiler-owned, `width` outside `[2, 64]`, stride mismatch, or owned-stage bounds checks fail.
- `Rejected(code="unknown_stage" | "unknown_target")` — Invalid stage ID or unresolved worker loop path.
