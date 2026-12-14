---
name: loop.tile_serial
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.tile_serial` (v1)

```python
session.lower(stage, "loop.tile_serial", *, at=None, tile=(width, stride))
# or: session.lower(stage, "loop.tile_serial", *, at=None, integers=[width, stride])
```

Tiles a serial `scf.for` loop with a constant positive stride into an ordered outer/inner full-tile nest followed by a scalar cleanup tail. Copies the loop body unchanged in exact increasing iteration order, preserving bitwise semantics (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target `scf.for` label or instruction path (may descend through admitted prefixes and nested void output loops; cannot descend through carried or conditional ancestors).
- **`tile`** (`tuple[int, int]`) — Pair `(width, stride)` (also accepted as `size=(width, stride)` or `integers=[width, stride]`): tile width `2 <= width <= 64`, and positive constant `stride > 0` matching the source loop's checked constant step.

**Returns**
- `Session` with the selected serial loop replaced by a full-tile nest (`L.outer`, `L.inner`) and cleanup loop (`L.tail`), retaining `serial` execution semantics, policy `exact` (`bitwise/v1`), and identical caller contract.

**Input -> Output IR**
```mlir
// Input (serial loop with source-derived lower in [0, stride), bounded upper, constant stride)
%res = scf.for %k = %lo to %hi step %stride iter_args(%acc = %init) -> (f32) {
  %next = /* original callback body */
  scf.yield %next : f32
}

// Output (full tiles of width W, then exact cleanup tail for remaining iterations)
%main = scf.for %g = %c0 to %num_tiles step %c1 iter_args(%a0 = %init) -> (f32) {
  %tile_res = scf.for %off = %c0 to %cW step %c1 iter_args(%a1 = %a0) -> (f32) {
    %k = arith.addi %lo, (arith.muli (arith.addi (arith.muli %g, %cW), %off), %stride)
    /* identical callback body */
    scf.yield %next : f32
  }
  scf.yield %tile_res : f32
}
%res = scf.for %k = %tail_lo to %hi step %stride iter_args(%a2 = %main) -> (f32) {
  /* identical callback body */
}
```

**Notes**
- The selected loop may carry arbitrary admitted scalar types; no arithmetic reassociation or policy change occurs.
- Enables subsequent `loop.unroll_hint` on `L.inner` (e.g., to unroll a K-tile by `width`) before mapping outer loops with `loop.map_output_folds` / `loop.map_output_folds_tiled` / `loop.map_output_folds_lanes`.
- On a `{kcert.id}`-labeled loop `L`, label propagation assigns `L.outer`, `L.inner`, and `L.tail` to the generated loops.
- For tiling strided worker loops on already-parallelized owned stages, use `loop.tile_ordered` instead.

**Raises**
- `Rejected(code="invalid_params")` — Missing `tile`/`size`, both provided, or unexpected parameters.
- `Rejected(code="ambiguous_target" | "unknown_target")` — Unresolved or ambiguous loop target.
- `Rejected(code="premise_missing")` — Stage already launched, `width` outside `[2, 64]`, `stride` mismatch or non-positive, lower bound not in `[0, stride)`, carried/conditional ancestor loop, or unrepresentable generated controls.
