---
name: floating.half-dot.fma
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp16, fp32]
---

### `floating.half-dot.fma` (v1)

```python
session.lower(stage, "floating.half-dot.fma", at=loop_target)
```

Replaces the trailing `arith.addf` of a widened FP16-to-FP32 multiply-accumulate reduction loop with a single exact FP32 `math.fma`, retaining the original extensions and multiply in the IR. Preserves exact bitwise equality to the split multiply-add without a runtime guard or numerical budget because every FP16 product is representable exactly in normal FP32.

**Parameters**
- **`stage`** (`str`) — Serial stage or compiler-owned stage ID in the session.
- **`at`** (`str | Sequence[int]`) — Target `scf.for` loop label or canonical path (may be nested inside outer serial loops, or a loop inside a compiler-owned stage).
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` updated to use `math.fma` in the targeted reduction loop, preserving the launch shape, caller contract, and policy (`"exact"`, or the stage's existing tracked policy on an owned stage).

**Input -> Output IR**
```mlir
// Input (scf.for with 1 index IV and 1 f32 carry, ending in extf/extf/mulf/addf)
%res = scf.for %k = %c0 to %K step %c1 iter_args(%carry = %init) -> (f32) {
  ...
  %x = arith.extf %a : f16 to f32
  %y = arith.extf %b : f16 to f32
  %p = arith.mulf %x, %y : f32
  %n = arith.addf %carry, %p : f32
  scf.yield %n : f32
}

// Output (arith.addf replaced by exact f32 math.fma; dead arith.mulf retained for fuel/checking)
%res = scf.for %k = %c0 to %K step %c1 iter_args(%carry = %init) -> (f32) {
  ...
  %x = arith.extf %a : f16 to f32
  %y = arith.extf %b : f16 to f32
  %p = arith.mulf %x, %y : f32
  %n = math.fma %x, %y, %carry : f32
  scf.yield %n : f32
}
```

**Notes**
- Registered in the numerical pass catalog with both a serial rule (`half_dot_fma_extension`) and an owned-stage contextual rule (`owned_half_fma_rule`), using the proved `half_dot_fma_operation_law` (an FP16×FP16 product has at most 22 significand bits and exponent in `[-48, 30]`, so it never rounds or underflows/overflows in FP32).
- On serial stages, the targeted `scf.for` must have block arguments `[(iv, index), (carry, f32)]` and end with the four-instruction `arith.extf`, `arith.extf`, `arith.mulf`, `arith.addf` suffix; on owned stages, `owned_half_fma_rule` locates the contextual widened-half FMA site inside the targeted loop body.
- Retains `%p = arith.mulf %x, %y` in the IR so instruction count and fuel boundaries match; the LLVM/PTX backend removes the unused multiply as dead code.

**Raises**
- `Rejected(code="pass_rejected")` — Target is not a matching reduction loop, operands are not widened `f16 -> f32` inputs, nonempty fast-math flags, legacy non-owned launched stage, or non-empty `integers`/`strings`.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or unknown label.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
