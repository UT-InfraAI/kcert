---
name: floating.bf16-dot.fma
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [bf16, fp32]
---

### `floating.bf16-dot.fma` (v1)

```python
session.lower(stage, "floating.bf16-dot.fma", at=op_target)
```

Folds four adjacent instructions—two `bf16 -> f32` `arith.extf` widenings, an `f32` `arith.mulf`, and an `f32` `arith.addf`—into a guarded native FMA macro that executes `math.fma` when the BF16 exponent sum guarantees an exact FP32 product and falls back to split `arith.addf` otherwise. Preserves strict bitwise equality to the serial source with no numerical budget or finite-only precondition.

**Parameters**
- **`stage`** (`str`) — Admitted serial stage ID in the session.
- **`at`** (`str | Sequence[int]`) — Label or canonical instruction path to the first of the four adjacent instructions (the first `arith.extf : bf16 to f32`).
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` updated to wrap the four instructions in a `NormalizedBFloatFmaMacro`, preserving policy `"exact"`, unchanged launch shape, and identical scalar reference expansion.

**Input -> Output IR**
```mlir
// Input (4 adjacent strict instructions: 2x bf16->f32 extf, f32 mulf, f32 addf)
%x = arith.extf %a : bf16 to f32
%y = arith.extf %b : bf16 to f32
%p = arith.mulf %x, %y : f32
%n = arith.addf %carry, %p : f32   // operand order %carry, %p or %p, %carry

// Output (emitted natively with biased-exponent guard: 119 <= max(exp(a),1) + max(exp(b),1) <= 380)
%x = arith.extf %a : bf16 to f32
%y = arith.extf %b : bf16 to f32
%p = arith.mulf %x, %y : f32
// bitcast %a, %b to i16 -> shrui 7 -> andi 255 -> maxui 1 -> sum in [119, 380]
%n = scf.if %safe -> (f32) {
  %f = math.fma %x, %y, %carry : f32
  scf.yield %f : f32
} else {
  %s = arith.addf %p, %carry : f32
  scf.yield %s : f32
}
```

**Notes**
- Unlike `floating.half-dot.fma` (which targets an `scf.for` loop and requires no guard because FP16 products always stay in normal FP32 range), BF16 shares FP32's 8-bit exponent range, so extreme BF16 products can overflow or underflow to subnormals where FMA and split mul+add differ; the runtime exponent-sum guard `[119, 380]` restricts `math.fma` to the exact-product region.
- Registered in the strict axiom-free pass catalog (`StrictPassCatalog.v`) with no owned-stage rule; apply before lowering/mapping onto owned stages.
- Accepts either `%p` as the left or right operand of `arith.addf` and either `%x, %y` or `%y, %x` in `arith.mulf`; strips empty fast-math attributes and refuses nonempty fast-math flags.

**Raises**
- `Rejected(code="pass_rejected")` — Path does not point to four adjacent matching `extf`/`extf`/`mulf`/`addf` ops (`bf16 -> f32`), nonempty fast-math flags, stage cannot certify a serial source step, or non-empty `integers`/`strings`.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple ops or unknown label.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
