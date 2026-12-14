---
name: floating.pack_half2
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp16, bf16]
---

### `floating.pack_half2` (v1)

```python
session.lower(stage, "floating.pack_half2", at=op_target)
```

Groups two adjacent, data-independent strict FP16 or BF16 `arith.addf` or `arith.mulf` instructions into a single typed packed macro whose native lowering executes one packed `f16x2` or `bf16x2` hardware instruction. Because the macro's scalar reference expansion is the original two-instruction sequence, the pass preserves exact bitwise semantics (and existing arithmetic NaN relations).

**Parameters**
- **`stage`** (`str`) — Serial stage or compiler-owned stage ID in the session.
- **`at`** (`str | Sequence[int]`) — Label or canonical instruction path to the first of the two adjacent operations (must be inside the same block/region).
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` updated to wrap the two adjacent instructions in a `NormalizedHalfPairMacro`, preserving the current launch shape, caller domain, and policy (`"exact"`, or the stage's existing tracked policy on an owned stage).

**Input -> Output IR**
```mlir
// Input (two adjacent independent strict f16 or bf16 adds or multiplies, empty fastmath flags)
%low  = arith.mulf %x0, %y0 : f16
%high = arith.mulf %x1, %y1 : f16

// Output (typed macro lowered natively to packed PTX; scalar expansion remains identical)
// FP16: pack (%x0, %x1), (%y0, %y1) -> mul.rn.f16x2 (or add.rn.f16x2) -> extract (%low, %high)
// BF16: pack (%x0, %x1), (%y0, %y1) -> fma.rn.bf16x2 with neutral operand -> extract (%low, %high)
```

**Notes**
- Requires target capability `floating_packed_half_supported` with nearest-even FP16/BF16 add/mul modes (enabled on both `a100@v0` and `h100@v0`).
- Both instructions must have identical opcode (`arith.addf` or `arith.mulf`), identical element type (`f16` or `bf16`), zero regions, and empty fast-math flags; the second instruction must not read the first instruction's result (`%low`).
- Works on both serial stages and compiler-owned stages (`owned_half2_rule`) via decoded-program equality. When independent operations live in separate coarsened participant scopes, apply `loop.fuse_current_readonly_flat_members` (and scheduling passes) first to bring them adjacent in one scope.
- Because the macro expands to two scalar operations during path decoding, instruction paths after the macro remain aligned with the scalar-expansion index space.

**Raises**
- `Rejected(code="pass_rejected")` — Target lacks packed-half capability, operations differ in opcode or dtype, dtype is not `f16`/`bf16`, second op depends on first result, nonempty fast-math flags, invalid path, or non-empty `integers`/`strings`.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple ops or unknown label.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
