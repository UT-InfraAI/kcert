---
name: parallel-bf16-dot-tree
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [bf16-dot-native/v1]
dtypes: [bf16, fp32]
---

### `parallel-bf16-dot-tree` (v1)

```python
session.lower(stage, "parallel-bf16-dot-tree", at=row_loop_target, policy="bf16-dot-native/v1")
```

Lowers a fixed `K = 16` BF16-to-FP32 dot-product tile (`rows x 1` or `rows x 8`) to a terminal native PTX kernel that partitions the 16 reduction terms cyclically across 4-lane groups (`fma.rn.f32`) and combines the four lane partials via a 2-level binary butterfly tree. Preserves a caller-bound numerical error budget (`caller-bound-bf16-dot/v1`) rather than bitwise equality.

**Parameters**
- **`stage`** (`str`) — Serial stage ID in a single-stage `Session` constructed with `"bf16-dot-native/v1"` in `allowed_policies`.
- **`at`** (`str | Sequence[int]`) — Label or canonical path to the outer row `scf.for` loop.
- **`policy`** (`str`) — Must be `"bf16-dot-native/v1"`.
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `"bf16-dot-native/v1"`, launch shape `grid=(1, 1, 1)` and `block=(32, 1, 1)` on `a100@v0` (`rows == 16`) or `block=(128, 1, 1)` on `h100@v0` (`rows == 64`).

**Input -> Output IR**
```mlir
// Input (4 args: A: memref<(R*16)xbf16>, B: memref<(C*16)xbf16>, Out: memref<(R*C)xf32>, bound: index)
// R = 16 (a100@v0) or 64 (h100@v0); C in {1, 8}; K = 16; seed = +0.0f
scf.for %r = %c0 to %bound step %c1 {
  scf.for %c = %c0 to %C step %c1 {
    %acc = scf.for %k = %c0 to %c16 step %c1 iter_args(%s = %c0_f32) -> (f32) {
      // load A[r*16+k], B[c*16+k] (bf16) -> extf -> mulf -> addf %s, %prod
    }
    memref.store %acc, %Out[%r * %C + %c] : memref<(R*C)xf32>
  }
}

// Output (emitted with argument_metadata="contract-facts": native PTX, 4 lanes per output slot)
// lid = tid & 3; slot = tid >> 2; each lane accumulates k = lid, lid+4, lid+8, lid+12 via fma.rn.f32
// Binary tree join: shfl.sync.bfly.b32 value, acc, 1, 31, -1 + add.rn.f32
//                   shfl.sync.bfly.b32 value, acc, 2, 31, -1 + add.rn.f32
// Lane lid == 0 stores @row_valid st.global.b32 [Out + (row*C + col)*4], acc
```

**Notes**
- Terminal single-stage lowering: `Session` must have `len(stages) == 1`. Uses zero shared memory; `block_x / 4` output slots run concurrently (`8` slots/iter on `a100@v0`, `32` slots/iter on `h100@v0`), looping over `R * C` outputs.
- Launch precondition requires finite BF16 operands, exact FP32 products, and proof headroom; validate inputs and obtain per-output tolerances via `session.output_budgets(stage, caller)` (direct `session.execute(caller)` is refused on lowered native BF16 dot stages).
- Compared to `parallel-bf16-dot`, the 2-level binary tree computes `(p0 + p1) + (p2 + p3)` in two shuffle-add steps (shorter reduction latency and shallower rounding tree) rather than three linear steps.

**Raises**
- `Rejected(code="invalid_native_policy_scope")` — Session has more than one stage.
- `Rejected(code="policy_not_allowed")` — `"bf16-dot-native/v1"` not in `Session.allowed_policies`.
- `Rejected(code="pass_rejected")` — Source does not match the exact 4-argument `K = 16`, `C in {1, 8}`, `R in {16 (a100), 64 (h100)}` BF16 dot template, wrong `at` site, or non-empty `integers`/`strings`.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
