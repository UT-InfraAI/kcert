---
name: loop.fuse_current_readonly_members
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact, fp16-rounded-dot/v1, fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.fuse_current_readonly_members` (v1)

```python
session.lower(stage, "loop.fuse_current_readonly_members", *, at=[], integers=[])
```

Fuses the independent readonly reduction loops of two coarsened logical members within a compiler-owned stage into a single shared loop nest while keeping each member's arithmetic body separate. Preserves exact per-member accumulation order and complete caller memory.

**Parameters**
- **`stage`** (`str`) — ID of a compiler-owned lowered stage produced after `gpu.coarsen_participants`.
- **`at`** (`Sequence[int]`, optional) — Must be empty (`[]`).
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with the two coarsened members' reduction loops fused into a single lockstep loop carrying both accumulators, preserving exact semantics.

**Input -> Output IR**
```mlir
// Input (two sequential readonly reduction loops for coarsened members m0, m1)
%a0 = scf.for %k = %lo to %hi step %s iter_args(%x = %init0) -> (f32) { /* member 0 */ }
%a1 = scf.for %k = %lo to %hi step %s iter_args(%y = %init1) -> (f32) { /* member 1 */ }

// Output (single fused loop carrying both member accumulators with separate bodies)
%a0, %a1 = scf.for %k = %lo to %hi step %s iter_args(%x = %init0, %y = %init1) -> (f32, f32) {
  /* member 0 step */
  /* member 1 step */
}
```

**Notes**
- Both member loops must share identical bounds, stride, and readonly-only memory effects (no intervening stores or barriers).
- To flatten both member bodies into one common SSA scope so `floating.pack_half2` can pair their FP16/BF16 operations, use `loop.fuse_current_readonly_flat_members`.

**Raises**
- `Rejected(code="invalid_params")` — Non-empty `at`, `integers`, or `strings`.
- `Rejected(code="premise_missing")` — Stage is not a coarsened owned stage or the two member loops do not satisfy readonly lockstep fusion premises.
- `Rejected(code="unknown_stage")` — Invalid stage ID.
