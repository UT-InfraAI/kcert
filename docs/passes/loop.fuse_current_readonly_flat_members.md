---
name: loop.fuse_current_readonly_flat_members
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact, fp16-rounded-dot/v1, fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.fuse_current_readonly_flat_members` (v1)

```python
session.lower(stage, "loop.fuse_current_readonly_flat_members", *, at=[], integers=[])
```

Fuses the readonly reduction loops of coarsened logical members in a compiler-owned stage into a single flat common SSA scope, interleaving both members' operations inside one loop body so subsequent packing passes (`floating.pack_half2`, `memory.fp16.vector_load`) can pair independent FP16/BF16 instructions across members. Preserves exact per-member semantics.

**Parameters**
- **`stage`** (`str`) — ID of a compiler-owned lowered stage produced after `gpu.coarsen_participants`.
- **`at`** (`Sequence[int]`, optional) — Must be empty (`[]`).
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with the coarsened member loops merged into one flattened lockstep loop body, preserving exact semantics and caller contract.

**Input -> Output IR**
```mlir
// Input (coarsened member reduction loops with identical bounds and readonly effects)
%a0 = scf.for %k = %lo to %hi step %s iter_args(%x = %init0) -> (f32) { /* member 0 */ }
%a1 = scf.for %k = %lo to %hi step %s iter_args(%y = %init1) -> (f32) { /* member 1 */ }

// Output (flattened shared body exposing adjacent member 0 / member 1 ops for packing)
%a0, %a1 = scf.for %k = %lo to %hi step %s iter_args(%x = %init0, %y = %init1) -> (f32, f32) {
  /* flattened member 0 and member 1 operations in one scope */
}
```

**Notes**
- Unlike `loop.fuse_current_readonly_members`, which keeps separate sub-scopes per member, this pass emits a flat instruction sequence directly amenable to `sequence.schedule` and `floating.pack_half2`.
- Requires empty `at`, `integers`, and `strings`.

**Raises**
- `Rejected(code="invalid_params")` — Non-empty `at`, `integers`, or `strings`.
- `Rejected(code="premise_missing")` — Stage is not a coarsened owned stage or member loops fail readonly flattening premises.
- `Rejected(code="unknown_stage")` — Invalid stage ID.
