---
name: loop.unroll_hint
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `loop.unroll_hint` (v1)

```python
session.lower(stage, "loop.unroll_hint", *, at=None, count=...)
# or: session.lower(stage, "loop.unroll_hint", *, at=None, integers=[count])
```

Attaches a bounded advisory LLVM unroll-count attribute to an `scf.for` loop on a serial or admitted compiler-owned stage. Erases identically during decoded semantics, preserving exact bitwise behavior (`bitwise/v1`) and zero added numerical error.

**Parameters**
- **`stage`** (`str`) — ID of a serial or admitted compiler-owned stage in the session.
- **`at`** (`str | Sequence[int] | None`) — Target `scf.for` label or nested instruction path (including loops inside `scf.if` branches on owned stages).
- **`count`** (`int`) — Advisory unroll factor; must satisfy `2 <= count <= 64`.

**Returns**
- `Session` with the selected loop annotated in place, preserving all instruction paths, `{kcert.id}` labels, launch shape, policy, and numerical relation.

**Input -> Output IR**
```mlir
// Input (serial or owned scf.for with no existing attributes)
%res = scf.for %k = %c0 to %K step %c1 iter_args(%acc = %init) -> (f32) {
  /* loop body unchanged */
  scf.yield %next : f32
}

// Output (identical operands, body, and order; LLVM loop annotation attached)
%res = scf.for %k = %c0 to %K step %c1 iter_args(%acc = %init) -> (f32) {
  /* loop body unchanged */
  scf.yield %next : f32
} {loop_annotation = #llvm.loop_annotation<unroll = <count = N : i32>>}
```

**Notes**
- Uses the intrinsic key `loop_annotation` (not the discardable `llvm.loop_annotation`), which MLIR's SCF-to-CF and LLVM export passes carry to `llvm.loop.unroll.count` on the loop latch branch.
- Advisory only: the downstream LLVM optimizer decides whether and how to unroll; excessive counts can increase register pressure and cause spills.
- Apply before mapping passes (`loop.map_output_folds`, `loop.map_output_folds_tiled`, `loop.map_output_folds_lanes`), which retain bounded unroll annotations on output and inner loops; on non-owned launched stages, `loop.unroll_hint` is refused unless first converted via `source.own_complete_launch`.
- Does not shift any instruction paths or alter loop bounds, carry order, or caller contracts.

**Raises**
- `Rejected(code="invalid_params")` — Missing `count` or unexpected keyword arguments.
- `Rejected(code="ambiguous_target" | "unknown_target")` — `at=None` matches multiple loops, or label not found.
- `Rejected(code="premise_missing")` — Target is not an `scf.for`, `count` outside `[2, 64]`, loop already has attributes, non-empty `strings`, or stage is a non-owned launched stage.
