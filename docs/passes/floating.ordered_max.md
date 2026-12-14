---
name: floating.ordered_max
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `floating.ordered_max` (v1)

```python
session.lower(stage, "floating.ordered_max", at=loop_target)
```

Simplifies the canonical six-instruction FP32 ordered-maximum suffix inside a serial reduction loop with one FP32 carry into a compact `ogt`/`uno`/`select` sequence while preserving exact raw storage-word semantics (first equal tie, signed zeros, last NaN payload/sign, infinities, and typed poison override).

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID in the session.
- **`at`** (`str | Sequence[int]`) — Target `scf.for` loop label or canonical path (may be nested inside outer serial loops); may be omitted only if the stage has a single candidate operation.
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` still serial (updated IR, policy `"exact"`, unchanged launch shape and caller contract), preserving identical fuel count and exact region outcomes for every input word.

**Input -> Output IR**
```mlir
// Input (6-instruction canonical ordered-max suffix inside scf.for iter_args(%acc : f32))
%aord   = arith.cmpf ole, %acc, %acc : f32
%keep   = arith.cmpf ole, %x, %acc : f32
%picked = ... // 4-op branchy/select suffix selecting first-tie, last-NaN
%next   = arith.select ..., %x, %acc : f32
scf.yield %next : f32

// Output (2 unchanged prefix compares + compact 4-op OGT/UNO/select suffix)
%aord      = arith.cmpf ole, %acc, %acc : f32   // retained for checked-input/fuel preservation; DCE'd by backend
%keep      = arith.cmpf ole, %x, %acc : f32
%greater   = arith.cmpf ogt, %x, %acc : f32
%unordered = arith.cmpf uno, %x, %x : f32
%choose    = arith.select %unordered, %unordered, %greater : i1
%next      = arith.select %choose, %x, %acc : f32
scf.yield %next : f32
```

**Notes**
- Must be applied before loop mapping (`loop.map_output_folds`, `loop.parallelize`, etc.); launched stages are refused. Composes cleanly before `loop.unroll_hint` and output-fold mapping.
- Uses an `i1` `arith.select %unordered, %unordered, %greater` instead of eager boolean `ori` so that a defined NaN in `%x` overrides an earlier poisoned `%acc` identically to the source.
- All six suffix result identifiers must be distinct and disjoint from `%x` and `%acc`, and only `%next` may escape the suffix. The two retained `ole` compares preserve fuel boundaries and checked-input traps and are eliminated as dead code by the LLVM backend.

**Raises**
- `Rejected(code="pass_rejected")` — Stage already launched, non-loop path, loop without single `f32` carry/yield, suffix not matching the exact six-instruction ordered-max form, nonempty fast-math flags, repeated rewrite, or non-empty `integers`/`strings`.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` omitted with multiple candidates or unknown label.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
