---
name: floating.ordered_shared_tree
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `floating.ordered_shared_tree` (v1)

```python
session.lower(stage, "floating.ordered_shared_tree", at=[])
```

Replaces a checked post-barrier leader-only FP32 shared-memory reduction tree (`W = 32` or `W = 64` words) in a compiler-owned complete launch with a cooperative reduction in physical warp zero using shared loads and full-mask butterfly XOR shuffles. Preserves exact operand order and bitwise FP32 equality without requiring associativity or a numerical budget.

**Parameters**
- **`stage`** (`str`) — Compiler-owned complete-launch stage ID (`OwnedExecutionStage`).
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass; no caller-supplied tree or address hints).
- **`integers`** (`list[int]`, optional) — Must be empty (`[]`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` remaining in state `"lowered"` with unchanged launch shape and policy (`"exact"`, or preserving the stage's existing tracked numerical history when composed on an owned stage).

**Input -> Output IR**
```mlir
// Input (owned complete launch after gpu.barrier: leader thread reads W in {32, 64} shared f32s)
gpu.barrier
// 5 scalar guard ops + leader conditional (first G threads lead; G in {1, 2, 4, 8, 16, 32})
scf.if %is_leader {
  // W canonical memref.load %smem[lane * stride + row] + (W - 1) ordered arith.addf -> global store
}

// Output (producer in warp 0 outside leader conditional + consumer select inside conditional)
gpu.barrier
// All 32 lanes of warp 0 load W / (32 / G) shared words, reduce log2(G) levels (+1 if W=64),
// then finish remaining levels via nvvm.shfl.sync bfly (mask 0xffffffff, clamp 31)
scf.if %is_leader {
  %val = arith.select %is_leader, %coop_root, %orig_root : f32  // fallback DCE'd by backend
  memref.store %val, %out[...]
}
```

**Notes**
- Requires an owned complete launch (`source.own_complete_launch` or tracked owned-stage pipeline) with 1D block `(block_x, 1, 1)` where `block_x` is a multiple of 32 up to 1024, `Index64`, and `capability_ordered_shared_tree` (enabled on both `a100@v0` and `h100@v0`). Legacy non-owned stages refuse it.
- Workspace must have identity layout of `W * stride` FP32 words (`W in {32, 64}`, literal `stride`), with `G in {1, 2, 4, 8, 16, 32}` outputs per collective. Only scalar arithmetic, constants, and GPU ID queries may appear between the publication barrier and the guards.
- Supports coarsened participants (`gpu.coarsen_participants`) when every wrapped post-barrier copy yields the same plan. Apply after carry distribution, workgroup coalescing/interleaving, arithmetic macros, and `loop.unroll_hint`.
- Inactive rows skip shared reads and supply zero registers while still entering the full-mask shuffle so active outputs are isolated.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is not an owned complete launch, block dimensions are not 1D or do not match the derived plan, `W` not in `{32, 64}`, `G` not in `{1, 2, 4, 8, 16, 32}`, memory ops between barrier and guards, divergent row/guard across a tree group, or non-empty `at`/`integers`/`strings`.
- `Rejected(code="ambiguous_target")` — `at` omitted when multiple operations exist.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
