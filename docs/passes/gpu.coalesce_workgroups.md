---
name: gpu.coalesce_workgroups
kind: pass
version: 1
category: gpu
targets: [a100@v0, h100@v0]
policies: [exact, fp16-rounded-dot/v1, fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, bf16, i32]
---

### `gpu.coalesce_workgroups` (v1)

```python
session.lower(stage, "gpu.coalesce_workgroups", *, at=[], integers=[groups])
```

Combines `groups` adjacent workgroups of a compiler-owned GPU stage into one larger workgroup (multiplying `block_x` by `groups` and shrinking `grid_x` accordingly), remapping each sub-group's workgroup-scratch slice and preserving exact barrier and memory semantics.

**Parameters**
- **`stage`** (`str`) — ID of a compiler-owned lowered stage (`OwnedExecutionStage`).
- **`at`** (`Sequence[int]`, optional) — Must be empty (`[]`).
- **`integers`** (`list[int]`) — Single integer `[groups]` specifying how many original workgroups to pack into each coalesced CTA (`groups >= 2`).

**Returns**
- `Session` with `stage` updated to the coalesced owned launch (`block_x * groups <= 1024`, reduced `grid_x`, partitioned static workgroup scratch) while preserving exact semantics.

**Input -> Output IR**
```mlir
// Input (owned stage with grid = G, block = B, scratch = S)
// Block bid runs threads 0..B-1 on scratch[0..S-1]

// Output (owned stage with grid = ceil(G / groups), block = B * groups, scratch = groups * S)
// Sub-group g = tid / B runs original block bid * groups + g on scratch[g*S .. (g+1)*S-1]
```

**Notes**
- Useful for increasing warp occupancy per CTA on small-block stages (for example packing multiple 32-thread warps into a 128- or 256-thread block) while keeping each sub-group's shared-memory region disjoint.
- Enforces target `block_threads` (`<= 1024`) and static workgroup scratch limits.

**Raises**
- `Rejected(code="invalid_params")` — Non-empty `at`/`strings`, or `integers` does not have length 1.
- `Rejected(code="premise_missing")` — Stage is not compiler-owned, coalesced block or scratch exceeds target limits, or alignment checks fail.
- `Rejected(code="unknown_stage")` — Invalid stage ID.
