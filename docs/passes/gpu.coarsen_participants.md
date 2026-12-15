---
name: gpu.coarsen_participants
kind: pass
version: 1
category: gpu
targets: [a100@v0, h100@v0]
policies: [exact, fp16-rounded-dot/v1, fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, bf16, i32]
---

### `gpu.coarsen_participants` (v1)

```python
session.lower(stage, "gpu.coarsen_participants", *, at=[], integers=[factor])
```

Coarsens threads in a compiler-owned GPU stage by assigning the work of `factor` original logical participants to each physical thread, shrinking `block_x` by `factor` while preserving barrier synchronization, workgroup scratch layouts, and exact semantics.

**Parameters**
- **`stage`** (`str`) — ID of a compiler-owned lowered stage (`OwnedExecutionStage`).
- **`at`** (`Sequence[int]`, optional) — Must be empty (`[]`).
- **`integers`** (`list[int]`) — Single integer `[factor]` specifying the thread coarsening factor (`factor >= 2`, dividing the current workgroup thread count).

**Returns**
- `Session` with `stage` updated to the coarsened owned launch (`block_x` divided by `factor`) while preserving exact output semantics and caller contract.

**Input -> Output IR**
```mlir
// Input (owned stage with block_x = T threads)
// Each thread executes member m = tid

// Output (owned stage with block_x = T / factor threads)
// Each physical thread executes factor logical members sequentially between barriers
```

**Notes**
- Exposes multi-member loops per thread so `loop.fuse_current_readonly_members` and `loop.fuse_current_readonly_flat_members` can merge the coarsened members' reduction loops, enabling `floating.pack_half2` and wider vector loads.
- Requires `strings=[]` and `at=[]`.

**Raises**
- `Rejected(code="invalid_params")` — Non-empty `at`/`strings`, or `integers` does not have length 1.
- `Rejected(code="premise_missing")` — Stage is not compiler-owned, `factor` does not validly divide the block size, or coarsened scratch/barrier layout checks fail.
- `Rejected(code="unknown_stage")` — Invalid stage ID.
