---
name: loop.distribute_carries
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact, fp32-reassociated-fma/v1]
dtypes: [fp32]
---

### `loop.distribute_carries` (v1)

```python
session.lower(
    stage,
    "loop.distribute_carries",
    *,
    at=[outer_site, row_site, fold_site],
    integers=[rows, columns, group, shift],
)
```

Distributes 32 independent carried FP32 reductions across the 32 lanes of a warp in a compiler-owned GPU stage, publishing lane partials in workgroup scratch and joining them in exact source order. Typically applied immediately after `floating.reassociate_fma_carries` to lower the interleaved carries onto a GPU launch without changing the joined floating-point result (`exact` step).

**Parameters**
- **`stage`** (`str`) — ID of a serial stage containing a recognized 32-carry independent FP32 fold (for example produced by `floating.reassociate_fma_carries`).
- **`at`** (`Sequence[int]`) — Three site indices `[outer_site, row_site, fold_site]` identifying the outer loop, row loop, and carried fold loop.
- **`integers`** (`list[int]`) — Four integers `[rows, columns, group, shift]` selecting the launch geometry and workgroup staging layout.

**Returns**
- `Session` with `stage` lowered to a compiler-owned GPU stage (`OwnedExecutionStage`) publishing and joining the 32 lane carries in exact order.

**Input -> Output IR**
```mlir
// Input (serial multi-carry fold produced by floating.reassociate_fma_carries or source)
scf.for %r = %c0 to %rows step %c1 {
  /* 32 independent FP32 carry accumulators + balanced join */
}

// Output (owned GPU launch distributing 32 carries across warp lanes)
// Each lane accumulates its carry lane, publishes partial to workgroup scratch,
// and performs the exact ordered join before storing the row output
```

**Notes**
- Exact step (`bitwise/v1` relative to the current candidate): when composed after `floating.reassociate_fma_carries`, the overall error bound comes solely from the preceding reassociation step.
- May be followed by owned-stage passes such as `floating.ordered_shared_tree`, `gpu.coarsen_participants`, `gpu.coalesce_workgroups`, or `memory.readonly_cache`.

**Raises**
- `Rejected(code="invalid_params")` — `at` length is not 3, `integers` length is not 4, or `strings` is non-empty.
- `Rejected(code="premise_missing")` — Source does not match the 32-carry independent fold form, bounds/alignment checks fail, or stage is already lowered.
- `Rejected(code="unknown_stage" | "unknown_target")` — Invalid stage ID or unresolved site path.
