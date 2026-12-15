---
name: parallel-half-dot-fp16
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [fp16-rounded-dot/v1]
dtypes: [fp16, fp32]
---

### `parallel-half-dot-fp16` (v1)

```python
session.lower(
    stage,
    "parallel-half-dot-fp16",
    *,
    at=dot_loop_path,
    integers=[lanes],
    policy="fp16-rounded-dot/v1",
)
```

Splits a serial FP16-product, FP32-accumulate dot-product reduction across `lanes` parallel GPU threads in a compiler-owned launch, accumulating partial sums per lane and combining them linearly in lane order. Certified under `fp16-rounded-dot/v1` with a proved per-output numerical error budget derived from the original source.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage in a `Session` with `"fp16-rounded-dot/v1"` in `allowed_policies`.
- **`at`** (`Sequence[int] | str`) — Path to the original dot-product loop nest.
- **`integers`** (`list[int]`) — Single integer `[lanes]` specifying the number of parallel reduction lanes per output.
- **`policy`** (`str`) — Must be `"fp16-rounded-dot/v1"`.

**Returns**
- `Session` with `stage` lowered to a compiler-owned parallel GPU stage (`OwnedExecutionStage`) under policy `"fp16-rounded-dot/v1"`.

**Input -> Output IR**
```mlir
// Input (serial FP16-product, FP32-accumulate dot product)
%acc = scf.for %k = %c0 to %K step %c1 iter_args(%s = %c0_f32) -> (f32) {
  %a = arith.extf %a16 : f16 to f32
  %b = arith.extf %b16 : f16 to f32
  %p = arith.mulf %a, %b : f32
  %n = arith.addf %s, %p : f32
  scf.yield %n : f32
}

// Output (owned GPU launch: `lanes` threads compute strided partial sums,
// publish to workgroup scratch, and join linearly in lane order)
```

**Notes**
- Requires an exact current history (must be the initial numerical step on the stage); exact owned-stage passes (`floating.half-dot.fma`, `gpu.coarsen_participants`, `gpu.coalesce_workgroups`, `loop.tile_ordered`, `floating.pack_half2`, `memory.fp16.vector_load`) may follow.
- Query per-output certified tolerances for any caller via `session.output_budgets(stage, caller)`.
- For a balanced binary-tree reduction join with a tighter logarithmic error budget, use `parallel-half-dot-fp16-tree`.

**Raises**
- `Rejected(code="invalid_params")` — Missing `lanes` integer or non-empty `strings`.
- `Rejected(code="policy_not_allowed")` — `"fp16-rounded-dot/v1"` not in `Session.allowed_policies`.
- `Rejected(code="premise_missing")` — Stage history is not exact, source does not match the FP16-product dot form, or `lanes` / site checks fail.
- `Rejected(code="unknown_stage" | "unknown_target")` — Invalid stage ID or unresolved path.
