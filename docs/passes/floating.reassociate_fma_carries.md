---
name: floating.reassociate_fma_carries
kind: pass
version: 1
category: floating
targets: [a100@v0, h100@v0]
policies: [fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, i32]
---

### `floating.reassociate_fma_carries` (v1)

```python
session.lower(
    stage,
    "floating.reassociate_fma_carries",
    *,
    at=[root, outer, row],
    integers=[lanes],
    policy="fp32-reassociated-fma/v1",
)
```

Rewrites a serial FP32 FMA reduction fold into `lanes` interleaved independent carries combined by a balanced FP32 binary join tree, remaining in serial IR so subsequent exact passes (such as `loop.distribute_carries` or `loop.warp_fold_tree`) can map the independent carries onto GPU lanes. Certified under `fp32-reassociated-fma/v1` with a proved per-output numerical error budget.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage in a `Session` with `"fp32-reassociated-fma/v1"` in `allowed_policies`.
- **`at`** (`Sequence[int]`) — Three site indices `[root, outer, row]` selecting the operation indices of the kernel body, outer loop body, and row loop body containing the FMA fold.
- **`integers`** (`list[int]`) — Single power-of-two integer `[lanes]` in `{2, 4, 8, 16, 32, 64, 128, 256, 512, 1024}`.
- **`policy`** (`str`) — Must be `"fp32-reassociated-fma/v1"`.

**Returns**
- `Session` with `stage` rewritten into a re-admitted serial `lanes`-carry FMA fold plus balanced binary join under policy `"fp32-reassociated-fma/v1"`, preserving the original caller contract.

**Input -> Output IR**
```mlir
// Input (serial FP32 FMA fold in kernel/outer/row body)
%acc = scf.for %k = %c0 to %K step %c1 iter_args(%s = %c0_f32) -> (f32) {
  %n = math.fma %a, %b, %s : f32
  scf.yield %n : f32
}

// Output (serial `lanes`-way interleaved FMA carries + balanced FP32 tree join)
%c0, ..., %cL = scf.for %k = ... iter_args(...) { /* lanes independent FMA carries */ }
%acc = /* balanced binary tree of arith.addf joining %c0 .. %cL */
```

**Notes**
- Requires an exact current history (must be the initial numerical step on the stage); exact passes (`loop.distribute_carries`, `loop.warp_fold_tree`, `integer.pack_int4_fp32`, etc.) may follow without losing the proved error bound.
- Supports both plain FP32 FMA folds and AWQ-dequantized FMA dot products (used in quantized GEMV schedules).
- Query per-output certified tolerances via `session.output_budgets(stage, caller)`.

**Raises**
- `Rejected(code="invalid_params")` — `at` length is not 3, `lanes` is not a power of two in `[2, 1024]`, or `strings` is non-empty.
- `Rejected(code="policy_not_allowed")` — `"fp32-reassociated-fma/v1"` not in `Session.allowed_policies`.
- `Rejected(code="premise_missing")` — History is not exact, source does not match a supported FMA fold, or re-intake admission fails.
- `Rejected(code="unknown_stage" | "unknown_target")` — Invalid stage ID or unresolved site indices.
