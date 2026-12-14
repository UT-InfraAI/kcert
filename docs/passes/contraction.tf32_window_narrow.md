---
name: contraction.tf32_window_narrow
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_window_narrow` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_window_narrow",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Annotates a padded unit-stride direct TF32 convolution with `kcert.window_narrow = 1 : i32` and composes the exact `contraction.tf32_mma` mapping. Under `a100-tf32-mma/v1`, native emission narrows all internal loop and address arithmetic to 32-bit integers (or selects the 64-bit guard-free direct-window kernel for one-row-per-tile shapes under value premises), reducing register pressure without altering the numerical machine or budget.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the generalized TF32 convolution template (`tg_source_plan`, not Conv1d) in the padded unit-stride direct-weight bias-free class (`tg_splitb`, `negb tg_bias`) with an unannotated outer `scf.for`.
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` annotated (`kcert.window_narrow = 1 : i32`) and lowered via `contraction.tf32_mma` at launch `(grid, 128)`.

**Input -> Output IR**
```mlir
// Input (serial padded unit-stride direct TF32 conv, bias-free, no outer attributes)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (advisory annotation + exact mapped persistent launch)
// Outer loop carries {kcert.window_narrow = 1 : i32}
// Native emission prints i32 arithmetic indices (keeping 64-bit ABI and pointers)
```

**Notes**
- For multi-row tiles, native selection verifies conservative signed 32-bit headroom (`< 2^30`) on all printed index constants, weight extent, tile counts, and padded input/output address intermediates; memref indices, ABI parameters, and global pointers remain 64-bit.
- Supports both static (48 KiB) and opt-in dynamic workgroup shared memory (e.g., 4-stage pipelined kernels when `TERMS >= 1024`), checking static limits first so earlier geometries are unchanged.
- With `v2` value premises (`|x| < 2^56`) covering input and weight, prints the guard-free narrow kernel (or guard-free 64-bit kernel for one-row-per-tile shapes where 32-bit narrowing does not apply); without premises, retains the per-tile operand guard and exact scalar fallback.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, Conv1d or biased/flipped/strided source outside `tg_splitb`, outer loop already annotated, no fitting shared-memory geometry, or headroom check failed when not in the 64-bit direct-window fallback class.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
