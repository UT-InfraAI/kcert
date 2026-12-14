---
name: contraction.tf32_window_prerounded_periodic
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_window_prerounded_periodic` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_window_prerounded_periodic",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Annotates a padded unit-stride direct TF32 convolution with `kcert.window_prerounded = 2 : i32` and composes the exact `contraction.tf32_mma` mapping. Under `a100-tf32-mma/v1`, native emission selects the flag-gated `Tf32ConvFlagged` kernel with a compact periodic shared-memory offset table instead of a full per-chunk table.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching `contraction.tf32_window_prerounded` (`tg_splitb`, `negb tg_bias`, direct weights, unannotated outer `scf.for`) that additionally satisfies `tg_periodic_classb`: unit width dilation (`DW = 1`), `KW > 0`, strict table space saving (`tg_koff_period(KW) < tg_kp`), and `tg_chunks <= 2^31 - 1` (signed `i32` chunk headroom).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` annotated (`kcert.window_prerounded = 2 : i32`) and lowered via `contraction.tf32_mma` at launch `(grid, 128)`.

**Input -> Output IR**
```mlir
// Input (serial padded unit-stride direct TF32 conv, bias-free, no outer attributes)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (advisory annotation mode 2 + exact mapped persistent launch)
// Outer loop carries {kcert.window_prerounded = 2 : i32}
// Native emission selects flag-gated kernel with compact periodic offset table
```

**Notes**
- Retains the exact same launch-uniform flag test (`1.0` at the last element of input and weight views), `Tf32ConvFlagged` machine, `tf32-flagged` contract premises, and output budget as `contraction.tf32_window_prerounded`.
- Reduces shared-memory footprint of the B-fragment offset table by indexing modulo the period `tg_koff_period(KW)` using exact 32-bit unsigned remainder (`tg_chunks <= 2^31 - 1`), while preserving the originally admitted tile geometry.
- Refused unless the compact table achieves a strict space saving over the full table (`tg_koff_period(KW) < tg_kp`).

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, source outside `tg_splitb` or `tg_periodic_classb` (non-unit `DW`, no table saving, or chunk count exceeding signed `i32`), outer loop already annotated, or no fitting geometry.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
