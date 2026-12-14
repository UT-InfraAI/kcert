---
name: contraction.tf32_window_prerounded
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_window_prerounded` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_window_prerounded",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Annotates a padded unit-stride direct TF32 convolution with `kcert.window_prerounded = 1 : i32` and composes the exact `contraction.tf32_mma` mapping. Under `a100-tf32-mma/v1`, native emission selects the flag-gated kernel (`Tf32ConvFlagged`), which skips in-loop TF32 rounding and operand guards whenever the trailing flag words of input and weight both equal `1.0`.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the generalized TF32 convolution template (`tg_source_plan`, not Conv1d) in the padded unit-stride direct-weight bias-free class (`tg_splitb`, `negb tg_bias`) with positive input/weight extents and an unannotated outer `scf.for`.
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` annotated (`kcert.window_prerounded = 1 : i32`) and lowered via `contraction.tf32_mma` at launch `(grid, 128)`.

**Input -> Output IR**
```mlir
// Input (serial padded unit-stride direct TF32 conv, bias-free, no outer attributes)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (advisory annotation + exact mapped persistent launch)
// Outer loop carries {kcert.window_prerounded = 1 : i32}
// Native emission selects launch-uniform flag-gated fast/guarded tile loops
```

**Notes**
- At kernel entry, one launch-uniform device branch reads the final element of the input view (`extent - 1`) and weight view (`extent - 1`); stages allocate `N + 1` and `K_w + 1` words so flags never overlap data.
- When both flags equal `1.0` (`0x3f800000`), every tile runs the fast loop with no in-loop rounding pass, no guard fold, no vote, and no scalar fallback; otherwise every tile runs the standard guarded kernel on the same words.
- Soundness (`source_api_tf32_conv_prerounded_refinement`) relies on `v2` `tf32-flagged` premises stating that when the flag is `1.0`, every word in the view is a `tf32-rna/v1` fixed point with `|x| < 2^56`. Geometry selection considers both static and opt-in shared memory.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, Conv1d or biased/flipped/strided source outside `tg_splitb`, outer loop already annotated, or `tp_native_plan_of` unable to select a fitting geometry.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
