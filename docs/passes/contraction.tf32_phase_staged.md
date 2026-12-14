---
name: contraction.tf32_phase_staged
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_phase_staged` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_phase_staged",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Annotates a strided transposed convolution (phase-template) source with `kcert.phase_staging = 1 : i32` and composes the exact `contraction.tf32_mma` mapping. Under `a100-tf32-mma/v1`, native emission selects the four-slot staged phase kernel using 16-byte `cp.async` copies and 32-bit arithmetic indices while preserving the exact same numerical machine and output budget.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the strided transposed phase convolution template (`tq_source_plan`: single group, `16 | OC`, phase alignment `(PAD + SHIFT) mod (STEP*L) = 0`) whose outer `scf.for` has no existing attributes, satisfying four-word row containment and conservative 32-bit index headroom (`< 2^30`).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` annotated (`kcert.phase_staging = 1 : i32`) and lowered via `contraction.tf32_mma` at launch `(grid, 128)`.

**Input -> Output IR**
```mlir
// Input (serial strided transposed TF32 phase convolution, no outer attributes)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (advisory annotation + exact mapped persistent launch)
// Outer loop carries {kcert.phase_staging = 1 : i32}
// Native emission selects 4-slot 16-byte cp.async staged phase kernel
```

**Notes**
- Each copy owner handles four neighboring input slots: aligned, fully in-bounds groups issue one 16-byte `cp.async`, while border-crossing or unaligned groups fall back to four predicated 4-byte copies so no absent word is read.
- Internal loop and address arithmetic uses 32-bit integers (reducing register pressure) while ABI parameters, global pointers, and memref indices remain 64-bit; native selection verifies that active input/output capacities, printed constants, tile counts, and padded intermediates stay below `2^30`.
- Unmarked phase stages keep the default `contraction.tf32_mma` phase kernel unchanged; both share `source_api_tf32_phase_conv_refinement`.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, source outside the phase template, outer loop already annotated, four-word row containment or 32-bit headroom (`< 2^30`) violated, or workgroup shared memory exceeded.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
