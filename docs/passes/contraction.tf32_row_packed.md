---
name: contraction.tf32_row_packed
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_row_packed` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_row_packed",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Annotates a generalized TF32 convolution in the row-run class with `kcert.row_packed = 1 : i32` and composes the exact `contraction.tf32_mma` mapping. Under `a100-tf32-mma/v1` with value premises discharging the operand guard, native emission selects the packed-slot kernel (`Tf32ConvPacked`) instead of rectangular spatial tiles, eliminating idle slots when output width does not divide 128.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the generalized TF32 convolution template (`tg_source_plan`, not Conv1d) in the row-run class (`tr_classb`: `IC = 1`, `DW = 1`, `16 | KW`, `4 | SW`, `4 | PW`, `4 | W`, bias-free, direct weights, and either `D = KD = 1, PD = 0, OC = 128` or `D > 1, PD = PH = PW = 0, OC in {64, 128}`) with an unannotated outer `scf.for`.
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` annotated (`kcert.row_packed = 1 : i32`) and lowered via `contraction.tf32_mma` at launch `(grid, 128)`.

**Input -> Output IR**
```mlir
// Input (serial row-run class TF32 convolution, no outer attributes)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (advisory annotation + exact mapped persistent launch)
// Outer loop carries {kcert.row_packed = 1 : i32}
// Native emission selects 128-slot linearized packed tile kernel under premises
```

**Notes**
- Tile `t` packs the 128 consecutive `(batch, position)` pairs `128*t .. 128*t + 127` across active batches, allowing tiles to span spatial rows and batch boundaries with per-slot padding tests rather than leaving rectangular border slots idle.
- Requires `v2` finite-magnitude value premises (`|x| < 2^56`) on input and weight to select the guard-free `Tf32ConvPacked` native machine (`source_api_tf32_row_conv_packed_refinement`); without them, native selection does not activate the packed kernel.
- Unannotated row-run stages continue to select the rectangular `Tf32RowConvPrinter` kernel unchanged.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, Conv1d source or shape outside `tr_classb`, outer loop already annotated, or malformed request.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
