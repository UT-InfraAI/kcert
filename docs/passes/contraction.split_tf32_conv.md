---
name: contraction.split_tf32_conv
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.split_tf32_conv` (v1)

```python
session.lower(
    stage,
    "contraction.split_tf32_conv",
    *,
    integers: Sequence[int],
    policy: str | None = None,
) -> Session
```

Annotates an unpadded unit-stride 3×3 Conv2d source with `kcert.split_tf32_conv = slots : i32` and composes the exact `contraction.tf32_mma` mapping. Under `a100-tf32-mma/v1` with finite-magnitude value premises, native emission selects a guard-free three-component split-TF32 convolution kernel (`lo(W)*hi(X)`, `hi(W)*lo(X)`, `hi(W)*hi(X)`) with no materialization of an im2col buffer.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the generalized TF32 convolution template (`tg_source_plan`) in class `t3_classb`: `OC = 64`, `D = 1`, `KD = 1`, `KH = KW = 3`, unit stride and dilation, zero padding, `8 | IC`, no bias, direct (unflipped) weights, and an unannotated outer `scf.for`.
- **`integers`** (`Sequence[int]`) — Two integers `[grid, slots]`, where `1 <= grid <= 65535` and `slots in {128, 256}` (output position slots per tile).
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` annotated (`kcert.split_tf32_conv`) and lowered via `contraction.tf32_mma` at launch `(grid, 128)`.

**Input -> Output IR**
```mlir
// Input (serial unpadded 3x3 TF32 Conv2d, OC=64, 8|IC, no outer attributes)
scf.for %r = %c0 to %rows step %c1 { ... }

// Output (advisory annotation + exact mapped persistent launch)
// Outer loop carries {kcert.split_tf32_conv = 128 : i32} (or 256)
// Native emission selects 3-MMA split-TF32 direct convolution under premises
```

**Notes**
- Requires target capability `capability_tf32_mma_m16n8k8` (`a100@v0` and `h100@v0`) and checks at pass time (`t3_native_candidateb`) that the chosen `slots` geometry fits static workgroup shared memory (`tg_geometry_fitsb`) and 32-bit index headroom (`< 2^30`).
- Each tile models a virtual `64 x slots` row-major split-TF32 GEMM (`BK = 16`, 4 warps of `64 x (slots/4)`, 128 threads/block) directly over staged input windows.
- Unlike `contraction.split_tf32_mma`, the source IR keeps the single-component TF32 chain; the split-TF32 native kernel is selected only when `v2` finite-magnitude premises cover both input and weight, with a budget accounting for the correction products and both accumulation errors.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, `slots` not in `{128, 256}`, shape outside `t3_classb`, outer loop already annotated, shared-memory overflow, or 32-bit headroom exceeded.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
