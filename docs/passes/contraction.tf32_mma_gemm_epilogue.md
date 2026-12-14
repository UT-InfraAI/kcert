---
name: contraction.tf32_mma_gemm_epilogue
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_mma_gemm_epilogue` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_mma_gemm_epilogue",
    *,
    grid: int,
    variant: str | None = None,
    integers: Sequence[int] | None = None,
    policy: str | None = None,
) -> Session
```

Maps a serial single-TF32 GEMM whose fold result passes through a straight-line strict-FP32 epilogue before its single store (or a two-nest GEMM + GroupNorm moment-partials source). The IR step is exact; under `a100-tf32-mma/v1`, native emission fuses the epilogue into the pipelined `mma.sync` GEMM output stores.

**Parameters**
- **`stage`** (`str`) — ID of a serial single-TF32 GEMM stage (row-major `A`, possibly batched; row-major or transposed `B`; unmasked; `M, N >= 128`; `kact <= 65536` guard-free or `<= 16384` guarded) with a non-empty straight-line epilogue (`addf`, `subf`, `mulf`, `divf`, `math.fma`, `cmpf`, `select`, FP32 root literals, and read-only FP32 view loads at column `c`, row `r`, or output index `cbase + c`, separated from `C`).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`variant`** (`str | None`) — Optional `sm_80`-only schedule: `"steady-peel"` (`rows_cap >= 1024`, `8192 <= pitch < 16384`).
- **`integers`** (`Sequence[int] | None`) — Alternative raw form `[grid, W]` with `W in {16, 32, 64}` (no `variant`) for the two-nest GroupNorm moment-partials form writing shifted moments into a separated FP32 partials view `P` (`128 | N`).
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` lowered at launch `(grid, 128)` (or kept serial with reflexivity refinement for `[grid, W]` partials, emitted at `(grid, 128)` under `a100-tf32-mma/v1`).

**Input -> Output IR**
```mlir
// Input (serial single-TF32 GEMM + straight-line epilogue)
%dot = scf.for %k = %c0 to %kact step %c1 iter_args(%acc = %zero) -> (f32) {
  %ar = /* tf32-rna/v1(%a) */ ; %br = /* tf32-rna/v1(%b) */
  %next = math.fma %ar, %br, %acc : f32
  scf.yield %next : f32
}
%val = /* strict FP32 epilogue E(%dot, %bias[%c], %res[%cidx], ...) */
memref.store %val, %C[%cidx] : memref<...xf32>

// Output (mapped persistent launch; native emission fuses E at both output stores)
```

**Notes**
- On the tensor-core path, all owned outputs of a thread are prepared (indices and epilogue evaluation) before storing so column loads are shared across rows; the exact fallback evaluates `E` on the exact scalar chain.
- Under `v2` value premises (`|x| < 2^54`, `no-subnormal`) on `A` and `B`, guard-free emission is selected and feeds lean operand words `w + 0x1000` directly into `mma.sync`.
- Sources without an epilogue are refused and belong to `contraction.tf32_mma_gemm`.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, missing epilogue, transposed `A`, `M < 128` or `N < 128`, `grid` out of range, unsupported epilogue op/view aliasing, ineligible `variant`, or invalid partials width `W`.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
