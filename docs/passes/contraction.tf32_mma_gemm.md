---
name: contraction.tf32_mma_gemm
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_mma_gemm` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_mma_gemm",
    *,
    grid: int,
    variant: str | None = None,
    policy: str | None = None,
) -> Session
```

Maps a serial ordered single-TF32 GEMM (`ar = rna(a)`, `br = rna(b)`, `acc = fma(ar, br, acc)`) via `loop.map_output_folds` to persistent thread blocks. The transformation is exact on the IR; under `a100-tf32-mma/v1`, native emission selects a pipelined `mma.sync.aligned.m16n8k8` TF32 kernel within a proved per-output numerical budget.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the single-TF32 GEMM template (row-major `A`, possibly batched for split-K partials, or unbatched transposed `A`; row-major or transposed `B`; optional upper/lower triangular mask `c >= r` or `c <= r`; 64-bit indices; `kact <= 65536` guard-free or `<= 16384` guarded).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`variant`** (`str | None`) — Optional `sm_80`-only schedule: `"tail-128x128"` (batched `B^T`, batch rows 128, `pitch >= 16384`, `N >= 256`, 256 threads), `"steady-peel"` (`rows_cap >= 1024`, `8192 <= pitch < 16384`, 128 threads), `"tile-setup"` (`B^T`, `pitch >= 16384`), `"wide-128x256"` (row-major `A`, `B^T`, unmasked, `pitch >= 16384`, `N >= 256`, `128 | rows`, 256 threads), `"staged-cs"` (unmasked, `N >= 128`, shared-staged `st.global.cs.v4`), or `"small-64x64w2"` (unmasked, `M, N >= 64`, `64 | batch_rows`, 64 threads).
- **`policy`** (`str | None`) — `"exact"` (keeps scalar mapped kernel) or `"a100-tf32-mma/v1"` (enables TF32 MMA native emission).

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered`, launch `(grid, threads)` (`128` by default; `256` for `tail-128x128`/`wide-128x256`; `64` for `small-64x64w2`), and exact or `a100-tf32-mma/v1` relation.

**Input -> Output IR**
```mlir
// Input (serial single-TF32 GEMM)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %N step %c1 {
    %dot = scf.for %k = %c0 to %kact step %c1 iter_args(%acc = %zero) -> (f32) {
      %ar = /* tf32-rna/v1(%a) */ ; %br = /* tf32-rna/v1(%b) */
      %next = math.fma %ar, %br, %acc : f32
      scf.yield %next : f32
    }
    memref.store %dot, %C[%cidx] : memref<...xf32>
  }
}

// Output (mapped persistent launch; native emission selects mma.sync under a100-tf32-mma/v1)
// gpu.func ... known_grid_size = [grid, 1, 1], known_block_size = [128, 1, 1]
```

**Notes**
- Default tile is `128x128` (or `128x64` when `64 <= N < 128`), using group-M tile order, 4-stage `cp.async` K-pipelining (`BK=16`, or `BK=32` when `pitch >= 16384`; `wide-128x256` uses 3 stages), and swizzled `ldmatrix` fragments rounded in registers.
- Without `v2` value premises (`|x| < 2^54` and `no-subnormal` on `A` and `B`), the kernel votes on raw fragment magnitudes (`|w| < 0x5B7FF000`) and falls back per tile to the exact scalar chain; with premises covering `A` and `B`, guard-free emission is selected and admits `kact <= 65536`.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, unknown/ineligible `variant` (or non-default `variant` on `h100@v0`), source outside template, or tile/dimension bounds violated.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in the session's `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
