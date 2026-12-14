---
name: contraction.split_tf32_mma
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.split_tf32_mma` (v1)

```python
session.lower(
    stage,
    "contraction.split_tf32_mma",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Maps a serial ordered GEMM whose K-loop spells the three-component split-TF32 product (`hi = rna(w)`, `lo = rna(w - hi)`, three FP32 FMAs: `lo(a)*hi(b)`, `hi(a)*lo(b)`, `hi(a)*hi(b)`) to persistent blocks of 256 threads via `loop.map_output_folds`. Under `a100-tf32-mma/v1`, native emission selects the split-TF32 `mma.sync` tensor-core kernel for near-FP32 accuracy.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching the unmasked split-TF32 GEMM template (row-major or transposed `A` and `B`, optionally batched; 64-bit indices; caller bounds with `kact <= 10240`, `kact <= pitch`, and `kact <= bpitch` if `B^T`; shape must admit a valid printed tile in `sg_print_tiles`).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` (retains exact scalar mapped kernel) or `"a100-tf32-mma/v1"` (enables split-TF32 tensor-core emission under `source_api_split_tf32_refinement`).

**Returns**
- `Session` with `stage` transitioned to `lowered` at launch `(grid, 256)` and exact or `a100-tf32-mma/v1` numerical relation.

**Input -> Output IR**
```mlir
// Input (serial split-TF32 GEMM)
%dot = scf.for %k = %c0 to %kact step %c1 iter_args(%acc = %zero) -> (f32) {
  %ahi = /* tf32-rna/v1(%a) */ ; %alo = /* tf32-rna/v1(%a - %ahi) */
  %bhi = /* tf32-rna/v1(%b) */ ; %blo = /* tf32-rna/v1(%b - %bhi) */
  %t1 = math.fma %alo, %bhi, %acc : f32
  %t2 = math.fma %ahi, %blo, %t1  : f32
  %t3 = math.fma %ahi, %bhi, %t2  : f32
  scf.yield %t3 : f32
}

// Output (mapped persistent launch with 256 threads/block; native emission selects 3-MMA split kernel)
```

**Notes**
- Emits three `mma.sync.aligned.m16n8k8` chains per K group (`lo(A)*hi(B)`, `hi(A)*lo(B)`, `hi(A)*hi(B)`), eliminating the leading TF32 rounding error while staying on tensor cores.
- Batched transposed `A` requires `batch_rows <= pitch`; unbatched transposed `A` requires `rows_cap <= pitch`.
- The native kernel remains guarded (no guard-free machine yet): tiles whose operands exceed the magnitude guard fall back to the exact scalar split-TF32 chain.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, masked GEMM, `kact > 10240`, source body not matching the 3-FMA split-TF32 graph, or no valid tile in `sg_print_tiles`.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
