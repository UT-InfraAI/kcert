---
name: contraction.tf32_mma_bmm
kind: subgraph
version: 1
category: subgraph
targets: [a100@v0, h100@v0]
policies: [tf32-rna/v1, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_mma_bmm` (v1)

```python
session.lower(
    stage, "contraction.tf32_mma_bmm", *, names=None, policy=None,
    variant="guarded",       # "guarded" | "premised"
    schedule="auto",         # "auto" | "default" | "small-64x64w2"
    grid=None,
)
```

Lowers one batched matrix product, `C[b*SC + m*N + n] = sum_k A[b*SA + ...] * B[(b/g)*SB + ...]`, to one `mma.sync.m16n8k8` TF32 `native_launch` on A100 and Hopper. `g = 1` is a standard BMM; `g > 1` shares each B slice between `g` consecutive batches (grouped / Mamba-2 broadcast). It prints the kernel of `contraction.tf32_mma_gemm` over the rows of all batches.

**Parameters**
- **`stage`** (`str`) — A serial stage with a batch loop over a flattened `m*n` loop, or over `m` and `n` loops, and a zero-initialized unit-step `k` fold. `M`, `N`, `K`, `g` and all strides are constants; the batch count is a constant or an `index` argument with a contract upper bound. The fold body is `math.fma` on the loaded words (FP32 source) or on their `tf32-rna/v1` roundings (TF32 source). A and B may each be row-major or transposed (NN, TN, NT, TT).
- **`variant`** (`str`) — `"guarded"` checks the operand words and falls back per tile to the scalar chain (`K <= 16384`). `"premised"` drops the check; it needs `finite-magnitude` (power at most 54) and `no-subnormal` clauses on A and B (`K <= 65536`).
- **`schedule`** (`str`) — `"default"` is the `128 x 128` tile (`128 x 64` below 128 columns), for `M >= 128` and `N >= 64`. `"small-64x64w2"` is the `64 x 64` tile (and uses a predicated `64 x 64` tile with zero-filled OOB loads and masked OOB stores when `M < 64`, `N < 64`, or `M` is not divisible by 64, for row-major A). `"auto"` takes the default tile where it fits and has at least 108 tiles (the A100's SMs), else the small tile.
- **`grid`** (`int | None`) — Block count, 1 to 65535. Default: one block per tile at the largest admitted batch count, at most 65535. Fewer blocks each process several tiles.

**Returns**
- `Session` with the stage replaced by one `native_launch` stage. A TF32 source has the relation `a100-tf32-mma/v1`; an FP32 source has `tf32-rna/v1+a100-tf32-mma/v1`.

**Input -> Output IR**
```mlir
// Input
scf.for %b = %c0 to %batches step %c1 {
  %q = arith.divui %b, %g : index                 // omitted for g = 1
  scf.for %mn = %c0 to %MN step %c1 {             // or: scf.for %m { scf.for %n {
    %dot = scf.for %k = %c0 to %K step %c1 iter_args(%acc = %zero) -> (f32) {
      // %x = A[b*SA + m*P + k], %y = B[q*SB + k*N + n]
      %next = math.fma %x, %y, %acc : f32
      scf.yield %next : f32
    }
    memref.store %dot, %C[%at] : memref<...xf32>  // %at = b*SC + m*N + n
  }
}
// Output: kcert_tf32_mma_bmm(%A, %B, %C[, %batches]), 64 or 128 threads, dynamic shared memory
```

**Notes**
- The Coq checker requires `g >= 1`, `SC >= M*N` (C slices do not overlap), `SB` at least one B slice, every index of the admitted batches inside A, B (`(batches-1)/g`) and C, and all strides below `2^62`. The caller check repeats the extents, 16-byte alignment, the separation of C from A and B, and the batch bound.
- An FP32 source is related to the kernel only at outputs whose operand words are finite and below `2^54`. The receipt records this as `tf32-input-precondition`. A premised kernel gets it from its clauses; with `"guarded"` and no clauses (for example, on an internal buffer) it is the caller's obligation.
- `fuse(via="inline_producer")` can fold a producer into the product's `k` loop, but this lowering then refuses the stage: the tile loader copies words and does no arithmetic. Keep the producer as its own stage, as in TritonBench `mamba2_chunk_state` (`scale_x`, then `chunk_contract`).
- As in `contraction.tf32_mma_gemm`, the printed operand rounding relies on `a100_mma_tf32_operand_bits_conformance` (docs/TRUST_BOUNDARY.md), except in the guarded small tile.
- Theorems: `Tf32MmaBmmRefinement.tf32_mma_bmm_bound_refinement` and `tf32_mma_bmm_bound_premised_refinement` (numerics/output/Tf32MmaBmmRefinement.v).

**Raises**
- `Rejected(code="template_refused")` — Unsupported target, a source or size outside the template, missing clauses for `"premised"`, a schedule that does not fit, or a refused caller.
- `Rejected(code="policy_not_allowed")` — `a100-tf32-mma/v1` not allowed, or `tf32-rna/v1` not allowed for an FP32 source.
- `Rejected(code="invalid_params")` — Unknown variant or schedule, or `grid` out of range.
