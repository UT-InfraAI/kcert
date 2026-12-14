---
name: contraction.fp8_block_mma_gemm
kind: pass
version: 1
category: contraction
targets: [h100@v0]
policies: [fp8-block-gemm-native/v1]
dtypes: [fp8, fp32]
---

### `contraction.fp8_block_mma_gemm` (v1)

```python
session.lower(stage, "contraction.fp8_block_mma_gemm", at=None, policy="fp8-block-gemm-native/v1")
```

Lowers a blockwise-scaled `64 x 8` FP8 (`f8E4M3FN`) contraction tile with `K = 32 * NB` (`NB in {1, 2, 3, 4}`) onto Hopper warpgroup Tensor Core instructions (`wgmma.mma_async.sync.aligned.m64n8k32.f32.e4m3.e4m3`, 128 threads), applying per-block FP32 scaling and cross-block accumulation in separate IEEE-754 `mul.rn.f32` / `add.rn.f32` instructions. Preserves outputs within the checked per-element budget under `h100_wgmma_e4m3_numerical_conformance`. The budget of each block uses the premise's error bound for its operands (`fp8_mma_error`), which exceeds the normal-operand bound only when an operand is subnormal.

**Parameters**
- **`stage`** (`str`) — Stage ID of a single-stage `Session` containing an unlaunched (`serial`) blockwise-scaled E4M3 tile with signature `(A: memref<(64*K)xf8E4M3FN>, B: memref<(8*K)xf8E4M3FN>, S: memref<NBxf32>, out: memref<512xf32>, rows: index)`, where `K = 32 * NB` (`1 <= NB <= 4`), `B` is transposed (`8 x K`), and each block computes `p_b = sum_{j=0..31} extf(a) * extf(b)` in strict FP32 followed by `acc = acc + (p_b * S[b])`.
- **`at`** (`str | Sequence[int] | None`) — Optional loop label or site path identifying the outer row loop (`None` auto-resolves when unambiguous).
- **`policy`** (`str`) — Must be `"fp8-block-gemm-native/v1"` (requires `"fp8-block-gemm-native/v1"` in `allowed_policies`). Takes no integer or string parameters.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"fp8-block-gemm-native/v1"`, and launch shape `grid = (1, 1, 1)`, `block = (128, 1, 1)`.

**Input -> Output IR**
```mlir
// Input (serial 64 x 8 blockwise-scaled E4M3 tile, K = 32 * NB, 1 <= NB <= 4)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %c8 step %c1 {
    %acc = scf.for %b = %c0 to %NB step %c1 iter_args(%s = %f0) -> (f32) {
      // unrolled 32-term strict FP32 fold p_b of extf(A[..]) * extf(B[..])
      %scaled = arith.mulf %p_b, %S_b : f32
      %next = arith.addf %s, %scaled : f32
      scf.yield %next : f32
    }
    memref.store %acc, %out[%r * 8 + %c] : memref<512xf32>
  }
}

// Output (single-CTA Hopper warpgroup WGMMA kernel: grid = 1, block = 128)
// Each K-block runs a zero-seeded wgmma.m64n8k32.f32.e4m3.e4m3, then multiplies
// by S[b] (mul.rn.f32) and adds into the FP32 accumulator (add.rn.f32, no FMA).
```

**Notes**
- Supported only on `h100@v0` (`sm_90a`, requiring `capability_fp8_wgmma`); rejected on `a100@v0`.
- Zero-seeding each `wgmma` prevents Hopper's truncating FP8 accumulator from carrying truncation error across K-blocks; `E4M3 x E4M3` products are structurally exact in FP32.
- Checked native policy scope requires a single-stage `Session`; call `session.output_budgets(stage, caller)` to obtain the `kcert.checked-output-budgets/v1` receipt (units of `2^-149`) under `h100-wgmma-f32-e4m3-m64n8k32-envelope/v1`.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_native_policy_scope")` — Session has more than one stage under `fp8-block-gemm-native/v1`.
- `Rejected(code="policy_not_allowed")` — `"fp8-block-gemm-native/v1"` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` — Unexpected keyword arguments passed.
- `Rejected(code="template_refused")` — Target lacks `capability_fp8_wgmma` (e.g. `a100@v0`), non-empty integers/strings passed, `NB` not in `{1, 2, 3, 4}`, or source does not match the blockwise E4M3 template.
