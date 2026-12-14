---
name: contraction.bf16_mma_gemm
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [bf16-dot-native/v1]
dtypes: [bf16, fp32]
---

### `contraction.bf16_mma_gemm` (v1)

```python
session.lower(stage, "contraction.bf16_mma_gemm", at=None, policy="bf16-dot-native/v1")
```

Lowers a single-tile K=16 BF16 contraction with strict FP32 multiply/add accumulation onto native Tensor Core MMA instructions: a `16 x 8` tile via `mma.sync` (32 threads) on `a100@v0`, or a `64 x 8` tile via `wgmma` (128 threads) on `h100@v0`. Preserves output values within the checked per-element numerical budget under the target's BF16 MMA conformance premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of a single-stage `Session` containing an unlaunched (`serial`) K=16 BF16 contraction with signature `(A: memref<(R*16)xbf16>, B: memref<128xbf16>, out: memref<(R*8)xf32>, rows: index)`, where `R = 16` on `a100@v0` and `R = 64` on `h100@v0`, `B` is transposed (`8 x 16`), and the inner loop widens BF16 operands via `arith.extf` to `f32` and accumulates `carry + (x * y)` from `+0.0`.
- **`at`** (`str | Sequence[int] | None`) — Optional loop label or site path identifying the outer row loop (`None` auto-resolves when unambiguous).
- **`policy`** (`str`) — Must be `"bf16-dot-native/v1"` (requires `"bf16-dot-native/v1"` in the session's `allowed_policies`). Takes no integer or string parameters.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"bf16-dot-native/v1"`, and launch shape `grid = (1, 1, 1)`, `block = (32, 1, 1)` on `a100@v0` or `block = (128, 1, 1)` on `h100@v0`.

**Input -> Output IR**
```mlir
// Input (serial K=16 BF16 tile; R = 16 on a100@v0, R = 64 on h100@v0)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %c8 step %c1 {
    %acc = scf.for %k = %c0 to %c16 step %c1 iter_args(%s = %f0) -> (f32) {
      %x = arith.extf %a : bf16 to f32;  %y = arith.extf %b : bf16 to f32
      %next = arith.addf %s, (arith.mulf %x, %y) : f32
      scf.yield %next : f32
    }
    memref.store %acc, %out[%r * 8 + %c] : memref<?xf32>
  }
}

// Output (single-CTA native Tensor Core MMA kernel)
// a100@v0: 1 block x 32 threads, mma.sync.aligned.m16n8k16.row.col.f32.bf16.bf16.f32
// h100@v0: 1 block x 128 threads, wgmma.mma_async.sync.aligned.m64n8k16.f32.bf16.bf16
```

**Notes**
- Checked native policy scope: the session must contain exactly one stage.
- Numerical conformance depends on `a100_mma_bf16_numerical_conformance` (`a100-mma-f32-bf16-m16n8k16-envelope/v1`) on `a100@v0` and `h100_wgmma_bf16_numerical_conformance` (`h100-wgmma-f32-bf16-m64n8k16-envelope/v1`) on `h100@v0`.
- Call `session.output_budgets(stage, caller)` on the stage-entry snapshot to verify finite BF16 inputs, exact FP32 products, and envelope headroom and obtain per-output error budgets.
- On `a100@v0` and `h100@v0` every BF16 operand of an active row must be zero or normal. `session.validate_caller` and `session.output_budgets` refuse a subnormal operand, because A100 `mma.sync` and GH200 `wgmma` can exceed the error envelope on subnormals.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_native_policy_scope")` — Session has more than one stage under `bf16-dot-native/v1`.
- `Rejected(code="policy_not_allowed")` — `"bf16-dot-native/v1"` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` — Unexpected keyword arguments passed.
- `Rejected(code="template_refused")` — Target lacks BF16 MMA/WGMMA capability, non-empty integers/strings passed, or source does not match the exact `R x 8 x 16` BF16 template.
