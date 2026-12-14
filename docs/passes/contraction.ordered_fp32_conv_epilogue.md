---
name: contraction.ordered_fp32_conv_epilogue
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `contraction.ordered_fp32_conv_epilogue` (v1)

```python
session.lower(stage, "contraction.ordered_fp32_conv_epilogue", tile=[BM, BN, BK, WM, WN, LM, blocks])
```

Lowers a strict ordered FP32 2D/3D convolution with a single output store and one of four checked channel-bias epilogue recipes onto the implicit-GEMM tiled convolution kernel, evaluating the epilogue inside the guarded output store. Preserves bitwise-exact Binary32 semantics (including software `fp32-exp-approx/v1` evaluation for Mish) with no device numerical premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of an unlaunched (`serial`) strict 2D/3D convolution (unit stride/dilation, no padding, FMA fold) whose tail adds channel bias `bias[r % OC]` followed by one of four checked recipes:
  1. Positive-literal division + LeakyReLU (`ogt` against `+0.0`, selecting `x` or `x * slope`).
  2. ReLU -> HardSwish: `relu(x)`, `+ 3`, `* 0x3e2aaaab` (`1/6`), clamp `[0, 1]`, `* relu(x)`.
  3. HardSwish -> ReLU: `+ 3`, clamp `[0, 6]`, `* x`, `* 0x3e2aaaab`, `relu(...)`.
  4. Two positive-literal subtractions giving `v`, then guarded rational Mish `v * (e*e + 2*e) / (e*e + 2*e + 2)` where `e` is declared software `fp32-exp-approx/v1` clamped at `20.0` (passthrough `v` when `v > 20.0`).
- **`tile`** (`Sequence[int]`, 7 ints `[BM, BN, BK, WM, WN, LM, blocks]`) — Same block/warp/lane tile, occupancy hint (`1 <= blocks <= 32`), thread count (`32 <= NT <= 1024`), cooperative-load divisibility, and 48 KiB (`49152` B) static shared-memory constraints as `contraction.ordered_fp32_tiles` over the implicit `[rows x OP x TERMS]` GEMM. No string parameters are accepted.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"exact"`, and launch shape `grid = (tiles_m * tiles_n, 1, 1)`, `block = (NT, 1, 1)`.

**Input -> Output IR**
```mlir
// Input (strict 2D/3D conv + channel bias + checked activation recipe)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %op = %c0 to %OP step %c1 {
    %dot = scf.for %t = %c0 to %TERMS step %c1 iter_args(%s = %f0) -> (f32) { ... }
    %b = memref.load %bias[%ch] : memref<?xf32>      // %ch = %r remui %OC
    %x = arith.addf %dot, %b : f32
    // one of the 4 checked recipes (div+LeakyReLU, 2x HardSwish, sub+Mish)
    memref.store %val, %out[%idx] : memref<?xf32>
  }
}

// Output (mapped output-fold stage -> tiled implicit-GEMM conv with fused epilogue)
// Loads bias[ch] under the active-row guard and runs the exact recipe in registers
// inside the final guarded output store.
```

**Notes**
- The bias view must be a rank-1, unit-stride, read-only caller parameter with extent `>= OC` and initialized channel entries, separated from the output buffer in the contract.
- The pass re-verifies native module selection against the immutable origin at application time.
- For arbitrary straight-line scalar epilogues beyond these four fixed recipes, use `contraction.ordered_fp32_conv_tail`.
- Native emission (`emit-native-facts`) emits only the proved kernel of `core/OrderedTileConvEpilogueSyncEmission.v`, which covers the LeakyReLU and the two HardSwish recipes. Lowered stages outside that proved set (including the Mish recipe) have no verified native emission and are refused at emission time.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_params")` — Unknown keyword arguments or malformed parameter types.
- `Rejected(code="template_refused")` — Stage is already launched, epilogue does not match one of the four checked recipes, bias/output separation or extent fails, string parameters are non-empty, or tile/shared-memory/contract checks fail.
