---
name: contraction.ordered_fp32_tiles_epilogue
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `contraction.ordered_fp32_tiles_epilogue` (v1)

```python
session.lower(stage, "contraction.ordered_fp32_tiles_epilogue", tile=[BM, BN, BK, WM, WN, LM, blocks], variant=None)
```

Lowers a serial ordered FP32 GEMM whose fold result passes through a general straight-line scalar epilogue before its single output store onto the shared/register-tiled GEMM kernel, evaluating the epilogue in registers at each guarded output store. Preserves bitwise-exact Binary32 semantics with no device numerical premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of an unlaunched (`serial`) unmasked ordered FP32 GEMM stage (FMA or strict multiply/add body) with a straight-line epilogue between the `k` fold and `memref.store`.
- **`tile`** (`Sequence[int]`, 7 ints `[BM, BN, BK, WM, WN, LM, blocks]`) — Same block/warp/lane tile, occupancy hint, cooperative-load divisibility, and 48 KiB static shared-memory constraints as `contraction.ordered_fp32_tiles`.
- **`variant`** (`str | None`) — Optional staging selector: `None` (default register-staged double buffer) or `"register-vector-store"`. (`"group-m"` and `"stagger-k8"` are not accepted.) Request strings `"cp-async"`, `["cp-async", "2"]`, and `["cp-async", "3"]` are refused with a `retired-schedule` reason naming the stage-0 default.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"exact"`, and launch shape `grid = (tiles_m * tiles_n, 1, 1)`, `block = (NT, 1, 1)`.

**Input -> Output IR**
```mlir
// Input (serial ordered FP32 GEMM with straight-line scalar epilogue)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %N step %c1 {
    %dot = scf.for %k = %c0 to %kact step %c1 iter_args(%s = %f0) -> (f32) { ... }
    %b = memref.load %bias[%c] : memref<?xf32>       // col, row, or output-index load
    %v = arith.addf %dot, %b : f32                   // strict Binary32 ops / cmpf / select
    %cidx = arith.addi %cbase, %c : index
    memref.store %v, %C[%cidx] : memref<?xf32>
  }
}

// Output (mapped output-fold stage -> tiled GEMM kernel with fused epilogue)
// Runs the identical shared/register-tiled K-loop; evaluates the exact source
// epilogue per active (r, c) register accumulator immediately before the store.
```

**Notes**
- Admitted epilogue instructions: strict Binary32 nearest-even `arith.addf`, `subf`, `mulf`, `divf`, `math.fma`, `arith.cmpf` (`ogt`, `ole`, `uno`), `arith.select`, output-index computation `cbase + c`, and loads from read-only FP32 caller views separated from `C` indexed at column `c`, row `r`, or `cbase + c`.
- Floating operands must be the fold result, earlier epilogue results, or Binary32 root literals; the stored value must be the epilogue's final result.
- Fusing the epilogue eliminates an intermediate global-memory round-trip, yielding largest gains when output traffic is significant relative to `K`.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_params")` — Unknown keyword arguments or malformed parameter types.
- `Rejected(code="template_refused")` — Stage is already launched, contains a masked store, includes an unsupported epilogue op or aliased epilogue view, uses an unsupported `variant`, or violates tile/shared-memory/contract bounds.
