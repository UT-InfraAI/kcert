---
name: contraction.tf32_row_conv_epilogue
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_row_conv_epilogue` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_row_conv_epilogue",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Maps a bias-free generalized TF32 convolution whose fold result passes through a straight-line scalar epilogue (including declared software or hardware transcendentals) before its single store. The IR mapping is exact; under `a100-tf32-mma/v1` with input/weight value premises, native emission fuses the epilogue into the guard-free row-run or eligible direct NCHW TF32 kernel.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage whose projection matches the bias-free generalized TF32 convolution template (`tg_source_plan`, 64-bit indices) followed by a straight-line epilogue (`ScalarEpilogue`: strict FP32 `addf`, `subf`, `mulf`, `divf`, `math.fma`, `cmpf`, `select`, FP32 root literals, read-only FP32 view loads separated from output at position `p`, row `r`, channel `r mod OC`, or `obase + p`; plus declared software `math.exp`/`math.log`/`math.log1p`/`math.erf` profiles and declared hardware `fp32-exp-hw/v1`, `fp32-div-hw/v1`).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` lowered via `loop.map_output_folds` at launch `(grid, 128)`, preserving exact IR semantics or `a100-tf32-mma/v1` relation (`tf32-row-conv-epilogue-output-budget/v1` in mixed pipelines).

**Input -> Output IR**
```mlir
// Input (serial bias-free generalized TF32 conv + scalar epilogue)
%sum = scf.for %t = %c0 to %TERMS step %c1 iter_args(%acc = %zero) -> (f32) {
  %wr = /* tf32-rna/v1(%w) */ ; %xr = /* tf32-rna/v1(%x) */
  %next = math.fma %wr, %xr, %acc : f32
  scf.yield %next : f32
}
%val = /* ScalarEpilogue E(%sum, %bias[%ch], %res[%outidx], ...) */
memref.store %val, %out[%outidx] : memref<...xf32>

// Output (mapped persistent launch; native emission fuses E into guard-free conv stores)
```

**Notes**
- Native emission selects the guard-free rectangular row-run kernel (`tr_classb`) when `v2` value premises (`|x| < 2^56`) cover input and weight; it also admits direct NCHW unpadded `8->64` direct-store and one-row-per-tile padded unit-stride 3×3 shapes with channel-indexed epilogue views (requiring `no-subnormal` as well).
- Every owned output's epilogue is prepared before its guarded store so aligned paths emit vector stores (`v4`/`v2`) and unaligned paths emit single stores.
- Declared hardware words (`fp32-exp-hw/v1`, `fp32-div-hw/v1`) emit `ex2.approx.f32`/`rcp.approx.f32` and record `fp32_hardware_documented` in stage metadata; on `h100@v0`, the same source can alternatively target `contraction.tf32_wgmma` with `variant="conv"`.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, biased projection (bias must live in `E`), unsupported epilogue op or view aliasing, or insufficient view extent.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
