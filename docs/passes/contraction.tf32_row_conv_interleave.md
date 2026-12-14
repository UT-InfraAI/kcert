---
name: contraction.tf32_row_conv_interleave
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_row_conv_interleave` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_row_conv_interleave",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Maps a bias-free row-run TF32 convolution with a scalar epilogue whose single store scatters to a phase-interleaved NCHW output index (representing a strided transposed convolution's phase stage). The IR mapping is exact; under `a100-tf32-mma/v1` with value premises, native emission fuses both the epilogue and the interleaved scatter index into the guard-free row-run kernel.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage matching `contraction.tf32_row_conv_epilogue` (bias-free generalized TF32 conv + `ScalarEpilogue` with optional declared software/hardware transcendentals) followed by the exact 15-instruction phase-interleave address calculation over root index constants `OCT`, `WQ`, `HQ`, `SH` (`<= 4096`), `HP` (`< SH`), and `SW` with `OC = OCT * SW` and `OP = HQ * WQ`.
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` lowered via `loop.map_output_folds` at launch `(grid, 128)`, preserving exact IR semantics or `a100-tf32-mma/v1` relation (`tf32-row-conv-interleave-output-budget/v1` in mixed pipelines).

**Input -> Output IR**
```mlir
// Input (serial row-run TF32 conv + epilogue + phase-interleaved store)
%sum = scf.for %t = %c0 to %TERMS step %c1 iter_args(%acc = %zero) -> (f32) { ... }
%val = /* ScalarEpilogue E(%sum, ...) */
// wp = channel / OCT; c = channel % OCT; img = r / OC; qh = p / WQ; qw = p % WQ
// outidx = ((((img * OCT + c) * HQ + qh) * SH + HP) * WQ + qw) * SW + wp
memref.store %val, %out[%outidx] : memref<...xf32>

// Output (mapped persistent launch; native emission stores one epilogue word per interleaved index)
```

**Notes**
- The interleaved address map is proved injective (`tgi_address_injective`), and native selection checks that the output view extent covers every interleaved address of the accepted rows (`tri_address_extentb`).
- Requires `v2` finite-magnitude value premises (`|x| < 2^56`) covering input and weight to select the guard-free rectangular row-run kernel (`Tf32RowConvInterleavePrinter`); each published word is prepared with its epilogue and interleaved index before its guarded scalar store.
- Eliminates a separate post-convolution phase-interleave scatter kernel in strided transposed-convolution pipelines.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, projection outside the bias-free generalized conv template, non-matching interleave index sequence or constants (`OC != OCT*SW`, `OP != HQ*WQ`, `HP >= SH`, `SH > 4096`), or output extent too small.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
