---
name: contraction.tf32_mma
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_mma` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_mma",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Maps a serial TF32-rounded convolution (1D, generalized 2D/3D with stride/dilation/padding/bias/flipped-weights, or strided transposed phase convolution) to persistent thread blocks via `loop.map_output_folds`. Under `a100-tf32-mma/v1`, native emission selects the matching `mma.sync.aligned.m16n8k8` tensor-core kernel within a proved per-output budget.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage with 64-bit indices and positive caller row bound matching one of three checked `tf32-rna/v1` FMA templates (tried in order):
  1. **Unit Conv1d**: `16 | OC`, `OC <= 512`, `8 | IC`, `1 <= KW <= 5`, `KW <= L`, `IC*KW <= 4096`.
  2. **Generalized 1D/2D/3D Conv**: `8 | OC`, `OC <= 4096`, `IC >= 1`, `TERMS = IC*KD*KH*KW <= 4608`, `pad < extent`, positive stride/dilation `<= padded_extent`, optional bias or flipped `[IC, OC, K...]` weights.
  3. **Strided Transposed Phase Conv**: single group, `16 | OC`, phase alignment `(PAD + SHIFT) mod (STEP*L) = 0`.
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` (retains scalar mapped kernel) or `"a100-tf32-mma/v1"` (enables TF32 MMA emission).

**Returns**
- `Session` with `stage` transitioned to `lowered` at launch `(grid, 32*OC/16)` for unit Conv1d or `(grid, 128)` for generalized and phase convolutions.

**Input -> Output IR**
```mlir
// Input (serial convolution with explicit tf32-rna/v1 operands)
%sum = scf.for %k = %c0 to %TERMS step %c1 iter_args(%acc = %zero) -> (f32) {
  %wr = /* tf32-rna/v1(%w) */ ; %xr = /* tf32-rna/v1(%x) */
  %next = math.fma %wr, %xr, %acc : f32
  scf.yield %next : f32
}
memref.store %sum, %out[%idx] : memref<...xf32>

// Output (mapped persistent launch; native emission selects Tf32Mma/Tf32Conv/Tf32PhaseConv kernel)
```

**Notes**
- Generalized 2D/3D kernels stream K chunks of 16 through a 3-stage (or 4-stage when `TERMS >= 1024`, `block_channels > 64`, un-biased split class) `cp.async` pipeline with swizzled `ldmatrix` A-fragments and per-tile weight/input magnitude guards (`< 2^56`).
- Under `v2` value premises (`|x| < 2^56`) covering input and weight, generalized, row-run, and phase kernels select guard-free variants without runtime magnitude votes or scalar fallbacks.
- Native geometry selection checks static (48 KiB on A100) or opt-in workgroup shared memory; if no geometry fits, emission falls back to the exact scalar kernel.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, missing `tf32-rna/v1` operand graph, unsupported channel/term bounds, or source outside all three templates.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
