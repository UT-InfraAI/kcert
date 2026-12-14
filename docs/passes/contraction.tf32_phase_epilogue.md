---
name: contraction.tf32_phase_epilogue
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact, a100-tf32-mma/v1]
dtypes: [fp32, tf32]
---

### `contraction.tf32_phase_epilogue` (v1)

```python
session.lower(
    stage,
    "contraction.tf32_phase_epilogue",
    *,
    grid: int,
    policy: str | None = None,
) -> Session
```

Maps a serial TF32 strided transposed convolution (phase template) whose fold result passes through a general straight-line strict-FP32 epilogue before its single store. The IR mapping is exact; under `a100-tf32-mma/v1`, native emission fuses the epilogue into the persistent phase kernel's output stores.

**Parameters**
- **`stage`** (`str`) — ID of a serial stage whose projection (epilogue removed) matches the TF32 phase convolution template (`tq_source_plan`: single group, `16 | OC`, 64-bit indices) followed by a straight-line epilogue (`addf`, `subf`, `mulf`, `divf`, `math.fma`, `cmpf`, `select`, Binary32 root literals, and read-only FP32 view loads separated from output at position `p`, row `r`, channel `r mod OC`, or output index `obase + p`).
- **`grid`** (`int`) — Persistent block count, `1 <= grid <= 65535`.
- **`policy`** (`str | None`) — `"exact"` or `"a100-tf32-mma/v1"`.

**Returns**
- `Session` with `stage` lowered via `loop.map_output_folds` at launch `(grid, 128)`, preserving exact IR semantics or `a100-tf32-mma/v1` relation (`tf32-phase-epilogue-output-budget/v1` in mixed pipelines).

**Input -> Output IR**
```mlir
// Input (serial TF32 phase convolution + straight-line epilogue)
%sum = scf.for %t = %c0 to %TERMS step %c1 iter_args(%acc = %zero) -> (f32) {
  /* phase-aligned tf32-rna/v1 FMA */
}
%val = /* strict FP32 epilogue E(%sum, %bias[%ch], %add[%outidx], ...) */
memref.store %val, %out[%outidx] : memref<...xf32>

// Output (mapped persistent launch; native emission fuses E at tensor-core and fallback stores)
```

**Notes**
- Before the guarded stores, the native kernel prepares every owned output's epilogue with inactive indices clamped to `0` (so every loaded view must have extent `>= 1` and cover its active indices), keeping epilogue loads outside per-output guard branches.
- Under `v2` value premises (`|x| < 2^56`) covering input and weight, native emission selects the guard-free phase-epilogue kernel (`Tf32PhaseEpilogueFreePrinter`); without premises, the guarded kernel with exact scalar fallback is emitted.
- In mixed pipelines, the stage relation composes `tq_output_budget` with the exact epilogue (`tqe_mixed_stage_sound`), allowing unfused chain error certificates to carry over directly.

**Raises**
- `Rejected(code="template_refused")` — Non-serial stage, `grid` out of `[1, 65535]`, projection outside the phase template, unsupported epilogue operation or view aliasing, insufficient view extent, or geometry exceeding workgroup shared memory.
- `Rejected(code="policy_not_allowed")` — Requested `policy` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` / `Rejected(code="unknown_stage")` — Unsupported keyword arguments or missing stage ID.
