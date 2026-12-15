---
name: index.factor_tiled_quotient
kind: pass
version: 1
category: index
targets: [a100@v0, h100@v0]
policies: [exact, fp16-rounded-dot/v1, fp32-reassociated-fma/v1]
dtypes: [fp32, fp16, bf16, i32]
---

### `index.factor_tiled_quotient` (v1)

```python
session.lower(
    stage,
    "index.factor_tiled_quotient",
    *,
    at=wrapper_path,
    integers=[width, stride, divisor_identity],
)
```

Factors a repeated integer division (`arith.divui`) inside a canonical ordered worker tile produced by `loop.tile_ordered`, hoisting the outer tile quotient so inner-tile iterations avoid redundant division instructions. Preserves exact integer index arithmetic and complete caller memory (`exact` step on an owned stage).

**Parameters**
- **`stage`** (`str`) — ID of a compiler-owned lowered stage containing a canonical ordered worker tile.
- **`at`** (`Sequence[int] | str`) — Instruction path to the tiled worker wrapper loop.
- **`integers`** (`list[int]`) — Three integers `[width, stride, divisor_identity]`: tile `width`, loop `stride`, and the SSA identity of the divisor operand.

**Returns**
- `Session` with the matching `arith.divui` factored inside the owned stage while preserving exact output semantics and the original caller contract.

**Input -> Output IR**
```mlir
// Input (inside an ordered worker tile of width W, stride S)
%idx = arith.addi %lo, (arith.muli (arith.addi (arith.muli %tile, %W), %off), %S)
%q   = arith.divui %idx, %divisor

// Output (factored tile quotient with proved exactness under contextual bounds)
%q = /* factored quotient expression derived from tile index and offset */
```

**Notes**
- Applies only to compiler-owned stages (`OwnedExecutionStage`) within a tracked execution history (e.g., after `loop.tile_ordered`).
- Contextual admission proves all intermediate index bounds directly from the launch shape and caller contract; no runtime fallback is required.

**Raises**
- `Rejected(code="invalid_params")` — Missing or unexpected parameters (`integers` must have length 3).
- `Rejected(code="premise_missing")` — Stage is not compiler-owned, target is not a canonical ordered tile wrapper, or divisibility/contextual range checks fail.
- `Rejected(code="unknown_stage" | "unknown_target")` — Invalid stage ID or unresolved path.
