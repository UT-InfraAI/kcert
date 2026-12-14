---
name: expand.round_tf32_rna
kind: expand
version: 1
category: expand
targets: [a100@v0, h100@v0]
policies: [tf32-rna/v1]
dtypes: [fp32, tf32]
---

### `expand.round_tf32_rna` (v1)

```python
session.expand(
    stage: str,
    *,
    via: Literal["round_tf32_rna"] = "round_tf32_rna",
    names: Sequence[str] | None = None,
    policy: str | None = None,
) -> Session
```

Coq-synthesized 1-to-1 source rewrite that rounds both `f32` multiplicands of a strict FP32 GEMM `math.fma` to TF32 using round-to-nearest-ties-away (`tf32-rna/v1`) via a 7-instruction `i32` bitcast/mask graph. Preserves `tf32-rna-operand-rounding-budget/v1` (`rna_stage_refinement`, per-output budget `rna_gemm_budget`) under caller `finite-magnitude` premises on `A` and `B`.

**Parameters**
- **`stage`** (`str`) — ID of an unlowered serial FP32 GEMM stage matching the `GtFma` template with 64-bit indices (`Index64`), output separated from inputs, contract upper bound `kact <= 2^16`, and `finite-magnitude` premises of power `<= 54` on both `A` and `B`.
- **`via`** (`str`) — Must be `"round_tf32_rna"`.
- **`names`** (`Sequence[str] | None`, default `None`) — Optional 1-element list naming the replacement stage; defaults to `[f"{stage}_tf32_rna"]`.
- **`policy`** (`str | None`, default `None`) — Must be `"tf32-rna/v1"` (default) and included in `session.allowed_policies`.

**Returns**
- `Session` replacing `stage` with 1 serial stage (`state="serial"`, `policy="tf32-rna/v1"`, no new internal buffers) that retains the original kernel symbol for selector re-admission and records a `numerical_steps` entry (`kcert.tf32-rna-operands/v1`).

**Input -> Output IR**
```mlir
// Input (serial FP32 GEMM stage with strict math.fma)
%acc1 = math.fma %a, %b, %acc0 : f32

// Output (1-to-1 serial stage with 7-op i32 RNA rounding per multiplicand)
%a_tf32 = arith.bitcast %a_rnd_i32 : i32 to f32  // bitcast -> andi 0x7fffffff -> cmpi ugt 0x7f800000 -> addi 0x1000 -> andi 0xffffe000 -> select 0x7fc00000 -> bitcast
%b_tf32 = arith.bitcast %b_rnd_i32 : i32 to f32
%acc1   = math.fma %a_tf32, %b_tf32, %acc0 : f32
```

**Notes**
- Turns a `GtFma` serial GEMM into the `GtTf32` form accepted by `contraction.tf32_mma_gemm`; the worker synthesizes the module via `rna_prepare_auto` and independently re-verifies the printed/re-parsed candidate with `program_expand_round_tf32_rna_check` (`rna_check`).
- When subsequently lowered with `contraction.tf32_mma_gemm` under `a100-tf32-mma/v1`, the budgets compose additively (`rna_a100_tf32_mma_outputs`), yielding summary relation `"tf32-rna/v1+a100-tf32-mma/v1"`.
- Prepends five `i32` constants to the function body, shifting instruction site indices inside the stage.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
- `Rejected(code="already_lowered")` — `stage` has a non-empty schedule or is a `native_launch`.
- `Rejected(code="policy_not_allowed")` — `"tf32-rna/v1"` is not in `allowed_policies`.
- `Rejected(code="invalid_params")` — `names` does not have length 1.
- `Rejected(code="template_refused")` — `rna_prepare_auto` or `program_expand_round_tf32_rna_check` refused the stage (wrong GEMM template, missing `finite-magnitude <= 54` premises, `kact > 2^16`, or non-separated output).
