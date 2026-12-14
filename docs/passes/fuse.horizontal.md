---
name: fuse.horizontal
kind: fuse
version: 1
category: fuse
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `fuse.horizontal` (v1)

```python
session.fuse(
    stages: Sequence[str],
    *,
    via: Literal["horizontal"] = "horizontal",
    name: str | None = None,
    mode: str | None = None,
    candidate: bytes | str | dict[str, Any] | None = None,
) -> Session
```

Merges two or more adjacent independent flat serial loops with matching bounds, step, and index width into a single flat loop executing `body_A` followed by `body_B` per iteration. Verified by Coq `program_horizontal_fuse_check` (`HorizontalFusion.v`) under policy `exact` (`bitwise/v1`).

**Parameters**
- **`stages`** (`Sequence[str]`) — Two or more contiguous serial stage IDs in `@pipeline` order. Chains of `>= 3` stages fold left-to-right; multi-store loop bodies are preserved so arbitrary-width horizontal fusion closes cleanly.
- **`via`** (`str`) — Must be `"horizontal"`.
- **`name`** (`str | None`, default `None`) — ID/symbol for the fused stage; defaults to `"_".join(stages)`.
- **`mode`** (`str | None`, default `None`) — Ignored/defaults to `"horizontal"` (no intermediate buffer is eliminated).
- **`candidate`** (`bytes | str | dict | None`, default `None`) — Optional custom MLIR/JSON AST for a 2-stage fuse (verified by Coq).

**Returns**
- `Session` replacing `stages` with 1 unlowered serial stage (`state="serial"`, `policy="exact"`, relation `"bitwise/v1"`), deduplicating identical `(arg, type)` parameters and pruning unused parameters.

**Input -> Output IR**
```mlir
// Input (two independent adjacent flat loops over 0..N step 1)
func.call @branch_a(%X, %Y1) {kcert.stage = "branch_a"} // scf.for %i: %a = ...; memref.store %a, %Y1[%i]
func.call @branch_b(%X, %Y2) {kcert.stage = "branch_b"} // scf.for %i: %b = ...; memref.store %b, %Y2[%i]

// Output (single flat loop sharing %X and induction variable %i)
func.call @branch_a_branch_b(%X, %Y1, %Y2) {kcert.stage = "branch_a_branch_b"}
// scf.for %i: %a = ...; memref.store %a, %Y1[%i]; %b = ...; memref.store %b, %Y2[%i]
```

**Notes**
- Admissibility checked by `horizontal_fusable` requires: (1) single top-level flat `scf.for` per stage with no `iter_args` and no nested control-flow regions (`scf.for`/`scf.if`), (2) matching lower/upper bounds, step, and index width, and (3) pairwise disjoint write footprints (`W_A ⊥ W_B`, `R_A ⊥ (W_A ∪ W_B)`, `R_B ⊥ (W_A ∪ W_B)` via contract separations).
- Cuts kernel launch overhead and allows L1/register reuse of shared read-only inputs (e.g., `%X`) across sibling elementwise outputs, while trading off slightly higher per-thread register pressure when fusing many wide branches.
- Call `session.reorder(...)` first if independent sibling stages are separated by unrelated stages; lower the resulting flat loop with `loop.parallelize` / `loop.vectorize`.

**Raises**
- `Rejected(code="invalid_fuse_arity")` — Fewer than 2 stages, or `candidate=` passed with `len(stages) != 2`.
- `Rejected(code="unknown_stage" | "non_adjacent" | "already_lowered")` — Missing, non-adjacent, or already-lowered stage.
- `Rejected(code="template_refused")` — Non-flat loop, `iter_args` or nested regions present, mismatched bounds/step, write/read aliasing conflict, or Coq `program_horizontal_fuse_check` refusal.
