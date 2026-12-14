---
name: fuse.same_index
kind: fuse
version: 1
category: fuse
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, fp16, bf16, i32]
---

### `fuse.same_index` (v1)

```python
session.fuse(
    stages: Sequence[str],
    *,
    via: Literal["same_index"] = "same_index",
    name: str | None = None,
    mode: Literal["drop", "keep", "inplace"] | None = None,
    candidate: bytes | str | dict[str, Any] | None = None,
) -> Session
```

Fuses two or more adjacent serial producer-consumer stages whose consumer loads the producer's written intermediate buffer `T` at the same loop induction index `T[i]`, replacing every `memref.load %T[%i]` with the producer's computed SSA value. Verified by Coq `program_same_index_fuse_check2` under policy `exact` (relation `bitwise/v1` for `"keep"`/`"inplace"`, `bitwise-outside/v1` for `"drop"`).

**Parameters**
- **`stages`** (`Sequence[str]`) — Two or more contiguous serial stage IDs in `@pipeline` order. Chains of `>= 3` stages fold left-to-right into intermediate names `{name}__step{idx}` ending at `name`.
- **`via`** (`str`, default `"same_index"`) — Selects same-index producer-consumer fusion.
- **`name`** (`str | None`, default `None`) — ID/symbol for the fused stage; defaults to `"_".join(stages)`.
- **`mode`** (`"drop" | "keep" | "inplace" | None`, default `None`) — Controls handling of intermediate `T`:
  - `"drop"`: omits producer's store to `T` and prunes dead parameter `T`; requires `T` to be an internal buffer unread by any later stage (including `native_launch` stages).
  - `"keep"`: retains producer's store to `T` while still forwarding the SSA value to the consumer.
  - `"inplace"`: consumer writes back into `T` itself; producer's intermediate store is elided and consumer overwrites `T[i]`.
  - `None`: auto-infers `"inplace"` if consumer writes `T`, `"drop"` if `T` is internal and unread downstream, else `"keep"`.
- **`candidate`** (`bytes | str | dict | None`, default `None`) — Optional custom MLIR/JSON AST for a 2-stage fuse (bypassing the Python synthesizer; still verified by Coq).

**Returns**
- `Session` replacing `stages` with 1 unlowered serial stage (`state="serial"`, `policy="exact"`), deduplicating shared parameters, pruning dead internal buffer parameters, and updating `dead_flags` and `producers`.

**Input -> Output IR**
```mlir
// Input (adjacent serial producer + consumer on internal %T)
func.call @prod(%X, %T) {kcert.stage = "prod"} // scf.for %i: %v = ...; memref.store %v, %T[%i]
func.call @cons(%T, %Y) {kcert.stage = "cons"} // scf.for %i: %t = memref.load %T[%i]; %r = f(%t); memref.store %r, %Y[%i]

// Output (mode="drop": single fused serial stage, %T eliminated)
func.call @prod_cons(%X, %Y) {kcert.stage = "prod_cons"} // scf.for %i: %v = ...; %r = f(%v); memref.store %r, %Y[%i]
```

**Notes**
- Supports both flat single-loop producers and 2-level row/column output-fold nest producers (`SameIndexNestForm`), as well as consumers that load `T[i]` multiple times (`SameIndexPrune`).
- Eliminates one full global memory round-trip of `T` (in `"drop"`/`"inplace"`) and halves kernel launch overhead; dead internal `memref.alloc` buffers are elided at build/launch time.
- If stages are not adjacent, call `session.reorder(...)` first. If deduplicated parameter binding is rejected on destination-reading residuals, `Session.fuse` automatically retries with full parameter lists.

**Raises**
- `Rejected(code="invalid_fuse_arity")` — Fewer than 2 stages, or `candidate=` passed with `len(stages) != 2`.
- `Rejected(code="unknown_stage" | "non_adjacent" | "already_lowered" | "invalid_mode")` — Missing/non-adjacent/lowered stage or invalid `mode`.
- `Rejected(code="live_intermediate")` — `mode="drop"` requested on a public buffer or an internal buffer still read downstream.
- `Rejected(code="template_refused")` — No shared intermediate buffer, mismatched loop bounds/steps, aliasing conflict, or Coq `program_same_index_fuse_check2` refusal.
