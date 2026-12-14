---
name: index.narrow_readonly
kind: pass
version: 1
category: index
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [i32, fp32, bf16, fp16]
---

### `index.narrow_readonly` (v1)

```python
session.lower(
    stage,
    "index.narrow_readonly",
    at=loop_target,
    integers=[32],
    strings=[],          # or ["wide_sums"]
)
```

Narrows source-bounded, non-wrapping unsigned `index` arithmetic (`arith.addi`, `arith.muli`, and positive-constant unsigned `divui`/`remui`) inside a straight-line read-only serial `scf.for` loop to unsigned `i32` and widens each result back to `index`. Preserves the `exact` numerical relation, original loop controls, parameter types, memory views, and complete final byte memory.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a checked serial stage (refused on launched stages).
- **`at`** (`str | Sequence[int] | None`) — Loop label (e.g. `"L0"`) or decoded loop instruction path (e.g. `[6, 2, 0]`) targeting an `scf.for` whose body contains straight-line read-only scalar, floating-point, and `memref.load` work. When `None`, auto-resolves if the stage has a single loop.
- **`integers`** (`list[int]`) — Must be `[32]` (only unsigned 32-bit narrowing is supported).
- **`strings`** (`list[str]`, optional) — Either `[]` (narrow eligible add, multiply, and positive-constant unsigned div/rem) or `["wide_sums"]` (narrow only multiply and unsigned div/rem, keeping `arith.addi` index-typed).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `exact`, loop label preserved 1-to-1, and every narrowed index op replaced by cast-to-`i32`, `i32` op, and zero-extending cast back to `index` using fresh SSA IDs above all source IDs.

**Input -> Output IR**
```mlir
// Input (inside straight-line readonly scf.for with proved non-wrapping bounds)
%p = arith.muli %row, %pitch : index
%idx = arith.addi %base, %p : index

// Output (strings=["wide_sums"]: multiply narrowed, sum stays 64-bit index)
%row32 = arith.index_castui %row : index to i32
%pitch32 = arith.index_castui %pitch : index to i32
%p32 = arith.muli %row32, %pitch32 : i32
%p = arith.index_castui %p32 : i32 to index
%idx = arith.addi %base, %p : index
```

**Notes**
- Use `strings=["wide_sums"]` when pairing with `loop.unroll_hint`: narrowing additions yields `zext(i32(base + row*pitch + col))`, which prevents LLVM from distributing the extension across unrolled rows (costing a 64-bit address pair per row), whereas keeping sums wide lets unrolled loads share one 64-bit base register with constant immediate offsets.
- Both operand intervals and the complete result interval must be provably non-wrapping within unsigned `i32` and portable nonnegative index bounds from source admission facts; a request that performs zero narrowings is rejected.
- Must run before GPU mapping/parallelization since it requires a serial stage.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is launched, `integers != [32]`, unsupported `strings`, loop body is not straight-line read-only, bounds are unavailable or may wrap, divisor is zero/variable, or no operation could be narrowed.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at=None` with multiple loops or unknown label.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
