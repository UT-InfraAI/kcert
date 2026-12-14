---
name: kcert-author-kernel
description: >-
  Write an admissible KCert `source.mlir` kernel and caller `contract.json`,
  validate admission with `kcert.Session`, and resolve `admission_refused` or
  `caller_contract_violation` diagnostics. Use when porting a new GPU kernel or
  PyTorch operator to KCert.
---

# Authoring & Admitting a KCert Source Kernel

KCert requires three inputs to admit a kernel or multi-stage pipeline:
1. **`source.mlir`** — serial reference MLIR (`func`, `scf`, `arith`, `math`, `memref`) defining the exact mathematical behavior.
2. **`contract.json`** — caller preconditions (buffer extents, element types, alignments, read/write access modes, disjointness/separation, scalar bounds, and optional value premises).
3. **`witness` (optional or auto-derived)** — one concrete caller satisfying `contract.json`, proving the contract is non-empty.

## 1. Writing Admissible `source.mlir`

Keep the source IR clean, flat, and explicit:
- Wrap multi-stage pipelines in `module attributes {kcert.schema = "kcert.program/v1"}` with a top-level `func.func @pipeline(...)` calling stage functions annotated with `{kcert.stage = "<id>"}`.
- Use static 1D `memref<N x f32>` (or `f16`, `i32`, `i8`) buffers and explicit `index` arithmetic (`arith.muli`, `arith.addi`, `arith.divui`, `arith.remui`).
- Express reductions with `scf.for %k = %c0 to %K step %c1 iter_args(%acc = %init) -> (f32)` and `scf.yield`.
- Use `math.fma` explicitly if fused multiply-add is part of the source semantics; KCert never silently contracts `arith.mulf` + `arith.addf` under `exact` policy.
- Avoid unsupported dynamic allocations inside stage bodies; allocate intermediate stage workspaces in `@pipeline` via `memref.alloc() : memref<N x f32>`.

Check existing examples in `docs/examples/quickstart.py`, `docs/examples/fp32.py`, and `bench/micro/*/kcert/a100/default/source.mlir`.

## 2. Writing `contract.json`

Use schema `"kcert.program-contract/v1"` with top-level keys `schema`, `buffers`, `scalars`, `separations`, and optional `values`:

```json
{
  "schema": "kcert.program-contract/v1",
  "buffers": [
    {"argument": 0, "role": "input", "alignment": 16},
    {"argument": 1, "role": "output", "alignment": 16}
  ],
  "scalars": [
    {"argument": 2, "lower": 0, "upper": 1024}
  ],
  "separations": [[0, 1]],
  "values": []
}
```

- **`buffers`**: each public memref argument specifies `"argument"` (0-based parameter index), `"role"` (`"input"`, `"output"`, or `"state"` — expanding to `"readable"`, `"writable"`, and `"initialized"` byte ranges, which may also be given explicitly), and `"alignment"` in bytes (use `16` for `float4` vectorization, `128`/`256` for TMA/WGMMA). Buffer extents come from the `memref<N x T>` types in `source.mlir`.
- **`separations`**: list of `[arg_a, arg_b]` index pairs between any written buffer and every other buffer it must not alias.
- **`scalars`**: each `index` / integer scalar argument specifies `"argument"`, `"lower"`, and `"upper"` bounds tight enough to rule out out-of-bounds accesses and `Int64` address overflow.
- **`values`** (optional): for guard-free TF32 or WGMMA kernels, declare explicit caller value premises (`"kind": "finite-magnitude"` with `"magnitude_below_power"`, `"kind": "no-subnormal"`, with `"argument"` and `"format": "f32"`), understanding that the guarantee holds **only** for callers satisfying those premises.

## 3. Validating Admission

```python
import json
from pathlib import Path
from kcert import Session, Rejected

try:
    s = Session(
        Path("source.mlir").read_text(encoding="utf-8"),
        json.loads(Path("contract.json").read_text(encoding="utf-8")),
        target="a100@v0",
        allowed_policies=("exact",),
    )
    # s.stages() returns StageInfo objects (with .id, .symbol, .state, .policy, .launch)
    print("ADMITTED stages:", [st.id for st in s.stages()])
    for st in s.stages():
        print(st.id, "labels:", s.labels(st.id))
except Rejected as err:
    print("REFUSED:", err.code, err.diagnostic)
```

## 4. Debugging Common Refusals

- **`toolchain_mismatch`**: `mlir-opt` (LLVM 22.x) not found or wrong version; set `KCERT_MLIR_OPT` or activate the pinned toolchain.
- **`admission_refused` (bounds/overflow)**: tighten scalar `lower`/`upper` bounds in `contract.json` or adjust `memref` extents in `source.mlir` so every index expression is provably in-range.
- **`admission_refused` (aliasing)**: add missing `separations` pairs between output and input buffers.
- **`caller_contract_violation` at launch**: verify host tensor contiguity, alignment, byte size, and non-overlap in `CompiledPipeline.prepare()`.
