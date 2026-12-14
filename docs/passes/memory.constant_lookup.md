---
name: memory.constant_lookup
kind: pass
version: 1
category: memory
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, i32]
---

### `memory.constant_lookup` (v1)

```python
session.lower(
    stage,
    "memory.constant_lookup",
    at=[],
)
```

Recognizes source-derived 16-entry constant selection chains (15 linked `arith.cmpi eq` / `arith.select` pairs for literal keys `0..14` plus an `f32` or `i32` default for entry 15) and lowers them to a cooperatively initialized 64-byte workgroup lookup table. Preserves the `exact` numerical relation bit-for-bit, including signed zeros and NaN payloads, by guarding the table lookup against the actual key/value bits and falling back to the original chain on mismatch.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a serial, launched, or compiler-owned stage on a 64-bit index target (`Index64`).
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass; omitting `at` triggers label resolution against stage operations).
- **`integers` / `strings`** — Must be omitted or empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy unchanged (`exact`), unchanged launch and decoded kernel, and each matched 15-pair selection chain wrapped in a `NormalizedConstantLookupMacro`.

**Input -> Output IR**
```mlir
// Input (15 linked cmpi eq / select pairs for keys 0..14 + default entry 15)
%c0 = arith.cmpi eq, %key, %k0 : i32
%s0 = arith.select %c0, %v0, %default : f32
// ... keys 1..14 ...
%c14 = arith.cmpi eq, %key, %k14 : i32
%res = arith.select %c14, %v14, %s13 : f32

// Output (entry-point 64-byte workgroup table + guarded lookup)
// Entry: lane l writes slots l + T*r < 16 into shared i32[16], then gpu.barrier
// Lookup: unsigned clamp(%key, 15) reads table word; bit-guard selects original %res on mismatch
```

**Notes**
- All 15 pairs must share one value type (`f32` or `i32`), with all 16 raw 32-bit words inferred from lexical source constants (no fixed codebook). Signed `i32` literals normalize to their 32-bit raw words.
- Native emission allocates one hidden 64-byte workgroup table per distinct 16-word codebook (`l + T*r < 16` where `T` is physical workgroup size) followed by an unconditional workgroup barrier before any source control flow.
- Retains the complete primitive expansion so every intermediate SSA definition and caller-memory observation is preserved; LLVM `freeze` handles unselected poison operands without adding control dependence.
- Added shared memory counts toward the 48 KiB recipe budget (when combined with `memory.readonly_cache`) and the physical cubin resource check.

**Raises**
- `Rejected(code="pass_rejected")` — Target does not use 64-bit indices, parameters are non-empty, or no valid 15-pair constant selection chain with literal keys `0..14` and uniform `f32`/`i32` value type is found.
- `Rejected(code="ambiguous_target")` — `at` was omitted instead of `at=[]`.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
