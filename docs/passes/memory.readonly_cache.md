---
name: memory.readonly_cache
kind: pass
version: 1
category: memory
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, i32]
---

### `memory.readonly_cache` (v1)

```python
session.lower(
    stage,
    "memory.readonly_cache",
    at=[],
    integers=[argument_position],
)
```

Stages one statically sized, dense, rank-one global `i32` or `f32` input view into workgroup shared memory via a cooperative prologue copy and publication barrier on a complete compiler-owned stage. Preserves the `exact` numerical relation by copying raw 32-bit storage words with no arithmetic or dtype conversion and retaining the original global load as a bounds-guarded fallback.

**Parameters**
- **`stage`** (`str`) — Stage identifier of a complete compiler-owned stage (`OwnedExecutionStage`, e.g. after a launch-owning pass or `source.own_complete_launch`) with 64-bit indices and a 1D block launch (`1 <= block.x <= 1024`, `block.y == 1`, `block.z == 1`).
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass; omitting `at` triggers label resolution against stage operations).
- **`integers`** (`list[int]`) — Single-element list `[argument_position]` (`argument_position >= 0`) naming a function parameter of type `memref<Nxi32>` or `memref<Nxf32>` in global space with static extent `N` and identity layout. The contract must mark this view readable, non-writable, 4-byte aligned, fully initialized (`initialized_length >= 4 * N` from view offset), and explicitly separated from every global `memref.store` target; derived pointer results are forbidden.

**Returns**
- `Session` with `stage` in state `"lowered"`, policy unchanged (`exact`), unchanged launch shape and argument ABI, and every eligible `memref.load` of the argument wrapped in a `NormalizedReadonlyCacheMacro`.

**Input -> Output IR**
```mlir
// Input (owned stage, 1D block of T threads, static memref<Nxf32>)
%v = memref.load %arg_k[%idx] : memref<Nxf32>

// Output (cooperative prologue + guarded cached read)
// Prologue: lane l copies indices l + T*r < N into workgroup scratch, then gpu.barrier
%in_bounds = arith.cmpi ult, %idx, %cN : index
%v = scf.if %in_bounds -> (f32) {
  %c = memref.load %workgroup_cache[%idx] : memref<Nxf32, 3>
  scf.yield %c : f32
} else {
  %g = memref.load %arg_k[%idx] : memref<Nxf32>
  scf.yield %g : f32
}
```

**Notes**
- Shared-memory budget: `static_workgroup_bytes + sum(4 * N_i for cached views) + lookup_table_bytes <= 49152` (48 KiB), in addition to the physical cubin resource gate at build time.
- Cannot cache the same `argument_position` twice, and rejects if no eligible `memref.load` of that argument exists.
- The decoded kernel is unchanged (`certify_owned_decoded_step`), so the pass preserves full caller-memory observations even on zero-work launches.

**Raises**
- `Rejected(code="pass_rejected")` — Stage is not a complete owned stage, block is not 1D in `1..1024`, target lacks `capability_readonly_cache` or 64-bit indices, argument type/contract/separation/48 KiB check fails, or no eligible load is found.
- `Rejected(code="ambiguous_target")` — `at` was omitted instead of `at=[]`.
- `Rejected(code="unknown_stage")` — `stage` does not exist in the session.
