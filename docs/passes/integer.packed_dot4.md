---
name: integer.packed_dot4
kind: pass
version: 1
category: integer
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [i8, i32]
---

### `integer.packed_dot4` (v1)

```python
session.lower(
    target: str,
    "integer.packed_dot4",
    *,
    at: Sequence[int] = (),
    policy: str | None = None,
) -> Session
```

Recognizes four consecutive scalar signed-byte products unpacked from two arbitrary `i32` words and accumulated into an `i32` sum, replacing the final addition with a single `dp4a.s32.s32` inline-PTX instruction. Preserves exact modular `i32` arithmetic across all signed-byte values and accumulator bit patterns while retaining all preceding scalar intermediates.

**Parameters**
- **`target`** (`str`) — Stage ID in the current `Session`.
- **`at`** (`Sequence[int]`) — Must be empty (`at=[]`). The pass scans the entire stage, including nested `scf.for` loops and `scf.if` branches. Passing `at=None` triggers label resolution and fails unless the stage has a single candidate op.
- **`policy`** (`str | None`) — Optional numerical policy override; defaults to the stage's current policy and must be in `Session.allowed_policies`. No integer or string pass parameters are accepted.

**Returns**
- `Session` with `target` in `state="lowered"`, unchanged launch shape and policy, and exact modular `i32` refinement.

**Input -> Output IR**
```mlir
// Input (4 consecutive 9-op lanes, shift = 0, 8, 16, 24; 36 ops total)
%c_sh = arith.constant 0 : i32   // then 8, 16, 24
%l_i8 = arith.trunci (arith.shrui %left, %c_sh) : i32 to i8
%l32  = arith.extsi %l_i8 : i8 to i32
%r_i8 = arith.trunci (arith.shrui %right, %c_sh) : i32 to i8
%r32  = arith.extsi %r_i8 : i8 to i32
%sum  = arith.addi %prev_sum, (arith.muli %l32, %r32) : i32

// Output (first 35 scalar ops printed unchanged; final sum replaced by dp4a)
// ... 35 retained scalar instructions (dead ones eliminated by LLVM) ...
%sum3 = llvm.inline_asm "dp4a.s32.s32 $0, $1, $2, $3;", "=r,r,r,r" %left, %right, %acc0 : (i32, i32, i32) -> i32
```

**Notes**
- Requires target `capability_dp4a` and 64-bit indices (`Index64`), supported on both `a100@v0` and `h100@v0`.
- Inputs `%left`, `%right`, and `%acc0` must be live on entry; only absent or explicit false/false overflow flags are accepted on `trunci`, `muli`, and `addi`; unsigned extensions (`extui`), alternate shift orders, or incomplete runs are rejected.
- Contains no memory loads, lookup tables, ternary bias, or runtime transport guards; imposes no 16-byte alignment requirement (upstream loads keep their ordinary alignment/bounds obligations).
- Supports serial, launched, and compiler-owned stages; composes in either order with `loop.parallelize`, and applies after `loop.distribute_carries` and `gpu.coalesce_workgroups`. Does not introduce warp shuffles or alter floating-point reductions.

**Raises**
- `Rejected(code="premise_missing")` — Non-empty `at`, no matching 4-lane signed-byte dot found, wrong shift/extension/overflow flags, or target lacks `dp4a`.
- `Rejected(code="invalid_params")` — Unexpected keyword, integer, or string parameters were supplied.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` was omitted (`None`) or invalid.
- `Rejected(code="unknown_stage")` / `Rejected(code="policy_not_allowed")` — Unknown `target` stage or disallowed `policy`.
