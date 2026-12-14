---
name: integer.ternary_dot16
kind: pass
version: 1
category: integer
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [i8, i32]
---

### `integer.ternary_dot16` (v1)

```python
session.lower(
    target: str,
    "integer.ternary_dot16",
    *,
    at: Sequence[int] = (),
    policy: str | None = None,
) -> Session
```

Recognizes 16 consecutive signed-`i8` activation products against interleaved 2-bit packed ternary weights with modular `i32` accumulation, emitting a runtime-guarded 16-byte activation load and four `dp4a.s32.s32` instructions. Retains complete scalar fallbacks and every intermediate SSA value, preserving exact modular `i32` semantics and caller-memory observations.

**Parameters**
- **`target`** (`str`) — Stage ID in the current `Session`.
- **`at`** (`Sequence[int]`) — Must be empty (`at=[]`). The pass scans the entire stage, including nested `scf.for` loops and `scf.if` branches. Passing `at=None` triggers label resolution and fails unless the stage has a single candidate op.
- **`policy`** (`str | None`) — Optional numerical policy override; defaults to the stage's current policy and must be in `Session.allowed_policies`. No integer or string pass parameters are accepted.

**Returns**
- `Session` with `target` in `state="lowered"`, unchanged launch shape and policy, and exact modular `i32` refinement.

**Input -> Output IR**
```mlir
// Input (16 consecutive 10-op lanes, offset = 0..15, shift = 2*(offset/4) + 8*(offset%4))
%idx = arith.addi %base, %c_offset : index
%b   = memref.load %act[%idx] : memref<Nxi8>
%a   = arith.extsi %b : i8 to i32
%w   = arith.subi (arith.andi (arith.shrui %word, %c_shift), %mask), %bias : i32
%sum = arith.addi %prev_sum, (arith.muli %a, %w) : i32

// Output (guarded 16-byte vector<4xi32> load + guarded 4x dp4a.s32.s32; scalar fallback retained)
%pkt = scf.if %aligned_and_in_bounds -> (vector<4xi32>) {
  %v = llvm.load %ptr {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>
  scf.yield %v : vector<4xi32>
} else { /* 16 scalar memref.load %act[...] packed into vector<4xi32> */ }
%final = scf.if %mask_eq_3_and_bias_eq_2 -> (i32) {
  // 4x: shr.u32 t, word, 2*i; lop3.b32 t, t, 0x03030303, 0x80808080, 0xea;
  //     sub.u32 t, t, 0x02020202; xor.b32 t, t, 0x80808080; dp4a.s32.s32 dot, a_i, t, prev;
  scf.yield %dot3 : i32
} else { scf.yield %fallback_sum : i32 }
```

**Notes**
- Requires target `capability_dp4a`, 64-bit indices (`Index64`), and 16-byte-aligned 4-`i32` global vector transport (supported on both `a100@v0` and `h100@v0`).
- Activation view must be a static positive rank-1 identity-layout `i8` memref; `%word`, `%mask`, `%bias`, initial `%sum`, `%act`, and `%base` must be live on entry; only absent or explicit false/false overflow flags are accepted on `addi`/`subi`/`muli`.
- Supports serial, launched, and compiler-owned stages; composes before or after `loop.map_output_folds` and feeds `loop.reduce_i32_subgroup`. Does not distribute the reduction or add memory atomicity.
- Runtime guards fall back to 16 scalar `i8` loads if the byte address is unaligned or out of bounds, and to the scalar sum if `mask != 3` or `bias != 2`.

**Raises**
- `Rejected(code="premise_missing")` — Non-empty `at`, no matching 16-lane ternary dot found, unsupported overflow flags/layout, or target lacks `dp4a`/16B transport.
- `Rejected(code="invalid_params")` — Unexpected keyword, integer, or string parameters were supplied.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` was omitted (`None`) or invalid.
- `Rejected(code="unknown_stage")` / `Rejected(code="policy_not_allowed")` — Unknown `target` stage or disallowed `policy`.
