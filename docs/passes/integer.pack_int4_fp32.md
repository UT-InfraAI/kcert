---
name: integer.pack_int4_fp32
kind: pass
version: 1
category: integer
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [int4, i32, fp16, fp32]
---

### `integer.pack_int4_fp32` (v1)

```python
session.lower(
    target: str,
    "integer.pack_int4_fp32",
    *,
    at: str | Sequence[int] | None = None,
    policy: str | None = None,
) -> Session
```

Replaces two adjacent signed `arith.sitofp` (`i32` to `f32`) conversions of raw unsigned 4-bit nibbles from a single `i32` word (at shifts 16 apart) with packed `f16x2` bias arithmetic followed by `cvt.f32.f16`. Preserves exact FP32 lane values in `[0, 15]` and complete decoded semantics with zero added numerical error.

**Parameters**
- **`target`** (`str`) — Stage ID in the current `Session`.
- **`at`** (`str | Sequence[int] | None`) — Pass `at=[]` to scan and rewrite all qualifying adjacent pairs across the stage in one batch, or pass a `kcert.id` label / zero-based path to rewrite a single pair. Passing `at=None` triggers label lookup and fails unless the stage has a single candidate op.
- **`policy`** (`str | None`) — Optional numerical policy override; defaults to the stage's current policy and must be in `Session.allowed_policies`. No integer or string pass parameters are accepted.

**Returns**
- `Session` with `target` in `state="lowered"`, unchanged launch shape and policy, and exact bit-for-bit FP32 lane refinement.

**Input -> Output IR**
```mlir
// Input (two adjacent raw-nibble conversions from %word; s0 in [0,16), s1 = s0 + 16)
%n0 = arith.andi (arith.shrui %word, %s0), %c15 : i32
%n1 = arith.andi (arith.shrui %word, %s1), %c15 : i32
%f0 = arith.sitofp %n0 : i32 to f32
%f1 = arith.sitofp %n1 : i32 to f32

// Output (emitted packed f16x2 decode + f16->f32; scalar pair retained as reference)
%p = llvm.inline_asm "{ .reg .b32 a, b, d; .reg .b16 lo, hi; shr.u32 a, $2, $3; lop3.b32 a, a, 0x000f000f, 0x64006400, 0xea; mov.b32 b, 0xe400e400; add.rn.f16x2 d, a, b; mov.b32 {lo, hi}, d; cvt.f32.f16 $0, lo; cvt.f32.f16 $1, hi; }", "=f,=f,r,r" %word, %s0 : (i32, i32) -> !llvm.struct<(f32, f32)>
%f0 = llvm.extractvalue %p[0] : !llvm.struct<(f32, f32)>
%f1 = llvm.extractvalue %p[1] : !llvm.struct<(f32, f32)>
```

**Notes**
- Requires 64-bit indices (`Index64`), a floating-point target with `floating_packed_half_enabled`, and a 1D statically known launch with positive `block.x`; supports serial and admitted compiler-owned stages.
- Checks across every thread coordinate in `block.x` that both conversions have empty attributes, distinct result/source bindings, mask `15`, identical source `%word`, `s0` in `[0, 16)`, and `s1 == s0 + 16`.
- Uses `lop3.b32` (`0xea`: `(a & 0x000f000f) | 0x64006400`) and `add.rn.f16x2` with `-1024.0` (`0xe400e400`) to decode two nibbles simultaneously before widening to `f32`.
- Scalar expansion keeps all instruction positions stable; composes cleanly before `memory.fp16.vector_load` and after `loop.distribute_carries`, coarsening, or coalescing.

**Raises**
- `Rejected(code="premise_missing")` — No qualifying pairs found (in batch mode `at=[]`), site fails pattern/shift/mask/thread-case checks, launch is not 1D static, or target lacks packed-half/64-bit-index support.
- `Rejected(code="invalid_params")` — Unexpected keyword, integer, or string parameters were supplied.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at=None` matched multiple/zero candidates or `at="<label>"` was not found.
- `Rejected(code="unknown_stage")` / `Rejected(code="policy_not_allowed")` — Unknown `target` stage or disallowed `policy`.
