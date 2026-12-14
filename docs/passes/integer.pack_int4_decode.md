---
name: integer.pack_int4_decode
kind: pass
version: 1
category: integer
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [int4, i32, fp16]
---

### `integer.pack_int4_decode` (v1)

```python
session.lower(
    target: str,
    "integer.pack_int4_decode",
    *,
    at: str | Sequence[int] | None = None,
    policy: str | None = None,
) -> Session
```

Replaces two adjacent signed `arith.sitofp` (`i32` to `f16`) conversions of 4-bit unsigned nibble differences with a single packed `f16x2` inline-PTX decode macro. Preserves exact FP16 lane payloads and complete caller-memory refinement with zero added numerical error.

**Parameters**
- **`target`** (`str`) — Stage ID in the current `Session`.
- **`at`** (`str | Sequence[int] | None`) — `kcert.id` label or zero-based instruction path to the first of two adjacent `arith.sitofp : i32 to f16` instructions.
- **`policy`** (`str | None`) — Optional numerical policy override; defaults to the stage's current policy and must be in `Session.allowed_policies`. No integer or string pass parameters are accepted.

**Returns**
- `Session` with `target` in `state="lowered"`, unchanged launch shape and policy, and exact bit-for-bit lane refinement.

**Input -> Output IR**
```mlir
// Input (two adjacent nibble-difference conversions; shifts s0 in [0,16), s1 = s0 + 16)
%w0 = arith.shrui %word0, %s0 : i32
%z0 = arith.shrui %zero0, %s0 : i32
%d0 = arith.subi (arith.andi %w0, %c15), (arith.andi %z0, %c15) : i32
// ... %d1 from equal-address weight/zero loads at %s1 = %s0 + 16 ...
%h0 = arith.sitofp %d0 : i32 to f16
%h1 = arith.sitofp %d1 : i32 to f16

// Output (emitted packed f16x2 decode macro; scalar pair retained as reference)
%p = llvm.inline_asm "{ .reg .b32 a, b, d; shr.u32 a, $2, $4; and.b32 a, a, 0x000f000f; or.b32 a, a, 0x64006400; shr.u32 b, $3, $4; and.b32 b, b, 0x000f000f; or.b32 b, b, 0xe400e400; add.rn.f16x2 d, a, b; mov.b32 {$0, $1}, d; }", "=h,=h,r,r,r" %word0, %zero0, %s0 : (i32, i32, i32) -> !llvm.struct<(f16, f16)>
%h0 = llvm.extractvalue %p[0] : !llvm.struct<(f16, f16)>
%h1 = llvm.extractvalue %p[1] : !llvm.struct<(f16, f16)>
```

**Notes**
- Requires 64-bit indices (`Index64`), a floating-point target with `floating_packed_half_enabled`, and a 1D statically known launch; supports serial and admitted compiler-owned stages.
- Verifies across all physical thread coordinates that the mask is `15`, weight load addresses match, zero-point load addresses match, weight/zero shifts agree per lane, `s0` is in `[0, 16)`, and `s1 == s0 + 16`. Intervening writes clear load facts; readonly `scf.if` branches must export identical facts.
- Because `d0, d1` lie in `[-15, 15]`, biasing into `[1024, 1039]` (`0x6400`) and `[-1039, -1024]` (`0xe400`) and summing with `add.rn.f16x2` is exact.
- The typed macro keeps the original two scalar conversions as its decoded reference expansion, preserving instruction paths; module emission revalidates every macro against its current prefix after later passes (e.g. `floating.pack_half2`, tiling).

**Raises**
- `Rejected(code="premise_missing")` — Site is not a valid `sitofp` pair, affine address/shift/mask proof fails, launch is not 1D static, or target lacks packed-half/64-bit-index support.
- `Rejected(code="invalid_params")` — Unexpected keyword, integer, or string parameters were supplied.
- `Rejected(code="ambiguous_target")` / `Rejected(code="unknown_target")` — `at` could not be uniquely resolved.
- `Rejected(code="unknown_stage")` / `Rejected(code="policy_not_allowed")` — Unknown `target` stage or disallowed `policy`.
