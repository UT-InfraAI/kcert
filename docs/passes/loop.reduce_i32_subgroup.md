---
name: loop.reduce_i32_subgroup
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [i32, fp32]
---

### `loop.reduce_i32_subgroup` (v1)

```python
session.lower(stage, "loop.reduce_i32_subgroup", *, at=[], integers=[32])
```

Partitions a serial 5-argument modular `i32` fold (checked 16-product ternary dot or readonly `i32`-load sum) across a full 32-lane warp with 4 outputs per 128-thread block. Preserves exact bitwise `i32` modular sums and FP32 epilogue rounding (`bitwise/v1`).

**Parameters**
- **`stage`** (`str`) — ID of a serial (unlowered) 5-argument stage: `(i8_activations, i32_weights, f32_scales, f32_output, active_groups_index)`.
- **`at`** (`Sequence[int]`) — Must be empty `[]` (whole-stage pattern pass; omitting `at` on a multi-loop stage triggers `ambiguous_target`).
- **`integers`** (`list[int]`) — Must be `[32]` (full 32-lane warp width; narrower widths such as 8 or 16 are refused).

**Returns**
- `Session` with `stage` transitioned from `serial` to `lowered` (`grid=(output_count // 4, 1, 1)`, `block=(128, 1, 1)`, `dynamic_smem=0`), retaining policy `exact` (`bitwise/v1`) and contract-facts native subgroup emission.

**Input -> Output IR**
```mlir
// Input (serial 5-arg stage: outer output loop + inner K fold of ternary dot16 or i32 load sum)
scf.for %out = %c0 to %N step %c1 {
  %sum = scf.for %k = %c0 to %K step %c1 iter_args(%acc = %init) -> (i32) { ... }
  %y = arith.mulf (arith.mulf (arith.sitofp %sum : i32 to f32), %s0), %s1 : f32
  memref.store %y, %dst[%out] : memref<Nxf32>
}

// Output (4 warps/block, 1 warp/output; grid_x = N/4, block_x = 128)
// Each lane accumulates K words at lane + 32*j (auto-applying integer.ternary_dot16 if matched)
// 5 descending full-mask XOR shuffles (offsets 16, 8, 4, 2, 1; mask 0xffffffff, clamp 31)
// Lane 0 adds %init once, runs the original FP32 epilogue, and stores %dst[%out]
```

**Notes**
- Requires 64-bit indices (`Index64`) and target `capability_dp4a` (supported on both `a100@v0` and `h100@v0`), positive output extent `N` divisible by both `4` and `column_count`, and output argument 3 separated from all inputs with active-group upper bound `<= N / column_count + 1`.
- Automatically packs matched 16-product ternary dot bodies via `integer.ternary_dot16` (`dp4a.s32.s32` + `lop3.b32`) while retaining the checked scalar reference; `i32`-load sums may leave the `i8` activation view unused and support `K = 0`.
- Every warp runs all five XOR shuffles with its 32 lanes, also a warp without an active output; requires `argument_metadata="contract-facts"` during native emission.

**Raises**
- `Rejected(code="invalid_params")` — Unexpected keyword arguments or non-integer values.
- `Rejected(code="ambiguous_target")` — `at` omitted (`None`) on a multi-loop stage instead of `at=[]`.
- `Rejected(code="premise_missing")` — Stage already launched, `at != []`, `integers != [32]`, non-empty `strings`, `N % 4 != 0`, missing output no-alias or group bound, or body does not match the checked ternary-dot16 / `i32`-load fold schema.
