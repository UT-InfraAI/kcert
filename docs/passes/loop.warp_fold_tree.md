---
name: loop.warp_fold_tree
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `loop.warp_fold_tree` (v1)

```python
session.lower(stage, "loop.warp_fold_tree", at=[], integers=[32, warps])
```

Maps each output of a strict FP32 row/column reduction with `F` families of 32 independent carries to one 32-lane warp, executing each lane's carry component in parallel and evaluating the source's explicit power-of-two addition tree via butterfly XOR shuffles. Preserves bitwise equality to the admitted serial source (with the standard arithmetic NaN relation for NaN/infinity inputs).

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID in the session.
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass; omitting `at` raises `ambiguous_target` if multiple loops exist).
- **`integers`** (`list[int]`) — `[lanes, warps]` where `lanes == 32` and `1 <= warps <= 32` (warps per block, so `block_x = 32 * warps`).
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `"exact"`, and launch shape `grid=(max(1, ceil((upper - 1) * columns / warps)), 1, 1)`, `block=(32 * warps, 1, 1)`, where `upper` is the contract upper bound on `rows` with `(upper - 1) * columns < 2^31`.

**Input -> Output IR**
```mlir
// Input (serial row/column loop with F families of 32 FP32 carries + explicit tree)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %C step %c1 {
    %s0, ..., %s31 = scf.for %k = %c0 to %K step %c1 iter_args(...) -> (f32, ...) { ... }
    // Explicit power-of-two tree: s[j] = s[j] + s[j + h] for h = 16, 8, 4, 2, 1
    // Lane-uniform epilogue -> single memref.store at r * C + c
  }
}

// Output (emitted with contract-facts metadata: 1 warp per output, lane 0 stores)
%output = arith.addi (warps * block_id_x), (thread_id_x / 32)
%lane = arith.remui thread_id_x, %c32
scf.if (%output < %rows * %C) {
  %acc = scf.for %k = %c0 to %K step %c1 iter_args(%init) -> (f32) { /* component 0 w/ lane captures */ }
  // For each family: 5x nvvm.shfl.sync bfly (offsets 16, 8, 4, 2, 1; mask -1; clamp 31) + own + received
  scf.if (%lane == 0) { /* epilogue + memref.store */ }
}
```

**Notes**
- Requires 64-bit target index width (`Index64`), a single GPU function whose root holds only index constants and FP32 literals, and a contract-bounded `rows` argument.
- Internally delegates to `loop.map_output_folds` to retain the scalar reference; native warp-shuffle emission is selected during `emit(..., argument_metadata="contract-facts")` when the output buffer carries no-alias contract metadata.
- Uses zero shared memory; increasing `warps` raises per-block occupancy up to 1024 threads/block at the cost of per-block register pressure (`F` carries per lane).
- `loop.unroll_hint` applied to the inner fold before `loop.warp_fold_tree` is preserved in the emitted warp kernel; index narrowing before the pass falls back to ordinary scalar mapped emission.

**Raises**
- `Rejected(code="pass_rejected")` — `lanes != 32`, `warps` outside `1..32`, non-empty `strings`, stage already mapped, non-power-of-two/sequential/swapped tree, dependent carries, or `(upper - 1) * columns >= 2^31`.
- `Rejected(code="ambiguous_target")` — `at` omitted when the stage has multiple loops.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
