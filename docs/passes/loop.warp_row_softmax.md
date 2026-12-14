---
name: loop.warp_row_softmax
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `loop.warp_row_softmax` (v1)

```python
session.lower(stage, "loop.warp_row_softmax", at=[], integers=[lanes, warps], strings=[order])
```

Maps each row of a strict FP32 row softmax to a power-of-two segment of `G = lanes` adjacent lanes within a warp (`G <= 32`), computing row max and sum statistics via oriented butterfly XOR shuffles and writing each lane's owned columns directly. Preserves bitwise equality to the admitted serial source (up to the arithmetic NaN relation for NaN/infinity inputs).

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID in the session.
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass).
- **`integers`** (`list[int]`) — `[lanes, warps]` with `1 <= lanes <= 32` (`lanes = 2^levels` matching the source's carry count `G`) and `1 <= warps <= 32`.
- **`strings`** (`list[str]`) — `[order]`, either `"tree"` (online-partials single-fold source) or `"single"` (two-fold register-retained max/exp-sum source, including packet width `P in {1, 2, 4}` and gathered-element variants).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `"exact"`, and launch shape `grid=(max(1, ceil((upper - 1) / block_rows)), 1, 1)`, `block=(32 * warps, 1, 1)`, where `block_rows = (32 * warps) / G` and `(upper - 1) * W < 2^31`.

**Input -> Output IR**
```mlir
// Input ("tree" order: 1 online-partials fold of 2*G carries -> max tree -> exp terms -> sum tree -> finish -> store)
// Input ("single" order: max fold of G carries -> max tree -> exp-sum fold of G carries -> sum tree -> finish -> store)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %W step %c1 { /* folds + oriented XOR trees + finish + element store at r*W + c */ }
}

// Output (emitted with contract-facts: G lanes per row, oriented nvvm.shfl.sync bfly)
%row = arith.addi (block_rows * block_id_x), (thread_id_x / G)
%lane = arith.remui thread_id_x, G
// Active lanes run component 0 fold(s); all warp lanes run log2(G) oriented shfl.sync bfly steps
// (if lane & offset != 0: op(received, own) else op(own, received)); each lane stores its owned columns
```

**Notes**
- Requires `Index64`, a contract-bounded `rows` argument, and no-alias output metadata for native warp-row emission (`argument_metadata="contract-facts"`).
- In `"tree"` order, the element epilogue reloads `x` from memory; in `"single"` order, each lane retains its `T = W / (G * P)` loaded words in registers across the max and exp-sum passes so `x` is read once and `exp(x - M)` is computed once per element (requires `1 <= T <= 64` for scalar single, or `1 <= T` and `T * P <= 512` with `P in {1, 2, 4}` for packet/gather plans).
- Choosing smaller `G` packs `32 / G` rows per warp (reducing shuffle depth `log2(G)` and improving utilization on narrow rows), while larger `G` lowers per-lane register retention `T` on wide rows.
- Uses zero shared memory; inactive lanes keep identity seeds during the fold and participate in full-warp shuffles without writing memory.

**Raises**
- `Rejected(code="pass_rejected")` — `lanes` not matching source `G = 2^levels`, `warps` outside `1..32`, `order` not in `{"tree", "single"}`, mismatched source/order (`"tree"` on `"single"` source or vice versa), swapped tree operands, fold reading output column, `T` or `T * P` out of bounds, or stage already mapped.
- `Rejected(code="ambiguous_target")` — `at` omitted when the stage has multiple loops.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
