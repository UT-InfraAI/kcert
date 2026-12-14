---
name: loop.warp_row_layernorm
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `loop.warp_row_layernorm` (v1)

```python
session.lower(stage, "loop.warp_row_layernorm", at=[], integers=[lanes, warps])
```

Maps each row of a strict FP32 two-pass row LayerNorm (mean sum fold, mean division, centered-squares fold, finish, and affine epilogue) to `G = lanes` adjacent lanes of a warp, retaining each lane's row elements in registers across both reductions and combining lane partials via oriented butterfly XOR shuffles. Preserves bitwise equality to the admitted serial source (up to the arithmetic NaN relation for NaN/infinity inputs).

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID in the session.
- **`at`** (`Sequence[int]`) — Must be `[]` (whole-stage pass).
- **`integers`** (`list[int]`) — `[lanes, warps]` with `1 <= lanes <= 32` (`lanes = 2^levels` matching the source's carry count `G`) and `1 <= warps <= 32`.
- **`strings`** (`list[str]`, optional) — Must be empty (`[]`).

**Returns**
- `Session` with `stage` in state `"lowered"`, policy `"exact"`, and launch shape `grid=(max(1, ceil((upper - 1) / block_rows)), 1, 1)`, `block=(32 * warps, 1, 1)`, where `block_rows = (32 * warps) / G` and `(upper - 1) * W < 2^31`.

**Input -> Output IR**
```mlir
// Input (serial two-fold row LayerNorm: sum fold -> sum tree -> mean = rawsum / W ->
//        centered-squares fold -> sum tree -> rstd finish -> (x - mean) * rstd * gamma + beta)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %W step %c1 { /* 2 folds of G carries + 2 oriented sum trees + finish + store */ }
}

// Output (emitted with contract-facts: G lanes/row, register-resident elements)
%row = arith.addi (block_rows * block_id_x), (thread_id_x / G)
%lane = arith.remui thread_id_x, G
// Active lanes load/compute T = W/G owned elements once into registers and accumulate sum;
// log2(G) oriented shfl.sync bfly -> mean = rawsum / W;
// reuse retained elements for centered-squares sum -> log2(G) oriented shfl.sync bfly -> finish;
// each lane applies affine tail and stores its T owned columns
```

**Notes**
- Recognizes three source variants automatically: contiguous raw loads (`layernorm_raw_source_plan`), shifted-anchor loads (`layernorm_shifted_source_plan`), and gathered/computed element expressions such as interleaved + bias inputs (`layernorm_gather_source_plan`).
- Requires `Index64`, a contract-bounded `rows` argument, `pitch == G`, `T * G == W` with `1 <= T <= 64`, and no-alias output metadata for native warp-row emission (`argument_metadata="contract-facts"`).
- Uses zero shared memory; each lane retains `T = W / G` FP32 values (and indices for per-column `gamma`/`beta` loads) in registers across both folds, so choosing larger `G` reduces register pressure on wider rows while smaller `G` packs `32 / G` rows per warp.

**Raises**
- `Rejected(code="pass_rejected")` — `lanes` not matching source `G = 2^levels`, `warps` outside `1..32`, non-empty `strings`, `W` not matching `T * G` or `T` outside `1..64`, unrecognized fold/tree/mean structure, `(upper - 1) * W >= 2^31`, or stage already mapped.
- `Rejected(code="ambiguous_target")` — `at` omitted when the stage has multiple loops.
- `Rejected(code="unknown_stage")` — `stage` not found in the session.
