---
name: contraction.ordered_fp32_tiles
kind: pass
version: 1
category: contraction
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32]
---

### `contraction.ordered_fp32_tiles` (v1)

```python
session.lower(stage, "contraction.ordered_fp32_tiles", tile=[BM, BN, BK, WM, WN, LM, blocks], variant=None)
```

Lowers a serial ordered FP32 GEMM (FMA or strict multiply/add body, ascending `k` from `+0.0`) onto a 1D grid of thread blocks via `loop.map_output_folds`, selecting a shared/register-tiled CUDA-core kernel on emission. Preserves bitwise-exact Binary32 results with no device numerical premise.

**Parameters**
- **`stage`** (`str`) — Stage ID of an unlaunched (`serial`) ordered FP32 GEMM stage (supports row-major or transposed `A`/`B`, optional batching, and optional upper/lower triangle mask).
- **`tile`** (`Sequence[int]`, 7 ints `[BM, BN, BK, WM, WN, LM, blocks]`) — Block tile (`1 <= BM, BN <= 1024`, `1 <= BK <= 64`), warp tile (`1 <= WM, WN <= 1024`), lane rows per warp (`1 <= LM <= 32`, `32 % LM == 0`), and `nvvm.minctasm` occupancy hint (`1 <= blocks <= 32`). Requires `WM % LM == 0`, `WN % (32 // LM) == 0`, `TM = WM // LM` and `TN = WN // (32 // LM)` positive multiples of 4 with `TM * TN <= 128`, `BM % WM == 0`, `BN % WN == 0`, `BM <= rows_cap`, `BN <= N`, `32 <= NT <= 1024` where `NT = 32 * (BM // WM) * (BN // WN)`, and `(BM * BK) % NT == (BN * BK) % NT == 0`. For batched shapes, `BM` must divide both batch rows `RB` and `rows_cap`.
- **`variant`** (`str | None`) — Optional kernel schedule selector (`None` for register-staged double buffering, `"register-vector-store"`, `"group-m"`, or `"stagger-k8"`). Request strings `"cp-async"`, `["cp-async", "2"]`, and `["cp-async", "3"]` are refused with a `retired-schedule` reason naming the stage-0 default. Omit `variant` to get the register-staged kernel proved by `core/OrderedTileSyncEmission.v` where its gate admits the tile.

**Returns**
- `Session` with `stage` marked `"lowered"`, policy `"exact"`, and launch shape `grid = (ceil(rows_cap / BM) * ceil(N / BN), 1, 1)`, `block = (NT, 1, 1)`.

**Input -> Output IR**
```mlir
// Input (serial ordered FP32 GEMM)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %N step %c1 {
    %acc = scf.for %k = %c0 to %kact step %c1 iter_args(%s = %f0) -> (f32) {
      %next = math.fma %a, %b, %s : f32   // or mulf + addf
      scf.yield %next : f32
    }
    memref.store %acc, %C[%cidx] : memref<?xf32>
  }
}

// Output (mapped output-fold stage -> native shared/register-tiled kernel)
// Launch: grid = tiles_m * tiles_n, block = NT; each thread owns TM x TN outputs
// and evaluates each output's exact k-ascending FP32 chain once.
```

**Notes**
- Static shared memory is `4 * 2 * BK * ((BM + 4) + (BN + b_pad))` bytes (a double buffer, `b_pad = 4` if `B` is transposed else `0`), which must fit the 48 KiB (`49152` B) static workgroup limit on both `a100@v0` and `h100@v0`.
- Cooperative staging requires `BK % (NT // gcd(NT, BN)) == 0`, `BM % (NT // akw) == 0` (`akw = 8` if `BK % 8 == 0` else `BK`), and symmetric divisibility for transposed `A`/`B`.
- `"group-m"` requires unbatched row-major `A`, transposed `B`, `tiles_n > 1`, and `tiles_m % 8 == 0`. `"stagger-k8"` requires FMA body, unbatched row-major `A`, transposed `B`, `BM = BN = 128`, `BK = 8`, `TM = 16`, `TN = 8`.
- Rejects split-TF32 and single-TF32 bodies; use the TF32 MMA passes for those.

**Raises**
- `Rejected(code="unknown_stage")` — `stage` is not in the session.
- `Rejected(code="invalid_params")` — Unknown keyword arguments or malformed parameter types.
- `Rejected(code="template_refused")` — Stage is already launched, source does not match the ordered GEMM template, `tile`/`variant` violates geometry/divisibility/48 KiB shared-memory bounds, caller contract bounds on `rows`/`kact` are missing or exceed pitch, or `variant` names the retired `cp.async` ring (reason `retired-schedule: ...`).
