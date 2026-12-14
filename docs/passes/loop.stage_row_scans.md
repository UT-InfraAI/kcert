---
name: loop.stage_row_scans
kind: pass
version: 1
category: loop
targets: [a100@v0, h100@v0]
policies: [exact]
dtypes: [fp32, i32]
---

### `loop.stage_row_scans` (v1)

```python
session.lower(
    stage,
    "loop.stage_row_scans",
    *,
    at=[4],
    integers=[rows_per_block, chunks],
)
```

Transforms a canonical serial FP32 row scan (inclusive or exclusive, forward or reverse, optionally byte-masked) into a warp-staged owned GPU kernel that prefetches each `32 * chunks`-column tile into bank-conflict-padded workgroup scratch before scanning each row in exact source order. Preserves complete caller memory and exact FP32 bit semantics (`exact`).

**Parameters**
- **`stage`** (`str`) — Serial (unlowered) stage ID matching the canonical 3-argument (`input`, `output`, `rows`) or 4-argument masked (`input`, `output`, `rows`, `mask`) row-scan signature.
- **`at`** (`Sequence[int] | str`) — Must resolve to the row-loop site `[4]`.
- **`integers`** (`list[int]`) — Two integers `[rows_per_block, chunks]` satisfying `1 <= rows_per_block <= 16`, `1 <= chunks <= 8`, and `rows_per_block * chunks <= 64`. For masked scans, `chunks` must be a multiple of `4` and the scan must be forward (`reverse = false`).

**Returns**
- `Session` with `stage` transitioned to `state="lowered"` as an owned GPU stage under `exact` (`grid = max(1, ceil(row_limit / rows_per_block))`, `block = 32`, `dynamic_smem = 0`, static workgroup attributions).

**Input -> Output IR**
```mlir
// Input (serial FP32 row scan over [rows x C], optional packed i32 byte-mask)
scf.for %r = %c0 to %rows step %c1 {
  scf.for %c = %c0 to %C step %c1 iter_args(%acc = %init) -> (f32) { ... }
}

// Output (32-lane owned CTA; 3 barriers per tile: prefetch -> scan -> writeback)
//   workgroup tile: memref<R * (32*K + 1) x f32, #gpu.address_space<workgroup>>
//   [masked tile:   memref<R * (8*K + 1)  x f32, #gpu.address_space<workgroup>>]
```

**Notes**
- One 32-lane warp owns `rows_per_block` consecutive rows; tile width is `W = 32 * chunks` and must divide the row column count `C` (`C > 0`, `C mod W == 0`).
- Static workgroup scratch uses padded row pitch `32 * chunks + 1` FP32 words (`4 * R * (32*K + 1)` bytes), plus `4 * R * (8*K + 1)` bytes for the mask-word tile when masked.
- Requires 64-bit target indices, 4-byte `Store32` alignment, separated readable/fully-initialized input (and mask, with `capacity mod 4 == 0`) and writable output, and overflow bounds `row_limit * C <= capacity`, `4 * capacity < 2^63`, `(groups * R + 1) * (C + W + 64) < 2^62`, and `C * C < 2^62`.
- Larger `rows_per_block` amortizes coalesced loads across more rows per CTA; larger `chunks` reduces barrier frequency at the cost of registers and static shared memory.

**Raises**
- `Rejected(code="invalid_params")` — Missing or unexpected parameters.
- `Rejected(code="premise_missing")` — Site is not `[4]`, parameter bounds or divisibility (`C mod (32*chunks) == 0`, masked `chunks mod 4 == 0`) fail, stage is already lowered, or source/contract does not match the canonical row-scan form.
- `Rejected(code="policy_not_allowed")` — `"exact"` not in `Session.allowed_policies`.
- `Rejected(code="unknown_stage" | "unknown_target")` — Invalid stage ID or unresolved `at=` label.
