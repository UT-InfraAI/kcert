# `ldmatrix.x4` as a bridge reader

This is the device evidence for the `ldmatrix.x4` clause of the premise `ptx_epoch_bridge` ([PtxEpochBridge.v](../../../src/spec/target/PtxEpochBridge.v)).

## The amendment
`ActGenericRead r s` stands for any generic-proxy load of slot `s` by the threads of role `r`. That includes `ldmatrix.sync.aligned.m8n8.x4.shared.b16` and its `.trans` form.
- For such a load, `ev_reads` records each `(s, offset, word)` that the warp received, across all of its lanes.
- The clauses `(SrcStore, RdGeneric)` and `(SrcCpAsync, RdGeneric)` then state that each of those words is the assigned word. This holds on both the A100 and the GH200 instance.
- Which lane receives which word is the PTX fragment layout. That is the emitter's concern, not this premise's. The litmus checks it anyway.
- `(SrcTma, ldmatrix.x4)` was not tested, because no TMA kernel reads its slots with `ldmatrix`.

The async checker already lowers `nvvm.ldmatrix` to `ActGenericRead` ([AsyncProtocolChecker.v](../../../src/analyses/staged/AsyncProtocolChecker.v)), so no statement changes. The validator now refuses the forms with no evidence:
- `occ_okb` accepts `NvvmLdMatrix` only with `num = 4`. `async_cfg_consistent_ldmatrix_x4` proves this, and `cex_ldmatrix_not_x4_rejected` gives the refusals of `.x1`, `.x2` and `.x8` ([AsyncOpConsistency.v](../../../src/analyses/staged/AsyncOpConsistency.v)).
- `elected_op_ok` refuses an `ldmatrix` inside an elected conditional (`elected_ldmatrix_refused`). In the `cp.async` ring, `cex_elected_cp_async_ops_rejected` now includes the case of its `ldmatrix` ops moved into one.

Option B was not taken: a separate `RdLdMatrix` reader with its own action would have added a constructor to every match on `epoch_action`.

## Results
In each table cell, the first number counts thread-rounds with a wrong word and the second counts thread-rounds checked. Every control, which is the same code with the synchronisation kept, had **0 wrong words**. Every test ran both without and with `.trans`. On both devices, each of the 12 `ldmatrix` sites compiled to one `LDSM`.

| Device | Run | Record |
|---|---|---|
| A100 80GB PCIe (the A100 verification host), driver 580.178.04, sm_80 | 2026-12-08, 216 blocks of 128 threads, 20 launches × 400 rounds per form | [a100.json](a100.json) |
| GH200 120GB (the GH200 verification host), driver 615.71.09, sm_90a | 2026-12-08, 264 blocks of 128 threads, 20 launches × 400 rounds per form | [gh200.json](gh200.json) |

Both cubins were built with `nvcc` and `ptxas` 13.0 (V13.0.88).

| Test | Pattern | Missing in the hazard form | A100 (no `.trans` / `.trans`), of 110,592,000 | GH200 (no `.trans` / `.trans`), of 135,168,000 |
|---|---|---|---|---|
| `LDM_CP_WAIT` | (SrcCpAsync, ldmatrix): the other role reads a copied tile | `cp.async.wait_group` (the barrier is kept) | 110,547,456 / 110,019,736 | 135,168,000 / 135,168,000 |
| `LDM_CP_BAR` | (SrcCpAsync, ldmatrix): the copy is retired by its writer | `bar.sync` | 110,592,000 / 110,592,000 | 135,168,000 / 135,168,000 |
| `LDM_ST_BAR` | (SrcStore, ldmatrix): generic stores | `bar.sync` | 110,592,000 / 110,592,000 | 135,168,000 / 135,168,000 |
| `LDM_CP_WAR` | ring overrun: a `cp.async` into the slot while the other role's `ldmatrix` may still read it | `bar.sync` | 46,784,512 / 46,479,944 | 59,430,016 / 58,032,048 |
| `LDM_ROLE_CP` | accepted by the monitor, excluded only by `thread_settled`: one warp of role 0 copies and waits, the role's other warp reads that tile | `bar.sync` | 18,112,352 / 18,620,528 | 23,104,064 / 24,049,664 |
| `LDM_ROLE_ST` | the same with generic stores | `bar.sync` | 40,305,384 / 42,458,136 | 45,579,744 / 48,450,376 |

On both devices, all 12 hazard forms were observed and all 12 controls were clean.

## How a word is checked
- Tile `k` holds 512 bytes: four 8x8 b16 matrices, 32 rows of 16 bytes.
- Lane `l` of writer warp `k` writes row `l`, with one 16-byte `cp.async` or with four 32-bit stores.
- The reader warp passes `T + 512k + 16l` as lane `l`'s row address.
- Without `.trans`, lane `l` must get word `32j + l` of the tile in register `j`.
- With `.trans`, register `j` must hold element (row `2(l%4)`, column `l/4`) of matrix `j` in its low half and (row `2(l%4)+1`, column `l/4`) in its high half.
- Each round draws a fresh source chunk, and the tile is first refilled with words unique to that round. So a stale word, a word from another round, a word in the wrong lane and a torn half all fail the check.

## Limits
- Only `.x4` and `.x4.trans` on b16 were tested. The validator refuses every other `num`.
- The layout has no swizzle, and row addresses are contiguous. Whether a swizzled address stays inside its slot is the emitter's job, not this premise's.
- Delays are random, so a rare control failure could be missed.

## Run
```bash
nvcc -arch=sm_80 -cubin -O3 -std=c++17 -o litmus.sm80.cubin litmus.cu        # sm_90a for GH200
python run.py litmus.sm80.cubin GPU_LOCK_FILE a100.json     # "-" for no lock; --quick for a short pass
GPU_LOCK=GPU_LOCK_FILE PYTHON=python3 ./run.sh             # GH200 wrapper: builds sm_90a if needed, writes gh200.json
```
