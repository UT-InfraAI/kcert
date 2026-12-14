# Negative litmus for the epoch monitor

Evidence for the premise `ptx_epoch_bridge` ([PtxEpochBridge.v](../../../src/spec/target/PtxEpochBridge.v)). For each way `epoch_step` rejects an action, a kernel commits that hazard. Its control is the same kernel with only the missing synchronisation added.

- **Observed:** the hazard form read a wrong word or never completed, so the rule rejects something that does fail on the device.
- **Not observed in N thread-rounds:** no evidence either way. It is not a pass, and no rule may be loosened because of it.
- A clean control supports the premise for that pattern. It does not prove it.

The A100 run was on 2026-12-08 (A100 80GB PCIe, GPU 1 of a100-host, `nvcc` and `ptxas` 13.0, driver 580.178.04): [a100.json](a100.json). The GH200 run was also on 2026-12-08 (GH200 120GB of TACC Vista, driver 615.71.09): [gh200.json](gh200.json).

## Results: A100
Wrong words out of the thread-rounds that check one. Every control had 0 wrong words over the same number of rounds.

| Test | Rule of `epoch_step` | Missing in the hazard form | Hazard | Outcome |
|---|---|---|---|---|
| `RAW` | generic read: writer not ordered before | `bar.sync` | 110,592,000 of 110,592,000 | observed |
| `WAW` | generic write: earlier writer not ordered | `bar.sync` | 83,667,584 of 221,184,000 | observed |
| `WAR` | generic write: earlier reader not ordered | `bar.sync` | 38,170,784 of 110,592,000 | observed |
| `CP_READ` | generic read: `cp.async` in flight | `cp.async.wait_group` | 220,994,770 of 221,184,000 | observed |
| `CP_WRITE` | generic write: `cp.async` in flight | `cp.async.wait_group` | 221,184,000 of 221,184,000 | observed |
| `CP_CP` | `cp.async` issue: `cp.async` in flight | `cp.async.wait_group` | 220,961,536 of 221,184,000 | observed |
| `CP_WAR` | `cp.async` issue: earlier reader not ordered (ring overrun) | `bar.sync` | 27,548,498 of 110,592,000 | observed |
| `CP_WAW` | `cp.async` issue: earlier writer not ordered | `bar.sync` | 62,312,708 of 221,184,000 | observed |
| `UNINIT` | generic read: slot never written | the store | 110,039,040 of 110,592,000 | observed |
| `BAR_COUNT` | `act_wf`: barrier count is not the participants' threads (too small) | count 128, not 64 | 353,283,488 of 707,788,800 | observed |
| `BAR_REUSE` | barrier id bound to another participant set | a second id | 229,369,248 of 707,788,800 | observed |

Two more tests commit hazards the monitor **accepts**. Only the premise's second hypothesis, `thread_settled`, excludes them:

| Test | Hazard inside one role | Missing | Hazard | Outcome |
|---|---|---|---|---|
| `ROLE_STORE` | one warp stores, the role's other warp reads | `bar.sync` | 46,532,128 of 110,592,000 | observed |
| `ROLE_CP` | one warp copies and waits, the role's other warp reads | `bar.sync` | 32,291,084 of 110,592,000 | observed |

## Results: GH200
All 34 controls had 0 wrong words and 0 timeouts. The 13 tests of the A100 tables also ran here, and every hazard was observed. The other 21:

| Test | Rule | Missing in the hazard form | Hazard: wrong words (and timeouts) of thread-rounds | Outcome |
|---|---|---|---|---|
| `TMA_READ` | generic read: TMA in flight | `try_wait` | 270,336,000 of 540,672,000 | observed |
| `TMA_WRITE` | generic write: TMA in flight | `try_wait` | 540,671,984 of 540,672,000 | observed |
| `TMA_WAR` | TMA issue: earlier reader not ordered | `bar.sync` | 52,786,440 of 540,672,000 | observed |
| `TMA_TMA` | TMA issue: TMA in flight | `try_wait` | 212,654,528 of 540,672,000 | observed |
| `WG_WRITE` | generic write: `wgmma` reading | `wgmma.wait_group` | 0 of 540,672,000 | **not observed** |
| `WG_TMA` | TMA issue: `wgmma` reading | `wgmma.wait_group` | 0 of 540,672,000 | **not observed** |
| `WG_FENCE` | `wgmma` issue: store not visible to the async proxy | `fence.proxy.async` | 1,506,912 of 540,672,000 | observed |
| `WG_RACE` | `wgmma` issue: writer not ordered before | `bar.sync` | 270,336,000 of 540,672,000 | observed |
| `WG_TMA_READ` | `wgmma` issue: TMA in flight | `try_wait` | 270,336,000 of 540,672,000 | observed |
| `BULK_FENCE` | bulk store: store not visible to the async proxy | `fence.proxy.async` | 0 of 540,672,000 | **not observed** |
| `BULK_RACE` | bulk store: writer not ordered before | `bar.sync` | 270,336,000 of 540,672,000 | observed |
| `BULK_WRITE` | generic write: bulk store reading | `cp.async.bulk.wait_group.read` | 1,752,137 of 540,672,000 | observed |
| `BULK_TMA_READ` | bulk store: TMA in flight | `try_wait` | 540,672,000 of 540,672,000 | observed |
| `OVER_ARRIVE` | `arrive`: more arrivals than the phase's count | (the early second arrival is moved after the store) | 24,768 (and 652,480) of 1,354,496 | observed |
| `REINIT` | `mbarrier.init` of an initialised mbarrier | (the second init is removed) | 0 (and 5,280) of 1,351,680 | observed |
| `WG_REG_FENCE` | `wgmma` issue: accumulator touched since the last fence | `wgmma.fence` | 0 of 270,336,000 | **not observed** |
| `WG_REG_READ` | register read: accumulator in flight | `wgmma.wait_group` | 0 of 270,336,000 | **not observed** |
| `ROLE_ELECT` | accepted by the monitor, excluded by `thread_settled`: one thread arrives for its role | the other threads' arrivals | 65,544,960 of 540,672,000 | observed |
| `DOUBLE_ARRIVE` | the same: a role arrives on one mbarrier again | `bar.sync` between the arrivals | 83,136,992 of 540,672,000 | observed |
| `OLD_PARITY_ALL` | the same: a role arrives, then waits for a later phase of the same parity as a completed one | `bar.sync` before the wait | 172,540,288 of 540,672,000 | observed |
| `OLD_PARITY_ONE` | the same, with one elected arrival per role | `bar.sync` before the wait | 202,752,000 of 540,672,000 | observed |

`WG_REG_FENCE` and `WG_REG_READ` only test their controls: `ptxas` 13.0 adds the missing fence or wait to the hazard forms, so a quiet result there is about `ptxas`, not the device. An earlier run of the same day had a failing `WG_REG_FENCE` control: the compiler had moved the accumulator writes past the fence. The test was fixed, and every non-faulting test was run again.

`WG_WRITE`, `WG_TMA` and `BULK_FENCE` are real hazard forms that never failed: no evidence that the device needs those rules, and no reason to loosen them.

These are expected to trap or hang. They ran last, one process each, in the earlier run; every control was clean:

| Test | Rule | Hazard |
|---|---|---|
| `MB_NOINIT` | `arrive` / `try_wait` on an mbarrier that was never initialised | trapped |
| `MB_RACE` | `arrive` with the other role's init not ordered before | trapped |
| `TMA_NO_EXPECT` | TMA completion with no `expect_tx` pending | wrong word, no trap |
| `MB_ZERO` | `mbarrier.init` with 0 arrivals | trapped |

## Rejections with no test
| Rule | Reason |
|---|---|
| Barrier count larger than the participants, or two counts on one id | Waits for threads that never come: hangs the GPU |
| Barrier id 16 or more; empty or repeated participants | No such instruction or thread set |
| Role not a multiple of 32 threads | `bar.sync` needs whole warps: undefined, may hang |
| `wgmma` role not warpgroup-aligned | `wgmma` by part of a warpgroup: illegal, may hang |
| Role out of range | No such thread |
| Slot out of range | Out-of-bounds shared-memory access: faults |
| `arrive` or `expect_tx` of 0 arrivals | The machine's own bookkeeping; no hazard on the device |
| `try_wait` or TMA issue on an uninitialised or unordered mbarrier | Same state as `MB_NOINIT` and `MB_RACE` |
| `expect_tx` beyond the phase's count | Same arrival counter as `OVER_ARRIVE` |
| TMA completion with none outstanding | The device cannot do it |
| Register write of an in-flight accumulator | Same `ptxas` handling as `WG_REG_READ` |
| Other pairs of async owners (`cp.async` against TMA, `wgmma` or bulk store; `wgmma` against bulk store; a bulk store of another role; TMA issue against an unordered writer or a bulk store) | Not written. Each combines a source and a victim tested above, or is two reads, which cannot change a value |

## Limits
- The bulk copies are the 1-D forms (`cp.async.bulk`), not tensor-map loads: the same completion and proxy rules, but no tensor map.
- Each test re-initialises its mbarriers every round between full barriers, which the monitor does not allow. Only the round's own steps mirror a rule.
- The `wgmma` tests use one shape (m64n8k8, TF32, no swizzle) and a constant tile, so they do not test which bytes a descriptor covers (the P3b gap).
- Delays are random. A rare failure of a control could be missed.

## Run
```bash
nvcc -cubin -arch=sm_80 -std=c++17 litmus.cu -o litmus.cubin    # sm_90a on GH200
python run.py litmus.cubin GPU_LOCK_FILE out.json               # "-" for no lock; needs torch
python run.py litmus.cubin GPU_LOCK_FILE out.json --faulting MB_NOINIT   # one process per faulting test
```
