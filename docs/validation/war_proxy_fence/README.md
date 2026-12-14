# GH200 litmus for the proxy fence after generic reads of a TMA slot

Based on the one-CTA result below, a `fence.proxy.async.shared::cta` must come
between a role's generic reads (`ld.shared`) of a TMA slot and the release that lets the TMA refill it. `wgmma`
reads are exempt; they are already in the async proxy. The rule is in the machine, not a new premise:
- [EpochStep.v](../../../src/spec/machine/EpochStep.v): `es_unfenced` keeps each role's unfenced generic reads; a
  role-wide proxy fence clears them; `ActMbarTmaIssue` is refused while a read of the slot is unfenced, and while a
  generic store to it is not fenced (`slot_reads_fenced`, `slot_store_fenced`).
- [PtxMbarPhases.v](../../../src/spec/target/PtxMbarPhases.v): the TMA's thread must know the fence that cleared each
  read (`kn_rf`, `knows_read_fences`) and the store fence (`knows_store_fence`). A fence before the read does not count.
- The `(SrcTma, RdGeneric)` clause of `ptx_epoch_bridge` is narrowed to require this fence.

Rules for reading the results are those of [epoch_bridge](../epoch_bridge/README.md). A hazard that is observed
(wrong words, POISON, a trap or an aborted wait) shows that the test can detect the failure. A quiet hazard shows
nothing. A clean control supports the rule for that pattern; it does not prove it.

All runs: GH200 120GB, driver 615.71.09, 3 processes, no other compute app on the GPU before or after. Sources are
built with `nvcc` 12.3 (`-arch=sm_90a -cubin -O3 -std=c++17`, ptxas 12.3.107). Host paths in the error texts of
the JSON files are replaced by `<host-workdir>`.

## One-CTA refutation of the earlier clause ([onecta/](onecta))

This is the approved one-CTA machine's own shape: no clusters, a consumer role of 128 threads that all arrive
(`.release.cta`) on `empty[s]` (count 128), and a producer that waits (`.acquire.cta`) and refills with
`cp.async.bulk`. The ring depth is 2. Each process ran 216,268,800 CTA-stages.

| form | what differs | bad warp-stages per process |
|---|---|---|
| `onecta_lds` | load, arrive, then compare: in SASS the last 4 of 8 `LDS.128` are in flight at the arrive | 82.81M, 82.83M, 82.84M |
| `onecta_lds_dep` | compare and vote before the arrive | 0, 0, 0 |
| `onecta_lds_fenced` | `fence.proxy.async.shared::cta` before the arrive (Option A) | 0, 0, 0 |
| `onecta_arrive_first` | positive control: arrive, sleep, load | about 308.4M |

So the approved clause (SrcTma, RdGeneric), which accepted a generic read ordered before the refill only by the
mbarrier, is refuted for reads still in flight at the release. That was the reason for Option A.

## Stores and generic refills ([store/](store))

Same shape. Each process ran 216,268,800 CTA-stages per form.

| form | what it tests | per process |
|---|---|---|
| `sts_tma` | consumer stores POISON over its words, then arrives with no proxy fence; TMA refill | about 203.3M POISON |
| `sts_tma_fenced` | the same with the fence before the arrive (the store rule, `slot_store_fenced`) | 0, 0, 0 |
| `sts_tma_late` | positive control: arrive, sleep, then store | about 218.5M POISON |
| `grefill_lds` | loads in flight at the arrive; the producer refills with generic `st.shared` | 0, 0, 0 |
| `grefill_arrive_first` | positive control for `grefill_lds` | about 31.1k |

A generic refill needs no proxy fence, and the machine asks for none.

## Litmus v3 ([v3/](v3))

29 forms, 10 rounds per process. The rows below cover the WAR proxy-fence rules. The other families (H0, H5,
`MC_TX`, `CLUSTER_INIT`, `CLUSTER_EXIT`) provide evidence for the cluster premises (H0–H3 and H5 validated;
H4 remains proposed and unused) and are recorded with them.

| form | per process | reading |
|---|---|---|
| `clean_cta_lds_fenced`, `clean_cluster_lds_fenced` (2-CTA cluster, Option A fence before the local and remote arrives) | 0, 0, 0 | control clean |
| `hazard_lds_unfenced` (the same without the fence) | about 25.6M bad | observed |
| `sts_tma` / `sts_tma_fenced` / `sts_tma_late` | about 203.5M / 0 / about 218.7M | the store rule, again |
| `grefill_lds` / `grefill_arrive_first` | 0 / about 27.1k | again |
| `onecta_lds_then_store_pre`, `_relaxed` | 0, 0, 0 | no hazard form fired here: detection not shown, no evidence either way |

The H5 wgmma arm also had clean forms at 0 and `hazard_early_arrive` at about 150M per process.

## Cost

The GH200 parity of the printer change is in
[printer_parity/1702-optA-gh200.json](../printer_parity/1702-optA-gh200.json) and the ledger
(`ci/printer_parity.json`). It covers 76 changed L3 stages, with 3 processes x 100 pairs, the buffer
slots swapped, and a bitwise-equal output check. The worst cell is 0.9946 (model_05 `s15_archived_gemm_rne_0`), and
14 cells are below 1.0.
