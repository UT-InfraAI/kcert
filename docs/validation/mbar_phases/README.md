# GH200 litmus for the mbarrier phase rule

Evidence for the `thread_phased` half of the premise `ptx_epoch_bridge` ([PtxMbarPhases.v](../../../src/spec/target/PtxMbarPhases.v)), the alternative to `thread_settled` in [PtxEpochBridge.v](../../../src/spec/target/PtxEpochBridge.v).

Each test runs a pattern that `thread_phased` accepts with no `bar.sync` in its loop (the control), and the same kernel with one link of what the threads know removed (the hazard form). The rules for reading the results are those of [epoch_bridge](../epoch_bridge/README.md):

- **Observed:** the hazard form read a wrong word, timed out or trapped.
- **Not observed:** no evidence either way. No rule may be loosened because of it.
- A clean control supports the rule for that pattern. It does not prove it.

Run on 2026-12-08, GH200 120GB of TACC Vista, driver 615.71.09, `nvcc` 13.0 for `sm_90a`: [gh200.json](gh200.json). Sources: [phases.cu](phases.cu), [phases.py](phases.py) (one process per form), [batch.sh](batch.sh). Two roles of 128 threads, chunks of 512 words loaded by TMA; a thread-chunk is one thread checking one chunk.

## Results

| Test | Pattern (control) | Removed in the hazard form | Control: wrong, timeouts of thread-chunks | Hazard | Outcome |
|---|---|---|---|---|---|
| `LEAD_TX` | one thread expects and loads, then its whole role waits; phases 0 and 1 of one mbarrier per round | the role's wait for the even phase, so it waits for phase g+1 not knowing that phase g is complete | 0, 0 of 811,008,000 | 78,177,833 wrong of 81,100,800 | observed |
| `LEAD_WAIT` | every thread of role 1 waits before it reads | only the elected thread waits | 0, 0 of 13,516,800 | 13,398,154 wrong of 13,516,800 | observed |
| `STAGE_RING` | ring of 2 stages: the consumer arrives on a stage's empty mbarrier again one ring later, with no barrier | the consumer's full wait in every other ring (the producer still waits for full, so no copy overruns) | 0, 0 of 817,344,000 | 9,099,416 wrong and 133,916 timeouts of 23,414,558 | observed |
| `CONVERTER` | role 0 converts raw stage s into output stage 3+s and arrives on full; its elected thread then waits for a free stage and loads two chunks ahead, with no barrier | the elected thread's wait for the free stage | 0, 0 of 1,622,016,000 | trapped at launch 0 | observed (cause **unexplained**) |
| `RING_OVER_TX` | (hazard only) | the first batch's `STAGE_RING` hazard form: the producer can expect on a full mbarrier whose copy is still in flight | — | trapped at launch 0 | observed |

All controls were clean.

`CONVERTER`'s hazard form was expected to read wrong words, not to trap. Why it traps is not known. One possibility is a warp's 32 arrivals crossing a count boundary after the elected thread arrived separately; this was not tested. The trap counts as an observation of the hazard, not as an explanation of it.

`RING_OVER_TX` is the hazard form of the first batch's `STAGE_RING` test (cubin `ad568e5d…`, [gh200.json](gh200.json) `first_batch`), which trapped there. Its trap shows that the hazard form traps, not the control: the second batch's `STAGE_RING` control is clean.

## What the tests do not cover

- `thread_phased` is a rule about values, not progress: an accepted launch can still hang. The tests have a time budget per wait and report timeouts.
- The patterns are the ones the TF32 `tma` form, the Hopper ring and the in-kernel converter use ([MbarPhaseExamples.v](../../../src/analyses/staged/MbarPhaseExamples.v)), at two roles of 128 threads. Other layouts were not run.
- The soundness argument is [phase_sound_holds](../../../src/analyses/staged/MbarPhaseSound.v): a proof over a machine of single threads, not a hardware fact. The litmus checks that the device behaves like that machine for these patterns.
