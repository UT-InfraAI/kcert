# Litmus for the warp vote through flag words

Evidence for the vote premise P7 ([PtxVoteSync.v](../../../src/spec/target/PtxVoteSync.v)) and for the rules of `ActVoteStore` and `ActVoteRead` ([EpochStep.v](../../../src/spec/machine/EpochStep.v)). The conventions are those of the [epoch-bridge litmus](../epoch_bridge/README.md): the hazard form commits what the monitor rejects, and the control is the same kernel with the missing step added. "Not observed" would be no evidence, not a pass.

The A100 run was on 2026-12-08 (A100 80GB PCIe, GPU 1 of a100-host, `nvcc` 13.0): [a100.json](a100.json). The GH200 run used the same sources: [gh200.json](gh200.json). P7 had no violation on either device.

Wrong decisions out of the thread-rounds checked. Every control had 0 over the same number. "Split" counts rounds in which two checked threads of one block decided differently.

| Test | Rule | Missing in the hazard form | A100 wrong | A100 split rounds | GH200 wrong | GH200 split rounds |
|---|---|---|---|---|---|---|
| `SAME_ROLE` | vote read: no barrier since the store, same role | `bar.sync` | 76,394,080 of 221,184,000 | 1,111,018 | 90,568,672 of 270,336,000 | 1,323,414 |
| `OTHER_ROLE` | vote read: no barrier since the store, other role | `bar.sync` | 110,592,000 of 110,592,000 | 0 | 135,168,000 of 135,168,000 | 0 |
| `WRONG_BAR` | vote read: the barrier did not include the reader | the reader in the `bar.sync` | 110,591,904 of 110,592,000 | 3 | 135,168,000 of 135,168,000 | 0 |
| `OVERWRITE` | vote store: earlier readers not done | `bar.sync` before the next vote | 58,247,616 of 110,592,000 | 614,362 | 70,637,408 of 135,168,000 | 749,671 |
| `STALE` | vote read: the bank holds another evaluation | this evaluation's vote | 110,592,000 of 110,592,000 | 0 | 135,168,000 of 135,168,000 | 0 |
| `PARTIAL` | vote read: fewer words than voting warps | the fourth word | 110,557,952 of 221,184,000 | 0 | 135,117,696 of 270,336,000 | 0 |
| `BARE_VOTE` | validator: a branch on a bare `vote.sync` result | the flag words and the `bar.sync` | 83,046,912 of 221,184,000 | 865,072 | 101,452,896 of 270,336,000 | 1,056,801 |
| `P7_VOTE` | P7: every lane gets the conjunction of the 32 predicates | (runs `vote.sync any`, to show that the check detects a wrong vote) | 158,390,592 of 221,184,000 | not counted | 193,617,344 of 270,336,000 | not counted |

No test: a vote by one elected thread (waits for the other 31 lanes: hangs the GPU), and other actions on a flag bank (the data races of the epoch-bridge litmus).

The im2col loads are tested separately in [tma_im2col](../tma_im2col/README.md), which checks their byte totals for rank 4 and 5 on GH200.

```bash
nvcc -cubin -arch=sm_80 -std=c++17 litmus.cu -o litmus.cubin    # sm_90a on GH200
python run.py litmus.cubin GPU_LOCK_FILE out.json               # "-" for no lock; needs torch
```
