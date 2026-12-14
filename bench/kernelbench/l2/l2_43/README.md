# KernelBench L2 #43: Conv3d, MaxPool3d, LogSumExp, ReLU

Part of [#498](https://github.com/ut-infraai/kcert/issues/498) (Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479)).
The channel-logsumexp stage, the proved bounds and the batch's results are in
[kernelbench_l2_lse_conv](../l2_lse_conv/README.md).

**Status: parity with the premised narrow schedule (1.054 / 1.044× in device events,
0.970 / 0.969× in CUDA-graph scope); certified to a proved bound (18.9× the tolerance).** The proved bound `l2l43_chain_error` is at most 18.9×
the tolerance (median 17.4×); the measured error against the FP64 Model is 0.11× the tolerance.

## Guard-free narrow follow-up

`spec(premised=True)` (`experiment.py --premised`) adds finite-magnitude value
premises to the convolution's input and weight views: every word is finite
with magnitude below 2^56. The runner checks those views before the first
launch. The registered narrow request then selects the existing guard-free
convolution machine with 32-bit arithmetic indices. It keeps the source,
tiles, TF32 rounding, instruction chains and output budget. The new mixed
pipeline case composes the existing guard-discharge equivalence with the
guarded convolution refinement. No new hardware premise or axiom is needed.
The default v1 contract still selects the guarded kernel.

| Seed | KDSL events ms | Compile events ms | Events | KDSL graph ms | Compile graph ms | Graph |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | 4.0223 | 4.2383 | 1.054× | 4.0166 | 3.8953 | 0.970× |
| 20261154 | 4.0371 | 4.2153 | 1.044× | 4.0207 | 3.8979 | 0.969× |

Fresh processes on the A100 80GB PCIe, GPU 1 of h100-host, under the shared timing
lock, two rounds of twenty interleaved samples. Both pinned baselines are
measured in both scopes; compile is faster. Every one of the 134,217,728
convolution words per seed passes its source budget, and all 262,144 outputs
match the independent tail trace and pass pinned eager tolerance. Full,
partial, zero, poisoned graph replay, post-timing, input and guard checks pass.
The unchanged certificate is at most 18.882× tolerance, with measured real
error at most 0.107× tolerance. The kernel still uses 255 registers, no stack
and 42,164 bytes of shared memory. Convolution stage medians are 3.68–3.70 ms.
Sealed evidence.

The 128-slot tile prototype preserved all convolution words but slowed the
pipeline from 3.905 to 4.844 ms; it was not promoted. The guard-free prototype
preserved every word and improved the pipeline by about 3.8%. The full
registered confirmations above determine the current label.

Reproduce with the pinned compiler and upstream source directory:

```sh
python bench/problems/kernelbench_l2_43/experiment.py --premised \
  --upstream "$pinned_level2" --output "$results" --seed "$seed" --graph-timing
python bench/problems/kernelbench_l2_43/run.py --premised --output "$modeled"
python bench/problems/kernelbench_l2_43/small_premised.py --output "$native"
```

## Earlier guarded 32-bit index convolution and fused pool (#544)

The convolution now requests `contraction.tf32_window_narrow [216]`
([forms/tf32_window_narrow](../../../../src/forms/tf32_window_narrow/README.md)): the same plan, tiles, guard and machine
as `contraction.tf32_mma`, with 32-bit arithmetic indices. The kernel had 255 registers and a 200-byte stack (7.4 M
local loads per call under `ncu`); it now has no stack and takes 7–8% less time in development screens. The max pool
is folded into the logsumexp (`poolse`, `kernelbench_l2_lse_conv.stages.pool_lse`, `loop.unroll_hint 64` on both
folds, block 128): each position reads its 512 `y` words once, 0.35–0.42 ms against 0.40 + 0.10 ms for the separate
stages. Every `out` word equals the unfused stages' word. The earlier forms remain available
(`spec(narrow=False, fused=False)`; `experiment.py --wide --unfused`). The development work is in
study/compiler_requests/tf32-window-narrow.

Confirmation on a quiet host (1-minute load average 6.0–6.9 at the start of each run, no other compute process on
GPU 1):

| Seed | Load (1 min) | KDSL ms | Eager ms | Compile ms | Events | Graph: KDSL / compile ms | Graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 20261026 | 6.91 | 4.1748 | 4.5399 | 4.1047 | 0.983 | 4.1595 / 3.9025 | 0.938 | 18.88 | 0.107 |
| 20261154 | 6.04 | 4.2240 | 4.5870 | 4.1236 | 0.976 | 4.2010 / 3.9311 | 0.936 | 18.88 | 0.106 |

Complete original-shape checks, one fresh process per seed, GPU 1 under the timing lock, two rounds of twenty
interleaved samples; the faster baseline (compile) is chosen per scope. Every `y` word is within `tg_output_budget`
of its TF32 source chain (worst 0.005 of the limit) and every `out` word is bitwise equal to the FP32 trace, at full,
partial and zero activity, with inactive words, inputs, guards, poisoned graph replay, the output after timing and
the certificate checked; 0 `allclose` violations against pinned eager (max difference 9.5e-7). Stage medians: conv
3.83–3.88 ms, poolse 0.36 ms.

Earlier runs of the same pipeline on a shared host (CPU load average 17–64) measured 1.004 / 1.078× in events and
0.941 / 0.947× in graph scope. The load inflated compile's device-event time (4.22 and 4.47 ms) much more than its
graph time, so those event ratios overstate the result; the quiet runs above are the confirmation. The narrow,
unfused form measured 0.984 / 1.053× in events and 0.913 / 0.919× in graph scope on the shared host. All records,
with their load averages: evidence/narrow-544. Sanitizers at 2 batches, full, partial and zero activity: 0 errors and
0 hazards (sanitizer).

**Ceiling.** Graph parity needs 4.11 / 4.14 ms, 0.05–0.06 ms less (events parity holds: 0.983 / 0.976×). The
`poolse` stage is at the time to read `y` once (537 MB), and grid 215, 288, 324 and 432 are no faster than 216. The
convolution is 92% of the pipeline: after the spill is gone it is still at its occupancy limit (255 registers for
128 FP32 accumulators and 42 KiB of shared memory: 2 blocks per SM, 12.5% occupancy) with the tensor pipe 45% active,
against cuDNN's ~2.5 ms kernel inside compile. Rounding the staged input words in place instead of in registers is
slower (3.77 against 3.60 ms). Closing the remaining gap needs a different convolution tile (fewer accumulators per
thread) or a pooled convolution epilogue, which change the machine and are outside #544.

The earlier confirmations, before #544 (64-bit index kernel, separate pool and lse stages, device events only):

**Model.** The pinned `43_Conv3d_Max_LogSumExp_ReLU.py` (SHA-256 `e274319f222a8938…`) computes
`relu(logsumexp(MaxPool3d(2)(Conv3d(32, 64, 3, padding 1)(x)), dim=1))` on `torch.rand` `[4, 32, 32, 128, 128]`.
The output is `[4, 1, 16, 64, 64]`. The eager convolution is TF32 (cuDNN), 232 GFLOP.

| Seed | KDSL | eager | compile | KDSL / faster | allclose vs eager | Proved bound / tolerance (max; median) | Measured error / tolerance |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 4.682 | 4.599 | 4.189 | 0.895 | 0 violations (max diff 9.5e-7) | 18.9; 17.4 | 0.11 |
| 20261154 | 4.650 | 4.576 | 4.194 | 0.902 | 0 violations (max diff 9.5e-7) | 18.9; 17.4 | 0.11 |

Device-event medians in ms, 2 rounds × 20 interleaved samples, one fresh process per seed. Stage medians: conv 4.19–4.22,
pool 0.40, lse 0.11.

- **Why below.** The TF32 direct convolution (`contraction.tf32_mma`) takes 4.2 ms, against about 2.85 ms for cuDNN's
  TF32 kernel inside compile's 4.19 ms. A grid sweep (108, 216, 432, 864, 1728, 16384; one seed, `--skip-checks`,
  evidence/) moves it by at most 3% (1728: 4.09 ms). An exact FP32 convolution would take about 20 ms.
  The 3D padded window keeps the operand guard and exact fallback of the v1 contract (as #79); the guard-free NHWC
  row-run plan of #470 is 2D only. Closing the gap needs a faster TF32 3D convolution plan, a compiler change outside
  this issue.
- **Bound.** The TF32 stage's own budget `tg_exact_factor(864) Σ|w||x|` (factor 1.2e-3) dominates: the max pool and
  the logsumexp carry it unchanged.

## Pipeline

The earlier form (`spec(narrow=False, fused=False)`); since #544 the default replaces `contraction.tf32_mma` with
`contraction.tf32_window_narrow` and the `pool` and `lse` stages with the single `poolse` stage described above.

One checked mixed `SourcePipeline` of three registered stages ([workload.py](workload.py)):

| Stage | Policy | Source | Schedule |
|---|---|---|---|
| `conv` | `a100-tf32-mma/v1` | the bias-free TF32 direct Conv3d with padding 1, 864 terms (`kernelbench_l2_norm_chain.workload.tf32_stage`) | `contraction.tf32_mma [216]` |
| `pool` | exact | per row and pooled position: PyTorch's max over the 2×2×2 window (from −inf, NaN kept) of `y + conv_bias[c]` | `loop.unroll_hint 8`, `loop.map_output_folds_tiled [256, 256, 256]` static |
| `lse` | exact | per batch and pooled position: the channel logsumexp of the 64 pooled words, then relu | `loop.map_output_folds_tiled [4, 256, 256]` static |

## Checks

- **Original shape** (experiment.py): construction, fresh replay and receipt-bound build; on GPU 1
  at full, partial (65 conv rows, one batch) and zero activity, every `y` word within `tg_output_budget` of its
  declared TF32 source chain (worst 0.005 of the limit) and identical across runs, every pooled and output word
  bitwise equal to the torch FP32 trace on the published `y` words, inactive words, inputs, parameters and guards
  unchanged, the pinned `allclose` against eager; the certificate; the same checks after timing.
- **Small modeled checks** (run.py): admission at the original shape; at `[2, 2, 4, 6, 6]` with 8 output
  channels, the exact stages over three value families at full and zero activity (candidate equals ordered sources
  and the trace), and the mixed pipeline (every TF32 FMA modeled) against the integer-rational TF32 source-chain
  oracle plus the trace; fresh replay.
- **Sanitizers**: 0 errors and 0 hazards (`evidence/sanitizer.json`).

Evidence: evidence/.
