# KernelBench L2 #92: Conv2d, GroupNorm, Tanh, HardSwish, ResidualAdd, LogSumExp

Part of [#498](https://github.com/ut-infraai/kcert/issues/498) (Level 2 tracker [#479](https://github.com/ut-infraai/kcert/issues/479)).
The channel-logsumexp stage, the proved bounds and the batch's results are in
[kernelbench_l2_lse_conv](../l2_lse_conv/README.md).

**Status: the `--tf32` variant wins on both original seeds: 1.163–1.175× in device events and
1.037–1.038× in CUDA graphs; certified to a proved bound (128× the tolerance).** Every output passes the
pinned eager evaluator. The measured error against the real Model is at most 0.235× tolerance.

## Guarded TF32 convolution follow-up

`experiment.py --tf32` replaces the strict convolution with the existing guarded `contraction.tf32_mma [216]`.
The six later sources, their operation order and their schedules are identical to the strict pipeline.
The default strict variant retains its narrower certification to evaluator tolerance and its 0.914× graph result.

| Seed | Events: KDSL / compile ms | Events | Graph: KDSL / compile ms | Graph | Bound / tolerance | Real error / tolerance |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | 2.6711 / 3.1396 | 1.175× | 2.6593 / 2.7587 | 1.037× | 127.52 | 0.2341 |
| 20261154 | 2.6726 / 3.1078 | 1.163× | 2.6516 / 2.7525 | 1.038× | 119.96 | 0.2190 |

These confirmations used physical GPU 1 of **h100-host**, an NVIDIA A100 80GB PCIe
(`GPU-REDACTED`), PyTorch 2.11.0+cu128 and cuDNN 9.19. They are fresh processes,
one per seed, under the common exclusive timing lock, with two rounds of twenty interleaved samples in each
scope. The host was shared with CPU proof audits; event compile times vary with host load. An earlier development
screen of the same emissions measured 1.082–1.084× events and 1.035–1.037× graphs. The full pipeline, including
layout, statistics and every activation, is timed. Convolution takes 1.15 ms, against 1.50 ms for the strict path.

Every one of the 130,056,192 convolution words per seed meets its independent declared TF32 source budget.
All subsequent stage words match the independent FP32 traces. Full, partial, zero, poisoned graph replay and
post-timing checks pass, including all inputs, parameters, guards and inactive words. Every final output passes
pinned eager tolerance; the maximum absolute differences are 1.26e-4 and 1.19e-4.

[Tf32Policy.v](../../../../src/policies/kernelbench_l2_92/Tf32Policy.v), `l2l92_tf32_chain_error`, composes `l2n_conv_stage` and the existing
`l2l92_element_error` and logsumexp theorem. The input envelope is `tg_exact_factor(72) * sum|x*w| + 2^-60`,
carried through the bias, GroupNorm perturbation, affine map, tanh, HardSwish, residual and logsumexp. The certificate
checks finite small TF32 inputs and the existing normalization, row-maximum, range and overflow premises at every
original output. Its wider worst-case bound is reported separately from the observed eager and real-Model errors.
The theorem uses exactly the same four mathematical foundations as the original chain; it adds no axiom or
hardware hypothesis.

small_tf32.py passes 15 exact-tail modeled callers and three complete mixed original-source
callers. Its 15 native callers pass in plain, memcheck, racecheck and synccheck modes, including TF32 ties,
signed zeros, subnormals, large finite words and guard fallback. Each mode checks 1,600 guarded and 400 fallback
convolution words with exact integer budgets, then every downstream word, input, guard and inactive region.
The sanitizers report zero errors or hazards.

Summary, manifest and
raw records retain the exact compiler identities, native emissions,
fresh replays, receipts, complete checks and raw timing samples.

Run the original confirmation with the pinned upstream directory and the intended A100 UUID:

```sh
export CUDA_VISIBLE_DEVICES=1
export KCERT_BENCH_DEVICE=cuda-uuid:redacted
python -I -B bench/problems/kernelbench_l2_92/experiment.py --tf32 --seed 20261026 \
  --graph-timing --upstream "$models" --output "$results"
python -I -B bench/problems/kernelbench_l2_92/small_tf32.py --output "$modeled"
python -I -B bench/problems/kernelbench_l2_92/small_tf32.py --native --output "$native"
```

Repeat the first command for seed 20261154. For each sanitizer, add `--native --reuse-native "$native"`
to the compact command under compute-sanitizer. The `--tf32-grid` option defaults to 216.

## Strict FP32 records

The strict variant is below in graph scope (0.914× compile on both seeds), at or above 1.0× in device events
(1.011 / 1.020×), and certified to the evaluator's tolerance. Before #532 it was 0.906 / 0.883× in events in the final November 3 review
(`review-20261103.json`). The proved bound `l2l92_chain_error` is at most 0.71× the
tolerance (median 0.35×); the measured error against the FP64 Model is 0.0016× the tolerance.

## Register-resident logsumexp (#532)

The `lse` stage now carries `loop.unroll_hint 64` on its maximum and sum folds (the workload default,
`lse_unroll=64`, with `lse_block=128`). The pinned LLVM pipeline unrolls both 64-trip folds completely and merges
their loads, so each position reads its 64 `r` words once and keeps them in registers. The PTX has 64 global loads
per thread and no loop branch (80 registers, no local memory), against two 64-word passes before
(load inspection). The stage source and every word are unchanged.
The stage takes 0.367–0.371 ms instead of 0.62 ms. That is about the time to read `r` once (520 MB).

| Seed | KDSL ms | Eager ms | Compile ms | Events | Graph: KDSL / compile ms | Graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 20261026 | 3.0310 | 8.7818 | 3.0653 | 1.011 | 3.0111 / 2.7525 | 0.914 | 0.7075 | 0.001612 |
| 20261154 | 3.0280 | 8.8003 | 3.0899 | 1.020 | 3.0177 / 2.7592 | 0.914 | 0.6714 | 0.001629 |

This is the first graph-scope run for #92 (GPU 1 under the timing lock; shared host, CPU load average 18–29). Both are complete original-shape checks: every word of `y`, the
statistics, `r` and `out` is bitwise equal to its oracle at full, partial and zero activity, with inactive words,
inputs, guards, poisoned graph replay, the output after timing and the certificate checked. Every output passes
`allclose(1e-4, 1e-4)` against pinned eager (max difference 9.5e-7). Stage medians are conv 1.50, shift 0.10,
moments 0.35, combine 0.03, stats 0.03, residual 0.75 and lse 0.37 ms.

**Ceiling.** Compile's CUDA graph takes 2.75–2.76 ms, but the exact FP32 convolution alone takes 1.50 ms (compile
runs it in TF32). The GroupNorm statistics take about 0.5 ms more, and the residual stage, which reads `y` and
writes `r`, is bandwidth-bound at 0.75 ms. The logsumexp is now at its single-read time. Parity in graph scope
(2.90 ms) would need a further 0.11 ms.

The obvious candidate is computing the residual words in registers. With the same hint, the combined form
(`spec(split=False)`) also reads `y` once and evaluates each element's tanh and divisions once (288 loads, 192
divisions per thread), but it takes 1.61–1.86 ms in development screens. The 92-register kernel has too little
occupancy to cover its serialized division and exponential chains, so the split form stays. The screens are in
evidence/rowcache-532/development.json.

**Model.** The pinned `92_Conv2d_GroupNorm_Tanh_HardSwish_ResidualAdd_LogSumExp.py` (SHA-256 `d5732faa8c80a56b…`)
computes `logsumexp(z + hardswish(tanh(GroupNorm(16, 64)(z))), dim=1)` with `z = Conv2d(8, 64, 3)(x)` on `torch.rand`
`[128, 8, 128, 128]`. The output is `[128, 1, 126, 126]`. The eager convolution is FP32 (cuDNN); compile's is TF32, and
compile's output still passes `allclose` against eager here.

The earlier confirmations, before #532 (unhinted logsumexp, `lse_block=256`, device events only):

| Run | Seed | KDSL | eager | compile | KDSL / faster | allclose vs eager | Proved bound / tolerance (max; median) | Measured error / tolerance |
|---|---|---:|---:|---:|---:|---|---:|---:|
| 1 | 20261026 | 3.322 | 8.947 | 3.435 | 1.034 | 0 violations (max diff 9.5e-7) | 0.708; 0.346 | 0.0016 |
| 1 | 20261154 | 3.347 | 8.759 | 3.026 | 0.904 | 0 violations (max diff 9.5e-7) | 0.671; 0.346 | 0.0016 |
| 2 | 20261026 | 3.326 | 8.761 | 2.968 | 0.892 | 0 violations (max diff 9.5e-7) | 0.708; 0.346 | 0.0016 |
| 2 | 20261154 | 3.331 | 8.752 | 3.027 | 0.909 | 0 violations (max diff 9.5e-7) | 0.671; 0.346 | 0.0016 |

Device-event medians in ms, 2 rounds × 20 interleaved samples, one fresh process per run and seed; both runs ran the
complete checks. In run 1, seed 20261026, compile measured 3.44 ms (2.97–3.03 ms in the other three runs) and the
small stages were twice as slow as in every other run, so that run had a busy device; it is not a repeatable win.
Stage medians: conv 1.51–1.52, shift 0.10, moments 0.35, combine 0.03, stats 0.03, residual 0.75–0.76, lse 0.62.

- **Why below (before #532).** The exact FP32 convolution alone (1.51 ms) is half of compile's time; compile runs it in TF32. The
  residual stage reads `y` and writes `r` (1 GB, near bandwidth) and the logsumexp reads `r` again. Folding the
  residual words into the logsumexp's prologue (`spec(split=False)`) evaluates the tanh and the three divisions twice
  per element and takes 2.0 ms instead of 1.38 ms (3.95 ms in all; evidence/). Block and unroll variants of
  the logsumexp moved it by under 3%.

## Pipeline

One exact `SourcePipeline` of seven registered stages ([workload.py](workload.py)). The first five are #85's.

| Stage | Source | Schedule |
|---|---|---|
| `conv` | the strict FP32 direct convolution without its bias | `contraction.ordered_fp32_conv [64, 64, 2, 16, 64, 2, 1]` |
| `shift` | per GroupNorm slice: the mean of the middle row of its 4 channels of `z = y + conv_bias` | narrow, unroll 8, `loop.map_output_folds` |
| `moments`, `combine`, `stats` | the shifted moments over `h`, then the 4 channels, then `w`; `mean = k + m1`, `denom = sqrt(var + eps)` (256 rounded additions on a path) | as #85 |
| `residual` | every element: `a = ((z - mean) / denom) * weight + bias`, `t` the stable tanh (#485), `h = (t * min(max(t + 3, 0), 6)) / 6`, `r = h + z` | `loop.parallelize`, `loop.vectorize [4]` |
| `lse` | per batch and position: the channel logsumexp of the 64 `r` words | `loop.unroll_hint 64` on the max and sum folds, `loop.map_output_folds_tiled [128, 128, 125]` static |

## Checks

- **Original shape** (experiment.py): construction, fresh replay and receipt-bound build; on GPU 1
  at full, partial (65 conv rows) and zero activity, every word of every allocation (`y`, the statistics, `r`, `out`)
  bitwise equal to its oracle (the strict conv chain, then the torch FP32 traces), inactive words, inputs, parameters
  and guards unchanged, the pinned `allclose` against eager; the certificate; the same checks after timing.
- **Small modeled checks** (run.py): admission at the original shape; at `[2, 2, 10, 10]` with 8 output
  channels in 2 groups, three value families, the candidate pipeline equals the ordered sources and the
  integer-rational conv oracle plus the traces; fresh replay.
- **Sanitizers**: 0 errors and 0 hazards (`evidence/sanitizer.json`; the hinted schedule: `evidence/rowcache-532`).

Evidence: evidence/.
