# KernelBench L2 conv chains with a channel logsumexp: #58, #42, #92, #43 (#498)

Part of [#498](https://github.com/ut-infraai/kcert/issues/498) in the [Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479).
The survey (#477) puts these four convolution chains in class D: a logsumexp over
the channels after (or around) an approximate stage needs the softmax/logsumexp lemmas of #489
([PolicySoftmax.v](../../../../src/spec/numerics/PolicySoftmax.v), [PolicySoftmaxWords.v](../../../../src/spec/numerics/PolicySoftmaxWords.v)),
with the transport and activation lemmas of #483 and, for #92, the normalization lemmas of #490.

The pinned files (KernelBench `423217d9`, SHA-256 in upstream_sha256.txt)
are not committed; `kernelbench_l2_common.upstream` loads them.

## Results

| L2 | Chain | KDSL | eager | compile | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance | Label |
|---|---|---:|---:|---:|---:|---|---:|---:|---|
| [58](../l2_58/README.md) | ConvT3d s2 → logsumexp(C) → x·σ(x+3)/6 → −b → clamp | 2.434 / 2.433 | 24.21 / 24.20 | 18.77 / 18.75 | **7.71 / 7.71** | 0 violations | 0.034 | 0.0011 | **win**, certified to the evaluator's tolerance |
| [42](../l2_42/README.md) | ConvT2d → global mean → +b → logsumexp(C) → sum → ×10 | 0.736 / 0.736 | 14.69 / 14.75 | 10.56 / 10.62 | **14.35 / 14.42** | 0 violations | 0.742 | 0.0011 | **win**, certified to the evaluator's tolerance (through the proved mean identity) |
| [92](../l2_92/README.md) | Conv2d → GroupNorm → tanh → hardswish → +conv → logsumexp(C) | 3.031 / 3.028 | 8.782 / 8.800 | 3.065 / 3.090 | 1.011 / 1.020 (graph 0.914 / 0.914) | 0 violations | 0.708 | 0.0016 | below in graph scope; certified to the evaluator's tolerance |
| [43](../l2_43/README.md) | Conv3d (TF32) → MaxPool3d → logsumexp(C) → relu | 4.175 / 4.224 | 4.540 / 4.587 | 4.105 / 4.124 | 0.983 / 0.976 (graph 0.938 / 0.936) | 0 violations | 18.9 | 0.11 | below, up from 0.895 / 0.902× (#544, quiet host); certified to a proved bound (19× the tolerance) |

Device-event medians in ms for seeds 20261026 / 20261154, 2 rounds × 20 interleaved samples after 5 warm-ups, one fresh
process per problem and seed (A100 80GB PCIe, physical GPU 1, under `/tmp/kcert-gpu.lock`). "Faster" is the
faster of eager and warmed `torch.compile(fullgraph=True)`: compile on all four, and compile passes `allclose`
against eager on all four. The bound and the measured error are the largest ratios over all outputs to the
evaluator's tolerance `1e-4 + 1e-4 |exact|`, with `exact` the pinned Model evaluated in FP64 on the caller's words.

- **#58.** The exact phase-form transposed convolution of #50/#96 (1.63 ms) and one logsumexp stage that reads its
  1 GB output once (0.83 ms). The eager convolution is a slow FP32 cuDNN path (3 input channels).
- **#42.** The pipeline never evaluates the 618 GFLOP transposed convolution: its global mean is, in the reals,
  `conv_bias + (1/514²) Σ_ic (Σ_taps W) (Σ_{h,w} x)` (stride 1, no padding). The identity is proved in Rocq
  (`l2l42_mean_identity`) and checked numerically against the direct FP64 transposed convolution (within 7e-15).
  The time is one read of the 1 GiB input.
- **#43.** Below: the TF32 direct 3D convolution plan takes 4.2 ms against about 2.85 ms for cuDNN (see its README).
- **#92.** The exact FP32 convolution (1.50 ms) is half of compile's whole time (compile runs it in TF32). The row is
  #532's hinted logsumexp (`loop.unroll_hint 64` on both folds; 0.37 ms instead of 0.62 ms). Compile's CUDA graph
  is 2.75 ms, so the graph-scope ratio is 0.914 (see its README).

## The logsumexp stage

`kernelbench_l2_common.reductions.channel_lse` (shared, additive): for row `r` and position `s` over the strided
channel axis, with `v_c` the prologue of `input[(r C + c) P + s]`,
- the ordered max `m` (from −inf, a larger value or a NaN replaces it, L1 #365);
- the ordered FP32 sum `S` from +0 of `exp(v_c − m)` (declared `fp32-exp-approx/v1`), recomputing `v_c`;
- `e = log(S) + m` (declared `fp32-log-approx/v1`), then the epilogue.

Its operands are per-channel views, per-group views (GroupNorm statistics) and one-word views. It maps with
`loop.map_output_folds_tiled` (static launch). This is the computed row form of PolicySoftmaxWords.v with one packet.

## The proofs ([ChainPolicy.v](../../../../src/policies/kernelbench_l2_lse_conv/ChainPolicy.v))

| Theorem | Statement |
|---|---|
| `l2l_lse_error` | if every channel word is within `D` of `vstar c`, then `|e − lse vstar| <= D + policy_lse_own R ((1+u)^n − 1) n + u |L + m|` (`policy_lse_computed`, `policy_lse_perturbation`; the one-fold sum by `policy_transport_sum`) |
| `l2l_lse_linear` | the same for channel words that are biased fma chains (`l2_linear`, a convolution word plus its bias) |
| `l2l58_epilogue_error`, `l2l58_chain_error` | #58: `+3`, the stable sigmoid (`l2_sigmoid_transport`), the product, `/6`, `−bias`, the clamp |
| `l2l42_tap_sum`, `l2l42_mean_identity`, `l2l42_exact_model` | #42: the global mean of a stride-1 unpadded transposed convolution, for any channel count, plane size and kernel |
| `l2l42_v_error`, `l2l42_chain_error` | #42: the plane sums (`policy_add_fold2_error`), the tap sums, the products, their sum over `ic`, `/ 514²`, the biases, the logsumexp, `×10` |
| `l2l_relu_word_real`, `l2l_hardswish_transport`, `l2l_tanh_transport` | relu, PyTorch's hardswish `x · clamp(x+3, 0, 6) / 6`, and the stable tanh of #485 (Lipschitz 1) on words |
| `l2l43_lse_error`, `l2l43_chain_error` | #43: the TF32 stage (`l2n_conv_stage`, `tg_published_exact` of #486), `+ conv_bias`, the 2×2×2 max (`policy_transport_max_fold`), the logsumexp, relu |
| `l2l92_element_error`, `l2l92_chain_error` | #92: the fma-chain conv, `+ conv_bias`, the GroupNorm budget stage (`policy_norm_budget_stage` over contiguous slices), `·gamma`, `+beta`, tanh, hardswish, the residual add (`policy_transport_add`), the logsumexp |

All 84 declarations use only the four reviewed real-number foundations and are registered in the
floating-foundation audit ([ci/floating_foundation_policy.json](../../../../ci/floating_foundation_policy.json),
[test/check_floating_assumptions.v](../../../../test/check_floating_assumptions.v)); no hardware hypothesis is added (the
TF32 device premise enters only through #43's stage relation, as for #79). As for #441, #483 and #489, that the
stage sources compute these word functions is checked bitwise at every original-shape output, not proved from the
source text. The premises (finite words, the maximum words, the range `R = 64`, `|a| <= 2^60` before tanh, the
nonnegative variance word, no overflow) are checked by the certificates at every output.

**The certificates** (certificate.py and each problem's `experiment.py`) evaluate the bounds in FP64
on the device from the computed words (bitwise equal to the KDSL words), with the constants of ChainPolicy.v and
PolicySoftmaxWords.v rounded up once and every FP64 sum or product rounded up by `1 + 2^-40`. #92's normalization
budget is the `l2n79_budget` evaluation of #486 (`kernelbench_l2_norm_chain/certify484.group_budget`, 256 rounded
additions on a path) and its carry `policy_norm_carry`. Every output lies within its bound.

## Shared changes (bench only, additive)

- `kernelbench_l2_common/reductions.py`: `channel_lse`.
- `kernelbench_l2_common/sources.py`: three `_apply` operations: `save` (keep the current value as an operand),
  `relu` and `hardswish`. Every existing source is byte-identical.
- This directory: [stages.py](stages.py) (`flat_map`, `dot_fold`), [trace.py](trace.py) (the torch FP32 traces of the
  `_apply` operations and of `channel_lse`), certificate.py, [ChainPolicy.v](../../../../src/policies/kernelbench_l2_lse_conv/ChainPolicy.v).
- No compiler, pass, printer or shared proof file changed.

## Checks

For each problem (details in its README):
- **Original shape**, one fresh process per seed (`kernelbench_l2_common/experiment.py`): public intake, the
  registered schedules, fresh-process replay of the pipeline and of every stage emission, a receipt-bound build;
  then on GPU 1 from poisoned workspace and output, at full, partial and zero activity, every word of every checked
  allocation against its independent oracle (bitwise; #43's TF32 words within `tg_output_budget` of their source
  chain), inactive words, inputs, parameters and 4096-byte guards unchanged, the pinned `allclose` against eager, the
  certificate, and the same checks after timing.
- **Small modeled checks** (each `run.py`, CPU): original-shape admission and pipeline checks; small shapes with the
  same stage forms and three value families; the candidate pipeline equals the ordered original sources and the
  independent oracles; fresh replay.
- **Sanitizers** (`kernelbench_l2_common/sanitize.py`): compute-sanitizer memcheck, racecheck and synccheck
  (`--launch-timeout 0`) at the original shapes with 2 batches, full, partial and zero activity.
- **CPU tests**: [test/local/test_l2_lse_conv_packages.py](../../../../test/local/test_l2_lse_conv_packages.py).

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
CUDA_VISIBLE_DEVICES= PYTHONPATH=. $PY -B bench/problems/kernelbench_l2_58/run.py --output OUT/58-checks
cd EMPTY_DIR && CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_58/experiment.py \
  --upstream UPSTREAM --output OUT/58 --seed 20261026
python3 KDV/bench/problems/kernelbench_l2_common/collect.py --out OUT --problems 58,42,92,43
```

## Independent review (November 3)

Both original-shape seeds were rerun for all four pipelines. Every run passes the complete stage traces,
eager allclose, certificate, guards, input preservation and post-timing checks. #42 and #58 remain wins;
#43 and #92 remain below the faster baseline in these confirmation runs.

| L2 | Seed | KDSL ms | eager ms | compile ms | speedup vs faster |
|---|---|---:|---:|---:|---:|
| 58 | 20261026 | 2.4279 | 24.1792 | 18.7305 | 7.715× |
| 58 | 20261154 | 2.4233 | 24.1567 | 18.6563 | 7.699× |
| 42 | 20261026 | 0.7270 | 14.6176 | 10.4520 | 14.376× |
| 42 | 20261154 | 0.7332 | 14.6862 | 10.5047 | 14.328× |
| 92 | 20261026 | 3.3321 | 8.7644 | 3.0203 | 0.906× |
| 92 | 20261154 | 3.3357 | 8.7700 | 2.9466 | 0.883× |
| 43 | 20261026 | 4.6044 | 4.5020 | 4.1416 | 0.899× |
| 43 | 20261154 | 4.6679 | 4.5455 | 4.1400 | 0.887× |

The hash-bound confirmation records include construction, fresh replay,
full/partial/zero activities, certificates and timing samples.

The #92 partial case now executes one whole batch through every stage, with one additional convolution row
when capacity permits. Previously it executed convolution rows but set every downstream stage to zero. Its
modeled runner now checks uniform, large-offset and special inputs at full, partial and zero activity (nine
complete comparisons against the original sources), with fresh replay. Fresh memcheck, racecheck and synccheck
runs cover the corrected full/partial/zero callers and retain their raw logs in
#92’s evidence.

Performance follow-up also tested LSE unroll factors 8/16 and six alternative FP32 convolution tiles on #92,
and persistent grids 215/323/431 with LSE unrolling on #43. None established a complete-operator win. Four tile
requests were refused with `unproved-premise`; no admission check was bypassed. The accepted #92 alternatives
ran around 3.34–3.51 ms, against the confirmed 3.33 ms default. The
orientation records retain the settings, measurements and refusals;
those runs deliberately skip correctness checks and do not replace the fully checked default results.

## Final verification (November 3)

This branch passes an isolated `make proof -j16` and **uncached**
`python3 ci/check_assumptions.py --full`: 2677 numerical declarations have exactly their reviewed
dependency sets, the strict and division audits are closed, and the hardware audit passes. All 36 local
L2 tests pass, along with layer, admitted-proof and extraction checks. The protected manifest and frozen
snapshot are refreshed and verified. The hash-bound gate records
retain the proof build, full audit and numerical/hardware reports.
