# KernelBench L2 #32: TF32 Conv2d, scale, minimum over the channels

This package tracks [#485](https://github.com/ut-infraai/kcert/issues/485) (class A1) in the [KernelBench Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479). It applies the #483 transport lemmas to a reduction after a TF32 stage.

- Pinned model ([`32_Conv2d_Scaling_Min.py`](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/32_Conv2d_Scaling_Min.py), SHA-256 in the survey table): `torch.min(conv(x) * 2.0, dim=1, keepdim=True)[0]`.
- `nn.Conv2d(64, 128, 3)` with its default bias `b0`, on a `torch.rand` input `[64, 64, 256, 256]`. The output is `[64, 1, 254, 254]`.
- The evaluator compares with `torch.allclose(atol = rtol = 1e-4)` against eager under the PyTorch defaults, where the eager convolution is cuDNN TF32. An exact FP32 convolution **fails** that check (seed 42: 549,776 violations, up to 3.65× the tolerance; `kernelbench_l2_common/tf32_probe.py`), so the convolution must be TF32.

**Status: win, certified to a proved bound (76× the tolerance).**

| Seed | KDSL | Eager | `torch.compile` | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance (vs exact) |
|---|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 9.435 | 14.967 | 10.480 | 1.111 | 0 violations (max diff 3.8e-6) | 76.3 | 3.63 |
| 20261154 | 9.480 | 14.977 | 10.500 | 1.108 | 0 violations (max diff 3.8e-6) | 76.2 | 3.52 |

These are device-event medians in ms, from 3 rounds × 20 interleaved repetitions in one fresh process per seed (A100 80GB PCIe, physical GPU 1). Warmed `torch.compile(fullgraph=True)` is the faster baseline, and its output passes `allclose` against eager. Stage medians: transpose 1.36, weight gather 0.01, TF32 conv 6.74–6.76, channel minimum 1.37.

## Source pipeline

[workload.py](workload.py) builds one checked mixed `SourcePipeline` of four stages over a shared caller. The first three are the #470 / #482 stages, unchanged:

| Stage | Policy | Source | Registered schedule |
|---|---|---|---|
| 0 | exact | NCHW → NHWC transpose | `contraction.ordered_fp32_conv` transpose launch `[128, GRID]` |
| W | exact | KRSC weight gather | `loop.parallelize` |
| 1 | `a100-tf32-mma/v1`, v2 value premises | bias-free NHWC convolution into the CONV workspace | `contraction.tf32_mma [216]` (row-run TF32 kernel) |
| 2 | exact | for image `b` and pixel `p`: the ordered minimum over `k = 0..127` of `(CONV[(b·128 + k)·P + p] + b0[k]) · 2` | `loop.map_output_folds_tiled [64, 256, 253]`, static launch |

- Stage 2 uses torch.min's fold (L1 #60): it starts from +inf, keeps the accumulator when `acc <= v`, and keeps a NaN accumulator. All its operations are strict nearest-even FP32.
- The mixed pipeline admits only bias-free TF32 stages, so `b0` is added in stage 2.
- The pipeline's caller check also refuses every caller whose stage-1 row count is not 128 × the stage-2 image count. The harness checks this refusal on the resident caller.
- **Shared changes.** None: no compiler, pass or printer file changed.

## Numerical policy and certificate

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_32/ChainPolicy.v) reuses the #482 stage lemmas ([kernelbench_l2_conv_epilogue/ChainPolicy.v](../../../../src/policies/kernelbench_l2_conv_epilogue/ChainPolicy.v)):

- `l2_conv32_channel_error`: each channel word `s_k = fl(fl(c_k + b0_k) · 2)` is within `2 (E0_k + u|c_k + b0_k|) + u|2 a_k| + 2^-150` of `(conv_k + b0_k) · 2`. The steps are:
  - `tg_published_exact`, the TF32 envelope `E0 = tg_exact_factor(576) · Σ|w||x| + 2^-60`, with factor ≤ 1.132e-3;
  - `policy_transport_add_word`;
  - `policy_transport_scale`.
- `l2_conv32_chain_error`: the word minimum fold (`l2_min_fold_word`, the source's select fold on finite words) carries any common envelope of its 128 operands (`policy_transport_min_fold`). So the output is within the largest channel envelope of the exact `min_k 2 (conv_k + b0_k)`.
- The premises are the stage relation, the v2 value premise and the no-overflow premise `|.| ≤ 2^127` on each operation. There is no hardware hypothesis beyond stage 1's relation.
- As for #1 and #31, the link between stage 2's source and these word functions is checked bitwise on every output. It is not proved from the source text.

experiment.py evaluates the bound on every output in FP64 from the computed words. The exact chain uses the FP64 convolution of the caller words, plus a `1e-12 Σ|w||x|` slack for its rounding.
- The bound reaches 76× the evaluator's tolerance `1e-4 + 1e-4|exact|`. That is the "proved bound" multiple in the label.
- The deterministic bound cannot certify `1e-4`: TF32 rounding of the operands alone gives `2^-10 Σ|w||x|`.
- The measured error against the exact chain is at most 0.06 of the bound (3.5–3.6× the tolerance). The TF32 eager reference has errors of the same size, and against eager the outputs differ by at most 3.8e-6.

## Checks

At the original shape, each seed runs in a fresh process with:
- public intake of the four unchanged sources, the registered schedules (with the row-run and tiled-transpose kernels checked) and a fresh-process replay of every stage and of the pipeline;
- receipt-bound cubins;
- the pipeline checker on the actual resident caller at 64, 1 and 0 images, and the refusal of an inconsistent image count.

After every launch from poisoned workspaces and output, it checks:
- the NHWC and KRSC workspaces are bitwise the transposed input and the laid-out weight, and inside stage 1's premise;
- every CONV word is within `tg_output_budget` of stage 1's TF32 source chain. The worst ratio is 0.008;
- every output word is bitwise the channel minimum of the CONV words (an independent device mirror);
- the pinned `allclose` against eager holds;
- every input, weight, bias, inactive-output, inactive-CONV and 4096-byte guard byte is unchanged.

small.py runs these smaller checks:
- **Stage 2 alone,** on two small geometries:
  - intake, the schedule and fresh-session replay;
  - modeled candidate and original-source callers against a NumPy FP32 oracle, over uniform, special (signed zeros, subnormals, `±FLT_MAX`, infinities, NaN) and random-bit families, at 0, 1 and all images;
  - `--native`: the same callers on the A100 at pointer residues 0 and 4 with 4096-byte guards.

  Evidence: evidence/small-native-stage2.json.
- **The four-stage pipeline** on one image of 8 × 16 pixels, 16 → 128 channels:
  - the checker accepts the caller and refuses an inconsistent image count;
  - the modeled composed source run equals the integer-rational TF32 source-chain oracle followed by the NumPy minimum, at 0 and 1 image;
  - the record replays.
- **Sanitizers.** compute-sanitizer memcheck, racecheck and synccheck (`--launch-timeout 0`) report 0 errors on the stage-2 native cases (evidence/sanitizer-stage2.txt). The other three kernels are the #470 kernels, sanitized there.

Evidence of the original-shape runs (timing samples, checks, certificate, construction digests) is in `evidence/original-seed{20261026,20261154}.json.gz`.

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python -I -B \
  bench/problems/kernelbench_l2_32/experiment.py --upstream UPSTREAM_DIR --seed 20261026 --rounds 3 --output OUT
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_l2_32/small.py --native --output OUT/small
```
