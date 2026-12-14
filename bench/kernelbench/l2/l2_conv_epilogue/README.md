# KernelBench L2 #1 and #31: TF32 Conv2d with an exact epilogue

This package tracks [#482](https://github.com/ut-infraai/kcert/issues/482) in the [KernelBench Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479). It demonstrates the class A1 error-propagation lemmas end to end on two problems:

| L2 | Pinned model | Chain |
|---|---|---|
| #1 | `relu(conv(x)) + bias` | `relu(conv + b0) + b1` |
| #31 | `min(conv(x), 0.5) + bias`, then `* 2.0` | `(min(conv + b0, 0.5) + b1) * 2` |

- Both use `nn.Conv2d(64, 128, 3)` with its default bias `b0`, on a `torch.rand` input `[128, 64, 128, 128]`.
- `b1` is the model's `bias` parameter `[128, 1, 1]`.
- The files are pinned at revision `423217d9`, with SHA-256 values as in survey.
- The evaluator compares with `torch.allclose(atol = rtol = 1e-4)` against eager under the PyTorch defaults (cuDNN TF32 allowed).

**Status: win on both, certified to a proved bound.**

| L2 | Seed | KDSL | Eager | `torch.compile` | KDSL / faster | allclose vs eager | Proved bound / tolerance | Measured error / tolerance (vs exact) | Label |
|---|---|---:|---:|---:|---:|---|---:|---:|---|
| 1 | 20261026 | 5.148 | 8.053 | 5.772 | 1.121 | 0 violations (max diff 2.4e-6) | 78.9 | 5.22 | **win**, certified to a proved bound (80× the tolerance) |
| 1 | 20261154 | 5.155 | 8.103 | 5.819 | 1.129 | 0 violations (max diff 2.3e-6) | 80.1 | 5.12 | |
| 31 | 20261026 | 5.153 | 9.331 | 5.754 | 1.117 | 0 violations (max diff 4.1e-6) | 158.9 | 10.09 | **win**, certified to a proved bound (160× the tolerance) |
| 31 | 20261154 | 5.143 | 9.342 | 5.785 | 1.125 | 0 violations (max diff 3.9e-6) | 159.4 | 9.87 | |

Device-event medians in ms, 3 rounds × 20 interleaved repetitions, one fresh process per problem and seed (A100 80GB PCIe, physical GPU 1). Warmed `torch.compile(fullgraph=True)` is the faster baseline on both, and its output passes `allclose` against eager (0 violations).

The two seeds (`seed + batch` per-batch generators) share no per-batch seed. The Level 1 pair 20261026 / 20261027 shares 127 of 128.

## Source pipeline

[workload.py](workload.py) builds one checked mixed `SourcePipeline` of four stages over a shared caller:

| Stage | Policy | Source | Registered schedule | Alone (ms) |
|---|---|---|---|---:|
| 0 | exact | NCHW → NHWC transpose (#470, [nhwc.py](../../l1/conv/conv_standard/nhwc.py)) | `contraction.ordered_fp32_conv` transpose launch `[128, GRID]` | 0.68 |
| W | exact | KRSC weight gather | `loop.parallelize` | 0.01 |
| 1 | `a100-tf32-mma/v1`, v2 value premises | bias-free NHWC convolution into the CONV workspace | `contraction.tf32_mma [216]` (row-run TF32 kernel) | 3.22–3.24 |
| 2 | exact | the epilogue | `loop.parallelize [GRID, 256]`, `loop.vectorize 4` | 1.26 |

- **Stage 2.** Output `i`, of channel `c = (i / 15876) mod 128`, applies to `CONV[i]`, with strict nearest-even FP32 arithmetic:
  - `add b0[c]`;
  - `relu`, written `cmpf ole x, 0 → select +0 else x` (#1), or `min 0.5`, written `cmpf ole 0.5, x → select 0.5 else x` (#31);
  - `add b1[c]`;
  - for #31, `mul 2.0`.
- **Why `b0` is in the epilogue.** The mixed-pipeline checker admits only bias-free TF32 convolution stages (`tg_producers_checkb`).
- **The count argument.** `loop.parallelize` admits only a constant or caller-scalar loop bound, so stage 2's count is a caller argument. The pipeline's caller check refuses every caller whose count is not `rows * 15876`. The harness checks this refusal on the resident caller.
- **Relations.** The checker reports `bitwise/v1` for stages 0, W and 2, and `tf32-conv-output-budget/v1` for stage 1 under its value premises (`Tf32PipelineStage.tr_mixed_stage_sound`).
- **Shared changes.** No compiler, pass or printer was changed.

## Numerical policy and certificate

The end-to-end bound is proved in [ChainPolicy.v](../../../../src/policies/kernelbench_l2_conv_epilogue/ChainPolicy.v) from the generic lemmas of #482:

1. **Stage 1** ([Tf32ConvExact.v](../../../../src/analyses/numerics/Tf32ConvExact.v), `tg_published_exact`). Every output related to its source chain by `tg_output_budget`, with valid words below `2^56` (the v2 premise), is within `tg_exact_factor(K) · Σ|w||x| + 2^-60` of the exact real convolution. `tg_exact_factor_576 ≤ 1.132e-3`. The factor is dominated by `tf32-rna/v1` of both operands (`2^-10`).
2. **Stage 2.** Each op is a stage of [PolicyTransport.v](../../../../src/spec/numerics/PolicyTransport.v):
   - the bias adds carry `e + u|operand sum|` (`policy_transport_add_word`);
   - ReLU and `min 0.5` carry `e` (`policy_transport_relu`, `policy_transport_min_constant`);
   - `* 2` carries `2e + u|2s| + 2^-150` (`policy_transport_scale`).
3. **Composition.** `policy_chain_error` composes them from the stage-1 envelope:
   - `l2_conv1_chain_error`: `|out − (max(conv + b0, 0) + b1)| ≤ E0 + u|c + b0| + u|r + b1|`;
   - `l2_conv31_chain_error`: `|out − (min(conv + b0, 1/2) + b1)·2| ≤ 2(E0 + u|c + b0| + u|m + b1|) + u|2s| + 2^-150`.

   Here `c`, `r`, `m` and `s` are the computed words.

The proofs use only the four reviewed real-number foundations, and they add no hardware hypothesis. The device premise enters only through stage 1's relation.

As for the SDPA chain (#441), the link between stage 2's source and these word functions is checked bitwise on every original-shape output. It is not proved from the source text.

**The certificate.** experiment.py evaluates the bound on every output in FP64 on the device, using the computed words. The exact chain uses the FP64 convolution of the caller words, with slack `1e-12 · Σ|w||x|` for its rounding.
- The bound reaches 79–80× the evaluator's tolerance `1e-4 + 1e-4|exact|` for #1, and 159× for #31, where the `* 2` doubles every term. These are the "proved bound" multiples in the labels.
- The deterministic bound does not certify `1e-4`, because TF32 rounding of the operands alone gives `2^-10 Σ|w||x|`.
- The measured error against the exact chain is 0.08 of the bound. Measured against the tolerance, it is 5.1–5.2× for #1 and 9.9–10.1× for #31: the TF32 eager reference has errors of the same size. Against eager itself the outputs differ by at most 4.1e-6, with 0 `allclose` violations.

## Checks

Each original-shape run goes through these steps:
- public intake of the four unchanged sources;
- the registered schedules and a fresh-process replay of every stage and of the pipeline;
- receipt-bound cubins;
- the pipeline checker on the actual resident caller, at full, `OC + 1` (129) and 0 active rows.

After every launch from poisoned workspaces and output, it checks:
- the NHWC and KRSC workspaces are bitwise the transposed input and the laid-out weight, and inside stage 1's value premise;
- every CONV word is within `tg_output_budget` of stage 1's TF32 source chain. The worst ratio is 0.007; about 2.46 M of the 260 M words equal it bitwise;
- every output word is bitwise the epilogue of the CONV words (an independent device mirror);
- the pinned `allclose` against eager holds;
- every input, weight, parameter, inactive-output and 4096-byte guard byte is unchanged.

Evidence (timing samples, checks, certificate, construction digests) is in `evidence/original-{1,31}-seed{20261026,20261154}.json`.

small.py, evidence evidence/small.json:
- **The epilogue stage alone,** for both problems on two small geometries:
  - fresh-session replay;
  - modeled candidate and original-source callers against an independent NumPy FP32 oracle, over uniform, special (signed zeros, subnormals, `±FLT_MAX`, infinities, NaN, neighbours of 0.5) and random-bit families, at counts 0, 1, 5, `OC + 1` rows and full;
  - the same callers natively at pointer residues 0 and 4, with 4096-byte guards: every output bitwise the oracle, and every input, parameter, inactive-output and guard byte unchanged.
- **The four-stage pipeline** on one image of 8 × 16 pixels, 16 → 128 channels:
  - the checker accepts the caller and refuses an inconsistent count;
  - the modeled composed source run equals the integer-rational TF32 source-chain oracle followed by the NumPy epilogue, at 0 and 1 rows (the modeled source runs every FMA; the full-row native pipeline is the 2-batch development run of experiment.py);
  - the record replays.
- **Sanitizers.** compute-sanitizer memcheck, racecheck and synccheck (`--launch-timeout 0`) report 0 errors on the epilogue native cases of both problems. The other three stage kernels are the #470 kernels, sanitized there.

## Reproduce

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_l2_conv_epilogue/experiment.py --problem 1 --seed 20261026 --rounds 3 --output OUT/1
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_l2_conv_epilogue/small.py --native --output OUT/small
```
