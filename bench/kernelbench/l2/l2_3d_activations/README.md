# KernelBench Level 2 #7 and #47

Both kernels use registered passes. #7 wins against the faster pinned baseline in events and graph replay on both original seeds. The direct packed volume reaches parity for #47.

The upstream pin is KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. Both Models use a biased valid 3×3×3 convolution with unit stride and dilation on NCDHW input of spatial size 32×64×64. The checked pinned eager runs enable cuDNN TF32. Turning it off changes contraction words in both Models, as recorded in the original-run evidence.

| Problem | Input and output | Pinned activation order | Pinned source SHA-256 |
| --- | --- | --- | --- |
| #7 | 64×8×32×64×64 → 64×32×30×62×62 | ReLU, LeakyReLU(0.01), exact-erf GELU, sigmoid, separate learned channel bias | `cd0390e07dda478af0316a61bd1a407677992229ffdf3fa857d143e40a8533d7` |
| #47 | 16×32×32×64×64 → 16×64×30×62×62 | Mish, tanh | `dad33b133cc3a085e46d7237887e872c4c7c05dd34b48d742f6edabc87aa8b44` |

## Selected schedules

- #7 uses the guarded direct `contraction.tf32_mma` pipeline with 324 blocks, followed by a 256-thread vector-4 epilogue. The 216-block orientation took 5.245 ms in graph replay versus 4.607 ms with 324 blocks. The ordered tail adds the convolution bias before ReLU and the learned bias after sigmoid. The proof retains the source LeakyReLU operation and uses nonnegativity from ReLU for the real chain.
- The original #47 depth-paired schedule uses an exact NCDHW-to-NDHWC transpose and packs four input depth planes for each pair of adjacent output depths. It exposes a 2D NHWC row run with 128 input lanes and 128 output channels. Each output phase has three live depth taps and one zero-weight endpoint. The row run has 216 blocks, and a 256-thread vector-4 epilogue restores NCDHW order while applying the convolution bias, Mish, and tanh. The depth-paired orientation reduced the contraction from 4.262 ms to 2.689 ms and the complete graph from 5.268 ms to 4.934 ms. The input transforms and output gather account for about 2.35 ms of the selected path. A matched 128-thread epilogue showed similar total time and slightly slower graph replay.

## Original-capacity measurements before the direct packed volume

All times are A100-SXM4-80GB medians in milliseconds, including every candidate stage. The pinned run used PyTorch 2.11.0+cu128 and cuDNN 9.19. The compiled pinned Model was faster than pinned eager in all four runs. The speedup columns divide its time by the candidate time. The archived records include both baselines, per-stage medians, and the full validation results.

| Problem | Seed | Candidate events | Compile events | Event speedup | Candidate graph | Compile graph | Graph speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| #7 | 20261026 | 4.656 | 5.545 | 1.191× | 4.646 | 5.313 | 1.143× |
| #7 | 20261154 | 4.624 | 5.520 | 1.194× | 4.604 | 5.279 | 1.146× |
| #47 | 20261026 | 4.996 | 3.535 | 0.708× | 4.987 | 3.438 | 0.689× |
| #47 | 20261154 | 5.049 | 3.578 | 0.709× | 5.035 | 3.476 | 0.690× |

## #47 direct packed volume

The checked transpose writes one NDHWC input. Packing produces KRSC weights,
and the packed row run flattens width and channel while retaining the three
depth and height taps. The volume writes NCDHW directly with 864 terms per
output. For the packed 64-channel three-by-three depth/height class, the
printer uses the small depth quotient and a nonnegative row-offset adjustment.
The 192-thread tail applies bias, rational Mish, and stable tanh with the
declared A100 FP32 exponential and reciprocal-division profiles.

| Seed | Event ms, direct / eager / compile | Graph ms, direct / eager / compile | Events | Graph |
|---:|---:|---:|---:|---:|
| 20261026 | 3.599872 / 4.711424 / 3.743232 | 3.581440 / 4.598272 / 3.482112 | 1.039824× | 0.972266× |
| 20261154 | 3.626496 / 4.739072 / 3.769344 | 3.597824 / 4.623360 / 3.502592 | 1.039390× | 0.973531× |

Both original seeds reach parity on A100 80GB PCIe GPU 0 on h100-host. Each run
checks all 118,087,680 outputs, the full layout and source-budget words, and
96 exact contraction samples. Full, partial and zero activities, guards,
inactive regions, poisoned graph replay and post-timing checks pass.

`HardwarePolicy.v` proves the direct layout, depth-tap offset identity, and
the composed real-Model error bound under the existing TF32 and documented
FP32 instruction premises. The all-word evaluator checks the hardware-tail
envelope and the composed real-Model bound, with maximum observed error 0.02798
times that envelope. Rounded input and weight operands contain zero subnormals.
Twelve compact modeled and twelve compact native cases pass. Memcheck,
racecheck and synccheck pass the same compact cases. The caller check accepts
four valid cases and rejects eight invalid cases. Sealed evidence

```sh
python -I -B bench/problems/kernelbench_l2_3d_activations/experiment.py \
  --problem 47 --volume --graph-timing --seed "$seed" \
  --upstream "$pinned_level2" --output "$results"
```

Use `volume_small.py` for the compact modeled, native and caller checks.

## Original numerical and caller evidence

`ChainPolicy.v` composes `tg_published_exact` with the ordered FP32 activation chains and both models' bias placements. `DepthPolicy.v` proves the adjacent-depth address identities, omitted-tap equivalence, and equality of the original and packed real product sums. The sum equality also applies to absolute product masses. The final packed theorem takes the resulting exact-contraction equality and the checked magnitude and rounding premises. The original #7 contraction has 216 terms. The #47 packed contraction has 1152 terms including the zero endpoint terms, with 864 live terms per output.

Both pipelines are **certified to the proved bound**. The table gives maxima across the two original seeds. The evaluator tolerance is `1e-4 + 1e-4·abs(real Model output)` and is reported separately from the pinned eager comparison. Every output met the proved bound and the pinned eager allclose check.

| Problem | Proved bound / evaluator tolerance | Measured real error / evaluator tolerance | Measured real error / proved bound | Max absolute error vs pinned eager |
| --- | ---: | ---: | ---: | ---: |
| #7 | 14.898× | 0.869× | 0.0921 | 4.77e-07 |
| #47 | 171.498× | 3.291× | 0.0263 | 2.26e-06 |

Each original run checks every contraction word against an independent ordered TF32 source budget, 96 exact integer samples, and every output against an independent FP32 tail trace. The #47 runner separately checks the transpose, both packed operands, and the logical output reorder. Each run checks full, partial, and zero activity, inputs and parameters, guards and inactive words, poisoned graph replay, and output words after timing. Partial #47 calls produce complete output images before publishing the requested output prefix.

The compact suites check 24 modeled callers and 24 native callers per mode across plain execution, memcheck, racecheck, and synccheck. The 96 native callers include four operand families at full, partial, and zero activity for each kernel. The #7 compact suite exercises guarded and ordered fallback paths. The #47 packed native suite uses finite words satisfying the row-run premise. Separate public-boundary cases admit 8 valid calls and refuse 18 invalid calls. Compact comparisons allow different NaN payloads only when both words are NaNs.

The initial #7 compact run exposed a name collision in the host harness that compared a parameter buffer against the contraction budget. A standalone GPU replay of the same native kernel passed all 1,920 uniform contraction words. The archived diagnostic retains the initial log and replay, and the compact results use the corrected harness.

The proof and numerical audit register 29 declarations with exact existing assumption sets. There are no added axioms. The sealed evidence records the source-bound compiler for each kernel, separate orientation artifacts, fresh public replay, stage contracts and witnesses, and all raw checks.

## Reproduction

Use the pinned CUDA/Rocq toolchain, the source-bound public compiler in `KCERT_SOURCE_CORE`, the pinned upstream directory, and the A100 GPU visible to the repository's shared lock. For each seed `20261026` and `20261154`, run the package's `experiment.py` with `--problem 7 --grid 324` or `--problem 47 --depth-pair --grid 216`. Supply `--seed`, `--upstream`, `--output`, a unique `--label`, and `--graph-timing`. The same script accepts `--screen` for an orientation with a `screen-` label.

Run `small.py` with the corresponding problem and `--output` for modeled checks, `--native` for native checks, or `--callers` for boundary checks. Add `--depth-pair` for #47. For each sanitizer tool, repeat the compact native run with `--reuse-native` pointing to its plain native result directory. The manifest identifies the measurement source snapshots and archive digests. The #7 measurement compiler contains `ChainPolicy.v`. The #47 measurement compiler also contains `DepthPolicy.v`.
