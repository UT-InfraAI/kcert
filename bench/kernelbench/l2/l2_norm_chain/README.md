# KernelBench L2 #79 and #15: a TF32 convolution followed by a normalization

This package tracks [#486](https://github.com/ut-infraai/kcert/issues/486) in the [KernelBench Level 2 campaign](https://github.com/ut-infraai/kcert/issues/479). It demonstrates the normalization perturbation lemmas end to end on the two problems that #484 reclassified from A0 to D (their eager convolution is TF32, so an exact FP32 convolution fails the pinned `allclose`):

| L2 | Pinned model | Stages |
|---|---|---|
| #79 | `Conv3d(3, 16, 3)` on `[128, 3, 16, 32, 32]` → `* multiplier` → `InstanceNorm3d(16)` → `clamp(-1, 1)` → `* multiplier` → `max(dim=1)` | 6, 1 TF32 |
| #15 | `ConvTranspose3d(16, 32, 3, stride 2, padding 1)` on `[16, 16, 16, 32, 32]` → `BatchNorm3d(32)` (training) → `x - mean(x, dim=(2, 3, 4))` | 15, 2 TF32 |

- The files are pinned at KernelBench `423217d9`, with SHA-256 values as in survey. They are not committed: fetch them as `upstream.py` describes.
- The evaluator compares with `torch.allclose(atol = rtol = 1e-4)` against eager under the PyTorch defaults (cuDNN TF32 allowed).

**Status: win on both, certified to a proved bound.**

| L2 | Seed | KDSL | Eager | `torch.compile` | KDSL / faster | allclose vs eager | Proved bound / tolerance (max; median) | Measured error / tolerance (vs exact) | Label |
|---|---|---:|---:|---:|---:|---|---:|---:|---|
| 79 | 20261026 | 0.550 | 1.507 | 0.824 | 1.50 | 0 violations (max diff 3.2e-6) | 1493; 371 | 25.8 | **win**, certified to a proved bound (1.5e3× the tolerance) |
| 79 | 20261154 | 0.550 | 1.510 | 0.832 | 1.51 | 0 violations (max diff 5.2e-6) | 1471; 371 | 23.8 | |
| 15 | 20261026 | 1.630 | 4.031 | 2.574 | 1.58 | 0 violations (max diff 4.5e-6) | 375; 97 | 28.4 | **win**, certified to a proved bound (377× the tolerance) |
| 15 | 20261154 | 1.636 | 4.030 | 2.582 | 1.58 | 0 violations (max diff 4.5e-6) | 377; 97 | 30.5 | |

Device-event medians in ms, 3 rounds × 20 interleaved repetitions, one fresh process per problem and seed (A100 80GB PCIe, physical GPU 1, under `/tmp/kcert-gpu.lock`).
- Warmed `torch.compile(fullgraph=True)` is the faster baseline on both problems, and its output passes `allclose` against eager.
- The measured error against the exact chain is 0.06 (#79) and 0.13 (#15) of the proved bound. Against the tolerance it is 24–31×: the TF32 eager reference has errors of the same size.
- The deterministic bound cannot certify `1e-4`: TF32 rounding of the operands alone allows `2^-10 Σ|w||x|` per convolution output, and the normalization divides by `S ≈ σ`.

## Source pipelines

Each problem is one checked mixed `SourcePipeline` of registered passes ([workload.py](workload.py), [phase.py](phase.py)). The checker reports:
- `tf32-conv-output-budget/v1` for the TF32 stages (`Tf32PipelineStage.tg_mixed_stage_sound`, under the device premise `a100_mma_tf32_numerical_conformance`, a hypothesis);
- `bitwise/v1` for every other stage.

**TF32 stages.** The bias-free direct TF32 template (`kernelbench_conv_standard.workload.source`) runs under `contraction.tf32_mma [216]` with the v1 contract.
- The mixed checker admits value premises only for the row-run (NHWC) plan, so these 3D kernels keep their operand guard and exact fallback.
- The mixed pipeline admits only bias-free TF32 convolution stages. The bias moves to the next exact stage (#79), or cancels (#15).

### #79

| Stage | Policy | Source | Schedule | Alone (ms) |
|---|---|---|---|---:|
| conv | TF32 | `Conv3d(3, 16, 3)`, bias-free, 81 terms: `y [2048, 12600]` | `contraction.tf32_mma [216]` | 0.33 |
| shift | exact | per instance `g = (b, c)`: `k = (y[g, 0] + bias[c]) * m[c]` | `loop.map_output_folds` | 0.03 |
| moments | exact | owners `(h, w)` fold over `d` (14) from +0: `d = (y + bias) * m - k`, `d*d` | narrow, unroll 7, tiled `[2048, 128, 8]` | 0.10 |
| combine | exact | owners `w` fold over `h` (30) | narrow, tiled `[2048, 32, 1]` | 0.03 |
| stats | exact | fold over `w` (30); `mean = k + u1/12600`, `denom = sqrt(max(u2/12600 - m1^2, 0) + eps)` | narrow, unroll 10, `loop.map_output_folds` | 0.03 |
| out | exact | per `(b, position)`: max over `c` (from −inf, NaN kept) of `clamp(((y + bias) * m - mean)/denom, -1, 1) * m` | unroll 16, tiled `[128, 256, 50]` | 0.12 |

The shift is the instance's first element; the stage generators are [stages.py](stages.py) and `kernelbench_l2_common/norms.py`.

### #15

- **Identity.** In the reals, `BN(v) - mean_s BN(v) = gamma_c (v - mean_s v) / S_c` for every slice `s = (b, c)`: `beta` cancels (`policy_center_after_norm`). The conv bias also cancels (`policy_norm_shift`). The pipeline therefore computes `((y - mean_bc) / denom_c) * gamma_c` on the bias-free convolution `y`, in one pass after the statistics. The bias and `beta` are not read; the exact chain of the certificate includes them.
- **Phase decomposition.** Output `o = 2m + r` of each stride-2, padding-1, kernel-3 axis reads input `m` with tap 1 (`r = 0`), or inputs `m` and `m + 1` with taps 2 and 0 (`r = 1`).
  - Per depth residue, one TF32 direct convolution computes all four `(h, w)` residues as four blocks of 32 output channels (128).
  - It uses a 2-tap window with padding 1 in `h` and `w`. The pre-laid weight holds `W[ic, c, (2q + a) mod 3]`, and +0 at the absent tap (`q = a = 0`).
  - The depth kernel is 1 tap for `r_d = 0` (16 outputs) and 2 taps for `r_d = 1` (15 outputs).
  - An FMA with a +0 TF32 weight leaves the accumulator's value unchanged. The exact sum is the transposed convolution's: small.py checks the term multisets on three geometries.

| Stage | Policy | Source | Alone (ms) |
|---|---|---|---:|
| prelay0, prelay1 | exact | the pre-laid weights, `loop.parallelize` | 0.02 |
| conv0 | TF32 | `r_d = 0`: kernel `(1, 2, 2)`, padding `(0, 1, 1)`, 64 terms: `Y0 [2048, 16·33·33]` | 0.40 |
| xcopy | exact | `x1 = x`, `loop.parallelize` + `loop.vectorize 4`. The mixed checker declares a budget stage's input as the caller's only if no earlier stage binds it, so conv1 reads this copy | 0.03 |
| conv1 | TF32 | `r_d = 1`: kernel `(2, 2, 2)`, padding `(0, 1, 1)`, 128 terms: `Y1 [2048, 15·33·33]` | 0.45 |
| shift | exact | `k[c]` = the first output of channel `c` of batch 0 | 0.02 |
| moments0, moments1 | exact | per slice, owners `(md, w)` fold over `h` (63) at the logical position: `d = y - k[c]`, `d*d` | 0.12, 0.11 |
| combine0, combine1 | exact | owners `w` fold over `md` (16, 15) | 0.02 |
| totals | exact | per slice: fold over `w` (63) of `c0 + c1`: `U1`, `U2` | 0.02 |
| smean | exact | `mean[b, c] = k[c] + (0 + U1)/123039` | 0.02 |
| ctotals, cstats | exact | per channel: fold over `b` (16), then `denom[c] = sqrt(var + eps)` with `D = 1968624` | 0.02 |
| final | exact | every output in NCDHW order: `((y - mean) / denom) * gamma` | 0.53 |

- **The final stage.** `loop.parallelize` stores only at its induction index. The final stage therefore walks the output in order and loads both phase words, `Y0[.., d/2, ..]` and `Y1[.., (d/2) mod 15, ..]`, then selects by the parity of `d`. Both loads are in range, and the unselected word is the one the neighbouring depth plane reads.
- **Path additions.** The slice mean has 145 rounded additions on a path, and the channel scale has 161.

## Numerical policy and certificate

The bounds are proved in [ChainPolicy.v](../../../../src/policies/kernelbench_l2_norm_chain/ChainPolicy.v) from the #486 lemmas, [PolicyNormalization.v](../../../../src/spec/numerics/PolicyNormalization.v) and [PolicyMoments.v](../../../../src/spec/numerics/PolicyMoments.v), and from #482's [PolicyTransport.v](../../../../src/spec/numerics/PolicyTransport.v) and [Tf32ConvExact.v](../../../../src/analyses/numerics/Tf32ConvExact.v).

1. **TF32 stage** (`tg_published_exact`). `|y - X| <= tg_exact_factor(K) M + 2^-60`, with `X` the exact convolution of the caller words and `M = Σ|w||x|`. The factor is at most `1e-3` (81 terms), `995e-6` (64) and `1012e-6` (128); see `l2n_tf32_factor_*`.
2. **The normalization stage** (`policy_norm_budget_stage`). A result within `B` of the exact normalization of the words it read carries `T(E) + B`.
   - `T(E)_i = |gamma| (E_i + mean_A E + |z'_i| rms_B E) / max(S'_B - rms_B E, sqrt eps)` (`policy_normalize_perturbation`). Here `z'` and `S'` are the normalized value and the scale of the computed input, `A` is the mean group and `B` the scale group.
   - `B` comes from the shifted-data statistics words (`policy_moments_statistics`, `policy_moments_normalize`; `l2n79_norm_budget`, `l2n15_norm_budget`). The mean error depends on `(A1 + u Σ|z - k|)/n`, and the scale error on the variance terms, through `Σ(z - k)^2`.
   - The partial sums enter as `|t1 - Σd| <= A1 = ((1+u)^L - 1) Σ|d|` (and the same for `t2`), by `policy_relative_fold_error` level by level.
3. **Composition.**
   - #79 (`l2n79_chain_error`): `policy_chain_error` composes `+bias`, `*m` (transport), the instance norm, the clamp and `*m`, and `policy_transport_max_fold` takes the channel maximum.
   - #15 (`l2n15_chain_error`): the one normalization stage, against the model's exact chain by `l2n15_exact_identity`.

The proofs use only the four reviewed real-number foundations. They add no hardware hypothesis: the device premise enters only through the TF32 stages' relation.

As for #441 and #482, the link between each exact stage's source and these word functions is checked bitwise at every original-shape output; it is not proved from the source text.

**The certificate** ([certificate.py](certificate.py), called by the experiments) evaluates the bound on every output, in FP64 on the device, from the computed words.
- The exact chain uses the FP64 convolution of the caller words, with slack `1e-12 M`, and then the exact operations of the pinned model. For #15 that is BatchNorm with batch statistics of the transposed convolution with its bias, then the mean subtraction; for #79, `eps` is the FP32 value of `1e-5`, as in the source.
- Every output lies within its bound.

## Checks

**Original shape** (experiment79.py, experiment15.py, on the shared runner kernelbench_l2_common/experiment.py). For each seed, in one fresh process:
- **Construction.** Public intake of every stage, the registered schedules, a fresh-process replay of the pipeline and of every stage emission, and a receipt-bound build. The pipeline checker also runs on the resident caller at the actual device addresses, at full, partial (the convolutions alone on `OC + 1` rows) and zero activity.
- **Oracles.** Every TF32 word lies within `tg_output_budget` of its declared TF32 source chain (worst ratio 0.03–0.05). Every other word of every allocation (shift, partials, statistics, pre-laid weights, input copy, output) is bitwise equal to a torch FP32 trace of its source, computed on the words the TF32 stages published.
- **Callers.** Every inactive word keeps its poison, and every input and parameter word and every 4096-byte guard is unchanged. The pinned `allclose` against eager holds.
- **Repetition.** All checks run again after timing.

Evidence (records, construction, small checks, sanitizers, summary): evidence/.

**Small modeled checks** (small.py, evidence/small.json.gz), at small shapes with the same stage forms:
- **The exact stages.** Three value families (uniform, large offset with wide multipliers, NaN and infinities) at full and zero activity. The candidate pipeline's complete caller bytes equal the ordered original sources', and every allocation equals the CPU torch trace.
- **The mixed pipeline.** Its composed original-source run (every TF32 FMA modeled) equals the integer-rational TF32 source-chain oracle followed by the traces. The pipeline record replays in a fresh process.
- **The phase decomposition.** The term multisets are equal on three geometries.

**Sanitizers.** compute-sanitizer memcheck, racecheck and synccheck (`--launch-timeout 0`) report 0 errors and 0 hazards on both pipelines at 2 batches, at full, partial and zero activity (evidence/sanitizer.json).

## #484's #23 and #72 under the lemmas

certify484.py evaluates, on #484's words, the rigorous bound that the lemmas give in place of the written first-order analysis. It uses the same exact reference: the exact norm of the computed `z` words, then the exact mean or averages. The #484 labels are unchanged; see evidence/certify484.json.

| L2 | Seed | Path additions | κ max | #484 first-order bound / tolerance | Rigorous bound / tolerance | Measured error / rigorous bound |
|---|---|---|---:|---:|---:|---:|
| 23 | 20261026 | 126 statistics, 106 mean | 0.06 | 0.24 | **0.196** | 1.0e-3 |
| 23 | 20261027 | 126, 106 | 0.18 | 0.24 | **0.200** | 1.4e-3 |
| 72 | 20261026 | 253 statistics, 8 + 8 averages | 1.30 | 0.79 | **0.965** | 5.1e-3 |
| 72 | 20261027 | 253, 8 + 8 | 0.94 | 0.72 | **0.878** | 5.2e-3 |

On both seeds of both problems the rigorous bound stays within the evaluator's tolerance, so the proved lemmas certify #23 and #72 to the tolerance.

The rigorous bound is per element:
- `e = |w| B + u|n w| + 2^-150 + u|p + b|`, with `B` the normalized-word budget of `policy_moments_normalize` and the statistics errors of `policy_moments_statistics`;
- #23: the mean is `(gamma_106 Σ|a| + Σ e)/N + u|total/N| + 2^-150`;
- #72: each average is `(gamma_8 Σ|a| + Σ e)/8 + u|sum/8| + 2^-150`, applied twice.

On #72 it is 1.22× the first-order bound. It keeps every term that the first-order analysis drops, and it counts the exact division by 8 as a rounding. On #23 it is 0.83× the first-order bound.

The words are #484's stage traces on the strict-convolution oracle, which #484 checked bitwise against the pipeline at both seeds. The statistics' internal words are recomputed with the same FP32 operations and checked against the traced mean and denominator.

## Reproduce

Fetch the pinned files into a directory of their own (see `kernelbench_l2_common/upstream.py`). Then, on a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PY=<workspace>/alpha-evolve-sparsity/venv/bin/python
$PY bench/problems/kernelbench_l2_norm_chain/small.py --output OUT/small
cd EMPTY_DIR && CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_norm_chain/experiment79.py \
  --upstream UPSTREAM_DIR --output OUT/79 --label original-79 --seed 20261026 --rounds 3
CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_norm_chain/experiment15.py \
  --upstream UPSTREAM_DIR --output OUT/15 --label original-15 --seed 20261026 --rounds 3
CUDA_VISIBLE_DEVICES=1 $PY -I -B KDV/bench/problems/kernelbench_l2_norm_chain/certify484.py --upstream UPSTREAM_DIR --output OUT/certify484
PYTHONPATH=. python3 bench/problems/kernelbench_l2_norm_chain/collect.py --out OUT
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_l2_norm_chain_package.py
```
