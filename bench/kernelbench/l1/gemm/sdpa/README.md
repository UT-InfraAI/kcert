# KernelBench L1 #97: scaled dot-product attention

This package tracks [#426](https://github.com/ut-infraai/kcert/issues/426) in the [KernelBench campaign](https://github.com/ut-infraai/kcert/issues/264). The pinned model computes `torch.nn.functional.scaled_dot_product_attention(Q, K, V)`:
- `Q`, `K` and `V` are FP32 `[32, 32, 512, 1024]` from `torch.rand`, 2 GiB each;
- there is no mask, no dropout and no causal flag;
- the scale is the default `1/sqrt(1024) = 2^-5`.

The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`. upstream/provenance.json pins revision `423217d9` and the file hash.

**Status with the split-TF32 pass (#433): narrow measured win, 1.016–1.028x.** See [Split-TF32 pipeline](#split-tf32-pipeline-433).
- qk and pv run as registered `contraction.split_tf32_mma` budget stages in a mixed pipeline. Every word is checked at the original shape on two seeds.
- The pipeline takes 46.9–47.1 ms against 47.8–48.2 ms for the faster PyTorch baseline, in all four timing scopes on both seeds.
- It is **certified to a proved bound**: the whole-chain bound is proved in Rocq ([ChainPolicy.v](../../../../../src/policies/kernelbench_sdpa/ChainPolicy.v), `sdpa_chain_error`, #441) at 15.7x the evaluator's tolerance on the data (the FP32 pipeline's is 1.20x). The measured error is 0.038–0.040 of the tolerance.

**Status of the FP32 pipeline: below (0.68–0.70x), with a demonstrated ceiling.**
- The registered nine-stage pipeline validates completely at the original shape on two seeds. It runs at 69.0–69.2 ms against 47.2–48.4 ms for the faster PyTorch baseline.
- No FP32 CUDA-core schedule can reach parity, staged or fused (see [Ceiling](#ceiling)).
- An unverified split-TF32 tensor-core prototype beats the reference by 1.18x. The [capability request](#capability-request-split-tf32-tensor-core-gemm) states what a registered version needs.

## Reference

These measurements were taken with torch 2.11.0+cu128 on an A100 80GB PCIe (physical GPU 1), with `allow_tf32 = False` and precision `highest`:

- **Backend.** Flash attention refuses FP32 (`can_use_flash_attention` is false), so memory-efficient attention is selected.
- **Kernels.** Eager and warmed `torch.compile` launch the same single kernel, `fmha_cutlassF_f32_aligned_32x128_gmem_sm80` (`AttentionKernel<float, Sm80, true, 32, 128, 65536, true, true>`). `torch.compile` does not decompose SDPA, and the two outputs are bitwise equal.
- **Times.** The kernel takes 47.2–48.6 ms. The math backend (`SDPBackend.MATH`, cuBLAS FP32 GEMMs and a softmax) takes 68.7 ms.
- **TF32.** At 1.1 TFLOP the kernel runs at about 23 TFLOP/s, above the 19.5 TFLOP/s FP32 CUDA-core peak, so it uses tensor cores. PyTorch's memory-efficient f32 Sm80 configuration is `OpMultiplyAddFastF32`: a 3xTF32 split-operand `mma.sync` with FP32 accumulation. `allow_tf32` does not reach it. The result is FP32-accurate: 6.3–6.6e-7 maximum error against FP64 on sampled pairs.

## Bytes and FLOPs

| Quantity | Value |
|---|---|
| Inputs Q, K, V; output O | 2 GiB each |
| S = QKᵀ, P = softmax(S/32) | 1 GiB each (`[1024 pairs, 512, 512]`) |
| FLOPs | 2 × 2·1024·512·512·1024 = 1.10 TFLOP of FMA work |
| FP32 CUDA-core time at the 19.5 TFLOP/s peak | 56.4 ms |
| Staged memory traffic outside the GEMMs | about 6 GiB (scale and Softmax), 3.5 ms measured |

The operator is compute-bound, so materializing S and P costs only the 3.5 ms of the scale and Softmax stages. The GEMMs decide the result: a fused flash-style kernel saves at most those 3.5 ms. The reference wins because it runs the GEMM FLOPs on tensor cores.

## Source pipeline

[workload.py](workload.py) flattens the 1024 (batch, head) pairs into `R = 524288` rows:
- Q, K, V and O are row-major `[R, 1024]`;
- S, X and P are row-major `[R, 512]`;
- row `r` belongs to pair `r / 512`.

| Stage | Source | Computation |
|---|---|---|
| 0 `qk` | ordered GEMM, transposed and batched B ([#411](../gemm_layouts/README.md)) | `S[r,c] = fma(Q[r,k], K[(r/512)*512+c, k], acc)` from +0, k ascending |
| 1 `scale` | pointwise | `X[i] = S[i] * 0x3D000000` (`2^-5`, one strict product) |
| 2–7 | the six unchanged online-partials Softmax sources at the tree `(R, 512, 16, 16, 2)` | `P = softmax(X)` per row, with `fp32-exp-approx/v1` |
| 8 `pv` | ordered GEMM, batched B | `O[r,d] = fma(P[r,j], V[(r/512)*512+j, d], acc)` from +0, j ascending |

The GEMM sources are the unchanged `LayoutShape` forms that `GemmSourceTemplate.v` accepts. The nine stages form one `SourcePipeline` over a shared caller with 13 allocations, the active row count and the active score count. The pipeline checker re-intakes every source and replays every schedule in the sealed core.

## Registered schedule

schedule.py applies only registered passes:

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
|---|---|---|---:|---:|
| qk | `contraction.ordered_fp32_tiles [64,128,8,32,64,4,2]` | 32768 × 128 | 137 | 31.0 |
| scale | `loop.parallelize [524288,128]`, `loop.vectorize 4` | 524288 × 128 | 18 | 1.29 |
| partial | `index.narrow_readonly`, `loop.unroll_hint 4`, `loop.map_output_folds_lanes [8192,1,64,2]` | 8192 × 128 | 40 | 0.68–0.75 |
| rowmax_a, sum_a | narrowing, `loop.map_output_folds_lanes [16384,1,32,1]` | 16384 × 32 | 10, 18 | 0.02 |
| rowmax_b, sum_b | narrowing, `loop.map_output_folds [16384,32]` | 16384 × 32 | 12, 18 | 0.05–0.06 |
| normalize | `loop.parallelize [524288,128]`, `loop.vectorize 4` | 524288 × 128 | | 1.28–1.32 |
| pv | `contraction.ordered_fp32_tiles [64,128,8,32,64,4,2]` | 65536 × 128 | 137 | 30.3–30.5 |

Two tile constraints apply. `BM` must divide the 512 rows of a pair, because a batched tile may not cross a batch. That rules out the 48-row tile of #8, so the tile is the #3 batched tile.

## Numerical policy

Every KDSL stage is an exact refinement of its source, so the KDSL output equals the source output bit for bit. That is checked at every word below. The source's own error against the exact real SDPA is bounded in five steps. policy.py writes these out. Let `u = 2^-24` and `gamma(n) = (1+u)^n - 1`. Fix one row, and let `z` be the exact scaled logits, `p = softmax(z)` and `o = p V`.

1. **`qk`.** Term `k` of the FMA chain passes through `D - k` roundings, so `|S^_j - S_j| <= sum_k gamma(D-k) |q_k k_jk|`.
2. **`scale`.** The product with `2^-5` is exact unless it is subnormal, where the error is below `2^-150`. So `|X_j - z_j| <= delta_j`.
3. **Softmax: proved.** [SoftmaxPolicy.v](../../../../../src/policies/kernelbench_sdpa/SoftmaxPolicy.v) proves `sdpa_softmax_bound` by instantiating the generic theorem of #418 (`softmax_generic_bound`) at the tree `(16, 16, 2, 1)`. For every row of 512 finite FP32 words, every output is finite and `|P^_j - p^_j| <= 3.95e-5 p^_j + 2.2e-8` against `p^ = softmax(X)`. A path has 17 exponentials and 273 roundings. The proof depends only on the four reviewed real-number foundations, and it is registered in `ci/floating_foundation_policy.json`.
4. **Logit perturbation.** `p^_j` is proportional to `p_j e^{d_j}` with `|d_j| <= Delta = max_j delta_j`. Their total variation distance is at most `tanh(Delta/2)`, so `|sum_j (p^_j - p_j) v_jd| <= tanh(Delta/2) (max_j v_jd - min_j v_jd)`.
5. **`pv`.** `|O^_d - sum_j P^_j v_jd| <= sum_j gamma(512-j) |P^_j v_jd|`.

These give, for every finite input without overflow:

`|O^_d - o_d| <= tanh(Delta/2) range_j(v_jd) + sum_j (3.95e-5 p^_j + 2.2e-8)|v_jd| + sum_j gamma(512-j)|P^_j v_jd|`

**Against the criterion.** The deterministic bound does not certify `atol = rtol = 1e-4`.
- Over every input in `[0,1)`, `Delta <= 9.8e-4`, so the bound is about 5.7e-4. The criterion at `|o| < 1` is at most 2e-4.
- Evaluated on the actual inputs (`evidence/original-seed*/policy.json`), for every one of the 537 M outputs in FP64 on the device, on both seeds:
  - the largest logit perturbation is `Delta = 2.9e-4`;
  - the bound reaches **1.20x** the criterion against the exact result. For example, at pair 304 of seed 42 the logit term is 1.44e-4, the Softmax term 2.3e-5 and the `pv` term 7.1e-6, with `o = 0.457`;
  - the measured error of the source output reaches 0.0073–0.0074 of the criterion and 0.0067–0.0068 of the bound.
- The first step is the strict k-ascending chain itself. So the gap is not created by any KDSL transformation: no order-preserving FP32 schedule has a smaller deterministic bound.

Acceptance therefore rests on the measured agreement, as for the strict GEMM packages (#243):
- the KDSL output reaches 0.0102 of the evaluator's bound against the Model on both seeds;
- against FP64 it reaches 0.0073–0.0074 over all outputs, and 0.0062–0.0064 on sampled pairs, where the reference reaches 0.0042–0.0044.

The two GEMM stages carry no numerical premise. The Softmax stage carries the proved bound. The GEMM-chain steps 1, 2 and 5 and the composition in step 4 are written here, not proved.

## Result

Each original-shape run (`run.py`) goes through these steps:
- public intake of the nine unchanged sources;
- the registered schedule and the pipeline checker on the actual resident caller descriptor;
- contract-facts emissions, a fresh-process replay of every stage and of the pipeline, and receipt-bound cubins.

The inputs are the evaluator's: `torch.manual_seed(seed)`, then the Model's own `get_inputs()` on the CPU (Q, K, V). The checks are complete:
- every word of all ten written buffers, about 1.34 G words: S, X, `pm`, `ps`, `q`, `maximum`, `t`, `inverse`, P and O;
- each is compared with an independent CPU trace: the ordered-FMA GEMM oracle of `kernelbench_gemm_layouts`, a NumPy `2^-5` product and the Softmax C trace `oracle.c`;
- the inputs are unchanged and the 4096-byte guards are intact, after validation and again after timing (from poisoned buffers).

| Seed | Bit mismatches (all buffers) | Inputs, guards | Margin to bound vs Model | KDSL vs FP64 | Eager vs FP64 |
|---|---:|---|---:|---:|---:|
| 42 | 0 | unchanged, intact | 0.0102 | 0.0064 | 0.0042 |
| 731 | 0 | unchanged, intact | 0.0102 | 0.0062 | 0.0044 |

Timing interleaves samples in shuffled orders: 2 rounds × 10 for seed 42 and 3 × 10 for seed 731, in four scopes. Values are medians in ms. Compilation, setup and transfers are excluded for every operation.

| Seed | Scope | KDSL | Eager | `torch.compile` | KDSL / faster |
|---|---|---:|---:|---:|---:|
| 42 | device events | 69.01 | 48.37 | 47.17 | 0.683x |
| 42 | queued | 68.72 | 48.14 | 46.73 | 0.680x |
| 42 | CUDA graph | 68.97 | 48.30 | 47.59 | 0.690x |
| 42 | CUDA graph, queued | 68.74 | 48.16 | 47.29 | 0.688x |
| 731 | device events | 69.21 | 47.30 | 48.64 | 0.683x |
| 731 | queued | 68.97 | 47.07 | 48.17 | 0.682x |
| 731 | CUDA graph | 69.17 | 48.39 | 48.42 | 0.700x |
| 731 | CUDA graph, queued | 68.86 | 48.07 | 48.32 | 0.698x |

Label: **below** (0.68–0.70x).

The stages alone sum to 64.8 ms. The 4 ms gap to the pipeline time is GEMM throughput under sustained load: the 300 W cap lowers the clock when the two GEMMs run back to back.

### Ceiling

Each GEMM is 0.55 TFLOP of FP32 FMA work. At the FP32 CUDA-core peak of 19.5 TFLOP/s (108 SMs × 64 lanes × 2 × 1.41 GHz) the two take at least 56.4 ms. Parity (0.95x) would need at most 49.7 ms for the whole operator.
- The registered GEMMs already run at 17.7–18.1 TFLOP/s: 30.3–31.0 ms against cuBLAS FP32 `bmm`'s 30.4 ms for `qk` (`split_probe`).
- So neither a better tile nor fusion can close the gap. Fusion removes at most the 3.5 ms of scale and Softmax.
- The reference runs the GEMM FLOPs on tensor cores (3xTF32). Matching it needs a tensor-core contraction, and in the KDV pass library that exists only for TF32 Conv1d (`contraction.tf32_mma`, #366).

## Unverified prototype

unverified_prototype.cu is a hand-written split-TF32 batched GEMM. It is not a KDSL emission and not an accepted result.
- **Split.** Each FP32 word `w` is split as `big = rna(w)` and `small = rna(w - big)`, where `rna` is the `tf32-rna/v1` rounding.
- **MMA.** Each 8-wide K step issues three `mma.sync.m16n8k8` TF32 instructions (`small·big`, `big·small`, `big·big`) with FP32 accumulation.
- **Tiling.** The block tile is 128×128×16 with 8 warps of 64×32 and `cp.async` double buffering. The split is done in registers, so it adds no memory traffic.

prototype.py runs the two contractions in this kernel and the scale and Softmax in PyTorch. Seed 42 results:

| | ms |
|---|---:|
| `qk` (split-TF32) | 17.94 |
| scale + `torch.softmax` | 2.66 |
| `pv` (split-TF32) | 19.84 |
| whole operator | **41.36** |
| eager SDPA, same session | 48.70 |

That is **1.18x** over eager, with `allclose` passing at 0.039 of the bound (maximum difference 6.0e-6).

`split_probe` composes the same algorithm from three cuBLAS TF32 `bmm` calls per GEMM, and takes 48.8 ms. A single-TF32 staged pipeline (`allow_tf32=True`) takes 14.8 ms and passes at 0.31 of the bound. It is not offered, because the reference is FP32-accurate and single TF32 has no source-level justification here.

With the registered Softmax stages (3.5 ms including the scale) in place of PyTorch's, a registered split-TF32 pipeline would take about 41 ms, about 1.15x over the faster baseline.

## Capability request: split-TF32 tensor-core GEMM

Filed on [#264](https://github.com/ut-infraai/kcert/issues/264). It is a request, not built here.

1. **Source form.** The `LayoutShape` GEMM template (#411 layouts: row-major A; transposed and/or batched B) with a split body. Per K step:
   - `ab = rna(a)` and `bb = rna(b)`, written with the `tf32-rna/v1` integer operations;
   - `as = rna(a - ab)` and `bs = rna(b - bb)`, where `a - ab` and `b - bb` are strict FP32 subtractions (both exact);
   - `acc = fma(as, bb, acc); acc = fma(ab, bs, acc); acc = fma(ab, bb, acc)`, from +0.

   The source is an ordered FP32 chain of `3K` FMAs on TF32 words, so its strict semantics need no premise.
2. **Policy.** A declared policy, for example `a100-split-tf32-mma/v1`, under which native emission may run each 8-step group of each product stream as one `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32`. This uses the existing `a100_mma_tf32_numerical_conformance` premise.
   - The output relation is the #366 one with `TERMS = 3K`: `tf32_source_budget(3K, T) + tc_a100_budget(30K/8, T)`.
   - At `K = 1024` that is 3840 allowances, about `4.6e-4·T`. Like the strict chain, it does not certify 1e-4 deterministically, so acceptance would again rest on measured agreement: the prototype is at 0.039 of the bound.
3. **Kernel.** A printer for a block-tiled MMA GEMM:
   - shared-memory staging of FP32 words, with the split done in registers;
   - the `[m][k]` A fragment layout;
   - B either `[n][k]` (transposed) or `[k][n]` (row-major), each with a 4- or 8-word pad, which is conflict-free for the fragment loads;
   - the batched B base `(r/RB)*SB`, with tiles not crossing a batch.

   It must print only for the handle the pass produced, after reconstruction of the immutable source, as `OrderedTileGemmPrinter.v` does.
4. **Measured prototype.** `qk` 17.9 ms and `pv` 19.8 ms, against the registered 31.0 and 30.3 ms. The operator at 41.4 ms is 1.18x over eager.
5. **Not needed.** Neither a fused flash-style kernel nor a new Softmax is needed. The Softmax stages and their proof carry over unchanged.

## Split-TF32 pipeline (#433)

`run.py --split` builds a different pipeline from the FP32 one.

**qk and pv.** These two sources are the split-TF32 `SplitShape` forms of the same layouts ([kernelbench_split_tf32](../split_tf32/README.md)). Each K step runs `hi = rna(w)` and `lo = rna(w - hi)` on both operands, then the three FMAs lo·hi, hi·lo, hi·hi. Both stages:
- are `a100-tf32-mma/v1` sessions scheduled with `contraction.split_tf32_mma [216]` (two persistent blocks per SM, 128 registers);
- have their producers declared: qk reads the caller's Q and K, and pv reads P from normalize (stage 7) and V from the caller.

**Other stages.** The other seven stages are unchanged and exact.

**Theorems.** The mixed checker (`source_mixed_pipeline_bound_check_sound`) composes the stage relations under the A100 premises `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds`:
- `split-tf32-output-budget/v1` for qk and pv (`sg_mixed_stage_sound`);
- `bitwise/v1` for the exact stages.

**Checks of every word** (split_checks.py), seeds 42 and 731:
- **qk and pv.** Every output is finite and within the proved envelope of the exact sum of its kept split products (`sg_guarded_output_error`). Products of TF32 words are exact in FP64, so the ideal and the norm are FP64 GEMMs on the device. The worst outputs use 0.048–0.049 (qk) and 0.050–0.051 (pv) of the envelope. Every tile is guarded.
- **Exact stages.** X, the Softmax buffers and P equal the independent CPU trace (the #365 C oracle) of the run's own native S, bit for bit.
- **Inputs.** Inputs and 4096-byte guards are unchanged. The same check passes again after timing.

**Accuracy.**

| Seed | vs eager / compile (`allclose`) | FP64, sampled pairs | Eager vs FP64 |
|---|---|---|---|
| 42 | pass, 0.039 of the bound | 6.1e-6 (0.040 of the bound) | 6.3e-7 |
| 731 | pass, 0.038 of the bound | 6.0e-6 (0.039 of the bound) | 6.6e-7 |

**Policy (evaluated bound).** split_checks.policy evaluates the whole-chain bound of [Numerical policy](#numerical-policy) on every output, with the two GEMM terms replaced by the proved split-TF32 bounds (`sg_guarded_policy`). On the data, the worst bound is 15.6x the evaluator's criterion `atol + rtol |o|`; the FP32 pipeline's is 1.20x. A priori, for inputs in [0,1), the qk logit perturbation alone is 7.3e-3.

**Proved whole-chain bound (#441).** [ChainPolicy.v](../../../../../src/policies/kernelbench_sdpa/ChainPolicy.v) replaces that Python evaluation with a Rocq proof against the exact real attention. It changes no kernel, schedule, emission or hardware hypothesis. For each output, it composes five steps:
1. **qk.** The split-TF32 envelope of `sg_guarded_policy` (`sdpa_guarded_stage`), in closed form (`sdpa_stage_closed`): `|S^_j − S_j| ≤ 4.596e-4·S_j + 2^-100`.
2. **scale.** The `2^-5` product.
3. **Softmax.** `sdpa_softmax_bound`.
4. **Logit perturbation.** `sdpa_softmax_perturbation` is Lipschitz in the max-norm: `|Σ_j (softmax(x)_j − softmax(z)_j) v_j| ≤ (e^Δ−1)/(e^Δ+1)·(max v − min v)`, which is `tanh(Δ/2)` times the range.
5. **pv.** The pv envelope on the perturbed probabilities: `|O^ − Σ P^_j v_j| ≤ 2.302e-4·Σ|P^_j| v_j + 2^-100`.

The result is `sdpa_chain_error`. For every word of Q, K and V in `[0, 1]`:

`|O^_d − o_d| ≤ f + ρ(o_d+f) + 512α + 2.302e-4·((1+ρ)(o_d+f) + 512α) + 2^-100`, with `f = Δ/(2−Δ)·range_d` and `Δ = ((4.596e-4 + u(1+4.596e-4))·smax + (1+u)2^-100)/32 + 2^-150`.

Here `smax` bounds the row's exact scores `q·k_j`. It depends only on the four reviewed real-number foundations and the device premise of `sg_guarded_policy`.
- **On the data.** The closed form reaches 15.71x (seed 731) and 15.74x (seed 42) of the criterion. The Python evaluation gives 15.63x and 15.66x, so the proved form is 0.5% looser (split_tf32_feasibility, `--proved`).
- **A priori.** Over the whole `[0, 1]` domain, `sdpa_chain_criterion` gives `|O^ − o| ≤ 7.424e-3 + 2.7e-4·o`, at most 75x the criterion (74.2x at `o = 0`).

So the bound is proved but still does not certify `atol = rtol = 1e-4`, and the label is unchanged.

The cause is the A100 MMA envelope (`a100-mma-f32-tf32-m16n8k8-envelope/v1`): 10 allowances of `2^-23` per instruction. At K = 1024 that is about `4.6e-4·T`, roughly 7.5x the strict FP32 chain's `gamma(1024)`. The measured error is 0.003 of the bound.

**Time** (median ms, A100 GPU 1, 2 rounds × 10 interleaved repetitions per scope):

| Seed | Scope | KDSL | eager | compile | Speedup |
|---|---|---:|---:|---:|---:|
| 42 | device events | 47.06 | 47.90 | 47.79 | 1.016 |
| 42 | queued | | | | 1.019 |
| 42 | CUDA graph | 46.63 | 47.84 | 47.78 | 1.025 |
| 42 | CUDA graph, queued | | | | 1.028 |
| 731 | device events | 46.92 | 48.02 | 48.23 | 1.023 |
| 731 | queued | | | | 1.020 |
| 731 | CUDA graph | 46.73 | 47.81 | 47.95 | 1.023 |
| 731 | CUDA graph, queued | | | | 1.021 |

Stage times (queued): qk 19.2–19.7 ms, pv 21.6–21.7 ms; the seven exact stages take 3.5 ms. The unverified prototype's GEMMs take 17.9 and 19.8 ms. The remaining gap is mostly per-tile overhead in pv: the epilogue stores and the first window are not overlapped.

**Sanitizers** (evidence/split-sanitizers.txt), on the split kernel:
- memcheck: 0 errors;
- racecheck: 0 hazards;
- synccheck: 0 errors;
- initcheck: no kernel-attributed reports (all reports are host copies of harness tensors).

**Evidence.** `evidence/split-seed42/` and `evidence/split-seed731/` hold the validation, policy, construction and timing records; `evidence/split-selected/` holds the qk and pv stage records.

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_sdpa/run.py --split \
  --output OUT/split-42 --data NFS/data-42 --seed 42 --stage-times
```

## GH200 wgmma route

On the GH200 (`h100@v0`, 132 SMs) the split pipeline runs at 0.87x of the faster torch: 26.4 ms against 22.9 ms.
Its qk and pv take 11.7 and 12.9 ms on the mma.sync split-TF32 kernel. `run.py --wgmma FORM` runs both GEMMs on the
pre-split TF32 wgmma GEMM, batched over the 1024 (batch, head) pairs. The form is one of two:

| Form | Stages | qk and pv request |
|---|---|---|
| `inkernel` | the nine stages of the split pipeline, unchanged sources | `contraction.tf32_wgmma [grid] ["presplit-inkernel"]` |
| `presplit` | thirteen: `presplit_q`, `presplit_k`, `qk`, `scale`, the six Softmax stages, `presplit_p`, `presplit_v`, `pv` | `contraction.tf32_wgmma [grid] ["presplit"]` |

`--wgmma-grid` sets the persistent grid (default 132, one 384-thread block per SM).

**What is reused.** Nothing here is a new kernel, pass, checker branch or theorem:
- **`presplit` stages.** The four pre-split stages are the exact stages of `kernelbench_tf32_wgmma/presplit.py`, as
  the wide pre-pass:
  - Q and P use the row-major layout `'a'`;
  - K uses the TN B layout `'tn'`, the stack of the pairs' `[L, D]` blocks;
  - V uses the batched NN B layout `'bnn'` with G = D (`PresplitBatchColumns`).
- **`presplit` GEMMs.** qk and pv are the batched pre-split GEMM sources of `presplit_gemm.py` with `batch_rows = L
  = 512` (`gps_bchain`, the rank-4 B box of L1 #3). A 128-row block tile lies in one pair because 128 divides 512.
- **`inkernel` GEMMs.** qk and pv are the split sources of #433. Their contracts align every buffer to 16 bytes
  (`presplit_inkernel.aligned_contract`) for the raw TMA maps: a batched TN B for qk, a batched NN B for pv.
- **Composition.** The mixed checker composes the stages (`core/MixedSourcePipeline.v`; `wp_pipeline_plan` for
  `presplit`, `wpi_pipeline_plan` for `inkernel`). The theorem is `source_mixed_pipeline_bound_check_sound_at`.
  - qk and pv report `presplit-tf32-wgmma-output-budget/v1` under `wgmma_tf32_numerical_conformance`.
  - The other stages report `bitwise/v1`.
  - The producers are declared. For `presplit`, qk reads stages 0 and 1, and pv reads stages 10 and 11. For
    `inkernel`, qk reads the caller's Q and K, and pv reads P from normalize and V from the caller.
- **Caller-level relations.** These are the existing ones:
  - `source_api_presplit_tf32_wgmma_caller_batched_at` for `presplit`, with the tested premise that the stages
    write `presplit_words`;
  - `source_api_presplit_inkernel_refinement_views_at` for `inkernel`.

**What is new.** Only the Python composition:
- `workload.Shape(wgmma=...)`: the stages, bindings and allocations. The workspaces are allocations 13 to 16 and
  caller arguments 15 to 18;
- the schedule;
- a launcher that encodes the GEMMs' tensor maps from the resident caller;
- the checks.

There is no new Rocq declaration, premise or hypothesis. The proved whole-chain bound of [ChainPolicy.v](../../../../../src/policies/kernelbench_sdpa/ChainPolicy.v)
is stated for the A100 envelope and does not cover this route. Its wgmma analogue is not written.

**Checks** (`split_checks.py` with `stage_envelope`; every word, both seeds):
- **qk and pv.** Every S and O word against the FP64 consequence of the pre-split relation. The bound is twice the
  source chain budget plus the wgmma split budget, `kernelbench_tf32_wgmma/gemm.py` `bound`, as for L1 #3.
- **Exact stages.** X, the Softmax buffers and P against the CPU trace of the run's own S.
- **Workspaces (`presplit`).** Every word of the four workspaces against the pre-split model.
- **Inputs and guards.** Unchanged.
- **Evaluator.** The `allclose` against eager and `torch.compile`.

`policy.json` evaluates the whole-chain bound with the same wgmma stage envelope.

**Tested** (CPU, `test/compiler/test_sdpa_wgmma_api.py`, at two pairs of 128 positions with D = 32):
- both forms pass the mixed check and the h100@v0 policy gate, and print the pre-split kernel;
- the caller check accepts 0, 1, one pair and all active rows;
- reuse:
  - the `inkernel` sources are the A100 split pipeline's, byte for byte;
  - the `presplit` stages and GEMMs are those of the batched `PresplitPipeline` of the same GEMMs.

A modeled run of the composed pipeline is beyond the model's execution budget even at this shape. The stage words are
covered by `test_tf32_wgmma_presplit_batched_api.py` and `test_tf32_wgmma_presplit_inkernel_api.py`.

**Construct-only at the original shape** (h100@v0 with the a100-host sm_90a pins, `--construct-only`, no GPU):
- both forms pass the intake, the mixed check and the fresh replays of every stage and of the pipeline;
- qk and pv report `presplit-tf32-wgmma-output-budget/v1`, and every other stage reports `bitwise/v1`;
- the compile-only builds give 168 registers for qk and pv, with no stack and no spills.

**Not yet measured.** gh200_runs.txt is the window manifest: the control (`--split`) and both forms
at grid 132, on seeds 42 and 731, with the complete checks, graph timing and stage times.

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_sdpa/run.py --wgmma presplit --construct-only --output OUT/c  # no GPU
PYTHONPATH=. python3 bench/problems/kernelbench_sdpa/run.py --wgmma presplit --output OUT/s42 --data DATA/data-42 \
  --seed 42 --stage-times
```

## GH200 FP32 tile

On the GH200 the strict FP32 pipeline (no `--split`, no `--wgmma`) runs at the A100 tile `64 128 8 32 64 4 2`. That gives
0.92x of torch in all four GH200 cells. torch runs one kernel in every cell: memory-efficient attention
(`fmha_cutlassF_f32_aligned_32x128_gmem_sm80`, 22.5–22.7 ms per call), which `matmul.allow_tf32` does not reach.

`--tile BM BN BK WM WN LM BLOCKS` sets the `contraction.ordered_fp32_tiles` tile of qk and pv. It is the same registered
pass and the same proved kernel; only the schedule integers change. The default is still the A100 tile.

`--output-memory per-call` times KCert on the same output memory as torch, as the L2 runners do. S, X, P and
O, each at least 16 MiB, are allocated per call from the caching allocator. The candidate and torch are captured into one
shared graph pool. The per-call launch and the graph replay (over a poisoned O) must equal the resident launch word for
word. Not with `--wgmma`.

Tile sweep, seed 20261026, resident buffers, complete checks (qk and pv stage times in ms; ratio against the faster torch, device events):

| Tile | qk | pv | ratio |
| --- | ---: | ---: | ---: |
| `64 128 8 32 64 4 2` (A100, control) | 11.46 | 11.42 | 0.922 |
| `128 128 8 64 64 4 2` | 11.26 | 11.05 | 0.947 |
| **`128 128 16 32 64 4 2`** | **10.89** | **10.91** | **0.973** |
| `64 128 8 32 64 4 3` | 11.52 | 11.42 | 0.924 |
| `64 128 16 32 64 4 2` | 11.76 | 11.40 | 0.917 |
| `128 128 16 32 64 2 2` | 11.82 | 11.97 | 0.898 |
| `128 128 16 64 64 8 2` | 12.18 | 12.07 | 0.879 |
| `128 128 16 64 32 8 2` | 12.03 | 12.61 | 0.863 |
| `128 128 16 32 64 4 1` | 12.27 | 12.46 | 0.860 |
| `128 64 16 32 32 4 2` | 13.76 | 13.50 | 0.785 |
| `128 256 16 32 64 4 1`, `256 128 16 64 64 4 1` | refused (`unproved-premise`) | | |

Both seeds, `--output-memory per-call`, complete checks, same window (ms; ratio against the faster torch):

| Seed | Tile | events | graph | ratio events | ratio graph |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261026 | A100 (control) | 25.10 | 25.03 | 0.918 | 0.918 |
| 20261026 | `128 128 16 32 64 4 2` | 23.81 | 23.77 | 0.964 | 0.963 |
| 20261154 | A100 (control) | 25.04 | 25.00 | 0.920 | 0.917 |
| 20261154 | `128 128 16 32 64 4 2` | 23.80 | 23.85 | 0.965 | 0.962 |

The GH200 tile is 1.05x faster than the same-window control in both scopes and on both seeds. Caveat: these runs used the sealed core of a 2026-11-25 snapshot (`d121aa771`), with this branch's `run.py` and
main's `kernelbench_l2_common/resident.py` layered on top. No main snapshot was built on the GH200 node. Main's later
`ordered_fp32_tiles` printer changes (the cp.async ring, vector publication, group-M order, staggered K8) are opt-in
request strings. The default emission used here is byte-identical by design, but it was not re-timed on main's core. All four GH200 cells move from below to within 5%. The worst ratios are 0.962 (both default cells), 0.957 (eager TF32-on)
and 0.955 (compile TF32-on, against the separate-process `torch_tf32.py` times). The cell labels are in
gh200_cells.json.

The rest of the time is spread across the stages. qk and pv take 10.8–10.9 ms each, about 50 TFLOP/s of FFMA. The
pointwise scale, partial and normalize stages take 1.5 ms, and each one reads or writes the 1 GiB score matrix. Fusing the
exact `2^-5` scale into the qk epilogue would save its 0.59 ms (about 0.99x). That needs a new stage source and
pipeline, not a tile. The balanced last-wave pass (`contraction.ordered_fp32_tiles_balanced`) does not apply, because it refuses batched sources.

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_sdpa/run.py --tile 128 128 16 32 64 4 2 --output-memory per-call \
  --output OUT/s20261026 --data DATA/sdpa-20261026 --seed 20261026 --stage-times
```

## Small callers

small.py checks complete dense callers at two shapes. The families are uniform, signed, wide and specials (±inf, NaN, a subnormal, −0). Active rows are 0, 1, one pair, 1.5 pairs and all.
- **`2x32x32`**, with one-warp tiles `[32,32,8,32,32,4,2]`:
  - modeled: the candidate pipeline equals the ordered original sources byte for byte, and both equal the independent NumPy trace. The model's execution budget refuses the 64-row GEMM stages, so the full-row callers are native only;
  - native: every allocation byte of every caller is compared with the trace, behind 4096-byte guards.
- **`2x128x128`**, with the original tiles `[64,128,8,32,64,4,2]`: multi-block GEMMs (4 blocks per stage), native against the trace. The dense caller of a larger shape exceeds the 8 MiB witness limit of the pipeline checker.

Results:
- 16 modeled callers pass (`evidence/small-modeled-summary.json`);
- 40 native callers pass across both shapes (`evidence/small-native-summary.json`);
- under compute-sanitizer (`--launch-timeout 0`), memcheck finds 0 errors over 10 callers and racecheck 0 hazards over 5 (`evidence/sanitizers.txt`).

Written buffers compare exactly except for NaN class in active cells. That includes the maxima `pm`, `q` and `maximum`. They select words of X, but a NaN produced by the `qk` FMA chain has an unspecified payload under the [NaN contract](../../../../../docs/FLOATING_NAN_CONTRACT.md): the A100 returns `0x7fffffff` where the trace propagates the operand's payload.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_sdpa/small.py --output OUT/small-model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_sdpa/small.py --native --mid --output OUT/small-native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_sdpa/run.py \
  --output OUT/orig-42 --data NFS/data-42 --seed 42 --stage-times
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <pytorch-python> bench/problems/kernelbench_sdpa/policy.py \
  --data NFS/data-42 --output OUT/orig-42/policy.json
```

`--data` takes 11 GiB per seed (inputs and the CPU trace), so put it on NFS. The run needs about 16 GiB of device memory. Each device phase holds `/tmp/kcert-gpu.lock`: the launch, the reference calls and the timing.

evidence/ keeps:
- the construction, validation and result records of both seeds, with raw samples (gzipped);
- the policy evaluation;
- the small-caller summaries;
- the prototype log;
- the reference probe.

## Bounded Hopper forward attention

`fused_online.py` constructs an admitted scalar Session program over contiguous FP32 Q, K, V, and O. Every output row processes up to 16,384 live keys in tiles of 64. Causal rows visit only their prefix. The optional scale is one post-dot FP32 multiplication. The source recomputes QK in the maximum and accumulation loops and the mapped schedule assigns one output coordinate to a work item.

`numerics/attention/StrictScore.v` proves the two arithmetic word programs return finite outputs within 0.0062 absolute error for head dimensions up to 128, `|Q|, |K| < 1/4`, `|V| < 1`, and a finite scale of magnitude at most one. The materialized reference takes an FP32 reciprocal of the exponential sum, multiplies each term by the reciprocal, then contracts with V. The implementation reuses the signed accumulator and extends its tile induction to clipped final tiles and 16,384 keys. The source-to-word correspondence is exercised by the Session regression. This scalar stage is a standalone kernel. Selecting a materialized L3 subgraph and lowering it to a shared-memory or tensor-core schedule requires additional proof.

To cross-compile the bounded smoke, set `KCERT_SOURCE_CORE` and `KCERT_TOOLCHAIN_PINS` for a local compiler and `h100@v0` toolchain. The replay checks artifact digests, checks the actual CUDA input values, and times the same strict kernel against compiled Torch in each precision mode.

```sh
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --causal --build /tmp/sdpa --build-only
# Copy the build directory to GH200 and run in the same repository revision.
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --causal --build /tmp/sdpa --replay
```

### Cooperative packed attention on GH200

The public Session family `attention.fused_online_sdpa` accepts four adjacent stages with constant full activity. The extracted checker compares the decoded QK, stable row-statistics, direct-division softmax and PV bodies, their buffer extents and their dataflow. K has packed layout `[pairs, depth, length]`. Q, V and output have layout `[pairs, length, depth]`. The cooperative kernel keeps Q, K and V in three shared tiles of 64 rows each. One CTA owns 64 queries and each lane owns all output coordinates of its query. The launch plan drops the temporary scores, maxima, sums and probabilities.

Both variants require finite FP32 inputs with `abs(Q), abs(K) < 0.25` and `abs(V) < 1`. Strict FP32 has a proved absolute error of 0.0062 against the staged direct-division row. The `tf32_qk` variant rounds Q and K to TF32, nearest with ties away, while staging them. It accumulates with ordered FP32 FMA and performs softmax and PV in FP32. Its absolute error against the original FP32 materialized reference is at most 0.0144. The implementation uses ordinary integer rounding and FP32 instructions. It has no tensor-core device-conformance premise. The shared-read lemmas cover both row-major input and depth-major K, arbitrary producer interleavings and the final partial key tile.

`materialized.py` can extract the four serial bodies and their original static arguments from #28 and #32. Their inputs are taken after the models' pre-scaling and packing steps. The measurements below use random tensors satisfying the range contract. They exclude K packing, Q/K scaling and the surrounding model. Whole-model use needs a range proof or a runtime check on the projected Q/K/V tensors. The archived #43/#44 masks are supplied as input data. The four-stage binder accepts dense attention. A second binder checks the full decoded scalar source including its active-row scalar, structural causal prefix and optional constant post-dot scale against the template in `SdpaSourceTemplate.v`. It accepts the same strict and TF32-QK cooperative schedules over row-major K. For TF32-QK with a finite scale of magnitude at most one, the signed absolute bound is 0.0144 against the strict direct-division live-prefix reference and 0.0206 against the original strict online recurrence. The concrete replay checks that the supplied L3-style mask's zero entries are exactly the strict upper triangle before using the structural causal source. The published #43/#44 pipeline takes an external mask and uses a separate softmax-row implementation, so the structural replay does not certify that original whole graph.

#### Vista job 1191347

The GPU was an NVIDIA GH200 120GB with Torch 2.11.0+cu128. Each cell gives the two-seed range of per-seed CUDA graph median times in milliseconds. Torch Default had matmul TF32 disabled and cuDNN TF32 enabled. Torch TF32-On enabled both flags. [Full measurements and cubin hashes](vista-1191347.json)

| Packed core | Candidate | Torch Default | Torch TF32-On | Worst absolute error |
|---|---:|---:|---:|---:|
| #28 strict, 1,576 pairs × 2 × 64 | 0.02758–0.02790 | 0.05232–0.05251 | 0.05222–0.05226 | 3.58e-7 |
| #28 TF32-QK | 0.02963–0.02986 | 0.05232–0.05248 | 0.05235–0.05245 | 1.06e-4 |
| #32 strict, 40 pairs × 2 × 32 | 0.01178–0.01210 | 0.01200–0.01296 | 0.01309–0.01325 | 2.99e-7 |
| #32 TF32-QK | 0.01011–0.01098 | 0.01200–0.01213 | 0.01190–0.01203 | 7.35e-5 |
| #43/#44 structural causal and scaled, strict, 1,024 pairs × 512 × 96 | 22.987–23.034 | 1.776–1.777 | 1.765–1.777 | 2.99e-7 |
| #43/#44 structural causal and scaled, TF32-QK | 23.228–23.245 | 1.778–1.779 | 1.766–1.780 | 1.27e-5 |
| Cooperative causal, negative scale −0.125, 4 pairs × 65 × 32 | 0.0528–0.0532 | 0.0176–0.0180 | 0.0177–0.0181 | 1.79e-07 |
| Dense strict, 4 pairs × 65 × 32 | 0.05200–0.05210 | 0.01693–0.01763 | 0.01734–0.01738 | 1.50e-7 |
| Dense TF32-QK, same shape | 0.05338–0.05350 | 0.01728–0.01754 | 0.01728–0.01744 | 9.06e-6 |
| Causal/scaled scalar strict, same shape | 0.05949–0.06061 | 0.01776–0.01798 | 0.01776–0.01795 | 1.79e-7 |

The #43/#44 and negative-scale rows used five CUDA graph replays per seed and mode. The GPT fixture used a supplied structural lower-triangular mask, checked before timing, and the archived post-dot scale of 1/√96. Both variants are substantially slower than compiled Torch at this geometry.

This package does not include a fused path for #31 (VisionAttention, 8 pairs × 16,384 × 32). On GH200 the #31 fused attention cores took 158–248 ms against about 13.5 ms for compiled Torch (jobs 1191347 and 1191685). The guarded full model was slower than the original KCert branch: 158–159 ms against 128 ms for strict FP32, and 159 ms against 142–143 ms for TF32 (job 1191685). The #31 binder, its replays and its rows in [vista-1191347.json](vista-1191347.json) are therefore omitted, and #31 keeps its existing schedules.

Build on the pinned compiler host and replay the same cubin on GH200. `--tf32-qk` selects the TF32-QK policy on both commands.

```sh
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --model 28 --build outputs/sdpa-28 --build-only
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --model 28 --build outputs/sdpa-28 --replay
```

### Wider caller bounds and the Hopper warp schedule

`wide_inputs=True` selects a Q/K contract using the head dimension and the actual signed FP32 post-dot scale word. The compiler checks the source contract at binding and checks the supplied words during `Session.validate_caller`. All variants require finite `|V| < 1` and at most 16,384 keys.

| Input to the score operator | Strict upper bound on `abs(Q)` and `abs(K)` |
| --- | ---: |
| Explicit `abs(scale) <= 1/8`, any supported head dimension | 1 |
| Other supported scales, `D <= 64` | 0.5 |
| Other supported scales, `65 <= D <= 128` | 0.25 |

Without `wide_inputs`, the Q/K bound is 0.25 throughout. For widened inputs, `WideScore.sdpa_wide_prefix_row` bounds each signed output coordinate against direct-division materialized attention by 0.0062 in strict FP32 and 0.027 with TF32-RNA dot operands. Against the ordered strict online source, the widened TF32 bound is 0.0332. The bounds include each FP32 post-dot multiply and apply to dense and structural causal rows.

`variant="tf32_mma"` uses two Hopper warps for the 64×64 QK tile. Each warp executes `mma.sync.m16n8k8.row.col` over staged TF32-RNA Q/K. It also distributes the FP32 PV numerator across output dimensions with ordered FMA over live keys. The native selector requires zero or normal Q/K words, `D` divisible by 32 and sufficient opt-in shared memory for `1,024*D + 16,640` bytes. `MmaScore.sdpa_mma_scaled_scores` bounds a conforming native dot, `MmaRow.sdpa_mma_prefix_row` proves the 0.027 materialized and 0.0332 ordered-source output bounds, and `WarpPv.sdpa_pv_all_tiles` preserves the numerator words under the shared-tile publications. The target premises are Hopper TF32 MMA numerical conformance and an instruction response on admitted operands.

```sh
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --gpt-causal --wide-inputs --mma --build outputs/sdpa-gpt-mma --build-only
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --gpt-causal --wide-inputs --mma --build outputs/sdpa-gpt-mma --replay
```

The updated replay checks Q/K/V immutability and guards around all four tensors. It poisons the output and verifies that graph replay restores every output bit. It reports matched eager and compiled Torch for both backend settings. The measurements above from 1191347 use the original cooperative schedules and their original, narrower caller bounds.


### External GPT masks

The public Hopper L3 exporter accepts `attention_cut="strict"`, `"tf32_qk"`, `"tf32_mma"`, `"strict_warp"`, or `"tf32_mma_pruned"` for #28, #32, #43 and #44. Set `wide_attention_inputs=True` to select the wider caller contract. For #43/#44 the source checker checks the original six decoded stages, including the scale word, the external 1024-word mask row pitch, the -infinity fill, and the 512-key reduction. K is already packed at the attention boundary. Core timings exclude this pack and the model projections.

The GPT softmax source reduces 16 values per lane followed by five oriented tree levels across 32 lanes. It multiplies each exponential by one FP32 reciprocal. The probability proof covers both captured packet widths and the dot against all 512 original value rows, including masked suffixes. A valid external mask has exactly +1 on the live prefix and either sign of zero outside it. Public caller validation checks the actual memory. A raw kernel traps on an invalid row. The full-model guarded replay runs the archived score/softmax/value fallback on other masks or inadmissible projected Q/K/V values, and keeps the original prefix and suffix. It synchronizes the guard and selects an attention path on every input. Its reports include original and guarded timings, branch selection, and matching eager and compiled Torch errors at the two KernelBench model tolerance tiers.

`strict_warp` distributes the exact ascending-depth FP32 score accumulations and the ordered FP32 PV over warps. `tf32_mma_pruned` skips inactive tiles with a warp-uniform predicate. Both require a head dimension divisible by 32. The new selectors share the tensor-core schedule's dynamic shared-memory capacity check. The strict warp path accepts subnormal Q/K and carries the FP32 policy.

```sh
python -m bench.kernelbench.l1.gemm.sdpa.fused_replay --gpt-capture 43 --wide-inputs --mma --build outputs/sdpa43 --build-only
python -m bench.kernelbench.l1.gemm.sdpa.guarded_gpt --build 43 --original outputs/sdpa43-original
python -m bench.kernelbench.l1.gemm.sdpa.guarded_gpt --replay --original outputs/sdpa43-original --core outputs/sdpa43 --control pinned
```

### Norm-checked original attention inputs

Set `norm_attention_inputs=True` on the public L3 export for the captured #43/#44 cut. The replay driver accepts `--norm-inputs`. The compiler checks the physical Q and packed K rows against integer upper bounds for their squared Euclidean norms. It rounds each magnitude up to units of 1/256 and accumulates squared bins in integer arithmetic. Signed Q/K components must have magnitude below 4. Native MMA also requires normal or zero Q/K. The strict variants accept finite subnormal inputs. The guard reads the external GPT mask and projected inputs on every full-model dispatch.

| Source arithmetic and geometry | Q squared norm cap | K squared norm cap | V magnitude bound | Absolute error bound per attention output coordinate |
| --- | ---: | ---: | ---: | ---: |
| #43/#44 strict archive, strict FP32 schedule | 128 | 128 | <4 | 0.0248 |
| #43/#44 strict archive, native TF32 QK | 128 | 128 | <4 | 0.108 |
| #43/#44 TF32 archive, native TF32 QK | 128 | 128 | <4 | 0.024 |

The GPT TF32 source applies round-to-nearest-away TF32 to both QK inputs and uses three ordered FP32 FMAs per PV term from the high and low parts of each operand. Select it with `--gpt-capture 43 --archived-tf32-source --norm-inputs --mma` (or model 44). Build the corresponding full original with `guarded_gpt --build 43 --archive-track tf32`. The replay checks the archive and fused receipt agree. It reports the full original against each Torch reference, the selected branch and the actual candidate/reference arithmetic. These absolute proof bounds cover the attention output. Full-model acceptance uses separate measured KernelBench comparisons.
