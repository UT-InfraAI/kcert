# KernelBench FP32 depthwise-separable 2D convolution (L1 #86)

This study tracks [issue #397](https://github.com/ut-infraai/kcert/issues/397), part of round 8 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model has two stages, both without bias, applied to an FP32 input `[16,64,512,512]` (1 GiB):

1. a depthwise `nn.Conv2d(64, 64, 3, stride=1, padding=1, groups=64)`;
2. a pointwise `nn.Conv2d(64, 128, 1)`.

The output is `[16,128,512,512]` (2 GiB). [problem.json](problem.json) records the source, evaluator and MIT-license hashes at KernelBench `423217d9`.

**Status: target met (win).** With the upgraded TF32 printer of [#396](https://github.com/ut-infraai/kcert/issues/396), the registered two-stage schedule (depthwise `n-b768-t1`, pointwise `contraction.tf32_mma [16384]`) runs the original shape in **4.318 / 4.318 ms**. Eager PyTorch, the faster baseline, takes **6.380 / 6.351 ms** and warmed `torch.compile` 7.847 / 7.724 ms (seeds 20261026 / 20261027). That is **1.477× / 1.471×** over the faster baseline. Before #396 it ran in 4.531 / 4.517 ms (1.375× / 1.381×). Since #417, the two stages also run as one checked mixed `SourcePipeline` in **4.451 / 4.443 ms** (1.43× over eager), with complete native checks; see Composition.

## Pinned reference settings

The pinned evaluator compares with `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` and calls `set_seed(42)` before building the model. It sets no precision flags, so PyTorch's defaults apply (`cudnn.allow_tf32=True`, `matmul.allow_tf32=False`, `cudnn.benchmark=False`).

With torch 2.11.0+cu128 and cuDNN 9.19.0, the profiler shows:

| Stage | Pinned kernel | TF32 |
|---|---|---|
| depthwise | `at::native::conv_depthwise2d_forward_kernel<3, float, int>` (PyTorch's own kernel, not cuDNN) | no: FP32 FMA, unaffected by `allow_tf32` |
| pointwise | cuDNN `cutlass_80_tensorop_s1688gemm_256x64_16x4_nn_align4` | **yes**: `mma` m16n8k8 TF32 |
| pointwise, TF32 off (secondary) | `_5x_cudnn_ampere_scudnn_128x64_relu_interior_nn_v1` | no |

The depthwise kernel skips a padded tap; it does not multiply it by zero:

```
if (h_in >= 0 && h_in < H && w_in >= 0 && w_in < W) value += w * x;
```

Warmed `torch.compile(fullgraph=True)` copies the input to NHWC with Triton and runs `conv2d_c1_k1_nhwc` for the depthwise stage. It then runs the same cutlass TF32 GEMM and copies back. Its output is bitwise equal to eager.

## Sources and numerical policy

[workload.py](workload.py) generates both stages. The small checked fixtures are [depthwise.mlir](depthwise.mlir) and [pointwise.mlir](pointwise.mlir), with their contracts and witnesses.

**Stage 1, exact policy.** Plane `p = b*64 + c` reads weight row `p mod 64` in the original `[64,1,3,3]` layout. Output `(p, oh, ow)` starts from `+0`, and its taps run in `(kh, kw)` order:

```
acc = select(inside, fma(w[c,kh,kw], x[p, row, col], acc), acc)
```

- `inside` is `1 <= oh+kh <= H` and `1 <= ow+kw <= W`.
- The load uses `row = (oh+kh+H-1) mod H` and `col = (ow+kw+W-1) mod W`. These equal `oh+kh-1` and `ow+kw-1` for every inside tap, and they stay in the plane for the discarded ones. Interval admission therefore bounds the address.
- A first form clamped the coordinates with `select`/`subi`, and admission refused it at the load (`no-instruction-admission-rule`).

This is exactly PyTorch's loop: the same order, FMA contraction and skipped padded taps. Policy: **exact**. Every original-shape intermediate word is compared bitwise with a strict oracle and with actual `model.depthwise(x)`; both comparisons show 0 mismatches.

**Stage 2, policy `a100-tf32-mma/v1`.** This is the KW=1 TF32 Conv1d source of the [#87 package](../pointwise_conv2d/README.md) over `L = H*W = 262144`. Row `r = b*128 + oc` reads stage 1's output `d` in place and weight row `oc` in the original `[128,64,1,1]` layout. Each output takes 64 FMAs from `+0` in increasing `ic`:

```
acc = fma(rna(w), rna(d), acc)
```

Here `rna` is `tf32-rna/v1`, spelled as integer operations. `source_api_tf32_mma_refinement` ([Tf32MmaNativeRefinement.v](../../../../../src/numerics/output/Tf32MmaNativeRefinement.v)) bounds every published word against this source chain within `tc_output_budget`, under the device premises `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds`. Both premises are hypotheses, not axioms.

**Numerical policy against the pinned reference:**

- **Depthwise:** exact (bitwise).
- **Pointwise:** the declared TF32 budget, against the TF32 reference. The completion criterion is the pinned allclose against actual eager under PyTorch defaults.

On both seeds, the KDSL output is **bitwise equal to the pinned eager output on all 536,870,912 words**. This is measured, not proved. Eager TF32 also lies within the declared budget of the source chain on all outputs. TF32-off FP32 does not: it falls outside on 425.6 M outputs and fails the pinned criterion on 28.75 M. No universal PyTorch equivalence is claimed.

**Composition (#417).** The two stages run as one checked mixed `SourcePipeline` (pipeline.py, [docs/SOURCE_PIPELINES.md](../../../../../docs/SOURCE_PIPELINES.md#mixed-policy-pipelines)). Until #417, `SourcePipeline` admitted exact-policy stages only and refused this pair with `pipeline stages must share the exact compiler, target and pins`.

The pipeline caller has seven arguments: `x`, the depthwise weight, `d`, the pointwise weight, the output, the active planes and the active rows. The pointwise stage declares `d` as produced by stage 0, and its weight as an untouched caller argument.

The extracted checker's soundness theorem, `source_mixed_pipeline_bound_check_sound` in [Tf32PipelineStage.v](../../../../../src/numerics/output/Tf32PipelineStage.v), takes `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds` as hypotheses. For every accepted caller, every pipeline result chains two relations:

- stage 0 is byte-equal to the depthwise source run;
- every published stage-1 word equals, or lies within `tc_output_budget` of, the TF32 source chain on the memory stage 1 read.

Every stage's contract and initialized-memory frame also hold. `source_mixed_pipeline_exact_prefix` shows that this memory is the exact depthwise result, so the budget is relative to the exact intermediate.

Earlier, the two stages ran as separately verified sessions, and the composition was argued from the two per-session theorems. The timings below come from that launch path: two receipt-bound launches in order on one stream, with the same cubins.

**Mixed-pipeline checks (CPU, no GPU):**

- run.py admits the small pipeline and compares the composed original sources with the oracles. It covers three value families and four activities: 12 callers at `(2,8,16,5,14)`. It also applies the declared-relation comparator to the modeled bytes, replays the pipeline record from fresh sessions, and checks that the scheduled candidates compose to the same bytes on `(1,8,16,3,4)`, where the mapped depthwise model is bounded.
- original_pipeline.py reconstructs the selected original-shape schedules (`dw n-b768-t1`, `pw g16384`). Their contract-facts emissions are byte-identical to the committed `evidence/*-candidate.mlir.gz`. The script then admits them as one mixed pipeline over the original 1 GiB / 2 GiB table:
  - full, zero and partial activity are accepted;
  - an unreadable intermediate and an output aliasing the intermediate are refused;
  - a fresh-session replay passes.

  The result is in evidence/original-pipeline.json.

**Native pipeline checks and timing** (native_pipeline.py, with the torch side in native_pipeline_torch.py). Every launch goes through the pipeline launcher: verified receipts, one ordered stream and 4096-byte external guards. Each launch is checked by a comparator of the declared stage relations. Results below use the #396 printer (main `72fe3339` merged into the branch). The original shape uses the registered pointwise schedule `contraction.tf32_mma [16384]`.

- **Small callers** (evidence/pipeline-native-small.json, on main `8e469afb`, before the #396 printer): **208 A100 callers** pass `runtime.launch.pipeline.check` with `pipeline.check_native`. They cover the 13 #82 value families × 4 activities × pointer residues 0 and 4, at `(2,8,16,5,14)` and `(3,8,16,4,17)`.
  - Every `d` word equals the exact depthwise word (NaN families compare by class).
  - Every output is within the declared TF32 budget, worst 10.9% of it.
  - Inputs, weights, inactive words, allocation tails and guards are unchanged.
- **Compute Sanitizer on the #396 printer** (evidence/pipeline-memcheck.log, evidence/pipeline-sanitized-small.json): memcheck with `--launch-timeout 0` reports **0 errors** over 6 pipeline callers, that is 12 kernel launches (uniform, quiet NaN and subnormal families). The same 6 callers also pass the declared-relation comparator. The full 208-caller set has not yet been repeated on this printer; the GPU lock was too contended.
- **Original shape**, two seeds (evidence/pipeline-original-seed20261026.json.gz, evidence/pipeline-original-seed20261027.json.gz). Each seed runs at 1024/2048, 576/1025 and 0/0 active planes/rows. The read-back device bytes are checked in a separate torch process:
  - `d` has 0 mismatches against the strict oracle and against `model.depthwise`;
  - 0 outputs fall outside the declared budget (max 4.6% of the limit);
  - the pinned allclose against eager TF32 has 0 violations, and all 536,870,912 words are bitwise equal to eager;
  - the input bytes, weights, inactive words and allocation tails are unchanged.

  The comparator also runs after every timed measurement.

| Seed | KDSL single pipeline | Eager (pinned TF32) | Compile (pinned TF32) | Speedup over eager |
|---|---:|---:|---:|---:|
| 20261026 | **4.451** | 6.354 | 7.669 | 1.43× |
| 20261027 | **4.443** | 6.361 | 7.672 | 1.43× |

All times are device-event medians in ms, over 2 alternating rounds × 20 samples per operation after 5 warmups.

- The KDSL scope is `runtime.launch.pipeline.measure`: CUDA events around one ordered launch of both stages.
- Eager and warmed `torch.compile` are timed by the same scheme in a separate torch process. Unlike the confirmations below, the two are not interleaved in one process.
- The single-pipeline scope is about 0.13 ms slower than the two-session scope of the #396 confirmation (4.318 ms). That scope launched resident stages through torch streams, while this one adds the launcher's two driver launches inside the event scope. Before #396 (pointwise g108), the single pipeline ran in 4.677 / 4.664 ms.
- The result is still a repeatable **win** over the faster baseline (eager).

## Schedules

| Stage | Registered history | Launch | Resources |
|---|---|---|---|
| depthwise | `index.narrow_readonly` 32 at `[11,3,0]`; `loop.unroll_hint` 9 at `[11,3,0]`; `loop.map_output_folds_tiled [1024,768,1]` `static_launch` at `[11]` | 1024 × 768 | 40 registers, no spills, stack or shared memory |
| pointwise | `contraction.tf32_mma [108]` | 108 × 256 | 128 registers, 36,896 B static shared memory, 64 `mma.sync` per tile step set |

Both are reconstructed from source and history in a fresh process before every build.

Screens use 8 samples per operation, and every plan passes the complete validation:

| Plan | Median (ms) |
|---|---|
| depthwise b768 / b512 / b384 / b256-t2 / b1024 (all `n-…-t1`, unroll 9) | 2.01 / 2.07–2.13 / 2.16 / 2.14 / 3.61 |
| depthwise with pinned backend recipe `range32` / `range` | 2.010 / 2.007 (no gain) |
| pointwise grid 108 / 216 / 432 | 2.47 / 2.55 / 2.51 |
| pointwise, contract alignment 16 | 2.66 (no gain) |
| whole operator: dw b768 + pw g108 / g216; dw b512 + pw g108 / g216 | **4.518** / 4.675; 4.649 / 4.702 |
| PyTorch depthwise stage alone / pointwise stage alone | 3.90–4.12 / 2.19–2.25 |

## Identities

- KDV: branch base `7a27ea79`, merged with main `6df66186`.
- Native public compiler on the merged tree: `source_core` SHA-256 `447f1e197192cc6f5d5eee100d8b87f5629a77575fa1a60954c0cf0a68900bb8`; build identity `99a3fcb13fb700bc19df1fb79c1575672c7fa85043a1486719bae3a7a12d8f60`.
- Depthwise source (full shape) `25c0faa7…f35e`, contract `68088a6b…4281`. Selected cubin `954fb57b10364e606fe3cbdd83d2c591726bb92a2da05efb344f2a026bb401d5`, receipt `5e369edf…8a8a`.
- Pointwise source (full shape) `0207c399…0800`, contract `541d22ab…0692`. Cubin `c244faad2e1ebef52efcca55dd98b426dc3a52f89f8cfb2c0f64f0488fd86ab2`, receipt `7e7febf5…a4c5`.
- Effect of the merge. #393 drops the 4-byte alignment prologue from contract-facts emission, so the emitted MLIR changed. Both selected cubins and PTX are nevertheless **byte-identical** to those built on `7a27ea79`, with compiler `f5e9406d…f5e1` and receipts `650ce855…` / `df25c759…`.
- The pre-merge confirmations are kept as `pre-merge-confirmed-seed*.json.gz`: 4.554 / 4.537 ms against eager 6.356 / 6.402 ms, so 1.396× / 1.411×.
- Device: A100 80GB PCIe `GPU-REDACTED`, driver 580.178.04. torch 2.11.0+cu128, cuDNN 9.19.0, CUDA 12.3 backend with `fp_contract=off` and no fast math.

Full hashes, schedules and bindings are in evidence/: `*-construction.json.gz`, `*-replay.json.gz` and `*-candidate.mlir.gz`.

## Correctness gates

**Small callers** (run.py, evidence/native-small.json.gz; run on the merged compiler, with the same results as before the merge):

- Stage 1 runs on four geometries: `(2,8,_,5,14)` and `(3,8,_,4,17)` (composition geometries), plus `(2,2,_,4,5)` and `(1,3,_,3,6)` (also mapped-model). It covers the 13 #82 value families (uniform, mixed signs, zeros, negative-zero products and weights, subnormals, infinities, opposite infinities, infinity × 0, NaN, overflow, cancellation, fused rounding) with 0, 1, capacity−1 and capacity active planes.
- Every caller is checked byte for byte (input, weight, output and 4096-byte guards) against the integer-rational oracle [reference.py](reference.py). Bytes are exact, except that NaN-producing families compare NaN by class. The checks cover:
  - 208 modeled callers of the source;
  - 104 callers of the mapped candidate's bounded model execution (last two geometries);
  - **416 A100 callers** at pointer residues 0 and 4.
- Stage 2 runs the #87 small checks at each composition geometry: 48 native callers, worst error at 13% of the declared budget.
- Composition: native stage 1 output feeds native stage 2 at activity 0, 1, OC+1 and rows. Stage 1 is bitwise equal to the oracle, and stage 2 outputs pass the declared contract (worst 10% of the budget).
- At the time, the checked `SourcePipeline` refused the pair. Since #417 it admits them as one mixed pipeline (see Composition).

Compute Sanitizer memcheck reports **0 errors** over 41 instrumented launches: 24 depthwise, 5 composition and 12 pointwise.

**Original shape** (each seed): validation covers 1024 planes / 2048 rows, then 576 / 1025, then 0 / 0.

- Every intermediate word equals the strict device oracle and actual `model.depthwise` (0 mismatches).
- Every output lies within the declared budget of the TF32 source chain on the oracle's `d`, evaluated on the device in FP64. The largest distance is 4.6% of the limit. 256 sampled outputs per full and partial case pass the exact integer contract of [mma_tf32_contract.py](../../../../../runtime/numerics/mma_tf32_contract.py), with worst use 1.6% / 1.9%.
- The pinned allclose against eager TF32 holds with 0 violations and maximum difference 0.
- All 1 GiB of input bytes (regenerated), all weight bytes and every 4096-byte guard are unchanged, as are the inactive intermediate planes and inactive outputs (poison `0xA5`).

## Performance

These are matched resident device-event medians: 40 interleaved samples per operation (2 rounds × 20, with 5 warmups per round). Only the benchmark process held GPU 1 (seed 20261026, seed 20261027). The KDSL scope contains both stage launches.

On the #396 compiler (`68045ced`):

| Seed | KDSL dw b768 + pw g16384 | dw b768 + pw g32768 | dw b768 + pw g108 | Eager (pinned) | Compile (pinned) | Eager / compile, TF32 off |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | **4.318** | 4.357 | 4.492 | 6.380 | 7.847 | 8.527 / 24.07 |
| 20261027 | **4.318** | – | 4.481 | 6.351 | 7.724 | 8.466 / 23.98 |

- The stage breakdown for the selected plan is 2.17 ms (depthwise) and 2.20 ms (pointwise). The pointwise stage was 2.42 ms before #396; cuDNN's cutlass GEMM takes 2.19–2.25 ms.
- Every original-shape gate passes for each pointwise grid: 0 pinned-allclose violations, and the largest distance is 4.6% of the declared budget.
- Pointwise cubin: `4820290c2db887defdb46a59771d13df9f21b8dde3cec4b43d093d9fee0199d3`; construction, replay, build and emission are in `evidence/pw-g16384-*`.
- The previous confirmations are kept as `pre-396-confirmed-seed*.json.gz`.
- The small-caller checks above were run with the earlier printer. The upgraded printer is covered by the #87 small checks and by the shared native check.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_pointwise_and_separable_conv2d.py
PYTHONPATH=. python3 test/compiler/test_mixed_source_pipeline_api.py      # mixed pipeline API (#417), CPU
PYTHONPATH=. python3 bench/problems/kernelbench_depthwise_separable_conv2d/original_pipeline.py --output OUT/pipeline
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_depthwise_separable_conv2d/native_pipeline.py small --output OUT/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_depthwise_separable_conv2d/native_pipeline.py original --seed 20261026 --output OUT/native --scratch NFS_SCRATCH
P=bench/problems/kernelbench_depthwise_separable_conv2d
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 $P/run.py --native --output OUT/small
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python $P/experiment.py \
  --output OUT/full --depthwise n-b768-t1,n-b512-t1 --grids 108 --label confirmed --seed 20261026 --repetitions 20 --rounds 2
```

The original input, intermediate and oracles exist only in device memory. Scratch outputs were kept under `<outputs>/issue-396/` and deleted after the evidence was copied.
