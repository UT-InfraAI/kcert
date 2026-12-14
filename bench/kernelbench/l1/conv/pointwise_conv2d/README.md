# KernelBench FP32 pointwise 2D convolution (L1 #87)

This study tracks [issue #396](https://github.com/ut-infraai/kcert/issues/396), part of round 8 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `nn.Conv2d(64, 128, kernel_size=1, bias=False)` to an FP32 input `[16,64,1024,1024]` (4 GiB). The output is `[16,128,1024,1024]` (8 GiB, exactly 2^31 words).
[problem.json](problem.json) records the source, evaluator and MIT-license hashes at KernelBench `423217d9`.

**Status: parity (within 2.7%), not a win.** With the upgraded shared TF32 printer, the registered schedule `contraction.tf32_mma [32768]` selects the tensor-core kernel at the original shape. It runs in **8.936 / 8.932 ms** against eager PyTorch (cuDNN's cutlass TF32 GEMM) at 8.737 / 8.691 ms and warmed `torch.compile` at 24.52 / 24.44 ms (seeds 20261026 / 20261027). That is **0.978× / 0.973×** of eager, the faster baseline. Before the upgrade, the scalar fallback ran in 657 ms.

The printer changes are in [#396](https://github.com/ut-infraai/kcert/issues/396) and summarized under [Results](#results). A data-movement ceiling for this schedule is measured below.

## Pinned reference settings

The pinned evaluator compares with `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` and calls `set_seed(42)` before building the model. It sets no precision flags, so PyTorch's defaults apply (`cudnn.allow_tf32=True`, `matmul.allow_tf32=False`). With torch 2.11.0+cu128 and cuDNN 9.19.0, the profiler shows:

| Setting | Kernels | Time |
|---|---|---:|
| eager, pinned | cuDNN `cutlass_80_tensorop_s1688gemm_256x64_16x4_nn_align4` (**TF32** `mma` m16n8k8) | 8.58 ms kernel, 8.66–8.86 ms per call |
| warmed `torch.compile`, pinned | Triton NHWC copy, `cutlass_80_tensorop_s1688gemm_128x128_16x5_tn_align4`, Triton copy back | 24.4–24.7 ms |
| eager, TF32 off (secondary) | `_5x_cudnn_ampere_scudnn_128x64_relu_interior_nn_v1` (FP32 SIMT) | 16.1–16.5 ms |

Compiled output is bitwise equal to eager. The TF32-off FP32 output fails the pinned criterion against the pinned TF32 reference on **315,645,489 of 2,147,483,648** outputs (seed 20261026). A strict FP32 source therefore cannot meet the target, and the TF32 path is required.

## Source and numerical policy

A 1×1 convolution on contiguous NCHW data is the Conv1d of `contraction.tf32_mma` ([#366](https://github.com/ut-infraai/kcert/issues/366), [TF32 contraction](../../../../../docs/TF32_MMA_CONTRACTION.md)) with kernel width 1 over the flattened length `L = H*W = 2^20`.

[workload.py](workload.py) generates the source:

- Row `r = b*128 + oc` reads weight row `oc` in the original `[128,64,1,1]` layout.
- Output `(r, j)` is 64 FMAs from `+0` in increasing `ic`: `acc = fma(rna(w[oc,ic]), rna(x[b,ic,j]), acc)`.
- `rna` is `tf32-rna/v1`, spelled as integer operations.
- The source, contract and witness are textually identical to `test/compiler/tf32_mma_cases.py` with `kernel=1` (local test).
- The contract permits every row prefix up to capacity. It requires initialized readonly input and weight views, and a writable output separated from both.

The session is bound to `a100-tf32-mma/v1`. `source_api_tf32_mma_refinement` ([Tf32MmaNativeRefinement.v](../../../../../src/numerics/output/Tf32MmaNativeRefinement.v)) bounds every published word against this source chain within `tc_output_budget`. It does so under the device premises `a100_mma_tf32_numerical_conformance` and `mma_tf32_native_responds`, which are hypotheses, not axioms.

**Policy against the pinned reference.** The pinned reference is TF32, so the declared TF32 budget applies, and the completion criterion is the pinned allclose against actual eager under PyTorch defaults. On the measured inputs, eager TF32 lies within the declared budget of the source chain on every output. TF32-off FP32 falls outside it on 1.62 G outputs. No universal PyTorch equivalence is claimed.

## Results

### What changed in the shared TF32 printer (#396)

1. **Selection bound.** `tc_bound_siteb` required `output_extent < 2^31` (never used by the proof), `(upper-1)*LOUT < 2^31` and `input_extent < 2^31`. The #87 caller bound gives `(upper-1)*LOUT = 2048*2^20 = 2^31` and an output view of exactly 2^31 elements, so both of the first two failed. The proof of `source_api_tf32_mma_refinement` only needs `tc_source_sizes` (every source index below 2^62). Selection now checks exactly that bound at `upper-1` (`tc_sizes_boundb`). The printed kernel computes all indices in 64 bits.
2. **Guard window.** The machine guard `tc_guardb` (spec/machine/Tf32MmaContraction.v) read 68 positions per channel for every kernel width. It now reads the tile window `64+KW-1` (`tc_window`), which is 64 for KW=1. The numerical proofs only used positions inside the window. For KW=1 this removes a partial 32-byte sector per input row and tile, about 8% of the time.
3. **Printed kernel, inside the printer boundary.** The machine model is otherwise unchanged:
   - rounded input words are staged in channel-pair rows, so one 64-bit shared load gives both B registers;
   - prefetch is branch-free, with 128-bit loads under a runtime 16-byte alignment test and `L mod 4 = 0`, and a second, 32-bit copy of the tile loop otherwise;
   - outputs leave the per-warp staging with 128-bit row stores (16-byte aligned output and `LOUT mod 4 = 0`), and with guarded 32-bit stores otherwise;
   - the shared buffers are declared 16-byte aligned.
4. **Grid.** The pass grid stays a free parameter (1 to 65535). For this memory-bound shape, a large grid (16384 or 32768) beats one block per SM: 8.94 ms against 9.72 ms at grid 108.

### Registered schedule at the original shape

The registered schedule is `contraction.tf32_mma [32768]`. It is reconstructed from source and history in a fresh process before every build. Contract-facts emission selects the TF32 kernel: 128 `mma.sync` (64 per tile loop), grid 32768 × 256, 128 registers, 35,872 B of static shared memory.

Every original-shape gate passes, for both seeds and for active rows 2048, 1025 and 0:

- every output lies within the declared budget of the TF32 source chain, evaluated on the device in FP64; the largest distance is 4.35% of the limit;
- 256 sampled outputs per full and partial case pass the exact integer contract of [mma_tf32_contract.py](../../../../../runtime/numerics/mma_tf32_contract.py), with worst use 1.5% / 2.0%;
- the pinned allclose against eager TF32 has **0 violations**;
- all input bytes (regenerated), all weight bytes, every 4096-byte guard and the inactive outputs (poison `0xA5`) are unchanged.

Medians are matched resident device-event scopes: 40 interleaved samples per operation (2 rounds × 20, 5 warmups per round), only the benchmark process on GPU 1 (seed 20261026, seed 20261027).

| Seed | KDSL g32768 | KDSL g16384 | KDSL g108 | Eager (pinned TF32) | Compile (pinned TF32) | Eager / compile, TF32 off |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | **8.936** (sd 0.034) | 8.955 | 9.715 | 8.737 (sd 0.027) | 24.52 | 17.61 / 88.20 |
| 20261027 | **8.932** (sd 0.029) | 8.955 | – | 8.691 (sd 0.063) | 24.44 | 17.38 / 88.05 |

Label: **parity (within 2.7%)**, 0.978× and 0.973× of the faster baseline. It is not a win.

### Ceiling

The operator moves 12 GiB of compulsory traffic (4 GiB in, 8 GiB out). Unverified CUDA copy kernels with the same data movement (`out[b,oc,p] = x[b,oc mod 64,p]`, 8-batch prefix, timed in the same process as eager) give the ceiling of this tile schedule:

| Copy kernel (unverified, diagnostic) | × eager |
|---|---:|
| persistent, 64-position tiles, grid 108 (the old schedule's shape) | 0.93 |
| persistent, 64-position tiles, staged through shared memory, grid 16384 | 0.98 |
| one 64-position tile per block, 128 rows | 0.99 |
| one 256-position tile per block, 128 rows | 1.00 |
| TF32 kernel (this printer), grid 16384 | 0.97 |

So the TF32 kernel is within about 1–2% of a pure copy with its own tile shape. Only a larger position tile (256 positions, as cutlass's 256×64 tile) reaches eager, and the machine model fixes the tile at 64 positions. Further prototypes that did not help: deeper register prefetch (2 tiles), 3 blocks per SM (`minnctapersm 3` spills, 0.82×), one tile per block (0.72×), and 64-bit direct accumulator stores without staging (0.59×).

### Small checks

run.py records two refusals. The strict (unrounded) source in a TF32 session is refused with `unproved-premise`. An exact session maps the stage but emits 0 `mma.sync`.

It checks three geometries natively, `(32,16,8,70)`, `(48,32,64,130)` and `(17,16,8,64)`, plus the short model geometries `(32,16,8,12)` and `(17,16,8,10)`:

- five value families: uniform, specials, RNA ties, subnormals, and one unguarded tile;
- activity 0, 1, OC+1 and rows;
- pointer residues 0 and 4, with 4096-byte guards.

On the upgraded compiler, all **108 native callers** pass the declared contract, with worst error at 11.3% of the budget. Inputs, weights, inactive outputs and guards are unchanged. Two sets of modeled callers equal the exact source chain: 32 of the original source, and 14 of the mapped stage on the short rows. Results: evidence/native-small.json.gz.

The shared native check (`test/native/check_tf32_mma_conv1d_api.py`) adds a guard-window boundary family and two geometries on the 128-bit paths; 133 native callers pass. Compute Sanitizer memcheck (`--launch-timeout 0`) reports **0 errors** over the #87 smoke launches and over the complete shared native check: all five geometries and 133 callers, including the 128-bit fetch and store paths.

## Identities

- KDV: branch `claude/tf32-printer-396`, compiler commit `68045ced` on main `340cdb78`.
- Native public compiler: `source_core` SHA-256 `1979c475ce87f5a50499ca02e8bea30264955d152252ecacf7ce341a62e4f0c9`; build identity `3b2ba1d69a236f0f55a6b63286c7e783f4b23d06f2153dae1a897b5db0a7ec55`.
- Original source `3795ef28…39b8`, contract `dea8ff22…a960`. Selected cubin `c79d5053789837a6221f67934a94dbc14671abf62b08bbeba1a78a6ba799b659`, receipt `28f94c4d…a237`.
- Device: A100 80GB PCIe `GPU-REDACTED`, driver 580.178.04. torch 2.11.0+cu128, cuDNN 9.19.0, CUDA 12.3 backend with `fp_contract=off` and no fast math.
- Constructions, replays, builds and emissions: evidence/ (`b16-g32768-*`).

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_pointwise_and_separable_conv2d.py
P=bench/problems/kernelbench_pointwise_conv2d
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 $P/run.py --native --output OUT/small
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python $P/experiment.py \
  --output OUT/full --grids 108,16384,32768 --label original-seed20261026 --seed 20261026
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python $P/experiment.py \
  --output OUT/full --grids 16384,32768 --label original-seed20261027 --seed 20261027
```

The original input and oracles exist only in device memory. Scratch outputs were kept under `<outputs>/issue-396/` and deleted after the evidence was copied.
