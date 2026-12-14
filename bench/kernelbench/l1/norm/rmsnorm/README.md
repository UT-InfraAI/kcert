# KernelBench FP32 RMSNorm

This package tracks [issue #286](https://github.com/ut-infraai/kcert/issues/286), part of tracker [#264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `x / torch.sqrt(torch.mean(x ** 2, dim=1, keepdim=True) + 1e-5)` on FP32 input `[112, 64, 512, 512]`.
Input and output each hold 1,879,048,192 elements, which is 7,516,192,768 bytes.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`.
The pinned evaluator uses `torch.allclose(atol=1e-4, rtol=1e-4)` for FP32.

## Source program

[workload.py](workload.py) generates one ordinary KDSL source for any static capacity `[batches, features, positions]`.
The [small fixture](source.mlir) uses `[2, 4, 5]`; the original shape is `[112, 64, 262144]`, with the 512×512 plane flattened into positions.
Each `(batch, position)` pair is one output owner. Each owner computes:

```text
total = sum_f x[n,f,p] * x[n,f,p]     increasing f, from +0
rms   = sqrt(total / 64 + fp32(1e-5))
out[n,f,p] = x[n,f,p] / rms           for every feature f
```

Every operation is one strict FP32 operation: multiplication, addition, division by the feature count, addition of `0x3727C5AC` (the FP32 rounding of `1e-5`), nearest-even `math.sqrt` from #250, and one `arith.divf` per feature.
There is no reassociation, reciprocal substitution or fast-math flag.
The source writes the 64 feature stores explicitly; store `f` uses `batch*64*P + f*P + p`.

The [contract](contract.json) allows every active batch prefix up to capacity. The readable input is fully initialized, the output is separated from it, and the alignment is four bytes.
The compact [witness](witness.json) uses zero active batches only to establish satisfiability.

PyTorch's mean uses a different addition tree from the source's increasing feature order.
Agreement with the actual pinned Model is therefore a separate finite check under the pinned criterion; it is not part of the proof.
The squares are nonnegative, so the ordered sum has no cancellation. [Results](#results) records a maximum relative RMS error of 4.1e-7 against FP64.

## Registered schedule

The selected plan `g112.b128.t2048.u64` in schedule.py applies three registered passes to the unchanged source:

1. `index.narrow_readonly` (i32) at the feature fold `[71, 1, 0]`;
2. `loop.unroll_hint` 64 at the same fold;
3. `loop.map_output_folds_tiled [112, 128, 2048]` with `static_launch` at the batch loop `[71]`.

Step 3 accepts the 64 stores per owner only with the shared strided-store extension from this branch. Without it, the pass refuses the fused source with `unproved-premise`.
The launch has 229,376 blocks of 128 threads, with one position per thread.
With the fold fully unrolled, LLVM forwards the 64 fold loads to the 64 feature loads. The PTX therefore has 64 `ld.global` and 64 `st.global`, 64 `div.rn.f32` and one `sqrt.rn.f32`, and the kernel reads the input once.

## Reproduce

Build the proofs and the public compilers from this checkout:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 test/compiler/test_strided_output_fold_source_api.py
```

run.py checks small callers:

- three shapes: `[2,4,5]`, `[2,64,3]` (the original feature count) and `[2,1,6]` (one feature);
- ten value families: uniform, mixed signs, both zero signs, subnormals, eps-dominated values, mixed magnitudes, overflowing squares, infinities and NaNs;
- zero, one and two active batches.

For each caller it checks that the candidate equals the original source over every caller byte, and that the original equals an independent NumPy oracle. Comparisons are exact, except that NaN outputs compare by class. It also replays the schedule in a fresh session. `--native` adds receipt-bound builds, execution on GPU 1 with 64-byte external guards, and pointer residues 0 and 4.

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_rmsnorm/run.py --output OUT/model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_rmsnorm/run.py --native --output OUT/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_rmsnorm/experiment.py --output OUT/full \
  --plans g112.b128.t2048.u64 --repetitions 40 --rounds 2 --seed 20261024 --label confirmed-seed20261024
```

For the sanitizer, prefix the native `run.py` command with `compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 --error-exitcode 99` and add `--smoke`.

experiment.py builds the plan from the unchanged original-shape source and saves its emission and replay record. It reconstructs both in a fresh process (replay.py) and builds the receipt-bound cubin.
It then generates the input on the device with seeded `torch.rand`, one batch at a time, so no multi-GiB file is written.
Validation runs before and after timing, for 112, 77 and 0 active batches. It checks the following against an independent oracle:

- every active output element, bitwise;
- every inactive output byte, which must keep its poison;
- every input element, regenerated from the seed;
- the caller tails and 256-byte guards around both allocations.

The oracle evaluates the same FP32 trace with explicit elementwise PyTorch operations. It is cross-checked bitwise against NumPy on 4,224 positions in each of four batches.
The runner also applies the pinned `allclose` criterion against the actual eager Model.
Eager PyTorch, warmed `torch.compile` and the KDSL kernel are timed in randomized interleaved order.
Each sample is one CUDA-event interval around one complete operator call on the same stream.
Every native phase holds `/tmp/kcert-gpu.lock`.

prototype.py measures explicitly unverified literal MLIR edits. It was used only to select the shared extension.

## Results

Status: the optimization target is met on GPU 1. The registered schedule completes the original FP32 `[112, 64, 512, 512]` operator in **9.417 ms**. Warmed `torch.compile` takes **9.804 ms** and eager PyTorch **24.677 ms**, so the kernel is **1.041x faster than the faster PyTorch baseline**. A second fresh process with a different input seed also measured 1.041x. In both runs the KDSL and compiled sample ranges do not overlap. These confirmations use the compiler built after merging `main` (`6db5d3de`).

| Seed | KDSL (ms) | Range (ms) | `torch.compile` (ms) | Range (ms) | Eager (ms) | Speedup |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 20261024 | **9.416704** (sd 0.024) | 9.389–9.530 | 9.804288 (sd 0.114) | 9.756–10.520 | 24.677377 | 1.0412x |
| 20261025 | **9.422336** (sd 0.026) | 9.394–9.554 | 9.812480 (sd 0.099) | 9.758–10.390 | 24.705536 | 1.0414x |

Each run has 80 interleaved samples per operator (2 rounds × 40, with 5 warmups per round). For PyTorch each sample is one actual Model call, including its returned-output allocation. Synchronized host medians are 9.414/9.423 ms for KDSL and 9.800/9.827 ms for `torch.compile`. No other process was active on GPU 1. The kernel moves 15.03 GB in 9.42 ms, which is 1.60 TB/s.

The pre-merge compiler (`25d76ea8`) produced the same emission and cubin. Its two confirmations measured 9.439/9.447 ms against 9.850/9.862 ms, or 1.044x (records, second seed).

The two screens below cover 30 samples per operator. Every plan passes the same complete validation.

| Plan | Median (ms) | Registers |
| --- | ---: | ---: |
| **`g112.b128.t2048.u64`** | **9.428 / 9.419** | 80 |
| `g112.b256.t1024.u64` | 9.514 | 80 |
| `g112.b256.t512.u64` (2 positions per thread) | 9.582 | 99 |
| `g112.b64.t4096.u64` | 9.592 | 80 |
| `g112.b128.t1024.u64` (2 positions per thread) | 9.628 | 95 |
| `g56.b128.t2048.u64` (2 batches per block) | 9.700 | 95 |
| `torch.compile` | 9.943 / 9.915 | |
| Eager | 24.680 / 24.637 | |

Unverified prototypes with fold unroll 16 measured 17.1 ms, because the input is then read twice; see the request.
The screens (second) and confirmations (second seed) keep every sample, the device and process conditions, the resources and both validations.
The selected emission, replay record, construction record and build receipt keep the artifact identities:

- compiler build identity: `f7018afa7e09a88e62b0b4fa4225008e7fce805449f585f71052687b6f9346d1` (merged; `cdc68eb7…733c` before the merge);
- native executable SHA-256: `87bd96b49be192e7a6f9c5bf2393120256caa4761b4c79556c4d5ef83cfff8d4`;
- original-shape source SHA-256: `0afb1db21ef04c08747302aff698c6fb30a0375d26630929fdbb0146b4151088`;
- emission SHA-256: `da634ff4bea16569c317e969a645ebee7b4e6cf5c240ca75c7b581b426a43e48`;
- cubin SHA-256: `e06cb073d0a93b08ded5eb58f2c77f6330a64b96ed0e32be0e9f27ed809ce326` in all four confirmation processes.

### Correctness evidence

- **Original-shape native validation.** It ran before and after timing in all four confirmations, for 112, 77 and 0 active batches:
  - every active output element is bitwise equal to the independent exact-trace oracle;
  - every inactive output byte keeps its poison;
  - every input element is unchanged, checked by regenerating it from the seed;
  - the 16-byte caller tails and 256-byte external guards are unchanged.

  A NumPy evaluation of 4,224 positions in each of four batches reproduces the oracle bitwise. The input SHA-256 values are `ebb3558b…84a1` (seed 20261024) and `dc49049f…5f`.
- **Agreement with PyTorch.** The KDSL output meets the pinned criterion against the actual eager Model, with largest differences of 8.3e-7 absolute and 5.2e-7 relative. Every RMS value is within a relative 4.1e-7 of an FP64 evaluation. Compiled PyTorch differs from eager by at most 4.8e-7. Both use other addition trees: KDSL differs from eager in 838.7 million of 1.88 billion words, and compiled PyTorch in 637.7 million.
- **Small modeled callers.** Modeled checks run 90 complete callers. The candidate equals the original source over every caller byte, and the original equals the NumPy oracle exactly, except for NaN class. Fresh replay passes.
- **Small native callers.** Native checks repeat the modeled checks with the merged compiler and run the same 90 callers in 180 receipt-bound executions on GPU 1, at pointer residues 0 and 4 with 64-byte external guards. All bytes match both the model and the oracle under the same rule. The native observation of this fragment is `unsupported-arithmetic-observation/v1`, so the runner uses the shared pipeline launcher with an explicit NaN-class comparator.
- **Compute Sanitizer.** memcheck reports **0 errors** across 27 instrumented callers (54 executions). They cover the uniform, infinity and NaN families, all three shapes, all active counts and both pointer residues. This is bounded memory-safety evidence; the 15 GB workload was not instrumented.
- **Shared extension.** The full proof build passes before and after merging `main`. On the merged tree, the strict audit closes 12,720 statements with 0 axioms, and 625 numerical constants keep their reviewed dependency sets. The no-admit, layer and extraction-policy checks pass. The strided-store API test passes, as do the tiled, static-launch and partial-launch output-fold regressions and `make source-public-regression`.

### Limits

- The source's increasing feature order is a design choice, checked finitely against PyTorch. The proofs do not relate it to PyTorch's reduction tree.
- The fold is fully unrolled for performance; the 64 store statements are part of the source, generated for the static feature count.
- Parser, printer, backend, ABI, driver and device correspondence stay external premises. That LLVM forwards the fold loads is a backend optimization, not part of the proof.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.

Device and tools:

- GPU: A100 80GB PCIe, `GPU-REDACTED`.
- PyTorch `2.11.0+cu128`; candidate backend CUDA 12.3 ptxas, strict FP32.
