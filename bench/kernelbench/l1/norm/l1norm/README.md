# KernelBench FP32 L1 normalization

This package tracks [issue #267](https://github.com/ut-infraai/kcert/issues/267), part of tracker [#264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `x / torch.mean(torch.abs(x), dim=1, keepdim=True)` on FP32 input `[32768, 65535]`.
Each tensor holds 2,147,450,880 elements, which is 8,589,803,520 bytes.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`.
The pinned evaluator uses `torch.allclose(atol=1e-4, rtol=1e-4)` for FP32.

## Source program

[workload.py](workload.py) generates three ordinary KDSL sources for any static capacity.
The [small fixture](partial.mlir) uses capacity `[3, 4, 5]`.
At the original shape, each 65535-element row is viewed as a row-major `[257, 255]` block.

| Stage | Source | Computation |
| --- | --- | --- |
| 1 | [partial.mlir](partial.mlir) | `partial[r, c] = sum_k |x[r, 255k + c]|`, increasing `k` |
| 2 | [mean.mlir](mean.mlir) | `mean[r] = (sum_c partial[r, c]) / 65535`, increasing `c` |
| 3 | [normalize.mlir](normalize.mlir) | `out[i] = x[i] / mean[i / 65535]` for `i < count` |

Every sum starts from `+0` and rounds after each FP32 addition.
Each division is one IEEE FP32 division.
There is no reassociation, approximation or fast-math flag.
`math.absf` is not a source primitive, so the magnitude uses the supported `x <= +0 ? x * -1 : x` form.
For `+0` this selects `-0`. Adding `-0` to a nonnegative carry gives the same bits, so the sums equal those computed with `abs`.

The operator is one `runtime.compiler.pipeline.SourcePipeline` of these three exact sessions.
The shared caller has these arguments:

- `x` and the `out` buffer;
- the `partial` and `mean` workspaces;
- `rows` for stages 1 and 2;
- `count` for stage 3.

The operator passes `rows = 32768` and `count = rows * 65535`.
The [stage contracts](partial.contract.json) allow every active prefix up to capacity.
Readable views are fully initialized, outputs are separated from inputs, and alignment is four bytes.
The pipeline checker re-intakes each source, replays each schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

The source fixes its reduction order, and PyTorch does not specify its CUDA reduction tree.
Agreement with the actual pinned Model is therefore a separate finite check under the pinned criterion; it is not part of the proof.
All inputs are nonnegative magnitudes, so the blocked order has no cancellation.
The rounding error is far below the criterion: [Results](#results) records a maximum relative error of the mean against FP64 of 9.2e-7.

## Registered schedule

The selected plan applies only registered passes, starting from the unchanged sources.
schedule.py names it `p16.m0.v524280`:

1. Stage 1: `index.narrow_readonly`, then `loop.unroll_hint` 16 on the fold, then `loop.map_output_folds [32768, 256]`.
2. Stage 2: `loop.map_output_folds [32768, 32]`.
3. Stage 3: `loop.parallelize [524280, 1024]`, then width-four `loop.vectorize`.

Stage 3 vectorizes only with the shared lane-index extension from this branch.
Each lane recomputes its row quotient from its own element index.

## Reproduce

Build the proofs and the public compilers from this checkout:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

The modeled checks cover these cases:

- three small shapes, including the original fold count and the original column count;
- nine data families: uniform, mixed signs, both zero signs, subnormals, mixed magnitudes, overflow, infinities and NaNs;
- active rows of zero, one and all.

They compare every byte of the candidate pipeline with the ordered original sources and with an independent NumPy oracle.
They also replay every stage and the pipeline in fresh processes.
The `--native` flag adds the following:

- receipt-bound builds;
- execution on GPU 1 with 64-byte external guards;
- pointer residues 0 and 4.

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_l1norm/run.py --output outputs/l1norm/model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_l1norm/run.py --native \
  --output outputs/l1norm/native
```

The original-shape study generates seeded `torch.rand` inputs on the device, so no multi-GiB file is written.
It holds `/tmp/kcert-gpu.lock` for all native phases.

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_l1norm/experiment.py --output outputs/l1norm/full \
  --plans p16.m0.v524280 --repetitions 40 --rounds 2 --label confirmed
```

The runner first constructs each registered plan and saves stage emissions and replay records.
It then reconstructs every stage and the whole pipeline in fresh processes and builds receipt-bound cubins.
Validation runs before and after timing. It checks the following against an independent oracle:

- every output element, bitwise;
- both workspaces, every word;
- every input element, regenerated from the seed;
- guards around every allocation.

The oracle evaluates the same FP32 trace with explicit elementwise PyTorch operations and is cross-checked against NumPy on sampled rows.
The runner also applies the pinned `allclose` criterion against the actual eager Model.
Eager PyTorch, warmed `torch.compile` and each KDSL pipeline are timed in randomized interleaved order.
Each sample is one CUDA-event interval around one complete operator call on the same stream.

prototype.py measures explicitly unverified literal MLIR edits of stage 3.
It was used only to select the shared extension.
[Results](#results) lists the gates that have passed and the measured results.

## Results

Status: the optimization target is met on GPU 1. The selected registered pipeline completes the original FP32 `[32768, 65535]` operator in **15.760 ms**. Warmed `torch.compile` takes **17.716 ms** and eager PyTorch **27.427 ms**, so the pipeline is **1.124x faster than the faster PyTorch baseline**. These medians come from a fresh-process confirmation with 80 interleaved samples per operator, and the KDSL and compiled sample ranges do not overlap. Two earlier screening runs of the same plan measured 1.119x and 1.135x.

The win depends on the shared lane-index vectorization extension in this branch, which still needs integration review. Without it, the best schedule built only from passes on `main` (`p16.m0.n524280`, with a scalar stage 3) measures 17.595 ms in the same run, or 1.007x. That margin is too small to claim.

| Operator | Device median (ms) | Range (ms) | Stdev (ms) | Host median (ms) |
| --- | ---: | ---: | ---: | ---: |
| **Registered KDSL `p16.m0.v524280`** | **15.760384** | 15.721–15.910 | 0.030 | 15.771 |
| Registered KDSL, scalar stage 3 (`p16.m0.n524280`) | 17.595392 | 17.536–17.686 | 0.031 | 17.628 |
| Warmed `torch.compile` Model | 17.715713 | 17.588–17.981 | 0.066 | 17.766 |
| Eager Model | 27.427328 | 27.350–27.549 | 0.050 | 27.478 |

Each sample is one CUDA-event interval around one complete operator call on the PyTorch current stream. For KDSL that is three ordered launches; for PyTorch it is one actual Model call, including its returned-output allocation. The host column is the synchronized host latency, measured separately.

| Stage | Registered passes | Launch | Registers | Median (ms) | Bandwidth |
| --- | --- | --- | ---: | ---: | --- |
| partial | `index.narrow_readonly`, `loop.unroll_hint` 16, `loop.map_output_folds` | 32768 x 256 | 32 | 5.398 | 1.59 TB/s read |
| mean | `loop.map_output_folds` | 32768 x 32 | 62 | 0.156 | |
| normalize | `loop.parallelize`, `loop.vectorize` | 524280 x 1024 | 32 | 10.231 | 1.68 TB/s read+write |

Selected emissions, replay records and build receipts keep the artifact identities.

- Compiler source build: `113321eca393ca2a34080a528707796314e1c46e08b1f41e618f8ad1974e5f1c`.
- Native executable SHA-256: `7838fdbdb88917981b373bb728eadd7d10757e2836806cb6e60dbfbd925f8ff4`.
- Pipeline identity SHA-256: `8fddba9055a72b7b64b61ee2fa4a2e2f3cc8b9dc05899bc947db241c7fb481c1`.

The SASS shows the expected code. Stage 1 has 16 unrolled loads and FADDs per chunk. Stage 3 has `LDG.E.128` and `STG.E.128` with scalar fallbacks and the strict division sequence. No stage uses local memory, stack or shared memory.

Screening records keep every variant, including the losing ones:

| Run | Best KDSL plan | KDSL (ms) | Compiled (ms) | Note |
| --- | --- | ---: | ---: | --- |
| probe1 | `loop.map_rectangular` stage 3 | 18.677 | 18.054 | rectangular stage 3 takes 13.0 ms |
| probe2 | `p16.m0.n524280` | 17.556 | 17.743 | registered flat scalar stage 3 takes 12.0 ms |
| probe3 | `p16.m0.v524280` | 15.847 | 17.990 | vector stage 3 takes 10.23 ms |
| tune1 | `p4.m0.v524280` | 15.743 | 17.633 | stage-1 block, grid and unroll variants are within 1% |

These variants lost:

- stage-1 grids of 16384 or 8192 blocks;
- 128-thread stage-1 blocks;
- a 512-thread vector stage 3;
- vector stage-3 grids of a half or a quarter;
- a 2097120-block scalar stage 3.

Unverified unroll prototypes of the rectangular stage also lost; prototype.py generated them.

### Correctness evidence

Confirmation records keep every sample, the device and process conditions, the resources and both validations.

- **Original-shape native validation.** It ran before and after timing for both KDSL plans:
  - every output element is bitwise equal to the independent exact-trace oracle;
  - every word of both workspaces is bitwise equal to the oracle;
  - every input element is unchanged, checked by regenerating it from the seed;
  - 256-byte guards around every allocation, covering the caller's 16-byte tails, are unchanged.

  A NumPy evaluation of four sampled complete rows reproduces the oracle bitwise. Inputs come from seeded on-device `torch.rand` (seed 20261023); the input SHA-256 is `775ca22cbfa3cded36262b0e2604796b74dade7e6af533fbfb5a4cc84617149f`.
- **Agreement with PyTorch.** The KDSL output meets the pinned criterion against the actual eager Model, with largest differences of 1.91e-6 absolute and 1.07e-6 relative. Every row mean is within a relative 9.17e-7 of an FP64 mean. Compiled PyTorch differs from eager by at most 5.96e-7.
- **Small modeled callers.** Modeled checks run 81 complete callers:
  - shapes `[3,4,5]`, `[2,16,255]` (original column count) and `[2,257,3]` (original fold count);
  - nine data families: uniform, mixed signs, both zero signs, subnormals, mixed magnitudes, overflow to infinity, infinities and NaNs;
  - active rows of zero, one and all.

  The candidate pipeline equals the ordered original sources over every caller byte. The original sources match the independent NumPy oracle exactly, except that NaN outputs compare by class. Fresh-process stage and pipeline replay pass.
- **Small native callers.** Native checks run 66 of the same callers in 132 receipt-bound executions on GPU 1. Each execution has 64-byte external guards and uses pointer residue 0 or 4. All bytes match both the modeled original sources and the NumPy oracle, exactly except for NaN class in active arithmetic cells. The shared pipeline launcher compares exactly only, and failed for the all-zero family because native `0/0` NaN bits differ from the model's. The runner therefore uses an explicit comparator that applies that NaN-class rule.
- **Compute Sanitizer.** memcheck reports **0 errors** across 12 instrumented callers, 24 pipeline executions, covering uniform and NaN inputs, active rows of zero, one and all, and both pointer residues. This is bounded memory-safety evidence; the full 8 GiB workload was not instrumented.
- **Shared extension.** The full proof build passes. The strict audit passes with 12,446 closed declarations and 0 axioms, and 454 numerical constants keep their reviewed dependency sets. No-admit, layer and extraction-policy checks pass. The three-body lane-index API test passes. `make source-public-regression` passes against the rebuilt compiler.

### Limits

- The source's blocked order is a design choice, checked finitely against PyTorch. The proofs do not relate it to PyTorch's reduction tree.
- Stage 3 receives `count` as an explicit caller argument; the operator passes `rows * 65535`.
- Parser, printer, backend, ABI, driver and device correspondence stay external premises.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.

Device and tools:

- GPU: A100 80GB PCIe, `GPU-REDACTED`.
- PyTorch `2.11.0+cu128`; candidate backend CUDA 12.3 ptxas, strict FP32.
- Locking: every native phase held `/tmp/kcert-gpu.lock`.
