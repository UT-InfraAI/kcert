# KernelBench FP32 L2 normalization

This package tracks [issue #285](https://github.com/ut-infraai/kcert/issues/285), part of tracker [#264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `x / torch.norm(x, p=2, dim=1, keepdim=True)` on FP32 input `[32768, 65535]`.
Each tensor holds 2,147,450,880 elements, which is 8,589,803,520 bytes.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`.
The pinned evaluator uses `torch.allclose(atol=1e-4, rtol=1e-4)` for FP32.

The package follows the [L1Norm study](../l1norm/README.md).
Squares replace magnitudes, and the strict FP32 square root from [#250](../../../../../docs/FP32_SQRT_GUIDE.md) replaces the division by the row width.

## Source program

[workload.py](workload.py) generates three ordinary KDSL sources for any static capacity.
The [small fixture](partial.mlir) uses capacity `[3, 4, 5]`.
At the original shape, each 65535-element row is viewed as a row-major `[257, 255]` block.

| Stage | Source | Computation |
| --- | --- | --- |
| 1 | [partial.mlir](partial.mlir) | `partial[r, c] = sum_k x[r, 255k + c] * x[r, 255k + c]`, increasing `k` |
| 2 | [norm.mlir](norm.mlir) | `norm[r] = sqrt(sum_c partial[r, c])`, increasing `c` |
| 3 | [normalize.mlir](normalize.mlir) | `out[i] = x[i] / norm[i / 65535]` for `i < count` |

Each square is one FP32 multiplication, and each sum starts from `+0` and rounds after every FP32 addition.
There is no fused multiply-add: the SASS of stage 1 has separate `FMUL` and `FADD` instructions.
The root is `math.sqrt` with nearest-even rounding, which lowers to `sqrt.rn.f32`.
Each division is one IEEE FP32 division.
There is no reassociation, approximation or fast-math flag.

The operator is one `runtime.compiler.pipeline.SourcePipeline` of these three exact sessions.
The shared caller has these arguments:

- `x` and the `out` buffer;
- the `partial` and `norm` workspaces;
- `rows` for stages 1 and 2;
- `count` for stage 3.

The operator passes `rows = 32768` and `count = rows * 65535`.
The [stage contracts](partial.contract.json) allow every active prefix up to capacity.
Readable views are fully initialized, outputs are separated from inputs, and alignment is four bytes.
The pipeline checker re-intakes each source, replays each schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

### Reduction order and PyTorch

The source fixes its reduction order. PyTorch's `norm` on CUDA uses its own reduction tree, which it does not specify, and the compiler that built it may contract `acc + x * x` into a fused multiply-add.
Agreement with the actual pinned Model is therefore a separate finite check under the pinned criterion; it is not part of the proof, and it is not a claim about every PyTorch order (#243).
All squares are nonnegative, so the blocked order has no cancellation.
The measured rounding error is far below the criterion. On the confirmation seed, the source's row norms are within a relative 5.6e-7 of an FP64 norm, while PyTorch's are within 1.1e-7.
The two norms agree bitwise on 10,507 of 32,768 rows and differ by at most 6 ULP.

## Registered schedule

The selected plan applies only registered passes, starting from the unchanged sources.
schedule.py names it `p4.m0.v524280`:

1. Stage 1: `index.narrow_readonly`, then `loop.unroll_hint` 4 on the fold, then `loop.map_output_folds [32768, 256]`.
2. Stage 2: `loop.map_output_folds [32768, 32]`.
3. Stage 3: `loop.parallelize [524280, 1024]`, then width-four `loop.vectorize` with the lane-index extension merged in #276.

No compiler layer changed for this study.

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
The `--native` flag adds receipt-bound builds and execution on GPU 1 with 64-byte external guards and pointer residues 0 and 4.

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_l2norm/run.py --output outputs/l2norm/model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_l2norm/run.py --native \
  --output outputs/l2norm/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck --target-processes all \
  python3 bench/problems/kernelbench_l2norm/run.py --native --shapes 3x4x5,2x257x3 \
  --families uniform,nan --output outputs/l2norm/sanitized
```

The original-shape study generates seeded `torch.rand` inputs on the device, so no multi-GiB file is written.
It holds `/tmp/kcert-gpu.lock` for all native phases.

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_l2norm/experiment.py --output outputs/l2norm/full \
  --plans p4.m0.v524280,p16.m0.v524280 --repetitions 40 --rounds 2 --label confirmed
```

The runner first constructs each registered plan and saves stage emissions and replay records.
It then reconstructs every stage and the whole pipeline in fresh processes and builds receipt-bound cubins.
Validation runs before and after timing. It checks the following against an independent oracle:

- every output element, bitwise;
- both workspaces, every word;
- every input element, regenerated from the seed;
- guards around every allocation.

The oracle evaluates the same FP32 trace with separate elementwise PyTorch multiplications and additions, then takes each row's square root with NumPy's correctly rounded FP32 `sqrt` on the host.
It is cross-checked against a complete NumPy evaluation of four sampled rows.
The runner also applies the pinned `allclose` criterion against the actual eager Model.
Eager PyTorch, warmed `torch.compile` and each KDSL pipeline are timed in randomized interleaved order.
Each sample is one CUDA-event interval around one complete operator call on the same stream.

## Results

Status: the optimization target is met on GPU 1. The selected registered pipeline completes the original FP32 `[32768, 65535]` operator in **15.770 ms**. Eager PyTorch takes **17.244 ms** and warmed `torch.compile` **17.705 ms**, so the pipeline is **1.094x faster than the faster PyTorch baseline**, which here is eager. These medians come from a fresh-process confirmation with 80 interleaved samples per operator. The KDSL and eager sample ranges do not overlap. A second confirmation on a different seed measured 1.094x.

| Operator | Device median (ms) | Range (ms) | Stdev (ms) | Host median (ms) |
| --- | ---: | ---: | ---: | ---: |
| **Registered KDSL `p4.m0.v524280`** | **15.769600** | 15.739–15.818 | 0.014 | 15.776 |
| Registered KDSL `p16.m0.v524280` | 15.812608 | 15.784–15.855 | 0.014 | 15.819 |
| Eager Model | 17.244161 | 17.175–17.593 | 0.078 | 17.283 |
| Warmed `torch.compile` Model | 17.704960 | 17.641–17.887 | 0.051 | 17.696 |

Each sample is one CUDA-event interval around one complete operator call on the PyTorch current stream. For KDSL that is three ordered launches; for PyTorch it is one actual Model call, including its returned-output allocation. The host column is the synchronized host latency, measured separately.

Second seed (20261024), 80 samples each: KDSL `p4.m0.v524280` 15.793 ms (15.749–15.971), eager 17.277 ms (17.194–17.779), `torch.compile` 17.741 ms; 1.094x.

| Stage | Registered passes | Launch | Registers | Median (ms) | Bandwidth |
| --- | --- | --- | ---: | ---: | --- |
| partial | `index.narrow_readonly`, `loop.unroll_hint` 4, `loop.map_output_folds` | 32768 x 256 | 32 | 5.416 | 1.59 TB/s read |
| norm | `loop.map_output_folds` | 32768 x 32 | 62 | 0.155 | |
| normalize | `loop.parallelize`, `loop.vectorize` | 524280 x 1024 | 32 | 10.224 | 1.68 TB/s read+write |

Selected emissions, replay records and build receipts keep the artifact identities.

- Starting revision: `29d5ada8dc9b77b2437f1ce9141da6e8f85642bb`.
- Pipeline identity SHA-256: `c3b60577f87389e50ded2e5076ab6696ec04d9d1381e40c5e4996ccf42f38162`.
- Stage receipts are listed in the confirmation record under `resources`.

The emitted code is as expected. Stage 1 has four unrolled loads with separate `FMUL` and `FADD` per element. Stage 2 has `sqrt.rn.f32` in its PTX, which ptxas expands into the IEEE square-root sequence with a slow-path call. Stage 3 has `LDG.E.128` and `STG.E.128` with scalar fallbacks and the strict division sequence. No stage uses local memory, stack or shared memory.

Screening records keep every variant:

| Run | Plan | KDSL (ms) | Eager (ms) | Compiled (ms) |
| --- | --- | ---: | ---: | ---: |
| probe1 | `p16.m0.v524280` | 15.844 | 17.273 | 17.888 |
| probe1 | `p16.m0.n524280` (scalar stage 3) | 17.679 | | |
| tune1 | `p4.m0.v524280` | 15.778 | 17.384 | 17.806 |
| tune1 | `p8.m0.v524280` | 15.831 | | |
| tune1 | `p16.m0.v524280` | 15.822 | | |
| tune1 | `p16g16384.m0.v524280` (half stage-1 grid) | 16.019 | | |

The unroll variants are within 0.4% of each other. Without stage-3 vectorization the pipeline loses to eager by 2.3%.

### Correctness evidence

Confirmation records and the second-seed record keep every sample, the device and process conditions, the resources and both validations.

- **Original-shape native validation.** It ran before and after timing for every KDSL plan, on both seeds:
  - every output element is bitwise equal to the independent exact-trace oracle;
  - every word of both workspaces is bitwise equal to the oracle;
  - every input element is unchanged, checked by regenerating it from the seed;
  - 256-byte guards around every allocation, covering the caller's 16-byte tails, are unchanged.

  A NumPy evaluation of four sampled complete rows reproduces the oracle bitwise. Inputs come from seeded on-device `torch.rand` (seed 20261023, input SHA-256 `775ca22c…7149f`; seed 20261024, `6960ff0f…de542`).
- **Agreement with PyTorch.** The KDSL output meets the pinned criterion against the actual eager Model, with largest differences of 4.7e-9 absolute and 7.2e-7 relative. Compiled PyTorch differs from eager by at most 2.4e-7 relative.
- **Small modeled callers.** Modeled checks run 81 complete callers:
  - shapes `[3,4,5]`, `[2,16,255]` (original column count) and `[2,257,3]` (original fold count);
  - nine data families: uniform, mixed signs, both zero signs, subnormals, mixed magnitudes, overflow to infinity, infinities and NaNs;
  - active rows of zero, one and all.

  The candidate pipeline equals the ordered original sources over every caller byte. The original sources match the independent NumPy oracle exactly, except that NaN outputs compare by class. Fresh-process stage and pipeline replay pass.
- **Small native callers.** Native checks run all 81 callers in 162 receipt-bound executions on GPU 1. Each execution has 64-byte external guards and uses pointer residue 0 or 4. All bytes match both the modeled original sources and the NumPy oracle, exactly except for NaN class in active arithmetic cells. As in the L1Norm study, the runner uses an explicit comparator with that NaN-class rule, because native NaN bits from `0/0` and invalid square roots can differ from the model's canonical NaN.
- **Compute Sanitizer.** memcheck reports **0 errors** across 12 instrumented callers and 24 pipeline executions. They cover uniform and NaN inputs, active rows of zero, one and all, and both pointer residues. This is bounded memory-safety evidence; the full 8 GiB workload was not instrumented.
- **Compiler gates.** The full proof build and both public compiler builds pass on the starting revision. `check_assumptions` passes: all audited theorems are closed with 0 axioms, and 514 numerical constants keep their reviewed dependency sets. The no-admit, layer, extraction-policy and protected-path checks pass, and so does the freeze verification. This study changes no compiler layer.

### Limits

- The source's blocked order is a design choice, checked finitely against PyTorch. The proofs do not relate it to PyTorch's reduction tree.
- Stage 3 receives `count` as an explicit caller argument; the operator passes `rows * 65535`.
- Parser, printer, backend, ABI, driver and device correspondence stay external premises, including the `sqrt.rn.f32` lowering described in the [square-root guide](../../../../../docs/FP32_SQRT_GUIDE.md).
- Clocks were not fixed. The margin holds on this device, shape and toolchain.

Device and tools:

- GPU: A100 80GB PCIe, `GPU-REDACTED`.
- PyTorch `2.11.0+cu128`; candidate backend CUDA 12.3 ptxas, strict FP32.
- Locking: every native phase held `/tmp/kcert-gpu.lock`.
