# KernelBench irregular FP32 GEMM

This study tracks [#240](https://github.com/ut-infraai/kcert/issues/240) in the
[KernelBench campaign](https://github.com/ut-infraai/kcert/issues/234). It retains the
original contiguous FP32 A `[8205,2949]`, B `[2949,5921]`, and C `[8205,5921]`
workload, including all 48,581,805 outputs and unpadded matrix dimensions.
REPORT.md records registered schedules, explicitly unverified
shared/register prototypes, complete validation, and the remaining gap.

## Source and caller contract

`upstream/provenance.json` pins original model, evaluator and MIT license to
KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`. The actual
model calls `torch.matmul(A,B)`. FP32 correctness uses
`torch.allclose(atol=1e-4,rtol=1e-4,equal_nan=False)`.

The source declares nearest-even FP32 `math.fma` in increasing K order, starting
at +0, before any performance comparison. No separate multiply/add is fused by
a claimed transformation. The source has independent M/N output loops and a
readonly K fold. Readable A/B are fully initialized; writable C is separated
from both. A/B may alias each other. All input values, initialized inactive
output, and caller allocation tails remain covered by the admitted contract.

M and K counts support empty and partial callers. The source's physical row
pitch and column loop use the original literal N; its convenience `active_n`
parameter is fixed to N. Neighboring compile-time shapes exercise odd column
counts and tile tails. The optional runtime partial-column-count generalization
is retained under `evidence/partial-columns/`, including its actual mapper
refusal. It is separate from the fixed-width original KernelBench domain.

`source.mlir` is the 2x3x5 modeled fixture. `full/` retains all original
capacities with a compact zero-active witness. That witness establishes
satisfiability only. Full native checks use complete seeded inputs from actual
CPU `torch.rand` calls in the original shapes, A then B; no periodic inputs,
sampling or shape reduction is used.

`reference.py` independently uses scalar host IEEE `fmaf` for small cases.
`native_reference.cpp` evaluates each full output through the same ordered
FP32 FMA trace; only independent output rows/columns are parallelized. Its
vectorized results match the separate scalar oracle. Generated oracle records
bind source, compiler, input hashes, shape and complete output hash.

## Registered tiled schedule

The pass `contraction.ordered_fp32_tiles` ([#252](https://github.com/ut-infraai/kcert/issues/252)) uses tile `[48, 64, 8, 48, 64, 4, 8]`. It beats the faster matched PyTorch on two seeds by 0.2–1.0%, in device-event, queued and CUDA-graph scopes. Every output bit, input byte and guard is checked. Results are in REPORT.md and the design in [ordered tiled GEMM](../../../../../docs/ORDERED_TILE_GEMM.md).

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16 && python3 extract/build_public.py && python3 extract/build_public.py --backend native
# Inputs and the CPU ordered-FMA oracle (CPU only):
PYTHONPATH=. python3 -c "from pathlib import Path; from bench.problems.kernelbench_irregular_matmul.workload import Shape; \
from bench.problems.kernelbench_irregular_matmul.native import prepare; prepare(Shape(), Path('outputs/gemm/data-731'), 731)"
# Construction, fresh replay, receipt-bound build, complete validation and interleaved timing (GPU 1, lock held per phase):
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_irregular_matmul/tiled.py \
  --output outputs/gemm/tiled-731 --data outputs/gemm/data-731 --seed 731 --rounds 4 --repetitions 15
# Multi-block edge cases against an independent nvcc oracle, plain and under compute-sanitizer:
CUDA_VISIBLE_DEVICES=1 python3 -m bench.problems.kernelbench_irregular_matmul.tiled_small --output outputs/gemm/tiled-small
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool racecheck --kernel-name kns=kernelbench \
  python3 -m bench.problems.kernelbench_irregular_matmul.tiled_small --output outputs/gemm/tiled-small-racecheck
```

## Reproduce

Build from this isolated worktree with the host toolchain:

```sh
. <toolchain>/hosts/a100-host/activate
mkdir -p outputs/kernelbench-gemm/compiler-tmp
make -j2 proof
TMPDIR="$PWD/outputs/kernelbench-gemm/compiler-tmp" \
  python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m bench.problems.kernelbench_irregular_matmul.check \
  --output outputs/kernelbench-gemm/model-small-launch
PYTHONPATH=. python3 -m bench.problems.kernelbench_irregular_matmul.check \
  --full --grid 108 --block 256 \
  --output outputs/kernelbench-gemm/full-intake-native-launch
```

Modeled cases use compact 4x8 launches; the source-step certificate remains
universal over the accepted launch. Use native execution for original-scale
work. The benchmark commands below use physical GPU 1 only, serialize all GPU
phases through `/tmp/kcert-gpu.lock`, and freeze checked compiler
prefixes before native inspection and timing.

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 PYTHONPATH=. \
  <workspace>/multi-agent-8b/venv/bin/python \
  -m bench.problems.kernelbench_irregular_matmul.native \
  --output outputs/kernelbench-gemm/full-seed731 --repetitions 7
```

The four registered plans compare output-fold mapping, static column tiling,
and advisory K-loop unroll counts. `--plan tiles4-g216-u8` runs only the selected
registered plan. `--seed 19` with a separate output directory supplies an
independent confirmation input. `--reuse-inputs` checks hashes before reusing
inputs and an oracle explicitly bound to those identities.

`manual_run.py` labels every literal prototype `experimental-unverified` with
`formal_refinement:false`. For the selected prototype:

```sh
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=1 PYTHONPATH=. \
  <workspace>/multi-agent-8b/venv/bin/python \
  -m bench.problems.kernelbench_irregular_matmul.manual_run \
  --tile 128 --k-width 32 --late-stores \
  --data outputs/kernelbench-gemm/full-seed731/data \
  --output outputs/kernelbench-gemm/manual-128-k32-late-full
```

Its 128x128 output tile uses scalar shared-memory loads, 64 private FP32 carries
per thread, two barriers per K tile, and bounds-checked global loads/stores.
The final K tile executes only actual source iterations. Appending padded zero
FMAs would change some signed-zero results; the negative-zero underflow case
checks this boundary.

Run small multi-block edge cases under Compute Sanitizer:

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck \
  --error-exitcode 99 <workspace>/multi-agent-8b/venv/bin/python \
  -m bench.problems.kernelbench_irregular_matmul.manual_run \
  --m 129 --n 131 --k 37 --tile 128 --k-width 32 --late-stores --edges \
  --output outputs/kernelbench-gemm/manual-best-memcheck
```

Use `--tool racecheck` and a distinct output directory for shared-memory hazard
checks. Edge coverage includes cancellation, empty rows/K, partial counts,
negative-zero underflow, and exact physical input/output allocations. These
finite checks supplement the source proof obligations; they do not verify the
manual transformation.

The measured shared/register construction and prepared distinct-arithmetic
consumer are described in the
shared request.
It requires generic ownership, initialized publication, synchronization,
complete progress and caller-memory refinement before registry integration.
The selected manual result is still slower than the faster matched PyTorch
reference, so the kernel issue remains open.
