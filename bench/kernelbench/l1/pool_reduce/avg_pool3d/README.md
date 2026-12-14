# KernelBench L1 #46: FP32 Average Pooling 3D

[Issue #265](https://github.com/ut-infraai/kcert/issues/265) owns this study, part of
wave 3 in [#264](https://github.com/ut-infraai/kcert/issues/264). Work starts from
main `56af9fe7` on branch `claude/kernelbench-avg-pool3d-265`, on a100-host physical
GPU 1 (A100 80GB PCIe, `GPU-a473e021-…`). The pinned source, MIT license and
provenance retain KernelBench revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1` (source SHA-256 `bb683a01…`).

**Result.** At the original shape, the checked kernel takes **6.711 / 6.708 ms**
in two fresh confirmations. Eager PyTorch takes **15.624 / 15.672 ms** and
warmed `torch.compile` takes **15.832 / 15.746 ms**. The kernel is **2.33x /
2.34x** faster than the faster baseline (eager in both runs). Every complete
output word matches the independent oracle bitwise, and every input,
inactive, tail and unrelated byte is unchanged. [Optimization](#optimization)
gives the schedule, screens and scopes.

## Workload

`nn.AvgPool3d(kernel_size=3, stride=2, padding=1)` on contiguous FP32
`[16,32,128,128,256]` from `torch.rand`. Defaults select `ceil_mode=False`,
`count_include_pad=True` and no divisor override. Every axis has
`floor((n+2-3)/2)+1` outputs, so the output is `[16,32,64,64,128]`. There are
2,147,483,648 input words (8 GiB) and 268,435,456 output words (1 GiB).

In floor mode with padding at most half the window, every window lies inside
the padded volume. The divisor is therefore always 27, padding included.

## Source and caller domain

[workload.py](workload.py) generates the small [source](source.mlir),
[contract](contract.json), [witness](witness.json), and the unchanged
[original-capacity source](full/source.mlir). It flattens batch and channel
into 512 volumes. Input `(c,z,y,x)` has address `((c*D+z)*H+y)*W+x`; output
positions flatten D/H/W in the same order. The fold visits window depth,
height, then width.

Padding reuses the guarded-coordinate form of the MaxPool3d study (#157).
Each coordinate adds its axis size to obtain a nonnegative biased value. An
unsigned remainder gives a safe in-volume load address. A `[size, 2*size)`
test selects `+0.0` for an invalid axis before the value reaches the sum.
The sum starts from `+0.0`, adds each value with nearest-even FP32 `addf`, and
the result is divided by exactly `27.0` with nearest-even `divf`. No fast-math
flags, reciprocal or reassociation are used.

Adding `+0.0` for a padded lane matches PyTorch, which skips padded lanes.
A carry that starts at `+0.0` can never become `-0.0` under nearest-even
addition: an exact zero sum of nonzero operands is `+0.0`, and a subnormal sum
is exact. For every other carry, `acc + 0.0` returns `acc`, including
infinities, and a NaN stays NaN. The actual pinned CUDA Model checks below
confirm this on negative-zero, underflow and NaN inputs.

The contract permits every active-volume prefix 0..512, unrestricted FP32
input bits, four-byte alignment, initialized readonly input and a separate
writable output. Input, inactive output, both 32-byte tails and a 19-byte
unrelated allocation must remain unchanged. Only active computed NaNs
compare by class; every other byte is exact.

## Oracles and upstream correspondence

The [integer-rational oracle](reference.py) uses signed mathematical
coordinates and skips padded lanes. It reuses the checked integer addition of
AvgPool1d (#123) and the division of AvgPool2d (#159). It does not execute the
source MLIR, Torch or compiler floating semantics. The vectorized
[ordered NumPy oracle](large_reference.py) is crosschecked against it on 112
cases, including every exceptional pattern and random data. The full-shape
checks use the NumPy oracle.

The pinned [PyTorch v2.11.0 CUDA kernel](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/cuda/AveragePool3d.cu#L35-L99)
starts from zero, loops over the clipped valid T/H/W range in that order, and
returns `sum / divide_factor`. upstream_checks.py runs
the actual pinned Model on 39 complete small cases and 2,080 outputs over
three geometries. CUDA matches every output with no differences, and every
input word is unchanged. CPU differs on six subnormal and negative-underflow
cases, where it returns `+0` for a `-0` result. The study retains that backend
difference and does not claim agreement with every backend.

## Reproduce the intake

From the repository root, with the a100-host toolchain active:

```sh
python3 -m unittest discover -s test/local -p test_avg_pool3d_reference.py -v
python3 bench/problems/kernelbench_avg_pool3d/intake.py --output OUT/intake-small-model
python3 bench/problems/kernelbench_avg_pool3d/intake.py --alternate --output OUT/intake-alternate
python3 bench/problems/kernelbench_avg_pool3d/intake.py --full --output OUT/intake-full
flock /tmp/kcert-gpu.lock env KCERT_GPU1_LOCK_HELD=1 CUDA_VISIBLE_DEVICES=1 \
  python3 bench/problems/kernelbench_avg_pool3d/intake.py --native --skip-model \
  --output OUT/intake-small-native
TORCH=<workspace>/alpha-evolve-sparsity/venv/bin/python
$TORCH bench/problems/kernelbench_avg_pool3d/upstream_checks.py --device cpu \
  --record-differences --output OUT/upstream-cpu.json
flock /tmp/kcert-gpu.lock env CUDA_VISIBLE_DEVICES=1 \
  $TORCH bench/problems/kernelbench_avg_pool3d/upstream_checks.py --device cuda \
  --output OUT/upstream-cuda.json
```

The intake admits the source, applies ordinary mapping, tiled mapping and the
selected schedule, and replays each emission in a fresh process. It records
stale-request, oversized-block, out-of-range hint, widened-domain, three
unsafe-load and six invalid-caller refusals. It then compares complete
modeled and guarded native observations with the oracle. The selected small
stage uses the same two requests with a static `[2,8,2]` launch.

| Run | Callers | Stages | Result |
| --- | ---: | ---: | --- |
| Small modeled | 36 | 4 | 12 numerical patterns x 0/1/2 active volumes; every candidate equals the source model and the oracle |
| Alternate modeled | 24 | 3 | 2x3x2 window, stride (1,2,2), padding (1,1,0), divisor 12 |
| Small guarded native | 39 | 4 | 156 launches with 32-byte external guards; residues rotate, mixed data covers 0/4/8/12 |
| Full-capacity probe | 1 | 4 | zero-active bounded windows; prefix contracts 0/1/511/512 |

The bounded public interpreter refuses to model the selected full static
launch, as in AvgPool2d. Universal admission and refinement, small modeled
comparisons and the complete original-shape native checks cover it instead. The `--full` run
admits the original capacity and checks zero-active bounded windows and all
prefix contracts. That bounded probe is separate from the complete
original-shape native checks in [Optimization](#optimization). evidence/
summarizes the retained records.

## Optimization

The kernel is built from the unchanged [original-capacity source](full/source.mlir)
and contract with two registered requests:

| Request | Site | Integers | Strings |
| --- | --- | --- | --- |
| `loop.unroll_hint/v1` | `[24,2,0]` (window fold) | `[27]` | |
| `loop.map_output_folds_tiled/v1` | `[24]` (volume loop) | `[512,512,16]` | `static_launch` |

The checked launch has 8,192 blocks of 512 threads. Each of the 512 batch
groups owns one volume. Its column stride, 512 x 16 = 8,192, is exactly one
output depth plane (64 x 128). Each thread therefore keeps one `(oh, ow)` and
walks the 64 output depths, so consecutive iterations reuse cached input
planes. The cubin uses 57 registers with no stack, local or shared memory.
Its PTX has 27 `ld.global.b32`, 27 `add.rn.f32` in source order and one
`div.rn.f32` by `0f41D80000` (27.0). The emission (SHA-256 `6f19dd95…`) is
byte-identical to the selected stage of the public full-capacity intake, and
it replays from the source in a fresh process. The build receipt SHA-256 is
`f3143c22…`.

### Screens

Each screen uses the actual pinned `get_inputs()` (seed 26510) and checks
every operation's complete original-shape bytes before timing. It takes 20
interleaved event samples per operation: two rounds of ten, with five warmups
per round. All candidates use the 27-lane hint and the static launch. Medians
are CUDA-event milliseconds.

| Screen | Candidate (groups x threads x tiles, options) | Median ms | Registers |
| --- | --- | ---: | ---: |
| first | 512x256x8 | 9.435 | 40 |
| first | 512x256x16 | 8.486 | 40 |
| first | 512x256x64 | 7.638 | 48 |
| launch | 512x256x32 | 6.759 | 57 |
| launch | 512x256x64 / x128 / x256 | 7.717 / 7.592 / 7.406 | 48 |
| launch | 512x128x128, 512x512x32 | 7.728, 7.114 | 48, 58 |
| launch | 256x256x64, 1024x256x64 | 8.025, 7.716 | 48 |
| plane | **512x512x16** | **6.727** | 57 |
| plane | 512x256x32, 1024x256x32 | 6.776, 6.773 | 57 |
| plane | 512x128x64, 512x1024x8 | 6.966, 6.796 | 56, 57 |
| plane | 512x256x32 + `contract-noalias` metadata | 6.777 | 57 |
| plane | 512x256x32 + output-loop hint 2 | 6.940 | 64 |
| plane | 512x256x32 + `range32` backend recipe | 7.030 | 58 |
| plane | 512x256x32 + `index.narrow_readonly` 32 | 7.046 | 61 |

The first screen tested whether more outputs per block help; latency is not
monotonic in the tile count. The launch screen found that a column stride of
8,192 is best. That stride equals the output depth plane, so the plane screen
kept the stride and varied the block shape. The 512-thread, 16-tile launch
was the fastest. Noalias metadata, an output-loop hint, 32-bit index
narrowing and the range recipe did not help, so they are not selected.
Across these screens, eager PyTorch measured 15.70–16.21 ms and
`torch.compile` 15.81–16.47 ms.

`torch.compile(fullgraph=True)` lowers this Model to a call of the ATen
kernel, `torch.ops.aten.avg_pool3d.default`, in its generated Inductor code.
Its output is bitwise identical to eager on the original inputs.

### Fresh confirmations

confirm.py runs two fresh processes
with new inputs (seeds 26511 and 26512) and new order seeds. Each operation
gets 80 event samples (four rounds of 20 interleaved repetitions) and 80
synchronized host samples. The 512x256x32 launch stays as a matched control.

| Run | Operation | Event median (min–max) ms | Host median ms |
| --- | --- | --- | ---: |
| A | **Checked 512x512x16** | **6.711** (6.624–6.745) | 6.727 |
| A | Checked 512x256x32 control | 6.762 (6.681–6.794) | 6.776 |
| A | PyTorch eager | 15.624 (15.385–15.988) | 15.692 |
| A | `torch.compile` | 15.832 (15.573–16.310) | 15.844 |
| B | **Checked 512x512x16** | **6.708** (6.656–6.743) | 6.718 |
| B | Checked 512x256x32 control | 6.761 (6.703–6.791) | 6.769 |
| B | PyTorch eager | 15.672 (15.348–16.211) | 15.681 |
| B | `torch.compile` | 15.746 (15.456–16.353) | 15.802 |

The kernel must read 8 GiB and write 1 GiB, so 6.71 ms is about 1.44 TB/s of
required DRAM traffic. The sample standard deviation is 0.017 ms for the
kernel and 0.15–0.20 ms for the PyTorch kernels.

The CUDA events bracket one call on the default stream. Checked kernels
write into resident caller buffers. PyTorch allocates its returned output
inside the call, which is the actual Model behavior. No CUDA graphs, batching
or stream overlap are used, and Inductor's `triton.cudagraphs` is off. Builds,
input generation, uploads, checks and compilation are outside the timed
region. GPU 1 had no other compute process before or after each batch. The SM
clock was 1,365–1,410 MHz and the memory clock 1,512 MHz, in P0.

### Original-shape correctness

Before timing, every operation runs on a freshly reset caller. The complete
device allocations are then streamed back and compared with:

- the generated input, all 8 GiB;
- the ordered NumPy oracle for all 268,435,456 active outputs;
- exact framing bytes for the 32-byte tails, inactive output and the 19-byte
  unrelated allocation.

On the screen input and both confirmation inputs, the checked kernels, eager
and compiled PyTorch all match bitwise.

The selected binary also passes complete exceptional callers at the original
capacity. Each repeats one independent 128x128x256 volume across all volumes.
The volume has bands of rounding, cancellation, negative-zero, underflow,
overflow, infinity, NaN and mixed-sign values.

| Caller | Active volumes | Result |
| --- | ---: | --- |
| exceptional-all | 512 | pass; eager and compile also pass |
| exceptional-inactive | 511 | pass; the last volume's output bytes are unchanged |
| exceptional-one | 1 | pass |
| exceptional-zero | 0 | pass; the whole output is unchanged |

Non-NaN words are exact. Computed NaNs compare by class: the oracle and the
GPU differ only in NaN payloads (71,303,168 words when all volumes are
active).

### Input residency and costs

The 8-GiB input is never written to disk. Each run seeds `torch.manual_seed`,
calls the pinned `get_inputs()` in host memory, and records the SHA-256 of
the input and of the oracle output. It then uploads the input into the
caller's input allocation. The extracted caller checker first validates the
compact caller, whose input contract places no condition on the stored
values. Every validation reset rewrites the complete allocations.

Workflow costs per confirmation, outside timing:

- input generation and oracle: 39–43 s;
- receipt verification: 3.6–3.9 s;
- four complete validations: 82–101 s;
- measurement: 8.2 s;
- `torch.compile` setup: 2.7 s.

Each candidate takes about 5 s to construct, including the fresh-process replay.

### Reproduce the optimization

On a100-host, with the toolchain active and `CUDA_VISIBLE_DEVICES=1`, from the
repository root:

```sh
TORCH=<workspace>/alpha-evolve-sparsity/venv/bin/python
OUT=<outputs>/issue-265/opt
flock /tmp/kcert-gpu.lock env KCERT_GPU1_LOCK_HELD=1 $TORCH \
  bench/problems/kernelbench_avg_pool3d/optimizations/output_folds/experiment.py \
  --output $OUT --label screen-plane --candidate 512x256x32 --candidate 512x512x16 \
  --candidate 512x128x64 --candidate 512x1024x8 --candidate 1024x256x32 \
  --candidate 512x256x32,meta=contract-noalias --candidate 512x256x32,outer=2 \
  --candidate 512x256x32,recipe=range32 --candidate 512x256x32,narrow=1
flock /tmp/kcert-gpu.lock env KCERT_GPU1_LOCK_HELD=1 $TORCH \
  bench/problems/kernelbench_avg_pool3d/optimizations/output_folds/confirm.py --output $OUT
```

optimizations/output_folds/evidence/, indexed by evidence/validation.json and written by archive.py,
keeps compressed screen, confirmation and edge records with raw samples, plus
the selected emission, replay record and schedule. It keeps no binaries or
tensors.
