# KernelBench L1 #42: FP32 MaxPool2d

Assignment: [issue #77](https://github.com/ut-infraai/kcert/issues/77). Work begins at
main `12bde4be4b2c769d9fb9ac48a69da32b541ea0b7`, after the completed
MaxPool1d study.
Source intake, small native callers and the initial original-shape screen pass.
The fastest initial candidate takes 14.18 ms versus 8.31 ms for `torch.compile`.
The current study report records later
shared capabilities and matched screens. The performance objective and fresh
full-shape confirmation remain open.

**Current result (#77):** the contract-facts continuation is registered and bit-exact.
It measures **8.174 / 8.175 ms** against `torch.compile` 8.759 / 8.853 ms and eager 17.87 / 17.94 ms in two fresh processes (1.072–1.083×).

## Immutable workload

The pinned upstream source and MIT license
come from KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.
[problem.json](problem.json) records their SHA-256 digests.

The original input is FP32 `32 x 64 x 512 x 512`, in contiguous NCHW order.
The window is `4 x 4`, stride 1, padding 1 and dilation 1, with no returned
indices and no ceiling mode. Output shape is `32 x 64 x 511 x 511`.
The [full source](full/source.mlir), [contract](full/contract.json) and
[compact witness](full/witness.json) retain all 2048 channels and every active
prefix from zero through 2048. They permit every FP32 bit pattern. The witness
uses zero active channels for bounded intake/model probes; it does not reduce
the contract or stand in for full-workload correctness.

Input has 536,870,912 elements (2,147,483,648 bytes); output has 534,775,808
elements (2,139,103,232 bytes). The input is initialized and readable, the
output is writable without required initialization, and both views are separate.
Concrete callers include sixteen-byte tails filled with `0xa5`.

The root [source](source.mlir), [contract](contract.json) and [witness](witness.json)
are a small two-channel, 4-by-5 fixture with the same pooling parameters.
[fixture.py](fixture.py) also constructs a rectangular 5-by-7 input, 2-by-3
window, strides `(2, 1)`, padding `(1, 1)` and dilation `(2, 1)` for reuse tests.

## Exact source and address safety

Each output visits window lanes in row-major order. Compare/select preserves
the first equal maximum's bits, including signed-zero ties, and the last
encountered NaN's original bits. Invalid coordinates contribute exact negative
infinity `0xFF800000`. [reference.py](reference.py) uses direct signed mathematical
coordinates and original integer bits; it does not reuse the source's remainder
address calculation. PyTorch comparisons test its actual behavior separately.

For output `(r, c)` and lane `(u, v)`, mathematical coordinates are
`y = r*stride_h - padding_h + u*dilation_h` and
`x = c*stride_w - padding_w + v*dilation_w`.
The source calculates biased coordinates `y + H` and `x + W`. It loads at
`channel*H*W + ((y+H) rem H)*W + ((x+W) rem W)` and selects negative infinity
if either biased coordinate is outside `[dimension, 2*dimension)`.

The shared [PaddedWindow laws](../../../../../src/analyses/base/PaddedWindow.v) apply to each
axis: `window_safe_address_bounded` bounds every load coordinate,
`window_validb_exact` identifies the true coordinate domain, and
`window_safe_address_exact` identifies valid loads. Therefore the safe local
linear address is always in `[0, H*W)`, including padded corners. Existing
typed bounded arithmetic/division/remainder rules certify the actual MLIR.
The generator requires positive dimensions and nonnegative biases; neither
an invalid coordinate nor a speculative out-of-view load enters admission.

`loop.map_output_folds/v1` at site `[18]` retains the complete serial lane order.
Its shared `prepared_output_fold_refines` proof covers output ownership,
completion and exact observations under the existing conditional machine model.
No production compiler or proof change was required for initial admission.
The subsequent [advisory loop-hint extension](../../../../../src/forms/loop_unroll_hint/README.md)
preserves the whole source loop while requesting downstream unrolling.
The parser/converter/printer, backend, ABI/device correspondence and physical
progress remain external premises; finite native checks supplement them.

## Reproduction

Use the pinned environment and authorized isolated-host procedure in the
[reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md). From the repository root:

```sh
python3 bench/problems/kernelbench_max_pool2d/intake.py --output outputs/max-pool2d/intake-small
python3 bench/problems/kernelbench_max_pool2d/intake.py --full --output outputs/max-pool2d/intake-full
python3 bench/problems/kernelbench_max_pool2d/intake.py --alternate --output outputs/max-pool2d/intake-alternate
python3 bench/problems/kernelbench_max_pool2d/run.py --output outputs/max-pool2d/model
python3 test/compiler/test_max_pool2d_source_api.py
python3 -m unittest discover -s test/local -p 'test_max_pool2d_reference.py' -v
```

Intake saves actual capabilities, registry/description, source-bound requests,
exact emitted MLIR, replay receipts and eight refusal cases. Replay is repeated
in an independent Python process. The model runner compares every small input
and output byte, inactive output and both allocation tails against the bit oracle.
It covers eight value patterns and active prefixes 0, 1 and 2 on both sources.
Four invalid callers per source must reject. The public regression also exercises
both sources, changed domains, unsafe axes, stale requests and invalid launches.

On an idle A100, complete native and eager-PyTorch validation is available with:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_max_pool2d/run.py --native --output outputs/max-pool2d/native
```

Native receipts bind the emitted compiler artifact and checked resources. The
runner compares both serial and mapped native observations completely; native
and performance claims require actual successful runs. Coordinate device use
before launching it. See PLAN.md for optimization hypotheses and the
remaining evidence protocol.

The original-shape runner in
experiment.py retains the exact
four-dimensional library call, produces deterministic streamed `torch.rand`
input, and checks every byte against an independent direct-slice oracle.
Cached data must match its complete saved digests before reuse. Exceptional
callers use [large_reference.py](large_reference.py)'s raw-bit ordered oracle.
Both process snapshots must be idle; the shared lock is held before creating
any CUDA context. Run the planned screen and fresh-process confirmation with:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_max_pool2d/optimizations/output_folds/experiment.py --output outputs/max-pool2d/original --label screen --shape 108x256 --shape 2048x128 --shape 2048x256 --shape 2048x512 --shape 2048x1024 --compile
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_max_pool2d/optimizations/output_folds/confirm.py --output outputs/max-pool2d/original
```

The confirmation runner selects from measured screening results, starts fresh
processes, repeats full finite and exceptional checks, and records 80 matched
samples per operation. It explicitly refuses a completion claim if the selected
candidate fails to beat the finite-input `torch.compile` event median. These
commands reproduce the initial workflow. The initial screen
passes all complete finite comparisons but remains slower than `torch.compile`.
The decision log records its feedback.
After the shared hint's gates pass, use a fresh artifact namespace:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_max_pool2d/optimizations/output_folds/experiment.py --output outputs/max-pool2d/original --label hint16-screen --artifacts candidates-hint16 --unroll 16 --shape 2048x128 --shape 2048x256 --shape 2048x512 --compile
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_max_pool2d/optimizations/output_folds/confirm.py --output outputs/max-pool2d/original --screen hint16-screen.json --artifacts candidates-hint16 --unroll 16
```

These commands reproduce the historical hinted cohort. Saved candidates must
match every requested transformation and launch, in addition to source-bound
replay. The current report retains measured results and remaining confirmation.

## Registered readonly index narrowing

The [shared narrowing guide](../../../../../src/forms/index_narrow/README.md) describes
`index.narrow_readonly/v1`. It derives nonwrapping i32 bounds from the original
source and caller contract and widens original SSA results back to index. The
signature, loop controls, complete caller framing and raw FP32 policy remain
unchanged. Proof/native evidence
records the universal source certificate, full affected gates and 128 complete
native/eager comparisons across independent 1D/2D consumers on a100-host.

Use a fresh artifact namespace for the narrowed original-shape screen:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_max_pool2d/optimizations/output_folds/experiment.py --output outputs/max-pool2d/original --label screen-readonly-index-grid8 --artifacts candidates-readonly-index-grid8 --narrow-index --ordered-max --unroll 8 --launch-mode static_grid --shape 2048x512x1 --shape 2048x1024x1 --compile
```

The resident full-allocation checks need several gigabytes of temporary space.
Set `TMPDIR` to a fresh task directory with enough capacity; the confirmation
runner creates a fresh RAM directory for each child on Linux. Timing requires
an idle device and both process snapshots. Preserve each host's own matched
library baseline; native reuse checks supply no original-shape speed claim.

## Completed small native checkpoint

The saved native results record 48 complete caller
cases, 96 serial/mapped native comparisons and 32 active-prefix eager-PyTorch
bit comparisons. Both window bodies pass all eight patterns and active counts
0, 1 and 2. The check includes input, output, inactive bytes and both tails.
It ran on idle A100 GPU1 under the shared device lock; the suite took 751.56 seconds,
including model re-execution, native builds, checks and PyTorch setup. This is
validation cost, not kernel latency.

Mapped small sources use 34 registers for the original window parameters and
46 for the rectangular/dilated body, with zero stack, local or shared memory.
Twenty-eight archived backend file hashes match their receipts. These small
resource counts do not describe an original-shape launch. The current
study report separately records original-shape correctness and screening.
Evidence notes
explain the exact archives and reproduction boundary.
