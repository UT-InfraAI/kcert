# KernelBench L1 #45: FP32 Average Pooling 2D

[Issue #159](https://github.com/ut-infraai/kcert/issues/159) owns this study, which
starts from main `e74aa7b6facec4b1d2efb6e547cb3283e283eaf5` on branch
`codex/kernelbench-avgpool2d`. Testing uses user-authorized `<user>@a100-host`,
in a dedicated build workspace. The pinned source, MIT license and
hashes retain KernelBench revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.

Shared [strict FP32 division #160](https://github.com/ut-infraai/kcert/issues/160)
is now implemented and proved. Both the faithful mean and the distinct runtime
quotient admit through the common normalized primitive interface. The
shared proof report
records the universal reference/totality laws, unchanged strict audit, exact
numerical dependencies and two-source public/native validation. The core
includes that capability and
the faithful kernel integration.

The accepted-kernel report records the
registered hint-11/sixteen-tile plan, fresh replay and receipt-bound builds.
All 33 complete small callers / 132 guarded native launches and seven complete
original-capacity guarded callers pass, including exceptional values, partial
and zero work, every natural pointer residue and complete framing. The bounded
interpreter refuses the full static launch; universal admission/refinement
certificates, small modeled comparisons and full guarded native checks are
retained with that explicit execution limitation. Two independent matched
confirmations measure **11.430 / 11.432 ms**, versus exact-output eager
**11.508 / 11.512 ms**. Compiled PyTorch takes 14.307 / 14.345 ms with different
finite output bits, so its latency remains contextual.

The earlier launch/row report and
initial screen preserve the authorized
measure-before-proof experiments. Their manually restored means remain
explicitly unverified historical artifacts. Hint 121 and both manual row
rewrites lost; their proof/registration work was declined. The winning launch
already uses registered passes, so shared division completes the missing
faithful source capability. Initial intake evidence
and decisions retain the original refusals and separate controls.

## Original workload and exact source

The actual pinned `get_inputs()` generates contiguous FP32
`[16,64,2048,2048]` with `torch.rand`. Initialization supplies only window size
11. Defaults therefore select stride 11, padding zero, floor mode,
include-padding true, and no divisor override. Output shape is
`[16,64,186,186]`. There are 4,294,967,296 input words (17,179,869,184 bytes)
and 35,426,304 output words (141,705,216 bytes). Each plane's last two rows
and columns are outside all windows but remain initialized caller memory.

[workload.py](workload.py) generates the small [source](source.mlir),
[contract](contract.json), [witness](witness.json), and unchanged original-capacity
[source](full/source.mlir). Flatten batch/channel to a plane `c`. Output
`(y,x)` reads `(c*H+y*11+ky)*W+x*11+kx`, visiting window rows then columns.
The immutable source adds each value to a +0 FP32 carry with nearest-even
rounding, then performs nearest-even FP32 division by **exactly 121**.

The [independent oracle](reference.py) uses integer multiples of 2^-149 and
integer-rational rounding for division. It reuses the previously checked
integer addition oracle from Average Pooling 1D. It does not execute source
MLIR, Torch, or compiler floating semantics. Tests crosscheck 10,000 random
operand pairs against independent host arithmetic and cover halfway underflow,
overflow, signed zeros, infinities, NaNs, ordered cancellation, ignored trailing
coordinates and full allocation framing.

A rounded reciprocal is an invalid exact replacement: `0x4411f3b8 / 121`
produces `0x409a6542`, while multiplication by rounded FP32 `1/121` produces
`0x409a6541`. No tolerance, fast-math or finite-only caller restriction is added.

The contract permits all active-plane prefixes 0..1024, unrestricted FP32
input bits, natural four-byte alignment, initialized readonly input and a
separate writable output. Input, inactive output, 32-byte tails and a 19-byte
unrelated allocation remain unchanged. The full witness is zero-active and
observes five bounded windows. That probe is separate from any complete
original-shape concrete comparison or timing. The exploratory report now
retains those full finite-input checks; full-binary exceptional and partial
prefix checks are retained in the followup. The accepted-kernel report now
records the faithful rerun through checked receipts.

## Upstream correspondence and compiler controls

The pinned [PyTorch v2.11.0 CUDA implementation](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/cuda/AveragePool2d.cu)
adds window rows/columns in that order and divides by the window area.
upstream_checks.py executes the actual pinned Model.
CUDA matches all 33 complete small cases / 143 outputs; complete input words
remain unchanged. Only active computed NaNs compare by class. CPU has one
subnormal-result signed-zero difference: expected `0x80000000`, observed
`0x00000000`. Raw evidence retains this backend difference. The CUDA source
relation does not assert universal CPU or Torch compiler bitwise agreement.

The explicitly separate `--sum-control` removes the final division and stores
the ordered sum. It retains addresses, window shape, active domain and framing,
but computes a different operation. Ordinary and tiled shared output-fold
mapping, process-isolated replay, complete modeled observations and guarded
native checks validate reusable window support on this control. These results
do not establish faithful average-pool admission or performance.

The completed preparation retains 279 complete modeled comparisons and 99
complete guarded native comparisons on source/mapped/tiled controls. Every
numerical pattern covers zero/one/all active planes, with rotated actual
pointer residues; the full mixed caller additionally covers all four residues.
Fourteen artifacts replay in fresh processes (12 sum controls and two
multiplication controls). All 216 local tests and 21 focused public tests pass.
The evidence index verifies 21 nonbinary native files against receipts and
133 lossless archives. Both a100-host A100s are idle after validation.

These are checking costs: the original-window small model run takes 248.25 s,
the alternate geometry 67.49 s, the full-capacity zero-active probe 12.50 s,
and the guarded native matrix 1052.19 s. They include source/candidate model
reconstruction, complete comparisons, tool requests, replay or build work as
applicable. None is a resident kernel latency. Those original preparation results predate
the shared division implementation and faithful rerun linked above.

## Reproduce preparation and controls

From the repository root:

```sh
python3 -m unittest discover -s test/local -p test_avg_pool2d_reference.py -v
python3 bench/problems/kernelbench_avg_pool2d/upstream_checks.py \
  --device cpu --record-differences --output outputs/issue159/upstream-cpu.json
```

On the isolated a100-host copy, using its relocated pinned tools and matching sealed
compiler, source its `env.sh` first. GPU scripts acquire the shared GPU1 lock
before creating a CUDA context.

```sh
python3 bench/problems/kernelbench_avg_pool2d/intake.py --probe \
  --output outputs/issue159/faithful-small
python3 bench/problems/kernelbench_avg_pool2d/intake.py --probe --full \
  --output outputs/issue159/faithful-full
python3 study/compiler_requests/exact-floating-division/reproduce.py \
  --output outputs/issue160/probe
python3 bench/problems/kernelbench_avg_pool2d/intake.py --sum-control \
  --output outputs/issue159/control-small
python3 bench/problems/kernelbench_avg_pool2d/intake.py --sum-control --alternate \
  --output outputs/issue159/control-alternate
python3 bench/problems/kernelbench_avg_pool2d/intake.py --sum-control --full \
  --output outputs/issue159/control-full
python3 bench/problems/kernelbench_avg_pool2d/intake.py --sum-control --native \
  --output outputs/issue159/control-native
<workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_avg_pool2d/upstream_checks.py \
  --device cuda --output outputs/issue159/upstream-cuda.json
```

`--probe` retains a rejection diagnostic; a recorded refusal is not a successful
intake. Omit that flag to require admission. `--sum-control` always identifies
its different computation in the saved record. PLAN.md describes
the required shared work and the subsequent matched benchmark protocol.


For current faithful-kernel proof, native validation and timing commands, use
the accepted-kernel report. The preparation
commands above retain their historical scopes; the rebuilt compiler now admits
both faithful division sources.
