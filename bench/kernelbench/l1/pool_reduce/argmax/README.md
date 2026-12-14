# KernelBench Level 1 #51: FP32 argmax

[Issue #122](https://github.com/ut-infraai/kcert/issues/122) owns this study.
The pinned upstream source is from
KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`; [problem.json](problem.json)
records source/license hashes and the original dimensions. Work started from
`0a35ffa` on `codex/kernelbench-argmax-intake`.

The current-checker confirmation reaches
**5.711 ms** on the original shape, versus **6.180 ms** for matched
`torch.compile` and **6.130 ms** for eager PyTorch: **1.082× / 1.073×** speedups.
The selected plan uses checked column
tiling and an advisory 64-iteration unroll hint. Fresh input, full exceptional
callers and a partial batch prefix pass complete native comparisons.

The original operation reduces contiguous FP32 `[128,4096,4095]` over dimension 1
to exact `int64` indices `[128,4095]`. Each column retains the first maximum;
if it contains NaNs, it retains the first NaN index. This follows the pinned
PyTorch v2.11.0 [argmax comparator](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/SharedReduceOps.h#L412).
The upstream checks compare the actual pinned KernelBench
model with the independent reference on small edge callers.

## Source and callers

The serial [source](source.mlir) has small capacity `[2,4,5]`. It loads row
zero and carries the winner's FP32 value and `i64` index through the remaining
rows. Ordered comparisons retain the earlier equal value, including either
zero sign. A NaN accumulator is retained; a NaN encountered after numeric
values replaces them. The source performs no floating arithmetic and requires
exact initialized-byte comparison, with no tolerance or fast-math flags.

The [contract](contract.json) permits zero through two active batches. Input
is initialized over its complete capacity and readable with four-byte
alignment. Output is writable with eight-byte alignment and is separated
from input. The [witness](witness.json) includes both allocation tails and an
unrelated allocation. Small comparisons cover every provided initialized byte,
including input, inactive output, tails, and unrelated memory.

[workload.py](workload.py) supplies an independent integer-only storage oracle.
It selects the first NaN encoding, or the first maximum integer order key,
with both zero signs assigned the same key. Fixtures cover equal maxima,
all-negative columns, negative infinity, signed zeros, positive/negative
subnormals, infinities, NaN sign/payload/signaling variants, maxima at each
row, and singleton folds.

`fixture(FULL, compact=True)` produces the original static capacities and the
whole active-batch range, using a compact zero-active witness. Admission of
that domain and comparison of its requested zero-active windows do not amount
to full active native validation.

## Run the checks

From the repository root, local reference and fixture checks require NumPy;
the upstream comparison additionally requires PyTorch:

```sh
PYTHONPATH=. python3 test/local/test_kernelbench_argmax.py
PYTHONPATH=. python3 bench/problems/kernelbench_argmax/upstream_checks.py
```

With a built public compiler and the [pinned tools](../../../../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
PYTHONPATH=. python3 bench/problems/kernelbench_argmax/run.py \
  --output outputs/issue-122/intake-small
PYTHONPATH=. python3 bench/problems/kernelbench_argmax/run.py --full \
  --output outputs/issue-122/intake-full
CUDA_VISIBLE_DEVICES=0 PYTHONPATH=. python3 bench/problems/kernelbench_argmax/run.py \
  --native --output outputs/issue-122/native-small
```

The runner admits each source, checks invalid callers, applies
`loop.map_output_folds/v1` at site `[7]`, archives emissions and replay records,
replays in fresh processes, and compares complete small observations. The
native mode builds exact checked emissions and uses the shared receipt-bound
launcher. A failed intake saves its actual phase and diagnostic and exits
nonzero. Missing local tools report `environment-unavailable`.

## Intake checkpoint

Local validation passes six focused tests and 239 complete output comparisons
against the pinned upstream model on PyTorch 2.11.0 CPU. On the user-authorized
`<user>@a100-host` host, both small source shapes pass admission, existing output-fold
mapping, 111 complete caller checks per stage, and fresh-process replay. The
original-capacity source and mapped stage also pass admission and replay with
the zero-active witness.

Native evidence passes **222 complete A100
comparisons**: 69 callers per stage for `[2,4,5]` and 42 per stage for `[2,1,5]`.
The exact checked emissions are built with LLVM 22.1.8 / CUDA 12.3 and launched
on a100-host's A100, UUID `GPU-REDACTED`.
Caller refusals cover 12 invalid callers across
the small, singleton and original-capacity sources, including aliasing with
sufficient memory permissions, count bounds and output alignment.

The initial a100-host intake records retain the saved sealed checker identity used
for those tests. The later current-checker integration
rebuilds from merged main and passes public regressions, fresh replay,
complete small/full native checks and repeated paired timing. It records exact
source, checker and device artifact identities. The combined branch passes
the protected-path gate after the upstream manifest reconciliation.

The evidence index distinguishes the original intake
checkpoint from the later optimization and integration records.

The report records 46 full-capacity
allocation comparisons, 22 distinct checked plans, raw timings and exact artifact
identities. PLAN.md retains the initial hypotheses and procedure.
The integration report records
the completed current-checker validation.
