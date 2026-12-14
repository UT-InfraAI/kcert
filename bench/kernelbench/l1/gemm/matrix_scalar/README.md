# KernelBench L1 #5: FP32 matrix–scalar multiplication

[Issue #119](https://github.com/ut-infraai/kcert/issues/119) tracks this study.
It starts at main `0a35ffaae027216195e4f636b14222d784b0e80a`.

## Re-measurement (2026-10-26)

The re-measurement on current `main` compares both baselines in matched graph-captured and queued device-event scopes. In those scopes the selected `[1048576, 256]` schedule below is within 0.14–0.30% of `torch.compile` and eager, so it is effectively tied. The same registered passes with launch `[262144, 1024]` measure 5.059 ms captured against 5.107 ms for `torch.compile` and 5.113 ms for eager (1.009–1.011×). This holds on two evaluator trials, with complete original-shape checks.
The pinned upstream source,
MIT license, and provenance
retain KernelBench revision `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`.

## Optimization checkpoint (2026-10-17)

The flat source now maps and vectorizes through shared proved capabilities
[#126](https://github.com/ut-infraai/kcert/issues/126) and
[#156](https://github.com/ut-infraai/kcert/issues/156). Two fresh 80-sample
original-input confirmations measure **5.101 ms versus 5.194–5.201 ms torch.compile**
on a100-host A100 GPU1. The report records the
checked chain, complete comparisons, actual allocation behavior, raw evidence
and final passing validation gates. The initial serial checkpoint below is
retained as historical evidence.

## Immutable workload and scalar representation

The original operation is `A * s`, where `A` is a contiguous FP32 matrix of
shape **65536 × 16384** and the benchmark supplies Python scalar **3.14**.
There are **1,073,741,824 elements** and **4,294,967,296 bytes per main buffer**.
Flatten `(row, column)` to `row*16384 + column`. The source permits every
active prefix from zero through the original element count.

Public source intake has integer/index scalar arguments. This package uses a
separate readonly `memref<1xf32>` for the runtime scalar. It supports every FP32
encoding; it does not replace the scalar with a compile-time constant. For the
pinned call, host nearest-even conversion of 3.14 yields `0x4048F5C3`.
upstream_checks.py checks this storage adapter against
the actual pinned operation, including varied scalar signs and exceptional
values. These are small correspondence checks, separate from full-shape
native validation and timing.

The output is writable and separate from both inputs. Both inputs must be
initialized and readable. The two readonly views may alias. The source has
one FP32 multiplication per active element. Exact modeled arithmetic uses
canonical NaNs. Native arithmetic comparison must use the compiler-derived
policy, with all non-arithmetic input/inactive/tail bytes exact. Upstream NaN
payloads are not treated as a stable bitwise guarantee.

## Source forms and development fixtures

[source.mlir](source.mlir), [contract.json](contract.json), and
[witness.json](witness.json) define a 64-element flat fixture.
[workload.py](workload.py) generates the original-capacity source and caller
schema under [full](full/). Its compact zero-active witness avoids interpreting
over a billion iterations and leaves the full caller domain intact.

An equivalent [one-iteration output-fold source](fold/source.mlir) makes the
single multiplication explicit as a fold result. Its loop always runs once;
the initial carry contributes no arithmetic. This form tests reuse of the
existing independent-output fold mapper. The flat and fold forms have separate
source identities and replay records. A study must freeze its selected source
before comparing performance candidates. Neither form supplies a new trusted
compiler rule.

The independent oracle uses an exact binary64 product of two finite FP32
significands, followed by one nearest-even FP32 rounding. It separately handles
NaNs, invalid zero/infinity multiplication, infinity signs and overflow.
Dense cases compare every allocation byte, including inactive output and
32-byte tails. They include every permitted pointer alignment residue in the
model and permitted readonly input aliasing.

## Run the first checks

Build the sealed compiler with the pinned [environment](../../../../../docs/REPRODUCTION_GUIDE.md).
For this assignment, use the authorized `<user>@a100-host` host and isolated task
scratch. Run from the repository root:

```sh
python3 -m unittest discover -s test/local -p test_matrix_scalar_reference.py -v
python3 bench/problems/kernelbench_matrix_scalar/intake.py --output outputs/issue119/flat-small
python3 bench/problems/kernelbench_matrix_scalar/intake.py --full --output outputs/issue119/flat-full
python3 bench/problems/kernelbench_matrix_scalar/intake.py --fold --output outputs/issue119/fold-small
python3 bench/problems/kernelbench_matrix_scalar/intake.py --fold --full --output outputs/issue119/fold-full
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_matrix_scalar/upstream_checks.py --output outputs/issue119/upstream.json
```

Intake saves actual admission metadata, the registry, source/mapping requests,
refusal diagnostics, exact emissions, independent-process replay, model cases,
and invalid caller checks. A refused mapping remains visible in `passes` and
is not counted as a successful optimization. Full-capacity execution probes
are explicitly zero-active windows; prefix validation includes the true maximum.

## First admitted and native checkpoint

On a100-host, both source forms admit at small and original capacity. They retain
the full caller domain, exact serial emissions and independent-process replay.
There are **42 complete small modeled allocation comparisons** and **two
zero-active, full-capacity window probes**. Four independent oracle/framing
tests pass. Source/API identity is
`54a2770e73a0c2e4d69f294422a40a5365f58069d9d182e81733bd37f03dab50`;
the source_core executable SHA-256 is
`45eb5d92bd6f93063524f40719fe3faf5a2fa4d01a48190f68198b965e5f70db`.

The flat serial baseline passes **18 complete aligned native comparisons** on
a100-host A100 GPU1. Every input/scalar/output allocation, inactive output and tail
is checked with exact non-NaN arithmetic bits and computed NaN class. The
binary uses 20 registers and zero stack, local or shared storage. Its 31.35 s
suite duration includes checking/build/setup and supplies no kernel latency.
The pinned upstream and scalar adapter pass **1,344 word comparisons** over
ten scalars; the compiled upstream comparison uses the pinned scalar 3.14.

Both `loop.parallelize` on the flat source and `loop.map_output_folds` on the
fold source refuse with `unproved-premise`. The flat native observation is
supported; the optional fold form's is unsupported. No optimized candidate
is accepted. [Shared issue #126](https://github.com/ut-infraai/kcert/issues/126)
and its reproducer
record the independence/mapping gap on multiply and scalar-bias addition.

Run the supported serial native baseline on an idle device:

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_matrix_scalar/native_checks.py --output outputs/issue119/native-flat
```

The checker retains a mapping refusal separately from successful serial cases.
Native nonzero pointer residues/external guards and full-shape matched timing
remain pending. The complete first-checkpoint records are indexed under
evidence.
PLAN.md records the acceptance protocol and next hypotheses.
Parser/printer/backend/ABI/device correspondence and physical progress retain
the framework's documented external-premise status.
