# A100 FP16 MMA numerical envelope

This checkpoint defines the reviewed numerical contract for one A100 instruction:

```text
mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16
```

The contract name is `a100-mma-f16-m16n8k16-envelope/v1`.
The model supplies an explicit target-conformance premise. A pass can use this
premise after it proves the instruction layout, execution conditions, and source
relationship. The current public compiler continues to use exact passes.

## Why MMA needs this contract

The current `fp16-rounded-dot/v1` profile uses a nearest-even local error bound.
For FP16 MMA, NVIDIA specifies minimum multiplication and accumulation precision.
It leaves the accumulation order, rounding, and treatment of subnormal inputs
unspecified. The compiler therefore needs an explicit MMA conformance premise.
See the pinned [PTX ISA 8.3 specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#warp-level-matrix-instructions-mma).

The reviewed envelope allows a larger relative rounding error and permits loss
of subnormal intermediate values. Its numerical constants and rounding-event
allowance are modeling choices. PTX does not establish this complete envelope.
The A100 tests below provide finite diagnostic evidence. Universal native
conformance remains a premise in each theorem that needs it.

## One scalar output of an MMA tile

This envelope serves as the target-conformance premise for the FP16 MMA pass, together with its Rocq definitions, proofs, and A100 instruction evidence.
The conformance premise remains explicit. The probe does not prove a universal hardware error bound.

One instruction computes a `16 x 8` output tile. Each output uses sixteen FP16
products and one FP16 accumulator:

```text
ideal = C + sum(A[k] * B[k], k = 0..15)
T     = abs(C) + sum(abs(A[k] * B[k]), k = 0..15)
```

The products and the ideal result in this formula are exact real values. The
implementation represents them as integers in units of `2^-48`. A finite FP16
value is an integer in units of `2^-24`. Conversion between these units uses
the exact factor `2^24`.

`T` measures the size of the terms, including terms that cancel. For example,
eight products of `4096` and eight products of `-4096` have ideal result zero
and `T = 65536`. This tile fails the overflow guard.

## Proposed bound

| Parameter | Value | Purpose |
| --- | --- | --- |
| Inner dimension | 16 | Number of products per output |
| Relative denominator `D` | 1024 | Relative allowance `2^-10` |
| Absolute allowance `H` | `2^34` product units | Value `2^-14`; covers the half subnormal range |
| Rounding allowances | 18 | Conservative allowance for accumulator injection, sixteen terms, and final conversion |
| Largest finite FP16 magnitude | 65504 | Guard finite output headroom |

Calculate the integer error budget:

```text
E(0)     = 0
E(j + 1) = E(j) + ceil((T + E(j)) / 1024) + 2^34
error    = E(18)
```

The conformance premise requires each guarded native output `D_actual` to be
finite and satisfy `abs(D_actual - ideal) <= error`. The denominator is twice
as permissive as the normal nearest-even half relative allowance. The absolute
allowance covers an intermediate half subnormal flushed to zero. Eighteen
allowances do not claim eighteen physical hardware rounding events.

Examples in value units:

| Absolute-product norm `T` | Proposed error |
| --- | --- |
| 0 | 0.0011078000 |
| 1 | 0.0188325999 |
| 16 | 0.2847045987 |

The bound is deliberately conservative. It gives approximately 1.8 percent of
`T` for a large norm. Cancellation can make this large relative to the final
result. Numerical applications can require a tighter reviewed profile later.
The guard and the budget use exact integer arithmetic; ordinary floating-point
estimates need a separate proof that they safely bound these integers.

## Guard and exceptional values

The fast path requires all of the following facts for each scalar output:

1. Both input lists contain exactly sixteen elements.
2. Each A, B, and C storage word is a valid FP16 normal value or signed zero.
3. `T + E(18) <= 65504` in value units.

| Case | Required treatment |
| --- | --- |
| Normal inputs and signed zero with headroom | MMA envelope can apply |
| Subnormal intermediate arithmetic | Covered by the absolute allowance |
| Subnormal A, B, or C operand | Exact fallback |
| NaN or infinity operand | Exact fallback |
| Finite inputs without absolute-product headroom | Exact fallback |
| NaN or infinity result on a guarded tile | Reject target conformance |
| Signed zero arithmetic result | Either sign satisfies the finite relation |
| Empty source reduction | Preserve the source bits through the exact path |
| Input, inactive output, allocation metadata | Preserve the existing exact observation requirements |

Subnormal operands need separate treatment because flushing an operand can lose
more than `H` after multiplication. A tiny operand multiplied by a large normal
value can produce a normal result. The first envelope excludes this case from
the MMA path. The original caller contract still permits every initialized FP16
bit pattern. A complete pass must retain an exact path for rejected inputs.

The instruction uses a complete warp. All threads must execute it with the same
qualifiers. A pass must turn per-output guards into a uniform tile decision.
NVIDIA specifies these execution requirements in the same
[PTX instruction section](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#warp-level-matrix-instructions-mma).

## Shared proof interfaces

[The generic model](../src/spec/target/MmaNumerics.v) contains parameterized definitions
and closed proofs. [The A100 instance](../src/spec/profiles/a100_v0/MmaNumerics.v) selects
the parameters above. The instance introduces no global Rocq axiom.

| Result | Established fact |
| --- | --- |
| `mma_half_operandb_spec` | The operand checker agrees with the normal-or-zero predicate |
| `mma_half_ideal_within_norm` | The exact ideal magnitude is at most the absolute-product norm |
| `mma_half_error_nonnegative`, `mma_half_error_monotone` | The envelope is nonnegative and grows with the norm |
| `mma_half_guard_has_headroom`, `decoded_mma_half_inputs_supported` | Accepted guards establish shape, operand domain, and headroom |
| `mma_half_output_check_spec` | The integer result checker agrees with the numerical relation |
| `conforming_mma_half_result_checked` | A native result satisfies the checker when target conformance is supplied |
| `rounded_trace_establishes_mma_envelope` | A trace with the specified local error premises is sufficient for the envelope |
| `mma_half_source_endpoint_budget` | Source and native errors from the same ideal compose into an FP16 output distance |
| `mma_half_chained_error` | Each tile retains the error already present in its accumulator |
| `mma_half_fallback_exact`, `mma_half_guarded_native` | The numerical dispatch relation retains exact reference bits when the guard fails |

The native conformance type is:

```text
forall input actual,
  guard(input) = true ->
  native_mma(input, actual) ->
  abs(actual - exact_dot(input)) <= envelope(input)
```

The trace theorem is a sufficient condition for this relation. The repository
does not yet prove that native MMA executes such a trace, or model arbitrary
MMA reduction trees. The fallback theorem describes scalar result equality.
The future pass must also prove program completion, memory observations, and
execution of its fallback branch.

To compare with the ordered source, first derive its finite result error `S`
from the same ideal dot. Then the shared endpoint theorem gives:

```text
source/native FP16 distance <= ceil((S + E(18)) / 2^24)
```

These budgets must compose across every tile and any split-K reduction. Each
tile includes the actual FP16 accumulator in its norm. The compiler must track
earlier accumulator error as well. One instruction's envelope cannot serve as
the whole GEMV budget.

If a later tile fails its guard, an exact fallback must recompute the original
output from its original inputs. Continuing the source fold from an approximate
accumulator retains earlier error. Such a continuation needs its own proved
budget and does not meet the exact fallback relation defined here.

## A100 diagnostic evidence

[The instruction probe](../test/native/check_a100_mma_envelope.py) uses a single
MMA instruction per tile, with a full warp and raw FP16 register bits.
Its fragment positions follow NVIDIA's
[m16n8k16 layout specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#warp-level-matrix-fragment-mma-16816-float).
It compares outputs with exact integer dots. Basis cases isolate each of the
sixteen reduction positions and distinguish output rows and columns.

On an A100 80 GB PCIe with CUDA 12.3.107, the probe checked 538 admitted tiles
and 68,864 output values. All outputs satisfied the proposed envelope. The
largest observed error used 5.18 percent of its allowed budget. Ten directed
tiles failed the guard and did not execute MMA. The tests include normal inputs,
signed zeros, seeded accumulators, cancellation, small products, near-limit
values, and 512 deterministic random tiles.

These tests validate a proposed instruction model. They do not produce an
optimized compiler candidate or discharge universal native conformance.
The complete record
contains device identity, toolchain information, hashes, and per-case errors.

Reproduce the checks:

```sh
make mma-numerical-regression
CUDA_VISIBLE_DEVICES=GPU-... python3 test/native/check_a100_mma_envelope.py \
  --output outputs/mma-envelope --random-tiles 512
```

## Integration decisions and remaining work

FP16 remains the AWQ study's default accumulation choice.
`fp16-rounded-dot/v1` retains its existing formulas and semantics. The MMA
envelope has its own versioned target name. A future compiler policy must
explicitly bind the total MMA budget and this target premise to the source
session, replay, and native receipt.

The next shared work is to prove source-to-term correspondence, derive safe
guard evidence, and compose tile budgets. Then add checked fragment transport,
warp-uniform execution, exact fallback, and numerical pass registration.
The current caller contract supplies no finite-value restriction, so checking
these conditions has runtime cost. A pass can reduce that cost with proved
interval bounds or shared guard calculations. The optimization study must
measure that cost as part of the generated kernel.

Other GPUs can instantiate `mma_half_parameters` and supply their own native
conformance premise. A different instruction shape, operand format, or
exceptional-value contract needs an appropriate shared model extension.
