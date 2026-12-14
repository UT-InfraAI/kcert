# Numerical evidence from an actual FP16 dot loop

Status: shared finite source-trace proofs and integer headroom guards implemented.

The compiler must obtain a numerical budget from the operations that the source executes.
For a recognized dot loop, the shared proofs now derive its ordered iteration indices, FP16 operands, exact products, FP32 rounding trace, and final FP16 conversion bound.
The finite path requires checked operand decoding and headroom guards.
Candidate generation, native guards, complete exact fallback, and approximate pass registration remain open.

## Follow a two-term example

Consider this source arithmetic inside a serial loop:

```mlir
%left32 = arith.extf %left : f16 to f32
%right32 = arith.extf %right : f16 to f32
%product = arith.mulf %left32, %right32 : f32
%next = arith.addf %carry, %product : f32
scf.yield %next : f32
```

The source starts the carry with an FP32 zero constant.
Suppose its two actual operand pairs are `(1, 3)` and `(1, -3)`.
The products are exactly `3` and `-3` in FP32.
The ordered carry values are `0`, `3`, and `0`.
Converting the last carry to FP16 stores zero.

The proof uses integer storage units to describe these operations:

| Quantity | Unit | Example |
| --- | --- | --- |
| Finite FP16 operand | `2^-24` | One has units `2^24` |
| Product or FP32 carry | `2^-48` | Three has units `3 * 2^48` |
| Term list | Product units | `[3 * 2^48, -3 * 2^48]` |
| Ideal sum | Product units | `0` |
| Term norm | Product units | `6 * 2^48` |

The ideal sum uses the decoded operands from each actual source iteration.
For AWQ, the weight operand is the FP16 value after source dequantization rounding.
A pass that changes dequantization must prove that change separately.

## Derive the iteration count

The shared loop-coverage theorem consumes a successful `run_runtime_for` execution with step one.
It uses the source's body-execution callback.
For lower bound `lower` and upper bound `upper`, it derives:

```text
count = Z.to_nat(upper - lower)
indices = [lower, lower + 1, ..., lower + count - 1]
length(samples) = count
```

For `[7, 10)`, the indices are `[7, 8, 9]` and the count is three.
The theorem also proves that the indices have no duplicates and that the readonly body leaves memory unchanged.
An empty or reversed range preserves the initial carry binding, including its bits.
The numerical theorem begins with successful execution. Admission remains responsible for complete source execution under the caller contract.

## Derive the scalar arithmetic trace

The [scalar bridge](../src/spec/numerics/HalfDotScalar.v) consumes actual `eval_floating` equations.
It decodes finite FP16 inputs, proves exact widening and multiplication, and derives the rounded FP32 carry.
It accepts both source operand orders for multiply and add.

If a carry has units `c`, a product has units `p`, and the actual result has units `next`, its local law is:

```text
2^24 * abs(next - (c + p)) <= abs(c + p)
```

The theorem derives result grid membership from the actual operation.
It also requires safe overflow headroom for that operation.
The initial FP32 zero constant supplies the zero seed directly.

The [generic trace consumer](../src/analyses/halfdot/HalfDotNumericalTrace.v) applies a scalar law to every actual fold step.
It derives the term list, its length, the rounded accumulation trace, and the final error bound.
Its premises separate arithmetic laws from structural execution.
The [concrete source consumer](../src/analyses/numerics/HalfDotSourceTrace.v) supplies the proved laws for the existing floating-point interpreter.

## Check overflow headroom

The [guard definitions](../src/spec/numerics/HalfDotGuards.v) use arbitrary-precision Rocq integers.
For a format `f`, `product_grid_guardb f value` checks that the absolute value is at most the maximum finite value of `f`, expressed in product units.

```text
FP16 maximum = 65504 * 2^48
FP32 maximum = (2^24 - 1) * 2^152
```

The guard proof establishes the real-valued overflow premise used by the rounding theorem.
It derives that premise from representable endpoints and monotonic rounding.

For a term norm `T` and `k` FP32 steps, the shared recurrence is:

```text
E(0) = 0
E(i + 1) = E(i) + ceil((T + E(i)) / 2^24)
```

`dot_trace_guardb f DotFP32 k T` checks `T >= 0` and `T + E(k) <= maximum(f)`.
The prefix proof then establishes headroom for every actual FP32 add.
A separate FP16 output guard establishes headroom for the final conversion.
The stored-output theorem includes gradual underflow and the final rounding allowance.

These guards are conservative.
Large terms can cancel to a finite output while their norm fails the guard.
NaNs and infinities also fail finite operand decoding.
The production transformation must recompute the complete original output for these cases.
If a guard fails after approximate work, continuing from the approximate carry does not supply that fallback.

## Use the proof interfaces

| Shared result | Input evidence | Derived evidence |
| --- | --- | --- |
| `source_ordered_half_dot_coverage` | Recognized body and successful unit-step source callback | Ordered indices, scalar fold trace, unchanged memory |
| `half_dot_actual_scalar_numerical_law` | Actual scalar step, finite decoded operands and carry, integer headroom guard | Actual next carry and local rounding error |
| `half_dot_actual_fold_numerical_trace` | Actual fold, finite operands, decoded zero seed, FP32 norm guard | Exact term count, accumulation trace, final FP32 bound |
| `half_dot_actual_fold_stored_budget` | The fold premises, FP16 output guard, actual truncation | Finite stored FP16 value and output error budget |
| `source_ordered_half_dot_finite_trace` | Source callback execution, recognized body, actual zero constant | Ordered source coverage and a finite numerical consumer |

These are shared proofs for the recognized source form.
They add no kernel-specific production theorem.
The source-entry theorem currently applies to the loop controller and callback.
Assembly at a selected loop site in a complete normalized module remains part of production integration.

## Validate this checkpoint

```sh
make half-dot-numerical-trace-regression
python3 ci/check_assumptions.py
```

The five regression modules contain 100 examples.
They cover actual interpreter steps, cancellation, rounding ties, zero signs, subnormals, exceptional rejection, fuel exhaustion, offset indices, empty loops, complete traces, and output guards.
Twenty-five new structural declarations have zero global axioms.
The numerical policy records exact dependencies for 43 new declarations.
These dependencies use the existing four reviewed [mathematical foundations](FLOATING_FOUNDATIONS.md).

The validation record records commands, source hashes, build identity, and audit results.

## Continue toward a production pass

The emitted guard needs a faithful native representation.
The FP16 threshold in product units exceeds the signed 64-bit range; the FP32 threshold is larger still.
Passing these integers through a signed 64-bit literal can change the guard.
A subsequent pass must prove its bounded representation or a sufficient guard expressible with supported native operations.

The next shared work is candidate trace coupling, native guard generation, complete exact fallback, and complete-stage output-memory refinement.
Then bind the result to the numerical policy, public registry, replay, and receipts.
An empty reduction retains its exact path because the selected policy gives it zero error allowance.
Native scalar FP16 FMA uses the repaired one-round route ([FP16 FMA guide](FP16_FMA_GUIDE.md)).
The [approved MMA envelope](A100_MMA_NUMERICAL_ENVELOPE.md) retains its separate target-conformance premise and budget-binding obligation.
This checkpoint supplies no new native latency measurement.
