# Typed serial accumulators

A serial loop can pass a scalar value from one iteration to the next.
MLIR represents this value with `scf.for iter_args`, a body argument, and `scf.yield`.
The compiler admits these loops through the shared `region.typed-serial/v1` extension.

This guide uses an integer sum and a strided FP32 max reduction.
Both use the same admission proof.
The kernel package supplies source MLIR and caller data.

## Start with an integer sum

The [integer fixture](../test/compiler/fixtures/admission/integer_sum/source.mlir) contains this loop:

```mlir
%init = arith.constant 0 : i32
%sum = scf.for %i = %zero to %count step %one
    iter_args(%acc = %init) -> (i32) {
  %x = memref.load %input[%i] : memref<4xi32>
  %next = arith.addi %acc, %x : i32
  scf.yield %next : i32
}
memref.store %sum, %output[%zero] : memref<1xi32>
```

The first iteration receives zero as `%acc`.
Each later iteration receives the previous `%next`.
The loop result `%sum` is the last yielded value.
When `%count` is zero, `%sum` is `%init`.
Integer addition uses modular arithmetic with the supported empty overflow flags.

The [caller contract](../test/compiler/fixtures/admission/integer_sum/contract.json) permits `0 <= count <= 4`.
It requires a readable, initialized input and a separate writable output.
The checker derives the induction interval and each load's address bounds from these facts.
The source provides the accumulator type, initial value, operations, yield, and result binding.

Create a session on the pinned test host:

```python
import json
from pathlib import Path
from kcert import Session

package = Path("test/compiler/fixtures/admission/integer_sum")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="typed-loop-example")
stage = s0.stages()[0].id
emission = s0.emit_one(stage)
recipe = s0.recipe()
replayed = Session.replay(source, contract, recipe, witness=witness, device="typed-loop-example")
assert replayed.emit_one(stage) == emission
```

The emitted generic MLIR retains the carried argument, typed yield, and loop result.
The native recipe can lower this representation through SCF and NVVM.

## What the shared certificate establishes

The [value-region certificate](../src/analyses/admission/ValueRegionAdmission.v) extends region composition with a list of result types.
For every environment that satisfies its entry facts, evaluation returns defined values of those types and valid initialized memory.
The top-level kernel still returns an empty value list.
A proved adapter connects its value-region certificate to the existing source-stage interface.

The loop constructor checks these obligations:

| Obligation | Construction |
| --- | --- |
| Initial values | Lookup the source operands and establish their declared types and defined representations |
| Local scope | Bind a fresh induction identifier and fresh carried arguments |
| Body execution | Recursively compose the registered instruction and region rules |
| Yield | Check result count, types, and defined values |
| Next iteration | Reuse the yielded values as the next carried arguments |
| Final results | Bind fresh result identifiers in the enclosing environment |
| Completion | Use the checked positive step and finite upper bound |
| Memory validity | Preserve initialized-memory validity through each iteration |

The invariant requires defined scalar values.
A runtime type check alone can also accept poison values, so it is insufficient for this invariant.
The primitive admission rules and typed yield certificate establish the stronger property.

An empty checked iteration range returns the initial values directly.
Its body has no executions.
The shared empty-range constructor proves this case without a body execution certificate.

These certificates permit dependent iterations.
An independent-output mapping pass also needs ownership, memory independence, coverage, and refinement evidence.

## Preserve FP32 comparison order

[KernelBench Level 1 Problem 49](../bench/problems/kernelbench_max_reduction/README.md) computes
`output[b,c] = max(input[b,:,c])`.
Its reduction runs along the middle dimension.
A serial fold starts with the first input row and visits later rows in increasing order.

The source uses these comparisons and selects:

```mlir
%acc_ordered = arith.cmpf ole, %acc, %acc : f32
%keep_acc = arith.cmpf ole, %x, %acc : f32
%picked = arith.select %keep_acc, %acc, %x : f32
%next = arith.select %acc_ordered, %picked, %acc : f32
scf.yield %next : f32
```

`%acc_ordered` is false when the accumulator is NaN.
In that case the next accumulator retains its bits.
Otherwise, the fold retains the accumulator when `%x <= %acc` and takes `%x` in the other cases.
This selects the first maximum on ties and the first NaN in the reduction sequence.
It preserves the selected signed-zero and NaN payload bits.

This program performs comparisons and exact value transport.
Its native observation descriptor requires exact initialized bytes.
A later parallel reduction must establish the same selection behavior or use a separately justified numerical relation.

## Continue to GPU output mapping

The [scoped-fold guide](SCOPED_FOLD_ADMISSION.md) explains launch-bound typed admission and saved fold frames.
Shared local completion and readonly effects are implemented.
The shared [output-fold mapping pass](OUTPUT_FOLD_MAPPING.md) now connects access provenance, ownership, schedule independence, and refinement.

## Current scope

The semantic constructor supports lists of integer, index, and floating scalar carries.
The public text converter and printer currently support one loop result.
The current public numerical operation fragment remains FP32.
The index carry receives a type fact; an address or loop bound needs an additional interval fact.
Memref carries need a view invariant and remain outside this extension.
Branches and general invariant synthesis remain planned work.

The [formal regression](../test/problem/TypedLoopAdmissionRegression.v) covers mixed scalar carries, dependent accumulation,
nested carries, arity errors, type errors, freshness, and scope.
The [public regression](../test/compiler/test_typed_loop_admission.py) covers integer sums, FP32 sums, nested max reductions,
empty iterations, exact replay, and pass rejection.

The [validation record](TYPED_LOOP_GUIDE.md) gives proof, API, audit, and native check results.
