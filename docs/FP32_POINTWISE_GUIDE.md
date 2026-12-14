# FP32 tutorial: two-input pointwise addition

This example applies the shared mapping and vector passes to FP32 arithmetic.
Its package has two input buffers, one output buffer, and an active count.
Read [getting started](GETTING_STARTED.md) for the general compiler session and replay procedure.

Run the complete modeled example:

```sh
PYTHONPATH=. python3 docs/examples/fp32.py
```

Use `--native` in the recorded A100 environment to build and compare the accepted binary:

```sh
PYTHONPATH=. python3 docs/examples/fp32.py --native --output outputs/docs/fp32-native
```

## Source program

The [package](../bench/problems/pointwise_fp32_add/) supplies this kernel:

```mlir
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @pointwise_add(%left: memref<256xf32>,
                           %right: memref<256xf32>,
                           %output: memref<256xf32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      scf.for %i = %lower to %n step %step {
        %x = memref.load %left[%i] : memref<256xf32>
        %y = memref.load %right[%i] : memref<256xf32>
        %sum = arith.addf %x, %y : f32
        memref.store %sum, %output[%i] : memref<256xf32>
      }
      gpu.return
    }
  }
}
```

The body performs one nearest-even FP32 addition per active element.
Empty fast-math flags preserve the selected arithmetic requirements.
The source has no fused operation or reassociated expression.

## Caller conditions

The count at argument three has inclusive bounds zero through 256.
Both input views require four-byte alignment and initialization across their static capacity.
The output requires writing and four-byte alignment.
It occupies a distinct allocation from each input.

The two input arguments can refer to the same allocation when their descriptors satisfy the contract.
Each initialization clause refers to its own argument's view offset.
The second input uses `["view_offset", 1]`.
The witness supplies edge-value bit patterns and initialized inactive bytes for comparison.

Shared admission derives access bounds, initialized loads, defined arithmetic, writable stores, and finite loop execution.
Shared independence checks connect source accesses to separated output and distinct iteration intervals.
The package supplies ordinary MLIR and caller data through the same interfaces as increment.

## Apply the shared passes

```python
import json
from pathlib import Path
from kcert import Session

package = Path("bench/micro/pointwise_fp32_add")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
s1 = s0.lower("pointwise_add", "loop.parallelize", at=[2], grid=2, block=8)
s2 = s1.lower("pointwise_add", "loop.vectorize", at=[9], width=4)
assert s2.execute(witness)["allocations"] == s0.execute(witness, original=True)["allocations"]
emission = s2.emit_one("pointwise_add")
recipe = s2.recipe()
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
assert replayed.emit_one("pointwise_add") == emission
```

Two constants precede the original loop at `[2]`.
Parallelization moves it to `[9]`.
Vectorization groups four source additions and retains a scalar tail.
Each of the three views has its own actual-address alignment guard and scalar fallback.

The complete script checks counts `0, 1, 3, 4, 5, 256`.
These cases cover empty work, full groups, incomplete groups, and maximum capacity.

## Exact modeled refinement

The reference arithmetic chooses deterministic FP32 result bits.
Current registered passes preserve these bits exactly in modeled execution.
They retain `exact-storage-bytes/v1` in modeled session metadata.

Load/store transport preserves actual NaN payloads and signed-zero bits.
Grouping changes work assignment and transport while retaining each element's arithmetic expression.
The model-only equality checks therefore compare complete exact observations.

## Native arithmetic NaNs

A target instruction can produce a permitted arithmetic NaN encoding different from the deterministic reference encoding.
The source API supplies a separate native observation descriptor:

```json
{
  "schema": "arithmetic-nan-outputs/v1",
  "count_argument": 3,
  "output_arguments": [2]
}
```

For active arithmetic output cells, the comparator accepts equal bits or two NaN classifications.
For all non-NaN results, it requires equal bits, including the sign of zero.
Input, inactive output, and allocation tails retain exact comparison requirements.
The wrapper retains actual native result bits.

For example, a reference NaN bit pattern and another native NaN encoding can satisfy this descriptor.
A positive zero and negative zero fail exact comparison when zero is the arithmetic result.
A copied input NaN payload also retains its exact-byte requirement outside declared arithmetic result cells.

For NaN cases, use the native wrapper's comparison result.
A direct Python equality assertion between native and deterministic modeled dictionaries can reject a permitted encoding difference.
The complete FP32 script calls the wrapper without adding that stronger equality assertion.

## Descriptor scope

The flat descriptor recognizes one loop from zero to a runtime count with unit step.
The prefix contains checked constants.
The body permits direct-index loads, FP32 binary arithmetic, and stores of arithmetic results through direct indices.
Every stored result must come from arithmetic.
Observation windows must contain complete FP32 result cells.

The rectangular descriptor recognizes two zero-based loops with unit steps.
The outer bound is a caller index argument.
The inner bound supplies a positive constant pitch.
Readonly row setup can load a row value and calculate indices.
The checker follows scalar index arithmetic to each element access.
Every element load and store must use `row*pitch + column`.
Every store must use an FP32 binary arithmetic result from the element body.

For the row-scaling source, the descriptor is:

```json
{
  "schema": "arithmetic-nan-outputs/v2",
  "count_argument": 3,
  "elements_per_count": 4,
  "output_arguments": [2]
}
```

With three active rows, this descriptor covers twelve output cells, or forty-eight bytes.
The fourth row and the allocation padding retain exact comparison requirements.
With zero active rows, all initialized bytes retain exact comparison requirements.
The descriptor comes from the immutable serial source and remains the same after rectangular mapping.
Replay binds the pitch and output arguments to that source.
A unit pitch can use the existing version-one descriptor.

Other arithmetic structures can have valid deterministic source admission and receive `unsupported-arithmetic-observation/v1`.
The native wrapper rejects that descriptor before allocation.
Broader source-derived numerical coupling is shared compiler work.

## ReLU and arithmetic order

ReLU's source uses ordered comparison and select to transport either positive zero or the input bits.
A NaN comparison is false in that source, so its select transports the original NaN bits.
Its source-dependent native observation remains exact storage.

Changing arithmetic expression order introduces a different numerical obligation.
Separate multiplication/addition and FMA can produce different rounded results.
Reassociation can also change results.
The current passes retain expression order; future arithmetic-changing passes need a stated relation and composition proof.

## Deeper validation

Run the existing arithmetic edge suite:

```sh
PYTHONPATH=. python3 bench/problems/pointwise_fp32_add/optimizations/baseline/native_checks.py \
  --output outputs/pointwise-fp32/native
```

The study checks addition and multiplication through serial, parallel, and vector binaries.
Its recorded 64 callers cover complete allocations, guards, edge values, and alignment residues.
The [study report](../bench/problems/pointwise_fp32_add/optimizations/baseline/REPORT.md) records the checkpoint evidence and measurements.

## Shared proof boundary

[FloatingArithmeticTotality.v](../src/spec/ir/FloatingArithmeticTotality.v) proves defined binary results for admitted operands.
[SequenceAdmission.v](../src/spec/ir/SequenceAdmission.v) uses that result in shared instruction admission.
The existing pass packages supply deterministic modeled preservation and completion.

[ArithmeticObservation.v](../src/analyses/base/ArithmeticObservation.v) derives output positions and their FP32 types from the immutable source.
[SourceFloatingObservation.v](../src/core/SourceFloatingObservation.v) lifts exact refinement under a supplied typed floating observation premise.
Automatic universal coupling between admitted reference executions and permitted arithmetic-choice executions remains open.

External parser, converter, printer, compiler, ABI, driver, and device correspondence remain acceptance premises.
The [floating architecture](FLOATING_POINT_ARCHITECTURE.md) explains the policy layers and future extensions.
