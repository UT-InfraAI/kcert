# Source-derived dot-product traces

The compiler can check that a serial loop body computes one ordered FP32 dot-product step from two FP16 values.
The shared execution proofs connect this description to the actual source interpreter.
This connection lets numerical transformations obtain their operands from the source program.

## Example

The [AWQ GEMV source](../bench/problems/awq_gemv/source.mlir) first unpacks the quantized weight and computes an FP16 dequantized weight.
It then extends that weight and the activation to FP32:

```mlir
%converted = arith.sitofp %difference : i32 to f16
%scale = memref.load %scales[%scale_index] : memref<32xf16>
%dequantized = arith.mulf %converted, %scale : f16
%activation = memref.load %activations[%activation_index] : memref<256xf16>
%weight32 = arith.extf %dequantized : f16 to f32
%activation32 = arith.extf %activation : f16 to f32
%product = arith.mulf %activation32, %weight32 : f32
%next = arith.addf %acc, %product : f32
scf.yield %next : f32
```

The dot inputs are the actual `%dequantized` and `%activation` bindings.
The dequantization multiplication can round before either extension occurs.
A later pass must preserve that part of the source computation or prove its own change to it.
Using an ideal real-valued weight in its place would need another proof.

## Use the pass via `kcert.Session`

```python
from bench.problems.awq_gemv.suite import load
from kcert import Session

source, contract, witness = load()
s0 = Session(source, contract, witness=witness, target="a100@v0", device="dot-analysis-test")
stage = s0.stages()[0].id
s1 = s0.lower(stage, "floating.half-dot.fma", at=[13, 2, 8])
```

For this unchanged source, the path selects the reduction inside the batch and output-column loops.
The query checks the current candidate AST.
Its result includes the candidate identity and analysis version.
After a transformation, use the path in the new candidate and query again.
A query with an earlier candidate identity returns `stale`.

Recognition works with renamed kernels.
It also works under the exact, FP16 rounded-dot, and FP32 rounded-dot policies.
This query adds zero numerical error and grants no additional target capability.

## What the checker establishes

The source loop has one FP32 carry, one initial value, one result, and an FP32 yield.
Its body has two parts:

1. A straight instruction prefix computes the FP16 operands. The prefix contains scalar instructions, floating instructions, and loads. Its result and operand identifiers exclude the carry identifier.
2. Two FP16-to-FP32 extensions feed a nearest-even FP32 multiply. A nearest-even FP32 add combines the product with the carry. The body yields that add result.

The checker retains the source operand order for both binary operations.
It accepts either order when both required operands are present.
It checks operation formats, rounding modes, identifiers, and the terminator against the reconstructed tail.
It checks that the tail result identifiers differ from the two inputs and the carry.
Actual successful execution also enforces fresh SSA bindings.

Writes, nested control in the operand prefix, carry-dependent dequantization, changed product dependencies, and other arithmetic tails return `unproved`.
Source admission supplies the existing type, scope, completion, memory-access, and initialization guarantees.

## How execution supplies a trace

For a successful body execution, the proofs identify the environment after the prefix.
That environment contains the actual FP16 operand bindings.
The proofs then extract these four operations:

```text
source prefix -> left, right, current carry
extend(left)  -> extended left
extend(right) -> extended right
multiply(source operand order) -> product
add(source operand order, current carry and product) -> next carry
```

The operation equations use `eval_floating`, which is also used by the source interpreter.
The prefix and the arithmetic tail leave byte memory unchanged.
The initial carry binding survives the prefix.
The result of each step becomes the next step's carry.

The whole-loop theorem applies to `run_runtime_for` with the source's actual binding and region-execution callback.
It produces a trace of source iteration indices and source operand bindings, in execution order.
An empty loop preserves its initial binding, including the sign of zero.
The generic prefix-decomposition equality also preserves failure and exhaustion outcomes.

| Shared file | Main responsibility |
| --- | --- |
| [HalfDotForm.v](../src/analyses/halfdot/HalfDotForm.v) | Checked body description, reconstruction, operand links, and prefix restrictions |
| [PrefixExecution.v](../src/analyses/prefix/PrefixExecution.v) | Exact execution decomposition, existing-binding preservation, and readonly memory |
| [HalfDotExecution.v](../src/analyses/halfdot/HalfDotExecution.v) | Actual body execution, operand bindings, scalar operation trace, and current carry |
| [HalfDotFoldExecution.v](../src/analyses/halfdot/HalfDotFoldExecution.v) | Source callback and complete ordered reduction trace |
| [HalfDotAnalysis.v](../src/domains/halfdot/HalfDotAnalysis.v) | Shared analysis record and public checked query |

`described_half_dot_iteration` connects one body execution to its scalar trace.
`source_ordered_half_dot_trace` connects the ordered loop controller to the complete trace.
These shared results require no new global axioms or kernel-specific production theorem.

## Remaining numerical work

The trace can contain all modeled floating bindings, including exceptional values and poison.
Recognition alone does not prove finiteness, safe overflow headroom, a rounding-error bound, or completion of a transformed program.
Numerical passes must establish those additional conditions.

The shared [scalar rounding proofs](SCALAR_ROUNDING_PROOFS.md) now connect finite storage units to real values and operation error bounds.
Shared [dot arithmetic proofs](HALF_DOT_ARITHMETIC_PROOFS.md) now establish exact widening, products, grid preservation, and final output rounding.
The shared [numerical trace consumer](HALF_DOT_NUMERICAL_TRACES.md) now connects these laws to every step of the actual unit-step source callback trace.
It derives the initial zero carry, ordered source term count, ideal sum, and norm.
Checked finite operand decoding and proved integer guards supply its overflow-headroom conditions.
Complete selected-module assembly, native guard generation, and exact fallback remain open.
The shared [prefix transport proof](../src/analyses/halfdot/HalfDotPrefixTransport.v) preserves source operands after a carry change.
Candidate error must then be related to the same source operands and ideal sum.
For MMA, this requires the [reviewed A100 envelope](A100_MMA_NUMERICAL_ENVELOPE.md), accumulated error across tiles, output coverage, and exact fallback when a guard fails.
Approximate pass registration and receipt evidence remain open.

## Validation

```sh
make half-dot-regression
python3 ci/check_assumptions.py
```

The [Rocq regression](../test/ir/HalfDotRegression.v) covers recognition, changed arithmetic, operand links, carry dependence, readonly loads, exact arithmetic results, exhaustion, empty loops, and complete source traces.
The [public tests](../test/compiler/test_half_dot_analysis.py) check the actual AWQ source, renamed sources, all registered policies, altered source programs, candidate binding, and exact mapping/replay compatibility.

The validation record stores the tested build identity, source hashes, and checkpoint results.
