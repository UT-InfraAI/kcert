# Exact ordered maximum

`floating.ordered_max/v1` recognizes a canonical six-instruction FP32 suffix
inside a serial loop with one FP32 carry and one FP32 yield. It accepts only
the selected loop path and empty integer/string lists. Apply it before mapping.

The source keeps the first equal maximum and the last NaN's original storage
word. The compact defined-word choice is `isnan(x) || x > acc`, selecting the
original `x` or `acc` bits. This preserves signed-zero ties, signaling and quiet
NaNs, payloads, signs, infinities and arbitrary finite words.

The shared interpreter also represents typed poison. A defined last NaN
overrides an earlier poisoned accumulator in the source. Eager boolean OR
would propagate the poison, so the replacement uses an i1 select instead:

```mlir
// The unchanged accumulator/self and x/acc OLE comparisons remain first.
%greater = arith.cmpf ogt, %x, %acc : f32
%unordered = arith.cmpf uno, %x, %x : f32
%choose = arith.select %unordered, %unordered, %greater : i1
%next = arith.select %choose, %x, %acc : f32
```

The two common comparisons preserve checked-input failures before changed
instructions. The complete six-instruction length preserves fuel boundaries.
All result identifiers must be distinct and separate from both inputs; only
the final FP32 result escapes. Local result types may change. Reintake checks
the candidate's scope/types, identical parameters, and retained source contract.
Loop headers, preceding computations and following instructions stay identical.
The ordinary backend can remove the now unused common comparisons.

[OrderedMaxValue.v](../../analyses/ordered/OrderedMaxValue.v) proves the arbitrary raw
storage-word law from pure `SpecFloat.SFcompare` case analysis.
[OrderedMaxRuntime.v](../../analyses/ordered/OrderedMaxRuntime.v) proves the checked
comparison/select operations and poison law.
[OrderedMaxForm.v](../../analyses/ordered/OrderedMaxForm.v) recognizes the exact graph
and checks identifier separation.
[OrderedMaxExecution.v](../../analyses/ordered/OrderedMaxExecution.v) proves equality
of all region outcomes for every environment, memory, fuel and execution context.
[OrderedMaxPath.v](../../analyses/ordered/OrderedMaxPath.v) transports it through nested
serial loops. [Extension.v](Extension.v) constructs universal complete source
refinement through serial reintake and the existing refinement engine.

Strict normalization/printing adds only modeled OGT (2) and UNO (14), alongside
OLE (5). Unsupported predicates, fastmath flags, altered graphs or yields,
extra parameters, nonloop paths, repeated rewrites and launched stages reject.
There is no workload-specific dimension, finite-only contract, numerical-law
parameter, alternate kernel, native max substitution or backend recipe change.
Parser/printer/backend/ABI/device correspondence and physical progress retain
their existing explicit external-premise status.

```python
compiler.apply(compiler.propose('floating.ordered_max', [18, 2, 0]))
compiler.apply(compiler.propose('loop.unroll_hint', [18, 2, 0], integers=[16]))
compiler.apply(compiler.propose('loop.map_output_folds', [18], integers=[2048, 256]))
```

Public tests reuse the
same extension for independent dilated 1D and two-axis 2D pooling, model
readmission, refusals, stale/domain changes and fresh-process replay.
[Formal examples](../../../test/ir/OrderedMaxRegression.v) cover graph recognition,
aliases, signed zeros, raw NaNs, poison override and all outcomes.
Native validation
checks both consumers, serial/mapped execution, all eight raw-bit patterns and
active prefixes 0, 1 and 2 against independent oracles, including complete
input/output/inactive bytes and allocation tails.
Shared request: [issue #95](https://github.com/ut-infraai/kcert/issues/95).
