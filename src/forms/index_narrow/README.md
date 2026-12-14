# Checked readonly index narrowing

`index.narrow_readonly` version 1 takes a decoded loop path, `integers=[32]`
and either no strings or `["wide_sums"]`. It operates on a serial normalized source stage. The selected
loop body must contain straight-line readonly scalar, floating and load work.
It narrows nonwrapping index add/multiply and positive-constant unsigned
division/remainder, retaining original index SSA values by widening their
results. Loop controls, function parameters, memory view types and FP32
operations retain their original types and behavior.

With `strings=["wide_sums"]` the pass narrows only multiplication and unsigned
division/remainder; every `arith.addi` keeps its original index type. Use it on
a loop that LLVM unrolls (`loop.unroll_hint`). With every addition narrowed, a
load index is `zext(i32 (base + row*pitch + column))`. The 32-bit sum may wrap
as far as LLVM knows, so the extension does not distribute and each unrolled row
keeps its own 64-bit address: two registers per row (48 registers for the #47
column sum at unroll 16 on sm_90a). With the sums wide, only `zext(i32 row*pitch)`
remains, and LLVM bounds it from the trip count. The unrolled loads then share
one base, and the row pitch becomes the immediate (`LDG.E.CONSTANT [R4.64+0x3ffc]`,
31 registers). The H100 study
(#47) records the numbers.

```python
compiler.apply(compiler.propose('index.narrow_readonly', [6, 2, 0], integers=[32], strings=['wide_sums']))
```

[Rewrite](Rewrite.v) proposes unsigned casts, an i32 operation and widening for
each selected index operation. Fresh identities start above every decoded
source and parameter identity. The proposal supplies no bounds or semantic laws.
[Extension](Extension.v) reintakes the complete candidate under the original
contract and derives initial facts from source admission.

[BoundedIndexNarrowing](../../analyses/memory/BoundedIndexNarrowing.v) checks both operand
ranges and the complete result interval against i32 and portable nonnegative
index bounds. Its prefix proof preserves all original bindings below the source
identity bound and keeps generated identities fresh.
[ReadonlyIndexNarrowing](../../analyses/readonly/ReadonlyIndexNarrowing.v) consumes exact
decoded prefixes. It also accepts an eligible instruction left unchanged. A narrowed
prefix must still match exactly, so a request in either mode certifies the same way. It maintains source-derived facts after each original instruction
and preserves exact returned values and full byte memory.
[BoundedIndexControl](../../analyses/execution/BoundedIndexControl.v) and
[ReadonlyIndexNarrowPath](../../analyses/readonly/ReadonlyIndexNarrowPath.v) transport this
refinement through checked loop geometry and defined typed carries, with enough
fuel for the inserted work. The public source-step certificate quantifies over
the original admitted caller domain.

Unavailable bounds, wrapping ranges, zero/variable divisors, unsupported source
properties, incompatible types, changed loop headers or suffixes, stale
identifiers and launched stages refuse. A request that would perform no
narrowing also refuses. The current implementation supports unsigned i32 only;
the original index64 ABI remains in use on A100.

[Formal consumer tests](../../../test/ir/ReadonlyIndexNarrowRegression.v) cover exact
certification and boundary/refusal checks. Public tests
exercise independent 1D/2D sources with exceptional FP32 bits, complete modeled
memory comparisons, partial prefixes, composition and fresh-process replay.
Shared assignment #104
tracks full gates, native reuse and the original-shape optimization study.

Parser/printer, ordinary backend, ABI/device correspondence and physical
progress remain external premises of the existing framework.
