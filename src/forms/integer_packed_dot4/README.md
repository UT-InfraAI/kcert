# Generic signed-byte dot4

`integer.packed_dot4/v1` recognizes four scalar signed-byte products and their
modular i32 accumulation from two arbitrary i32 words and an i32 accumulator.
It emits one `dp4a.s32.s32` while retaining every scalar intermediate.

```python
compiler.apply(compiler.propose("integer.packed_dot4", []))
```

The request takes no sites, integers, strings, or arithmetic flags. It scans
nested loops and branches in serial and admitted owned stages. The generic
flat-loop parallelizer composes in either order; Bonsai applies the pass after
checked carry distribution and optional workgroup coalescing.

## Source pattern

Each of four consecutive lanes has nine instructions: an i32 shift constant
0/8/16/24; unsigned shift, i8 truncation and signed i32 extension of the left
word; the same three operations for the right word; multiplication; and addition
to the preceding accumulator. The three original inputs must be live on entry.
Checked SSA/type admission validates the complete retained expansion.

The checker compares every operation, operand, result, type, constant, region
count and attribute, then compares recipes from the actual primitive decoder.
Absent overflow flags and explicit false/false flags on truncation, multiplication
and addition are accepted. Overflow promises, unsigned extension, different
shifts/widths, incomplete runs and malformed requests refuse.

This form contains no loads, lookup layout, ternary bias or transport guard.
Its operands may contain every signed-byte value and its accumulator every i32
bit pattern. Source loads retain their own ordinary alignment/bounds obligations;
the dot imposes no sixteen-byte load alignment requirement.

## Execution and native boundary

[NormalizedPackedDot4.v](../../spec/ir/NormalizedPackedDot4.v) proves checked
source shape, actual decoder recipes and exactly four lanes.
[PackedDot4Execution.v](../../analyses/integer/PackedDot4Execution.v) derives
byte extraction, products and every partial sum from the actual decoded scalar
run. Its final theorem connects the final source binding to the arbitrary-word
dot arithmetic, preserves memory, and preserves incoming bindings.
[PackedTernaryDot.v](../../analyses/integer/PackedTernaryDot.v) supplies the shared
modular dot/fold algebra; no BitNet-specific decoder is used by this interface.

The serial/owned certificates compare the complete decoded reference execution
and retain the existing caller domain, initialization, launch, phase certificate
and outcomes. The renderer prints the first 35 scalar instructions unchanged and
replaces only the last sum with the native dot. LLVM may discard dead prefix
values; externally used intermediates remain available.

The native signed-byte dot semantics follow the
[PTX specification](https://docs.nvidia.com/cuda/parallel-thread-execution/#integer-arithmetic-instructions-dp4a).
Interpreting inline PTX and the integer SSA ABI, compiler lowering and hardware
remains the existing pinned native correspondence premise. This pass does not
introduce a shuffle or alter a floating-point reduction.

## Bonsai consumer

[BonsaiPackedDot4.v](../../analyses/integer/BonsaiPackedDot4.v) composes the Q1/Q2
decode proofs with arbitrary-word dot accumulation, including Q2's bias-one and
positive-two weights. The scalar packed source in
packed_source.py keeps all four
signed products/additions. It uses the same caller byte allocations with an i32
activation view: Q8_1 has nine words per block and payload packets 1 through 8.
The contract supplies four-byte base alignment; the FP16 scale view remains a
separate source parameter. All per-block FP32 FMA operations and the original
descending XOR addition tree stay in source order.

Use `run.py --packed-dot4 --distribute --native` for exact modeled/native oracle
checks. Use `benchmark.py --packed-dot4 --distribute --coalesce 8 --unroll-dot`
for matched resident comparisons. These commands use registered transformations.
The older `--packed-prototype` mode retains its explicit unverified status.

## Validation

`make packed-dot4-regression` runs the assumption and compiler API checks.
The API cases include arbitrary words, signed boundaries, wraparound, an
externally consumed partial sum, independent replay, wrong-shift/type/extension
refusal, malformed requests, stale proposals, and both parallelization orders.

With `CUDA_VISIBLE_DEVICES=1`, `native_dot4.py` checks complete allocation bytes
and guards for three source bodies plus two mapped variants. Counts include
zero, partial and full work. Pointer residues zero and four exercise ordinary
four-byte alignment without sixteen-byte alignment. Performance batches use
the cooperative GPU1 timing lock; brief correctness checks permit shared use.
