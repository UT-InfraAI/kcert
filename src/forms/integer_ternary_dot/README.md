# Exact packed ternary dot

`integer.ternary_dot16/v1` recognizes sixteen signed-i8 products and a modular
i32 sum. It keeps their complete scalar reference expansion and emits four
`dp4a.s32.s32` instructions with guarded sixteen-byte activation transport.

```python
compiler.apply(compiler.propose("integer.ternary_dot16", []))
```

The request takes no sites, integers, strings, or trusted arithmetic flags.
The pass scans the admitted source, including nested loops and branches.
It supports the serial stage and compiler-owned stages. Apply it before or
after `loop.map_output_folds`. It does not distribute the reduction.

## Checked fragment

Each logical lane `offset` has ten consecutive instructions: index and shift
constants, an index addition, a global i8 load, signed extension to i32,
unsigned word shift, mask, bias subtraction, multiplication, and addition to
the preceding sum. The shift is `2*(offset/4)+8*(offset%4)`. The activation
view has a static, positive rank-one extent and identity layout. The word,
mask, bias, initial sum, view, and base index must be live on entry.

The checker verifies every opcode, operand, result, type, attribute, region
count, and constant. It additionally checks the actual primitive decoder's
instruction recipes. SSA/type admission checks the retained expansion;
only absent overflow flags or explicit false/false flags are accepted for
addition, subtraction, and multiplication. Static site identities remain in
the expansion; the accepted integer operations have no site-dependent value.

The target must select `sm_80`, 64-bit indices, and checked global four-i32
transport requiring sixteen-byte alignment. At runtime, the native load
requires the actual byte address to be aligned and all sixteen elements to
fit in the activation view. Otherwise, sixteen scalar i8 loads supply the
same bytes. The packed arithmetic requires mask three and bias two; other
values use the complete original scalar calculation. Every scalar
intermediate remains available to later source consumers.

## Proofs and native boundary

- [NormalizedTernaryDot.v](../../spec/ir/NormalizedTernaryDot.v) proves the
  shape checks and decoder-recipe equality, including exactly sixteen lanes.
- [TernaryDotExecution.v](../../analyses/integer/TernaryDotExecution.v) derives
  evaluation facts from the actual decoded instruction run, preserves memory
  and existing bindings, derives original load indices, proves each scalar
  product/sum, and connects the final scalar sum to the four native dots.
- [PackedTernaryWord.v](../../analyses/integer/PackedTernaryWord.v) proves
  byte extraction and borrow-isolated signed decode for arbitrary words.
- [PackedTernaryDot.v](../../analyses/integer/PackedTernaryDot.v) proves signed
  products and composition modulo 2^32, for every accumulator bit pattern.
- [TernaryPacketBytes.v](../../analyses/integer/TernaryPacketBytes.v) proves
  identical wide/scalar byte windows, including read failures, and alignment
  and bounds when the native guard succeeds. It asserts no added atomicity.

The source-step certificate rechecks equality of the complete decoded
reference expansion. For an already launched stage,
[LaunchedDecodedStep.v](../../framework/LaunchedDecodedStep.v) additionally
compares the complete decoded execution fields and transports the original
launch plan, caller domain, initialization, phase certificate, and outcomes.
The native arithmetic theorem states its byte-lane
correspondence premise explicitly; the transport proofs discharge the byte
window equality. As for the existing packed macros, interpreting the emitted
LLVM vector bitcasts, inline PTX, pointer ABI, compiler output, and hardware
remains part of the pinned external native correspondence contract. These
proofs do not certify arbitrary PTX or subgroup participation.

## Validation

`test/compiler/test_ternary_dot_source_api.py` checks two source bodies,
all four codes, signed inputs, i32 wraparound, an externally reused
intermediate sum, fallback bias, rejected near-matches and request fields,
stale proposals, mapping composition in both orders, and independent replay.

Run `make ternary-dot-regression` with the pinned proof and Python toolchain.
For brief native correctness checks, hold the cooperative GPU1 lock and run
`bench/problems/bitnet_ternary/packed_checks.py` with `CUDA_VISIBLE_DEVICES=1`.
It compares complete allocation bytes and guards for three source bodies and
a mapping-first variant, aligned and unaligned addresses, four data cases, and zero/full fixture work.
The BitNet native runner's `--packed-dot --all-codes --validate-only` mode
checks all eight production shapes against independent CPU and Torque results.

The [saved validation](../../../docs/validation/ternary_dot/README.md) records
proof audits, 64 native fixture cases, eight-shape checks, assembly, and a
matched one-shape timing comparison.
