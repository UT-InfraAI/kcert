# Checked advisory loop-unroll hints

`loop.unroll_hint/v1` selects one serial `scf.for` instruction path and one
integer count from 2 through 64. No strings or other parameters are accepted.
The selected loop must have no existing operation attributes. The extension
retains every operand, result, static site, loop body and following instruction.
It inserts only `loop_annotation = #llvm.loop_annotation<unroll = <count = N : i32>>`.

The hint requests downstream optimization. It makes no guarantee of complete
unrolling and changes no operational meaning, loop bounds, order, carry values,
caller domain, numerical policy, or target recipe. Other LLVM annotations,
unrecognized keys, duplicate attributes, out-of-range counts, nonloop sites,
and launched stages reject. Apply the hint before a checked mapping pass.
Output-fold mapping also retains a bounded hint on either selected output loop,
as described in the shared composition request.

[Rewrite.v](Rewrite.v)'s `unroll_hint_header_identical` and
`unroll_hint_instruction_identical` prove that the admitted hint erases to the
same decoded header and instruction for every index width and environment.
`unroll_hint_selected_body_retained` proves the structural selection retains
the body and requires the bounded hint. [Extension.v](Extension.v) reuses
`certify_source_step`: candidate reintake, identical parameters, and checked
decoded-region equivalence supply the existing universal complete-observation
refinement. The normalization and printer carry the recognized typed attribute.

The pinned SCF-to-CF conversion transports attributes with an LLVM dialect
value to the loop latch. The attribute key must be `loop_annotation`: LLVM
export reads that intrinsic branch property. The prefixed key
`llvm.loop_annotation` would survive as a discardable attribute and be ignored
by export, so intake explicitly rejects it. A diagnostic checks actual
`llvm.loop.unroll.count` export through the pinned tools.
The ordinary LLVM optimizer decides whether and how to use the count. No
handwritten kernel, replacement backend body or new numerical foundation is
introduced. Parser/printer/backend/device correspondence and physical progress
retain their existing external-premise status. Native checks supplement them.

```python
compiler.apply(compiler.propose('loop.unroll_hint', [18, 2, 0], integers=[16]))
compiler.apply(compiler.propose('loop.map_output_folds', [18], integers=[2048, 256]))
```

Public reuse tests
exercise independent 1D and 2D ordered folds, model equality, refusals,
stale requests, changed contracts and independent-process replay.
[Formal examples](../../../test/ir/LoopUnrollHintRegression.v) cover bounds,
attribute refusal, decoder identity and body retention.
Shared request: [issue #91](https://github.com/ut-infraai/kcert/issues/91);
consumer: [MaxPool2d #77](https://github.com/ut-infraai/kcert/issues/77).
