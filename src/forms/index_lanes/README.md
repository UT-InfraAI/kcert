# Rematerialize adjacent memory lane indices

`index.lanes.rematerialize/v1` inserts seven index constants and seven additions before eight adjacent scalar memory operations.
It retains the old definitions and replaces the memory indices with a canonical lane group.
The source must have completed the same scalar expressions before the group.
The pass checks these expressions through the shared source-fact replay rules.

## Apply the pass

First collect the memory operations with the scheduling passes.
If lane zero uses `base + zero`, apply `index.zero.replace` to use the base directly.
Then choose a fresh SSA range above every identity in the current decoded source, including function parameters and nested region arguments.

```python
compiler.apply(compiler.propose(
    "index.lanes.rematerialize", [loop_position, load_position],
    integers=[base_id, fresh_base, 8]))
compiler.apply(compiler.propose(
    "memory.fp16.pack", [loop_position, load_position], integers=[8]))
```

The rematerialization inserts fourteen decoded instructions at the selected position.
Later paths must account for that increase.
For example, if the load group starts at position 19 and the store group starts at 85, the store group moves to 99 after the first insertion.
Packing retains decoded expansion length, so it does not shift later decoded paths.

For several groups that share outer constants, normalize later sites first.
The current replay checker chooses the most recent matching source definition.
A previous fresh copy can otherwise become the selected constant while an original addition still uses its older identity.
The AWQ reproducer therefore normalizes stores before loads.
[Issue #26](https://github.com/ut-infraai/kcert/issues/26) tracks matching repeated source expressions in both group orders.

The new prefix has this order:

```mlir
%fresh1 = arith.constant 1 : index
// Constants 2 through 7 follow.
%lane1 = arith.addi %base, %fresh1 : index
// Additions for lanes 2 through 7 follow.
%value0 = memref.load %input[%base] : memref<32xf16>
%value1 = memref.load %input[%lane1] : memref<32xf16>
// Loads for lanes 2 through 7 follow.
```

The proposal preserves memory metadata and scalar operation properties.
The canonical additions use explicit false overflow flags, as required by the MLIR parser and packet expansion.

## What the consumer checks

The [rewrite](Rewrite.v) constructs a candidate from untrusted integer parameters.
The [consumer](Extension.v) independently checks:

1. Complete candidate admission under the original caller contract.
2. The unchanged function parameter signature.
3. A bound for all original SSA identities and parameters.
4. Exact source-derived replay for every generated definition.
5. Distinct generated result identities above the source bound.
6. Exact memory-index equality and unchanged memory results, views, and stored values.
7. Unchanged enclosing loop headers and unchanged continuation.

The shared [path theorem](../../analyses/rewrite/ScalarReplayRewrite.v) starts with an empty expression table.
Every successful original scalar instruction can add a fact.
Facts survive fresh bindings and loop entry.
Facts from a selected loop body stay inside that body.
The theorem retains returned values and the complete final byte memory for every completing source execution.
The candidate budget increases by fourteen for one insertion site.

The consumer composes this theorem with source admission and cumulative source refinement.
Fresh replay runs the same checks.
A concrete witness equality cannot establish an expression fact.

## Supported scope

The pass accepts serial checked stages, eight adjacent rank-one scalar memory operations, primitive prefixes, and selected nested `scf.for` descent.
FP16, FP32, and integer memory use the same scalar-index rule.
`memory.fp16.pack` can then pack a canonical global FP16 group with its existing address guard and scalar fallback.

The pass refuses branch descent, an unrelated loop in the prefix, launched stages, sites inside an existing vector or packet, missing expressions, low fresh identities, and changed scalar properties.
Existing transport nodes can precede a selected site; paths count their decoded scalar expansions.
After serial packet formation, the shared grouped mapper can preserve the packet nodes.
The mapped AWQ study checks this complete sequence.

## Reproduce

```sh
make scalar-replay-path-regression
python3 test/compiler/test_lane_replay_source_api.py
python3 study/compiler_requests/awq-dequantization/lane-rematerialization/reproduce.py
```

Add `--native` and use an A100 with the pinned backend tools for native comparisons.
The AWQ study records the original source, contract, pass schedule, and emitted artifacts.
