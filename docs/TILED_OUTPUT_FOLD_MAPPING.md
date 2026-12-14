# Map output folds across column tiles

`loop.map_output_folds_tiled/v1` assigns independent output columns to several blocks per batch. It retains each output's original serial fold, including accumulator types, comparison order, and output storage bits. The caller contract and active batch range remain unchanged.

The source fragment and separation checks are the same as [output-fold mapping](OUTPUT_FOLD_MAPPING.md). The new request has one outer-loop site and three positive integers:

```python
compiler.apply(compiler.propose(
    "loop.map_output_folds_tiled", [5], integers=[128, 256, 16]))
```

These integers mean batch groups, threads per block, and column tiles. The example launches 2048 blocks of 256 threads. Each batch group contains 16 adjacent physical blocks. A participant uses these loop bounds:

```text
batch owner = block_id.x / tiles
batch stride = grid_dim.x / tiles
column owner = (block_id.x % tiles) * block_dim.x + thread_id.x
column stride = block_dim.x * tiles
```

For 4095 output columns, 256 threads and 16 tiles give 4096 column residues. Column 4094 has one owner. The final residue has no active output. Source row order is unchanged.

The shared [launch geometry](../src/forms/loop_output_fold_tiled/TiledOutputFoldLaunch.v) proves owner ranges, unique ownership, and exact coverage of the complete physical participant list. [Prefix laws](../src/forms/loop_output_fold_tiled/TiledOutputFoldPrefix.v) prove that generated GPU queries and arithmetic return those exact owners. [Composable prefix admission](../src/analyses/contextual/ContextualPurePrefixFacts.v) establishes total execution from checked caller and launch facts.

[Complete mapping refinement](../src/forms/loop_output_fold_tiled/TiledOutputFoldMapping.v) groups physical participants into virtual batch groups and reuses the existing nested-loop completion theorem. The [pass](../src/forms/loop_output_fold_tiled/Extension.v) constructs candidate admission and source-stage refinement. Its phase certificate proves independent accesses; complete schedule confluence extends the canonical result to every complete modeled execution.

Preparation checks positive geometry, portable index bounds, physical launch limits, SSA freshness, structural correspondence, caller bounds, initialized reads, output footprints, and read/write separation. The row and column stride additions must fit the existing signed index bounds. No new hardware or mathematical premise is added.

An optional mode specializes the two launch-dimension queries:

```python
compiler.apply(compiler.propose(
    "loop.map_output_folds_tiled", [5], integers=[128, 512, 8],
    strings=["static_launch"]))
```

This example emits literal grid width 1024 and block width 512. Block and thread ID queries remain. Use `strings=["static_grid"]` to specialize only grid width, or `strings=["static_block"]` to specialize only block width. The checked physical context binds every participant to those launch dimensions. [Query/literal correspondence](../src/analyses/affine/LaunchDimensionConstants.v) proves identical instruction evaluation. [Launch-prefix correspondence](../src/forms/loop_output_fold_tiled/TiledOutputFoldLaunchPrefix.v) extends that equality to the generated prefix and its source environment, including failure outcomes. All four choices use the same ownership, complete admission, and source-refinement proofs. Empty strings select the dynamic mode; unknown or combined mode strings are rejected.

The public tests use [minimum](../bench/problems/kernelbench_min_reduction/source.mlir), [maximum](../bench/problems/kernelbench_max_reduction/source.mlir), and [integer sum](../test/compiler/fixtures/output_folds/integer_sum/source.mlir). Tests compare complete initialized caller bytes and fresh replay. Invalid geometry, stale requests, missing separation, and colliding writes are rejected.

```sh
make source-pass-regression source-public-regression
make tiled-output-fold-mapping-regression
make static-launch-output-fold-regression
make partial-launch-output-fold-regression
```

Original-shape measurements belong to the [minimum reduction study](../bench/problems/kernelbench_min_reduction/README.md).

Outer and inner output loops can retain the same strict bounded unroll
annotations as ordinary output-fold mapping. The shared composition request
records the exact schema, universal retention proof and two distinct consumers.

## Several stores per output owner

An output owner `(row, column)` may store several elements after its folds. Every store must use the address

```text
(S*P)*row + k*P + column,   0 <= k < S
```

`P` is the inner column bound, the existing pitch. `S` is derived from the first store's row coefficient and must be the same for every store. Each store slot `k` comes from a source constant. `S = 1` with `k = 0` is the ordinary row-major address, so every source that the row-major check accepts is still accepted, with the same rewrite and replay. The owner may write its slots in any order and may rewrite a slot.

This form covers a reduction over the middle dimension of `[batches, S, P]` whose result is broadcast back over that dimension. The [RMSNorm source](../bench/problems/kernelbench_rmsnorm/source.mlir) folds the squares of 64 features and then stores 64 normalized features:

```mlir
%feature_base_1 = arith.addi %base, %feature_offset_1 : index   // base = batch*64*P
%index_1 = arith.addi %feature_base_1, %column : index
%value_1 = memref.load %input[%index_1] : memref<1879048192xf32>
%normalized_1 = arith.divf %value_1, %rms : f32
memref.store %normalized_1, %output[%index_1] : memref<1879048192xf32>
```

The strided write check is in [OutputFoldStridedAccess.v](../src/analyses/mapping/OutputFoldStridedAccess.v). Its address decomposes uniquely as `(row*S + k)*P + column` with `column < P` and `k < S`, so writes from distinct owners never overlap (`strided_output_index_injective`). A row-stride capacity check bounds every address by `rows*S*P`. [FoldStridedAccessEvents.v](../src/analyses/execution/FoldStridedAccessEvents.v), [FoldStridedAccessIndependence.v](../src/analyses/execution/FoldStridedAccessIndependence.v) and [FoldStridedCollectiveIndependence.v](../src/analyses/collective/FoldStridedCollectiveIndependence.v) carry the result into the existing collective admission. Ownership, completion and refinement proofs are unchanged.

Unaligned slots, slots at or beyond `S*P`, row coefficients that are not `S*P`, and stores with mixed row coefficients are refused with `unproved-premise`. The non-tiled `loop.map_output_folds` retains the row-major check. [test_strided_output_fold_source_api.py](../test/compiler/test_strided_output_fold_source_api.py) maps the FP32 RMSNorm source and an integer feature-offset source, and checks complete caller bytes, refusals and fresh replay. The shared request records the refusal, the prototype measurement and the proof boundary.
