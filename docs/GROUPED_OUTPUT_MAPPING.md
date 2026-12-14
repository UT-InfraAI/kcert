# Map a group of outputs to each GPU owner

`loop.output-group/v1` maps a serial row loop to a complete one-dimensional GPU launch.
Each owner executes the original row body in its original instruction order.
The row can write several adjacent output cells and read shared input cells.
The [AWQ study](AWQ_WORKFLOW.md) uses this pass to decode eight output columns per packed weight word.

## Example

A serial source can compute two output cells per row:

```mlir
%zero = arith.constant 0 : index
%one = arith.constant 1 : index
%two = arith.constant 2 : index
scf.for %row = %zero to %rows step %one {
  %base = arith.muli %row, %two : index
  %index0 = arith.addi %base, %zero : index
  %x0 = memref.load %left[%index0] : memref<8xf32>
  %y0 = memref.load %right[%index0] : memref<8xf32>
  %value0 = arith.mulf %x0, %y0 : f32
  memref.store %value0, %out[%index0] : memref<8xf32>
  %index1 = arith.addi %base, %one : index
  %x1 = memref.load %left[%index1] : memref<8xf32>
  %y1 = memref.load %right[%index1] : memref<8xf32>
  %value1 = arith.mulf %x1, %y1 : f32
  memref.store %value1, %out[%index1] : memref<8xf32>
}
```

The caller contract permits zero through four rows, initializes the inputs, and separates each input from the output.
For two blocks of eight threads, apply this request:

```python
compiler.apply(compiler.propose("loop.output-group", [3], integers=[2, 8]))
emission, replay = compiler.artifact()
assert Compiler(source, contract, witness, device=device).replay(replay) == emission
```

The mapped header uses these indices:

```text
owner = block_id.x * block_dim.x + thread_id.x
stride = grid_dim.x * block_dim.x
for row = owner; row < rows; row += stride:
    execute the original row body
```

The seven generated mapping instructions precede the loop.
The input loop at path `[3]` moves to `[10]`.
A thread with an owner above the active row count completes without accessing a row.
A smaller launch assigns several rows to each owner through the stride.

## What the checker derives

The checker reads actual source SSA instructions.
It derives a positive output width from a store index of the form `row * width + lane`.
The width is at most 1,024, and each lane is between zero and `width - 1`.
Every store must have that form and refer directly to a supported rank-one caller view.

Read indices can use any operation supported by source and mapped admission.
For example, several rows can read the zero-point word at `row / 128`.
The caller contract supplies separation for each read/write pair.
Store pairs use checked argument identities, element widths, and allocation separation.

The capacity check uses the caller's upper bound for the row count.
It proves that actual output indices fit the modeled index width.
The saved upper bound and affine SSA facts remain valid through each executed row instruction.
The witness supplies a valid invocation; the pass checks its premises over the full contract domain.

The source must have one top-level unit-step row loop with a pure scalar prefix.
The body can contain supported straight-line primitive instructions and checked eight-lane FP16 packet nodes, followed by an empty loop yield.
The mapper retains packet nodes in the AST.
Independent scalar decoding, total mapped admission, and grouped ownership checks still certify the complete row body.
Nested loops and carried values need other registered passes or a shared extension.

## Compose FP16 packet formation

Form canonical packets while the candidate is serial, then map the complete row:

```python
compiler.apply(compiler.propose("memory.fp16.pack", [loop_site, load_site], integers=[8]))
compiler.apply(compiler.propose("memory.fp16.pack", [loop_site, store_site], integers=[8]))
compiler.apply(compiler.propose("loop.output-group", [loop_site], integers=[2, 128]))
```

Paths count decoded scalar instructions.
Each packet retains its 22-instruction decoded length, so packing preserves the following decoded positions.
The shared identity scan includes packet index definitions.
Generated mapping identities remain fresh.
The AWQ packet example shows the full schedule and index preparation.

## What is proved once

The shared ownership proof assigns disjoint output spans to distinct owners.
It connects the checked affine expression to actual store events and their byte ranges.
Caller separation covers arbitrary shared reads.
These facts establish race freedom and phase ordering for complete modeled launches.

The pass reuses the existing grid-stride AST rewrite, complete-launch initialization, and exact-memory refinement theorem.
The refinement proof preserves the complete final caller memory of the serial source.
Total mapped admission establishes completion for every allowed caller.
No AWQ-specific Rocq theorem is required.

Within-row stores keep their order, including repeated stores to a lane.
The separate [arithmetic observation checker](ARITHMETIC_OUTPUT_GROUPS.md) requires complete unique lane coverage for native arithmetic comparison.
That checker derives its scope from the original source.
The mapping pass preserves this numerical policy.

## Source locations

| Component | Location |
| --- | --- |
| Shared instruction rules | [InstructionAdmissionRules.v](../src/analyses/admission/InstructionAdmissionRules.v) |
| Store plan and capacity | [GroupedAccessPlan.v](../src/analyses/memory/GroupedAccessPlan.v) |
| Actual affine SSA state | [GroupedIndexOwnership.v](../src/analyses/memory/GroupedIndexOwnership.v) |
| Original row control | [GroupedIterationControl.v](../src/analyses/execution/GroupedIterationControl.v) |
| Collective ownership | [GroupedCollectiveOwnership.v](../src/analyses/collective/GroupedCollectiveOwnership.v) |
| Actual read and store provenance | [GroupedAccessEvents.v](../src/analyses/execution/GroupedAccessEvents.v) |
| Byte conflicts and phase order | [GroupedCollectiveIndependence.v](../src/analyses/collective/GroupedCollectiveIndependence.v) |
| Preparation, admission, and refinement | [loop_output_group](../src/forms/loop_output_group/) |
| Public regression examples | [test_grouped_mapping_source_api.py](../test/compiler/test_grouped_mapping_source_api.py) |
| Packet mapping and exact storage | [test_mapped_packet_source_api.py](../test/compiler/test_mapped_packet_source_api.py) |
| Mapped shift and conversion examples | [test_mapped_instruction_rules.py](../test/compiler/test_mapped_instruction_rules.py) |

## Validate AWQ

Build the public compiler on the pinned host, then run:

```sh
python3 test/compiler/test_grouped_mapping_source_api.py
python3 bench/problems/awq_dequantize/run.py --format f16 --map-output-group 1 128
```

For complete native validation and resident timings, use the [experiment runner](../bench/problems/awq_dequantize/optimizations/output_group/experiment.py):

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/optimizations/output_group/experiment.py --stage validate
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/optimizations/output_group/experiment.py --stage measure
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/optimizations/output_group/experiment.py --stage confirm
```

The native checks provide finite conformance evidence.
The external compiler and physical target correspondence premises remain in the end-to-end acceptance statement.
Timing samples exclude source checks, compilation, replay, initialization, and transfers.
The records distinguish CUDA event intervals from synchronized host launch latency.

The [AWQ study report](../bench/problems/awq_dequantize/optimizations/output_group/REPORT.md) records the selected launch, measured scope, and current next steps.
