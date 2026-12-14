# Shared iteration footprints and independence

The compiler can check independence for direct elementwise writes and readonly rank-one loop accesses.
The source signature supplies buffer layout and storage width.
The loop body supplies the view identity, induction index, and access mode.
The caller contract supplies separation between different buffer arguments.
No kernel name selects a rule.

The implementation is in [IterationFootprints.v](../src/analyses/execution/IterationFootprints.v) and [IterationIndependence.v](../src/analyses/execution/IterationIndependence.v).
The analysis name is `memory.iteration-independence`, module version 2.
The public query accepts version 2 and retains version 1 as a compatible alias
for the same checker in the current source-bound build.
The registered `loop.parallelize` pass consumes this analysis through its shared
coverage, ownership, collective admission and complete source-refinement proof.

## Supported source fragment

The subject is an actual decoded `ForInstruction` with no carried values or results.
Its body has a straight instruction sequence and an empty yield.
Each memory access uses one original buffer parameter. Writes use exactly the
loop induction identity. Reads may use any admitted singleton index, including
a source constant scalar broadcast or a computed readonly gather. Direct reads
retain their exact index; other reads retain allocation, mode and width only.
Each buffer has a static, global, rank-one identity layout, zero offset, and unit stride.
Integer and floating-point buffer types use the same analysis.

Scalar and floating-point instructions contribute no memory footprint.
Source admission separately checks their types, operands, and total execution.
The independence analysis does not establish numerical equivalence, initialization, bounds, progress, or launch legality.

Computed write indices, view casts, subviews, nested loops, branches, barriers,
and other instruction forms remain unproved. Source admission still proves
bounds and initialization for computed read indices.
Different arguments without a sufficient separation clause also remain unproved.
This result does not assert that the loop has a dependence.

## Example

```mlir
scf.for %i = %lower to %n step %step {
  %x = memref.load %input[%i] : memref<4xi32>
  %y = arith.addi %x, %one : i32
  memref.store %y, %output[%i] : memref<4xi32>
}
```

The checked signature has input argument 0 and output argument 1.
The analysis derives these footprints:

| Argument position | Access mode | Width | Relative byte offset |
| --- | --- | --- | --- |
| 0 | Read | 4 bytes | `4 * i` |
| 1 | Write | 4 bytes | `4 * i` |

A caller separation clause `[0, 1]` establishes that these arguments refer to different allocations.
The finite-memory contract also requires disjoint physical ranges for live allocations in the same domain.
The checker accepts the reversed clause `[1, 0]` too.
The result applies to every caller that satisfies the original contract.

For the increment package, the loop path is `[3]`:

```python
result = compiler.query("memory.iteration-independence", [3], None)
assert result["status"] == "proved"
```

Use `None` as the Python witness, which becomes JSON `null`.
The checker derives its facts from the current candidate and original caller schema.
Caller-supplied footprint tables are not accepted.
A primitive instruction path returns `unproved` because the analysis subject must be a loop.
A changed candidate invalidates an earlier candidate identity.

## Proof rules

The checker examines every footprint pair across two distinct iteration indices.

| Pair | Checked condition | Semantic consequence |
| --- | --- | --- |
| Read and read | None | Neither access writes |
| Same argument, with a write | Both accesses induction-indexed, equal storage width | Different indices give disjoint byte intervals |
| Different arguments, with a write | Caller separation clause | Different allocations have disjoint physical ranges |

An in-place loop can use the same-argument rule without a separation clause.
Accesses inside one iteration can conflict.
The theorem applies only when the two iteration indices differ.
Different argument positions can alias when the contract permits aliasing, so their accesses remain unproved without separation.

`instruction_iteration_event` connects the derived footprint to an actual successful load or store event.
The theorem covers integer and floating-point runtime views.
It derives the actual allocation identity, access mode and width. Direct accesses
also carry the exact byte offset. `readonly_iteration_footprint_sound` identifies
non-owner reads; the pair checker never uses them as owned writes. A broadcast
read that could alias a write is refused, while readonly views may alias.
It does not replace floating-point values or NaN encodings.

`attached_iteration_environment` derives the parameter bindings from checked argument attachment and fresh induction binding.
`iteration_instruction_preserves_existing` proves that successful supported instructions preserve earlier bindings.
`iteration_environment_preserved` retains the argument and induction invariant through the body.

`checked_loop_iteration_accesses_nonconflicting` supplies the semantic consumer result.
Its premises are the accepted analysis, valid caller contract, distinct indices, body membership, preserved bindings, successful accesses, and unchanged allocation headers.
The result is `observations_nonconflicting` for the two actual events.
The existing [operational commutation theorem](../src/spec/machine/OperationalCommutation.v) consumes this result when it exchanges independent collective steps.

## Mapping integration

The existing [flat mapping pass](../src/forms/loop_parallelize/README.md) maps serial iterations
to physical threads and retains the original body, including each broadcast
load and arithmetic operation. Its proof establishes coverage, unique ownership,
complete execution, initialization, framing and exact caller refinement, while
maintaining the environment and allocation-header premises used here.
Registration, fresh replay, emission, resource binding and native comparison
use the same pass path. Broadcast vectorization is a separate capability.
The kernel package supplies MLIR, caller contracts, tests, and search plans.
It requires no new production kernel result theorem.

## Validation

[IterationRegression.v](../test/problem/IterationRegression.v) checks integer copy, in-place access, FP32 ReLU, readonly broadcasts, computed reads, unsafe aliases and byte intervals.
[The public API tests](../test/compiler/test_source_api.py) check three integer sources, serial ReLU, missing separation, witness restrictions, and candidate binding.
[Broadcast API tests](../test/compiler/test_readonly_broadcast_source_api.py)
cover multiply and addition, active prefixes, readonly aliases, framing, refusal
paths and fresh-process replay. The strict assumption audit includes every new
production declaration.

Run the focused checks with the pinned toolchain:

```sh
make source-pass-regression
make source-public-regression
python3 ci/check_assumptions.py
```
