# Participant coarsening

`gpu.coarsen_participants/v1` assigns several original threads to each physical thread.
The pass keeps the grid and reduces the number of threads in each block by an exact factor.
Each physical thread executes its assigned members before the barrier, waits once, then executes their post-barrier work.
The shared proof preserves complete caller memory and adds zero numerical error.

## Example

A source block has 32 threads.
A factor of two produces 16 physical threads:

```text
physical 0: original threads 0 and 1
physical 1: original threads 2 and 3
...
physical 15: original threads 30 and 31
```

The original program reads its original thread index and block dimensions.
Generated setup supplies those values separately for each member.
Source loads and stores therefore keep their original addresses and values.
Workgroup allocations keep their original sizes and bytes.

Use the pass after a transformation has constructed an admitted owned stage:

```python
compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8],
                                integers=[32]))
compiler.apply(compiler.propose("gpu.coarsen_participants", [], integers=[2]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [], integers=[8]))
emitted_mlir, receipt = compiler.artifact()
```

For 16 original output blocks, this example first changes `16 × 32` to `16 × 16`.
Workgroup coalescing then changes the launch to `2 × 128`.
Coarsening reduces physical participants within each original block.
Coalescing places several original blocks in one physical block.

The coarsening request has an empty site list, one integer factor, and no strings.
The tracked catalog is `kcert.nested-numerical-execution/v11`.
An exact step adds a zero term to the existing numerical recipe.
The original caller domain, numerical policy, source binding, and selected output limit retain their values.

## Accepted source fragment

The finite constructor checks the following conditions:

- Each source block is one dimensional. The factor is greater than one and divides its width exactly.
- The source has a checked pure setup, a bounded pre-barrier region, one root barrier, and a bounded post-barrier region with a void return.
- The post-barrier region can reconstruct its entry from the retained setup. It does not require a local result defined only in the pre-barrier region.
- Generated identities are fresh relative to the source interface and body.
- Caller memrefs and owned workgroup declarations pass the existing identity-layout checks.
- The rewritten normalized module agrees with the checked runtime phase construction.

The existing target and preparation checks also apply.
Unsupported shapes, malformed requests, unsupported layouts, and legacy stages are refused.
The caller supplies the original values and allocations under the existing source contract.

## What the proof retains

One physical cell records all assigned logical members.
It records a completed prefix, an active member when one exists, and a pending suffix.
Before release, completed members wait at the original barrier.
After release, completed members are finished.
Pending post-barrier members retain their own original environments.

For each physical advance, the proof constructs either zero source advances or one source advance:

| Physical action | Matching source work |
| --- | --- |
| Generated truth binding, selection, setup, or scope exit | Empty schedule |
| An active member's instruction | The same logical member's original instruction |
| Completion of a member's pre-barrier work | Its original barrier arrival |
| Completion of a member's post-barrier work | Its original return |
| Physical barrier arrival or final return | Empty schedule; all assigned members have reached that boundary |
| Physical block release | One actual source block release covering all original participants |

The arbitrary-prefix theorem composes these cases for any successful finite candidate schedule.
It retains an actual source schedule, source reachability, every logical member, and exact memory.
Memory events retain their bytes, addresses, modes, and values.
Their owner changes from an original thread to its assigned physical thread.
Publication events cover every mapped original participant.
The shared trace theorem then transports source ordering to the candidate.

The compiler preparation supplies the initial cells and metadata.
The original admission certificate supplies enabled source steps.
The resulting factory derives candidate local safety, independent access frontiers, progress, descriptor layouts, and ordered traces.
A finished physical launch implies that every logical source member is finished.
The complete-output theorem preserves caller bytes through scratch retirement.

These laws are shared pass proofs.
A kernel package supplies its source and caller contract.
The pass constructor derives the launch mapping and setup metadata from checked preparation.

## Source map

| Files | Role |
| --- | --- |
| [CoarsenedAdvanceSimulation.v](../src/analyses/coarsen/CoarsenedAdvanceSimulation.v) | Complete per-advance simulation for all cell states |
| [CoarsenedTraceSimulation.v](../src/analyses/coarsen/CoarsenedTraceSimulation.v) | Actual release and arbitrary finite-prefix composition |
| [OwnerProjectedTrace.v](../src/analyses/execution/OwnerProjectedTrace.v) | Shared memory/publication ordering under an owner map |
| [CoarsenedPreparedSimulation.v](../src/framework/CoarsenedPreparedSimulation.v) | Actual owned initialization and original setup schedules |
| [CoarsenedPreparedAdmission.v](../src/forms/coarsen_participants/CoarsenedPreparedAdmission.v) | Local safety, frontier independence, and operational admission |
| [CoarsenedPreparedPhase.v](../src/forms/coarsen_participants/CoarsenedPreparedPhase.v) | Complete phase certificate |
| [CoarsenedPreparedCompletion.v](../src/forms/coarsen_participants/CoarsenedPreparedCompletion.v) | Completion and exact caller output through retirement |
| [CoarsenedExecutionStep.v](../src/forms/coarsen_participants/CoarsenedExecutionStep.v) | Finite exact-step constructor and refusal |
| [PassCatalog.v](../src/numerics/registry/PassCatalog.v) | Tracked catalog entry and numerical-history preservation |
| [CoarsenedTraceRegression.v](../test/ir/CoarsenedTraceRegression.v) | Concrete scheduling and publication examples |
| [Public API tests](../test/compiler/test_coarsened_participants_source_api.py) | Replay, refusal, composition, and output-budget checks |

## Validation

The [complete-prefix checkpoint](validation/packed_output_tiles/complete-prefix/README.md) binds the checked sources, audit logs, public API results, and native evidence. The reproduction runner validates the registered path and records matched timing against its verified control.

## Performance and remaining work

The earlier [experimental study](../bench/problems/awq_gemv/optimizations/packed_output_experimental/REPORT.md) found that scalar coarsening alone increased AWQ GEMV latency.
The [staged lane-order study](../bench/problems/awq_gemv/optimizations/staged_lane/README.md) found no material latency cost from the logical-pair permutation used by the wider recipe.
Those measurements retain their original experimental status.

The useful wide FP32 recipe also requires readonly member fusion and normalized packed arithmetic.
Those shared transformations still need their complete certificates and public integration.
The [registered-path benchmark](validation/packed_output_tiles/complete-prefix/README.md#matched-latency) now retains that recipe and compiler artifact.
At K = N = 4096, coarsening alone measures 43.528/43.472 us on random/cancellation input,
against a matched verified control at 24.900/24.624 us.
All nine diagnostics pass at both N = 16 and N = 4096.
The complete strict and numerical audits pass.
The coarsening certificate supplies no performance guarantee.
