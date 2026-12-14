# Coalesce adjacent workgroups

This shared transformation combines several logical workgroups in one physical
workgroup. It changes thread coordinates and shared-memory layout. Each logical
output keeps its arithmetic sequence and numerical policy.

The execution proof now applies to actual checked compiler preparations.
Every reachable candidate state has a reachable source state with related
controls and memory. The candidate has a complete modeled execution. Every
completed candidate run has a completed source run with identical caller-visible
bytes, including after scratch retirement. Valid source layouts also give valid
layouts in every reachable candidate state. Actual memory-event mapping now
also establishes candidate frontier independence and a complete operational
source certificate. Every successful candidate schedule now has an actual source
schedule with aligned memory events and publication batches. Source trace order
transfers to the candidate. These results complete the candidate phase certificate.

The public catalog now includes `gpu.coalesce_workgroups`, version 1. Its exact
execution step uses the complete phase certificate and caller-output theorem.
The registered numerical execution catalog has version 4.

## Apply the pass

Create an admitted numerical session, apply the parallel reduction, then coalesce
its owned workgroups. For the AWQ GEMV source:

```python
compiler.apply(compiler.propose("parallel-half-dot-fp16", [13, 2, 8],
                               integers=[32]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [], integers=[8]))
emitted_mlir, receipt = compiler.artifact()
```

The coalescing request has no source site, one integer group count, and no string
parameters. A session with an existing legacy stage refuses this pass. The
parallel reduction supplies the admitted owned stage used by this example.

The constructor checks the existing target alignment and finite preparation.
A successful request constructs an `exact_execution_step`. It keeps the caller
signature, derives the candidate phase certificate, and proves exact refinement
of the current stage's caller-memory observations. Scratch retirement is part
of this result.

The tracked catalog adds a zero recipe to the existing numerical recipe. The
original source binding, selected numerical limit, and output-budget values
remain the same. A candidate that follows the approximate parallel pass keeps
its numerical guarantee. The request does not require an exact-history tag.

Receipts bind catalog `kcert.nested-numerical-execution/v7`, the group count,
launch, source identity, and full pass schedule. Fresh replay reconstructs the
same MLIR. A stale proposal, malformed parameters, invalid launch, or unsupported
scratch use causes refusal.

## Example: eight outputs per block

The existing parallel half-dot pass gives each output its own block. With 32
workers per output and 4096 outputs, the launch has 4096 blocks of 32 threads.
Coalescing eight outputs gives 512 blocks of 256 threads.

For physical thread X coordinate `p`, the mapping is:

```text
output slice   = p % 8
logical thread = p / 8
logical block  = physical block X * 8 + output slice
```

| Physical thread | Output slice | Logical thread |
| ---: | ---: | ---: |
| 0 | 0 | 0 |
| 7 | 7 | 0 |
| 8 | 0 | 1 |
| 31 | 7 | 3 |
| 32 | 0 | 4 |

A warp works on several adjacent outputs. In AWQ, adjacent outputs can use the
same packed weight word and nearby scales. This access pattern is the
performance hypothesis for the next experiment.

## Shared-memory words

Each old workgroup has separate FP32 partial and i32 validity arrays. If an
array has 32 elements, the new array has 256 elements. Logical word `i` in slice
`s` maps to physical word `i * 8 + s`.

Word 31 in slice seven maps to word 255. Its four bytes occupy offsets 1020
through 1023. A store preserves every other slice. Bytes remain uninitialized
until a corresponding store writes them. Loads retain the exact integer or FP32
storage bits, including NaN encodings and negative zero.

The address expansion uses the existing `arith.muli` and `arith.addi` semantics.
A successful source access supplies the index bound. The checked parent extent
supplies the arithmetic headroom.

## What the checker establishes

The launch checker requires a positive group count, exact division of the old
X grid, and a one-dimensional old block. It checks both launches against the
target limits. Grid Y and Z remain in use. Inverse ordinal maps establish
participant uniqueness and complete coverage. The layout check uses binary
ordinals. It does not build a list of all thread contexts.

The supported fragment has direct rank-one, 32-bit owned scratch accesses and
one unconditional root barrier. The checker refuses scratch roots that escape
through casts, dimensions, carried values, or region results. Ordinary caller
memrefs can pass through loop arguments. Nested and multiple barriers require
a later control extension.

Preparation checks the decoded body, signature, fresh SSA identifiers, owned
declarations, and resource limits. The access proof uses four-byte `Store32`
alignment. The A100 table provides this value. The public constructor checks
this finite target fact before it constructs the step.

The caller contract and numerical policy keep their existing meaning. A refused
proposal leaves the admitted source available. The target resource checks must
also accept the enlarged scratch arrays.

## Correctness path

The intended compiler sequence is:

```text
admitted source
  -> checked parallel reduction under the existing FP16 output budget
  -> exact workgroup coalescing with zero additional numerical budget
  -> external lowering and native validation
```

The shared coalescing proof has eight parts.

1. **Prepare actual states.** Successful argument and attribution initialization
   provides each thread's entry environment. Allocation keys use the declaration
   and logical workgroup owner. Source and parent allocation numbers can differ.
   The initial relation copies caller allocations and maps each scratch slice.
2. **Advance threads.** Ready controls cover scalar and floating arithmetic,
   GPU queries, caller memory, scratch memory, branches, loops, and returns.
   Generated setup and address prefixes have explicit intermediate states.
   A pure prefix step leaves the source thread paused and keeps memory unchanged.
   Its final operation can match one source advance.
3. **Release barriers.** One physical release constructs and executes a finite
   batch of logical source releases. Complete participant coverage establishes
   source readiness. Matching waits retain the barrier occurrence, generation,
   and translated resume control.
4. **Preserve every execution prefix.** A successful candidate action yields
   a reachable related source state. An advance contributes zero or one source
   advance at the mapped ordinal. A release contributes the logical release
   batch. Actual memory extensions keep dense access facts valid after stores.
5. **Complete and compare outputs.** Source local safety supplies defined source
   operations. The related candidate state then has defined runnable steps.
   Existing positive-rank and uniform-barrier rules give candidate completion.
   A completed candidate state implies source completion. Related caller
   allocations give identical caller-visible headers and bytes. Scratch
   retirement preserves this projection.
6. **Admit candidate execution.** Each actual candidate memory event maps to
   a successful source advance. Caller accesses keep their byte locations.
   Scratch accesses use the checked interleaved word mapping. Candidate conflicts
   imply source conflicts. Distinct candidate ordinals map to distinct source
   ordinals, so source frontier independence applies. These facts complete the
   candidate operational source certificate.
7. **Retain advance events.** Each candidate scheduler advance constructs an
   actual source schedule fragment. A pure prefix step uses the empty fragment.
   A completed operation uses one source advance. Its state and memory relation
   and its mapped observations belong to that same fragment. Silent structured
   steps and barrier arrivals retain silent source observations.
8. **Preserve trace order.** A physical release executes a complete logical
   release batch. Its actual publications retain their occurrence and participant
   lists. Memory events pair in order, and logical publication batches map to
   physical publications. Source program-order and publication-order witnesses
   transfer to the corresponding candidate events. This completes phase admission.

These rules are shared pass proofs. A kernel author supplies no separate
coalescing theorem or new scratch-access premise. The source's existing admission
certificate provides its completion and local-safety facts.

The current result relates modeled executions, memory conflicts, trace order,
and caller observations. External compiler and hardware conformance retain
their existing obligations.

## Layout admission

The source phase certificate requires an injective descriptor for each ordinary
memref binding. Within one view, two valid index lists with the same byte offset
must be equal. This is an existing source admission field.

The shared layout proof now establishes that field for every reachable candidate
state. It uses three facts:

1. Original caller descriptors agree with the corresponding source bindings.
   Their existing source layout evidence applies.
2. Owned scratch roots use the dense descriptors from actual preparation.
   A rank-one descriptor with offset zero and stride one is injective.
3. Generated setup and address instructions bind scalar or floating values.
   They preserve descriptor properties through each partial prefix.

For example, an eight-element parent array uses byte offsets `4 * j` for
`0 <= j < 8`. Equal byte offsets imply equal indices. A four-element view with
stride zero maps indices zero and one to the same byte offset. Its descriptor
fails this admission field.

`coalesced_prepared_reachable_layouts` derives the candidate field from the
existing source phase certificate and checked preparations. It adds no caller
layout premise. The regression tests also cover a rank-two caller descriptor,
a partial address macro, FP32 negative zero, and a failed fresh binding.

## Operational admission

The compiler can now construct `operational_source_certificate` for the candidate
from the existing source certificate and checked preparation. The constructor is
`coalesced_prepared_operational_certificate`.

```text
source operational certificate
  + checked launch, rewrite, and scratch preparation
  + successful source and candidate initialization
  -> candidate operational certificate
```

The candidate certificate establishes positive execution rank, valid participants,
local safety, uniform barriers, and frontier independence for all reachable
states. The layout theorem supplies the separate phase layout field.

A frontier contains the next operations that runnable threads can execute.
If two candidate memory events conflict, their mapped source events conflict.
The source certificate excludes such a pair at distinct source ordinals.
The ordinal map is injective, so this proves candidate frontier independence.
Mixed caller and scratch accesses use allocation separation from actual
initialization. The proof adds no caller restriction or kernel theorem.

The event rule covers ready controls, setup, and partial address macros. A pure
prefix has no memory event. An event can occur only at the completed macro's
access boundary. A successful source event supplies the index and bound used
by the scratch address proof. The same rules cover integer and FP32 storage.

The phase certificate also requires ordered event traces. The shared publication
and ordering proofs now establish that field for every successful candidate
schedule.

## Trace fragments

The state simulation proves that a candidate state has a related source state.
The ordering proof also needs a consistent source execution path. The new
`coalesced_whole_advance_trace` rule retains that path for each scheduler advance.

For three outputs per block, logical word one in slice one maps to parent word
four. The candidate runs two address instructions before the load:

```text
source:       load scratch[1]
candidate:    product = 1 * 3
              address = product + 1
              load parent[address]
```

The first two candidate steps emit no memory event. Each keeps the source paused.
The candidate load then matches one actual source advance. Both loads emit one
event. The source byte offset is four; the candidate byte offset is sixteen.
The word-event relation connects their allocation identities and offsets.

The observation relation admits two silent observations or two mapped memory
observations. It refuses a memory observation paired with a silent observation.
The advance fragment retains the actual source schedule, both event lists, and
the pool and memory relation after execution. This rule covers branches, loops,
returns, setup, partial addresses, ordinary operations, and barrier arrivals.

For three logical blocks per physical block, one candidate release executes
three source releases. Each source publication retains the actual barrier site,
loop indices, generation, and logical participant set. The candidate publication
contains the complete physical participant set. The owner map takes each
logical participant to its physical participant.

For example, logical block one has threads zero and one. Their physical thread
numbers are one and four in physical block zero. A source publication for logical
block one covers both logical owners. The physical publication covers physical
threads one and four. It therefore supplies the corresponding ordering witness.

`coalesced_prepared_run_trace_simulation` constructs one actual source schedule
for a successful candidate schedule. Its trace alignment retains the order of
all memory pairs and all publication batches. Silent address steps add no events.

## Complete phase admission

`coalesced_prepared_phase_certificate` constructs the candidate phase certificate
from the original source phase certificate and checked preparations:

```text
source phase certificate
  + checked coalescing preparation
  + successful source and candidate initialization
  + existing four-byte Store32 alignment
  -> candidate phase certificate
```

The certificate contains operational safety and completion, valid reachable
layouts, and ordered traces. A conflicting candidate pair maps to a conflicting
source pair. A source program-order witness transfers through the owner map.
A source publication witness transfers through the aligned publication batch.
The shared proof preserves the executable conflict-order checker.

Memory-event validity comes from each actual reference trace. Allocation headers
remain stable, so events at different execution times can use the same initial
memory for conflict reflection. Candidate allocation separation comes from actual
preparation. The proof adds no source restriction or numerical premise.

## Complete execution example

[CoalescedExecutionRegression.v](../test/ir/CoalescedExecutionRegression.v) runs
six logical workgroups with two threads each. Each thread computes its global
index, stores that value in its workgroup scratch array, reaches a barrier,
loads its word, and stores it in the caller output.

```text
logical block b, thread t:
  i = 2 * b + t
  scratch[t] = i
  barrier
  output[i] = scratch[t]
```

With group count three, the candidate has two workgroups of six threads.
Its scratch index is `3 * logical_thread + output_slice`. Both complete
executions return `[0, 1, ..., 11]` in the caller allocation.

The regression also reverses the worker order and physical release order.
It checks that a missing arrival blocks release, that the complete trace passes
the existing finite trace checker, and that caller allocation metadata survives.
These are concrete execution tests of the shared implementation.

## Files and validation

| Proof layer | Main files |
| --- | --- |
| Coordinates, bytes, and coverage | [CoalescedBlockLayout.v](../src/analyses/coalesce/CoalescedBlockLayout.v), [CoalescedWordMemory.v](../src/analyses/coalesce/CoalescedWordMemory.v), [CoalescedLaunch.v](../src/analyses/coalesce/CoalescedLaunch.v), [CoalescedParticipants.v](../src/analyses/coalesce/CoalescedParticipants.v) |
| Checked syntax and declarations | [NormalizedCoalescing.v](../src/analyses/rewrite/NormalizedCoalescing.v), [CoalescedIRRewrite.v](../src/analyses/coalesce/CoalescedIRRewrite.v), [CoalescedOwnedPreparation.v](../src/framework/CoalescedOwnedPreparation.v), [CoalescedAttributionLayout.v](../src/analyses/coalesce/CoalescedAttributionLayout.v) |
| Allocation and entry facts | [CoalescedOwnedAccess.v](../src/analyses/coalesce/CoalescedOwnedAccess.v), [CoalescedPreparedAccess.v](../src/framework/CoalescedPreparedAccess.v), [CoalescedPreparedStateAccess.v](../src/framework/CoalescedPreparedStateAccess.v) |
| Thread execution | [CoalescedThreadProgress.v](../src/analyses/coalesce/CoalescedThreadProgress.v), [CoalescedReadyCollective.v](../src/analyses/coalesce/CoalescedReadyCollective.v), [CoalescedAddressCollective.v](../src/analyses/coalesce/CoalescedAddressCollective.v), [CoalescedControlNormalization.v](../src/analyses/coalesce/CoalescedControlNormalization.v) |
| Pool and reachable-state simulation | [CoalescedPoolProgress.v](../src/analyses/coalesce/CoalescedPoolProgress.v), [CoalescedReleaseSimulation.v](../src/analyses/coalesce/CoalescedReleaseSimulation.v), [CoalescedReachability.v](../src/analyses/coalesce/CoalescedReachability.v), [CoalescedPreparedSimulation.v](../src/framework/CoalescedPreparedSimulation.v) |
| Completion and caller results | [CoalescedPoolSafety.v](../src/forms/coalesce_workgroups/CoalescedPoolSafety.v), [CoalescedPreparedCompletion.v](../src/forms/coalesce_workgroups/CoalescedPreparedCompletion.v), [CoalescedCallerProjection.v](../src/forms/coalesce_workgroups/CoalescedCallerProjection.v), [CoalescedPreparedOutput.v](../src/forms/coalesce_workgroups/CoalescedPreparedOutput.v) |
| Reachable layout admission | [CoalescedDescriptorProperties.v](../src/forms/coalesce_workgroups/CoalescedDescriptorProperties.v), [CoalescedControlLayouts.v](../src/forms/coalesce_workgroups/CoalescedControlLayouts.v), [CoalescedPoolLayouts.v](../src/forms/coalesce_workgroups/CoalescedPoolLayouts.v), [CoalescedPreparedLayouts.v](../src/forms/coalesce_workgroups/CoalescedPreparedLayouts.v) |
| Traced scheduler advances | [CoalescedObservationMapping.v](../src/analyses/coalesce/CoalescedObservationMapping.v), [CoalescedPrimitiveTrace.v](../src/analyses/coalesce/CoalescedPrimitiveTrace.v), [CoalescedThreadTrace.v](../src/analyses/coalesce/CoalescedThreadTrace.v), [CoalescedAdvanceTrace.v](../src/analyses/coalesce/CoalescedAdvanceTrace.v) |
| Publications and whole traces | [CoalescedReleaseTraceBatch.v](../src/forms/coalesce_workgroups/CoalescedReleaseTraceBatch.v), [CoalescedPublicationMapping.v](../src/forms/coalesce_workgroups/CoalescedPublicationMapping.v), [CoalescedReleaseTrace.v](../src/forms/coalesce_workgroups/CoalescedReleaseTrace.v), [CoalescedTraceAlignment.v](../src/forms/coalesce_workgroups/CoalescedTraceAlignment.v), [CoalescedTracedSimulation.v](../src/forms/coalesce_workgroups/CoalescedTracedSimulation.v), [CoalescedPreparedTraces.v](../src/forms/coalesce_workgroups/CoalescedPreparedTraces.v) |
| Exact step and public registration | [CoalescedOwnedStage.v](../src/forms/coalesce_workgroups/CoalescedOwnedStage.v), [CoalescedExecutionStep.v](../src/forms/coalesce_workgroups/CoalescedExecutionStep.v), [PassCatalog.v](../src/numerics/registry/PassCatalog.v), [RegisteredNestedGateway.v](../src/numerics/registry/RegisteredNestedGateway.v) |
| Complete phase admission | [CoalescedOwnerMapping.v](../src/analyses/coalesce/CoalescedOwnerMapping.v), [CoalescedAdvanceOwners.v](../src/analyses/coalesce/CoalescedAdvanceOwners.v), [CoalescedTraceOrdering.v](../src/forms/coalesce_workgroups/CoalescedTraceOrdering.v), [CoalescedPreparedPhase.v](../src/forms/coalesce_workgroups/CoalescedPreparedPhase.v) |
| Operational admission | [CoalescedMappedEvents.v](../src/analyses/coalesce/CoalescedMappedEvents.v), [CoalescedScratchFrontiers.v](../src/analyses/coalesce/CoalescedScratchFrontiers.v), [CoalescedControlFrontiers.v](../src/analyses/coalesce/CoalescedControlFrontiers.v), [CoalescedPoolFrontiers.v](../src/forms/coalesce_workgroups/CoalescedPoolFrontiers.v), [CoalescedPreparedFrontiers.v](../src/forms/coalesce_workgroups/CoalescedPreparedFrontiers.v) |
| Events and conflict reflection | [CoalescedRuntimeEvents.v](../src/analyses/coalesce/CoalescedRuntimeEvents.v), [CoalescedEventTransport.v](../src/analyses/coalesce/CoalescedEventTransport.v), [CoalescedCallerEvents.v](../src/analyses/coalesce/CoalescedCallerEvents.v), [CoalescedCallerFrontiers.v](../src/forms/coalesce_workgroups/CoalescedCallerFrontiers.v) |

Run these targets in the pinned proof environment:

```sh
make coalesced-layout-regression normalized-coalescing-regression \
  coalesced-initialization-regression coalesced-provenance-regression \
  coalesced-primitive-regression coalesced-boundary-regression \
  coalesced-whole-pool-regression coalesced-expansion-regression \
  coalesced-execution-regression coalesced-descriptor-regression \
  coalesced-caller-frontier-regression coalesced-frontier-regression \
  coalesced-trace-coupling-regression coalesced-publication-regression
```

All new production declarations enter the strict assumption audit. Run
`python3 ci/check_assumptions.py` after a production proof build for a full audit.

The [current evidence](validation/coalesced_registration/validation.json)
records a complete strict audit of 9,131 declarations, all closed. The 16 new
exact-step and registration declarations are closed. All 410 numerical
constants retain their reviewed dependency sets. The production proof build,
147 formal coalescing examples, and 25 public API tests pass.

The registered candidate also passes 18 native diagnostic cases across
K=4096 with N=16 and N=4096. The eight-output, 32-worker candidate measures
36.644 microseconds at K=N=4096. A fresh 128-worker control measures
145.664 microseconds. The paired vLLM compute references measure about
60.4 microseconds. These runs use GPU 0 on `h100-host`, finite random inputs,
30 samples, and 128 resident launches per graph. The selected geometry remains
eight outputs with 32 workers per output. On the separate exact fixture, the
candidate measures 36.560 microseconds and the full vLLM split-K 8 wrapper
measures 36.864 microseconds. The
[optimization report](../bench/problems/awq_gemv/optimizations/coalesced_workgroups/REPORT.md)
contains the full geometry comparison, latency graphs, costs, and raw records.

Earlier evidence remains available for [control](validation/coalesced_control/validation.json),
[scope](validation/coalesced_scope/validation.json),
[annotated control](validation/coalesced_annotated_control/validation.json),
[primitives](validation/coalesced_primitives/validation.json),
[scratch and barriers](validation/coalesced_boundary/validation.json),
[whole pools](validation/coalesced_whole_pool/validation.json),
[advances](validation/coalesced_advance/validation.json), [owned accesses](validation/coalesced_owned_access/validation.json),
[execution simulation](validation/coalesced_simulation/validation.json),
[layout admission](validation/coalesced_layout_admission/validation.json),
[frontier admission](validation/coalesced_frontier_admission/validation.json), and
[advance traces](validation/coalesced_advance_trace/validation.json), and
[complete phase admission](validation/coalesced_publication_phase/validation.json).

The [capacity study](../bench/problems/awq_gemv/optimizations/capacity_parallel/REPORT.md)
contains the accepted candidates and their current measured latencies.

## Next steps

1. Replace the serial leader join with a shared reduction tree. Derive its
   guarantee from the original source under the existing output budget.
2. Integrate native MMA under its approved opt-in numerical profile.
3. Extend checked coalescing to padded tail groups and broader barrier shapes
   when a workload requires them.


## Integration with current main

The [combined validation](validation/coalesced_main_integration/README.md)
checks this pass together with main's masked-fold, argmax and native contract-fact
support. It includes the full 9,213-declaration strict audit, public regressions,
and fresh A100 AWQ and masked-source checks. The numerical policy is unchanged.
