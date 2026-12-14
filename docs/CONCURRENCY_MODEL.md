# Current concurrency model and proof scope

The physical certificate covers the guarded integer kernel without barriers.
It does not cover the general GPU discipline in the design.
This document records the integer milestone and the 2026-10-03 reference interleaving checkpoint.
The [style guide](DOCUMENTATION_STYLE.md) gives writing rules and technical terms.

## Thread execution

The legacy Release 1 AST thread-substitution module (`spec/ir/Thread.v`) has been retired; active GPU thread identity and collective execution are modeled in [LaunchContext.v](../src/spec/machine/LaunchContext.v) and [Interleaving.v](../src/spec/machine/Interleaving.v).
Each thread starts with the caller's arguments.
The canonical evaluator executes threads in increasing index order.

The accepted parallel plan has one block, 1,024 threads on the x axis, and zero dynamic shared memory.
The guard `tid < N` selects active threads.
The evaluator rejects unsupported dimensions, block or grid context, barriers, and multiple-block plans.
Legacy sequential GPU placeholders do not extend this evaluator's scope.

`integer_parallel_execution` proves exact source memory equality for canonical execution on each accepted input.
The proof derives successful execution from the input contract.
It does not assume evaluator success.

## Projected memory-event schedules

[Parallel.v](../bench/problems/elementwise_int32/Parallel.v) projects the actual body to each active thread's events:

```text
ReadA(i), ReadB(i), WriteC(i)
```

The load-swap body exchanges the first two events.
The model proves that the projection matches program order.
A legal schedule contains all canonical events and keeps each thread's event order.

Input reads are stable because C writes cannot change A or B.
The actual body-execution proof gives each write value.
Distinct active threads write disjoint four-byte intervals.
The input contract gives the bounds.
The body has no barriers, so a barrier-uniformity premise is not necessary.

| Result | Guarantee |
| --- | --- |
| `parallel_body_program_order` | The body projection has the specified per-thread order |
| `parallel_access_independence` | Different threads have no conflicting accesses |
| `parallel_read_stability` | C writes do not change A or B reads |
| `parallel_read_write_byte_disjoint` | Input reads and output writes use disjoint byte ranges |
| `parallel_write_byte_disjoint` | Different output indices use disjoint four-byte intervals |
| `parallel_write_byte_bounds` | Active writes satisfy allocation and address bounds |
| `canonical_parallel_interleaving_legal` | The canonical trace satisfies the legal-schedule definition |
| `parallel_interleaving_equiv` | Projected event permutations give equivalent cells and metadata |
| `parallel_schedule_matches_source` | Legal projected schedules match the source result |

This memory-event model also has a proof of actual AST execution.
It is not a general interleaved SSA interpreter.
It does not model register state, read results, barrier arrivals, or thread scheduling.
Schedules can give different memory-list orders.
The equivalence relation compares cells and metadata.

## Conditional legacy theorem

The historical `Concurrency.v` development (unused by the current compiler pipeline) gave a broader trace discipline and `concurrency_reduction_theorem`.
The theorem has this premise:

```text
forall phase in trace, forall x y state,
    apply_access y (apply_access x state)
  = apply_access x (apply_access y state)
```

The current proofs do not derive this universal commutativity premise from the race-freedom and barrier conditions.
The uniform-barrier field constrains thread IDs.
It does not model arrival of all threads or prove barrier progress.
Read events have no result state.
Failed writes do not change memory in this trace model.
Do not cite this theorem as a physical GPU execution guarantee.

The integer proof does not use that universal premise.
It derives event effects and commutation from the concrete body and memory ownership.

## Reference thread transitions

The [reference interleaving model](INTERLEAVING_MODEL.md) now keeps SSA states for each thread and nested region continuations.
It executes explicit finite schedules over checked physical participants.
Thread execution can stop inside branches and loops, between primitive instructions and structured control actions.
Successful transitions preserve launch settings, physical contexts, participant uniqueness, and all unscheduled thread states.

Its shared byte-memory state uses reference stores that update memory immediately.
The model does not establish hardware visibility, race freedom, full launch coverage, or fair scheduling.
Seeds can contain different internal bodies; a common kernel-body binding is an admission obligation.
The legacy integer certificates keep their existing evaluators and projected event proofs.
The new general thread transitions do not replace those certificates.

The primitive correspondence theorem reuses existing instruction semantics.
The [barrier model](BARRIER_MODEL.md) adds dynamic arrivals, full represented-block coverage, waiting threads, and release publications.
It supplies one common internal body and checks barrier schemas and static site uniqueness.
The [access-event model](ACCESS_EVENT_MODEL.md) records faithful loads, stores, and releases, including SSA read results and complete memory effects.

The [ordering model](ORDERING_MODEL.md) adds logical happens-before, checked byte conflicts, phase ownership, stable reference reads, and memory equivalence.
The [visibility model](VISIBILITY_MODEL.md) supplies per-byte laws, general reference correspondence, and typed read reconstruction.
The [byte-trace checker](BYTE_TRACE_ADMISSION.md) combines metadata, values, conflicts, visible bytes, and native mappings.
General continuation correspondence, device conformance, thread-state commutation, and target-dependent phase reduction remain open.
An incomplete supplied schedule gives exhaustion, without a deadlock conclusion.

## Hardware evidence and next obligations

The A100 differential suite compares four integer builds with the extracted source at nine sizes each.
It examines all cells and non-output buffers.
PTX barrier litmus tests give additional finite observations.
A successful test does not prove model fidelity or general barrier laws.

The launch-context model supplies block coordinates and unique physical owner identities.
Before multiple-block admission, prove full global index coverage and independence between blocks.
Before shared staging admission, connect faithful reference access events and barrier releases to target visibility laws.
Extend checked trace ownership to universal program proofs.
Prove uniform arrival and progress.
Use target contracts for these shared obligations, as specified in the [current roadmap](COMPILER_REFERENCE.md).

Small semantic examples and the current integer kernel give model validation cases.
New optimized kernels start after the applicable model completion gates.

The [operational memory model](OPERATIONAL_MEMORY_MODEL.md) preserves exact controls and traces through pointwise memory equivalence.
It also preserves enabled actions, maximal executions, local safety, uniform barrier participation, and structural variants.
The [operational commutation model](OPERATIONAL_COMMUTATION_MODEL.md) now supplies distinct nonconflicting action diamonds and contextual swaps.
Complete phase reduction and static source admission remain open.

The [independent block publication model](BLOCK_COMMUTATION_MODEL.md) proves actual release swaps with per-block publication and event order.
Its suffix replay preserves exact events, completion conditions, and structural rank.
Complete operational phase reduction and static source admission remain open.

The [operational confluence model](OPERATIONAL_CONFLUENCE_MODEL.md) compares all maximal modeled schedules under proved source conditions.
It derives completion, equivalent final memories, per-block publications, and fair paused execution observations.
Its source certificate is bound to one initial state.
Canonical phase construction, ownership-derived frontier independence, static validation, and external AST correspondence remain open.

The [canonical phase model](PHASE_SCHEDULE_MODEL.md) derives frontier independence from per-byte ownership.
It constructs a bounded complete reference schedule and compares its result with every maximal admitted schedule.
Structured phase correspondence, static validation, and normalized external AST correspondence remain open.
