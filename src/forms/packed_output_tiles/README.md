# Packed output tiles: compiler work in progress

Status: participant coarsening and current-source readonly fusion have complete launch proofs and registered exact passes. Normalized packed arithmetic remains in progress.
See the [complete fusion launch guide](../../../docs/FUSION_COMPLETE_LAUNCH.md) for the current interface and checks.
See the [current coarsening guide](../../../docs/COARSENED_PARTICIPANTS.md) and complete-prefix checkpoint.
The [joint wide-layout checkpoint](#joint-wide-layout-proof-checkpoint) adds 100 declarations to the strict audit and 38 formal examples.
Earlier checkpoints cover loop controllers, scoped SSA, participant transport, source phases, and normalized preparation.

The separate [experimental interface](../../../docs/EXPERIMENTAL_BENCHMARKING.md) now constructs and lowers these proposals before collective certification.
Its artifacts explicitly carry `experimental-unverified` status.
The AWQ experiment measures coarsening and fusion to select proof priorities.

## Intended use

The retained AWQ GEMV kernel uses 32 reduction workers for each output and eight outputs per block. Each physical thread computes one output. A block contains 256 threads.

A factor of two assigns two virtual participants to each physical thread:

```text
virtual_thread = 2 * physical_thread + member
member         = 0 or 1
physical_count = 128
virtual_count  = 256
```

The current interleaved layout puts adjacent outputs in those two virtual positions. The proposed pass retains their scratch cells, numerical policy, fallback, and caller contract. Every physical thread must finish both publications before the block barrier.

The next exact pass combines the two independent reductions into one loop with two sets of carried values. Each set retains its original operation order. The structure can expose shared packed words, activation reuse, and packed FP16 operations.

## Current shared laws

[`analyses/scheduling/ParticipantCoarseningCounts.v`](../../analyses/scheduling/ParticipantCoarseningCounts.v) reuses the existing coalescing bijection. Its laws establish range, inverse coordinates, unique ownership, and complete coverage. When the output-group size is divisible by the factor, both members have the same reduction lane. The checker for fusion must establish this condition or another proof of equal controls. Its finite constructor requires a factor greater than one, a positive source count, and exact division. Invalid or partial groups fail the check before program construction.

[`analyses/readonly/ReadonlyPairedCarriedLoops.v`](../../analyses/readonly/ReadonlyPairedCarriedLoops.v) proves the actual typed loop-controller law. Two readonly loops with equal controls produce the same carried values when combined. The proof retains the memory state. It applies to heterogeneous runtime types, including integers, floating-point values, and memref descriptors. A further law connects the result to `eval_runtime_for`, including control and result checks.

The scoped construction in [`analyses/execution/ScopedRegionApplication.v`](../../analyses/execution/ScopedRegionApplication.v) passes values into each original body with ordinary SCF result bindings. Each body has a local scope, so repeated temporary names stay independent. [`analyses/execution/ScopedPairedRegion.v`](../../analyses/execution/ScopedPairedRegion.v) proves actual execution of the two calls and their combined return. The finite checks in `ScopedRegionChecks.v` and `CheckedScopedPairedRegion.v` establish identity bounds, arity, unique bindings, readonly effects, and distinct outer results. The completion theorem constructs the runtime result bindings. `StructuredFuelMonotonicity.v` proves that adding execution fuel preserves a completed structured result.

For example, one body can update a carried integer from 4 to 5 while the other updates 9 to 10. Both bodies can use local `%1` and `%2`. The outer region receives separate results. The executable examples also combine an integer update with an exact FP16 NaN payload copy, and run two integer carries through a three-iteration SCF loop. See the scoped-region validation.

The theorem quantifies over internal loop bodies. A public constructor must derive its readonly and type premises from checked source facts. Kernel requests contain MLIR, contracts, and finite parameters.

The examples in `test/ir/PackedOutputControllerRegression.v` check a counted integer reduction with an exact NaN bit copy, zero iterations, invalid stride, insufficient fuel, bad result types, and complete participant groups.

## Checked virtual participant execution

`CoarsenedLaunch.v` checks complete groups, valid source and target shapes, and one-dimensional thread blocks. Its context laws retain the workgroup allocation owner. `CoarsenedThreadSetup.v`, `CoarsenedQueryTransport.v`, and `CoarsenedPrefixTransport.v` prove the generated index arithmetic and exact setup rewrite. Source `gpu.thread_id x` reads the virtual index. Source `gpu.block_dim x` reads the original block width. Other supported queries keep their values.

`WorkgroupMemoryContext.v` and its primitive and structured correspondence modules prove exact execution across physical threads in one block. They apply to global and workgroup allocations. A candidate with private state requires another proof and is outside this constructor.

`CoarsenedMemberCall.v` builds a local SCF call for one original segment. `CoarsenedPairCall.v` composes two such calls with the same parent SSA environment and the same sequential memory effects. `CoarsenedPublicationConflicts.v` establishes separation of the 32-bit scratch publications. The participant validation includes a complete four-to-two participant barrier example with four distinct output values.

## Source-derived phase calls

The phase-plan checkpoint adds 71 closed declarations and 36 formal examples. The source decoder derives the setup and both barrier segments. Its finite checks reject post-barrier captures of values defined only before the barrier. Generic identity-scope proofs justify replaying setup with the actual published memory.

`CoarsenedPhaseMemberExecution.v` proves the actual generated member call and post-barrier continuation. `ParticipantCallSequence.v` and `CoarsenedPhaseCallsExecution.v` prove complete member sequences with a retained memory invariant. The event laws in `WorkgroupEventTransport.v` preserve actual access bytes and conflicts when the physical owner changes within one block. These are interpreter and trace components for collective assembly.

## Normalized compiler preparation

The normalized checkpoint adds the MLIR builder and a finite preparation checker. The actual coalesced AWQ source prepares with factor two and refuses incomplete groups. The checker compares its decoded candidate with the source-derived runtime construction and retains caller parameters and workgroup declarations. Entry transport retains scratch reservations and same-block bindings. Owner projection retains phase ordering. All 38 component declarations close without axioms; eight formal examples pass.

The general collective construction must track the active virtual member of each physical thread. Before the barrier, completed members correspond to source participants waiting at the original barrier. A physical participant waits after every member has published. One physical release corresponds to the complete original virtual release. After release, the identity-scope law relates the retained source continuation to its reconstructed setup. Primitive steps use exact same-block memory transport. The simulation must derive progress, valid layouts, independent frontiers, actual event alignment, and complete caller observations from the existing source certificate.

## Joint wide-layout proof checkpoint

Date: 2026-10-17.
The selected FP32 recipe groups eight source blocks and puts two adjacent logical participants in each physical thread.
The finite checker tests the final launch in one operation.
For 512 source blocks of 256 threads, it accepts 64 physical blocks of 1024 threads.
Grouping the blocks first would produce an intermediate block of 2048 threads, which exceeds the A100 limit.

The shared proofs use tile parameters and source dimensions.
The AWQ package supplies the example values.

| Module | Proved result |
| --- | --- |
| [WideOutputLayout.v](../../analyses/vector/WideOutputLayout.v) | Coordinate bounds, both inverses, unique ownership, and the same worker and output indices. |
| [WideOutputLaunch.v](../../analyses/vector/WideOutputLaunch.v) | Final launch limits, exact population count, and complete logical coverage from finite arithmetic checks. |
| [WideOutputContext.v](../../analyses/vector/WideOutputContext.v) | Valid source and candidate machine contexts, both context inverses, and complete context coverage. |
| [WideOutputScratch.v](../../analyses/vector/WideOutputScratch.v) | An injective byte map, exact four-byte reads and writes, unchanged other slices, and retained uninitialized bytes. |
| [StructuredPrefixThreads.v](../../analyses/prefix/StructuredPrefixThreads.v) | Actual resumable execution of structured prefixes, including nested loops, and completion of ordinary prefixes at a terminal barrier boundary. |
| [CoarsenedPhaseCallsExecution.v](../../analyses/coarsen/CoarsenedPhaseCallsExecution.v) | Source-derived member calls execute as actual thread steps and retain the parent environment and memory invariant. |

For example, source participant `(block=511, thread=255)` maps to physical participant `(block=63, thread=1023, member=1)`.
Its original scratch word 255 in slice 7 maps to target word 2047.
The same map applies to all four bytes of the partial value or flag.

The packed arithmetic components also compile:

- [PackedHalfArithmetic.v](../../analyses/vector/PackedHalfArithmetic.v) proves raw lane codecs, independent rounded operations, and the existing arithmetic NaN relation in each lane.
- [PackedHalfBytes.v](../../analyses/vector/PackedHalfBytes.v) connects the arithmetic carrier to the existing little-endian FP16 packet codec.
- [PackedInt4Decode.v](../../analyses/int4/PackedInt4Decode.v) proves the shift, mask, and bias expression and both integer differences.

Rocq checks all 256 nibble and zero-point combinations for the bias identity.
The multiplication law retains FP16 rounding before either result is widened to FP32.
The current arithmetic model expresses the bias subtraction as addition of a negative biased lane.
The native recipe uses `sub.rn.f16x2`.
Integration must establish its lane correspondence and supported rounding and subnormal behavior.

These are pass components.
The remaining collective construction must relate arbitrary physical interleavings, all logical barrier arrivals, shared-memory ownership across merged blocks, and complete caller observations.
Readonly fusion, the normalized packed-arithmetic representation, target conformance, and the registered constructors also remain open.
Generated index arithmetic and shift instructions must also pass the existing width and definedness checks.
The validation record gives commands and retained evidence.
The public registry and historical performance claims retain their current status.

## Collective control and replay

The next collective checkpoint
connects the generated same-block member calls to actual collective execution.
It adds 26 closed production declarations and 17 formal regression statements.

| Module | Result |
| --- | --- |
| [CoarsenedPhaseControl.v](../../analyses/coarsen/CoarsenedPhaseControl.v) | The finite plan implies one retained barrier, a barrier-free suffix, uniform waits, and injective descriptors in every reachable interleaving. |
| [CoarsenedPhaseReplay.v](../../analyses/coarsen/CoarsenedPhaseReplay.v) | Complete source segments give actual generated prefix steps and barrier arrival. Complete physical arrivals permit release. Resumed post calls retain the source memory effects and finish the thread. |
| [CoarsenedPreparedControl.v](../../forms/coarsen_participants/CoarsenedPreparedControl.v) | The actual owned compiler preparation derives uniform waits for every candidate execution. |
| [CoarsenedPreparedLayouts.v](../../forms/coarsen_participants/CoarsenedPreparedLayouts.v) | Finite checks of source argument types and static layouts derive valid candidate descriptors from the existing caller contract. |

For example, four logical participants write the values 42, 43, 44, and 45 to separate shared words.
Two physical threads execute two members each.
Physical thread zero publishes 42 and 43, closes both local scopes, and waits.
A release attempt remains blocked while physical thread one has work to do.
After that thread publishes 44 and 45 and waits, one release publishes the complete physical participant set.
Both threads resume their post calls with the same parent environments and generation one.
The shared words retain all four values.

The replay theorem has source segment executions as internal proof premises.
The complete pass must derive these executions from the admitted source and its memory invariants.
Kernel callers supply their existing values and buffers.
The new interface checker reads identity-layout types and declared row-major scratch layouts.
The actual AWQ coarsening proposal passes this check.

A checked staged route can reuse the existing coalescing proof.
For the benchmark dimensions, coarsen by two first: `512 x 256` becomes `512 x 128`.
Coalesce eight blocks next: the launch becomes `64 x 1024`.
Both stages satisfy the A100 launch limits.
The actual small AWQ preparation also accepts coarsening followed by a second coalescing step.
It refuses incomplete block groups.

The staged route assigns the adjacent output pair to lanes in a different order within each warp.
For lane `p` in `[0,32)`, its pair index is `4 * (p mod 8) + p / 8`.
The direct wide recipe uses pair index `p`.
Both assignments cover the same 32 pairs.
The existing coalescer supplies its established scratch-byte map.
Native code and timing must confirm whether this staged route retains the measured gain.

These results cover control and descriptor invariants for the same-block construction.
Local memory safety, independent frontiers, ordered access traces, and complete caller observations still require the execution simulation.
The joint wide layout also moves bytes between old workgroup owners; its byte embedding must enter that simulation.
The regression suite includes a phase whose syntax is valid but whose load reads uninitialized scratch.
The execution returns `Undefined` for that load.
A complete phase certificate must rule out this execution from admitted source premises.

## Scoped execution and actual access steps

The scoped execution checkpoint
adds 24 shared declarations and 16 formal regression statements.
The finite scope check includes every operand, result, and nested binder in the ordinary replay body.
Agreement includes absent bindings, so a future SSA result must be free in both environments.
Unused earlier bindings can differ.

`WorkgroupScopedThread.v` transports actual machine steps through suspended branches and carried loops.
`WorkgroupScopedSymmetry.v` proves both directions and enabled-step equivalence.
`WorkgroupScopedCollective.v` gives actual collective advances and retains byte conflicts.
`WorkgroupScopedRefocus.v` derives the post-barrier scope relation from the checked source prefix.
These proofs retain exact memory and floating-point bits.

The regression moves logical thread one from a four-thread block to physical thread zero in a two-thread block.
Its loop and nested branch store the same final value, 45.
Further cases cover result collisions, dead bindings, shared-memory ownership, FP16 NaN bits, and signed zero.
The whole-pool invariant must still connect member switches and barrier boundaries before the compiler can construct a complete phase certificate.

## Actual member boundaries and admitted steps

The member-boundary checkpoint
adds 55 shared declarations and 12 formal regression examples.
`ThreadFragmentContext.v` embeds an ordinary local body under its actual source or generated caller frames.
The source can resume at a barrier while the candidate closes its two SCF scopes.
Nested branches and carried loops retain their saved values.

`PureSetupAdmission.v` derives complete setup execution from the original source admission certificate.
`CoarsenedAdmittedEntry.v` uses that result to construct generated member startup.
A complete source-body execution is no longer a premise of the entry theorem.
`WorkgroupAdmittedFragment.v` derives an enabled candidate body advance from admitted source local safety and a related active member.
The resulting source state remains reachable and both pools have the same final memory.

Generated entry has `8 + length(setup)` silent steps.
Member exit has two silent steps and restores the physical parent environment.
The `SilentThreadPath.v` laws permit writes by peer threads between these steps.
The regression suite checks interrupted entry, local binding removal, exact nested-loop results, barrier boundaries, and undefined body loads.
The whole-pool invariant still has to assemble these per-member laws and preserve post-barrier dependencies.

## Retained setup and grouped launch simulation

The grouped-pool checkpoint
adds 54 shared declarations and 17 formal examples.
Source admission now constructs setup execution for the complete logical pool with unchanged memory and an empty access trace.
The small-step root frame retains setup values and absent bindings through nested execution.
The candidate post entry uses that retained result and the existing source checks.

The complete-launch index law selects source index `factor * physical_index + member`.
It supplies bounds, coverage, actual context lookup, and distinct source indices for distinct physical participants.
The grouped pool relation has source-only, target-only, paired, and mapped update laws.
The frontier law transfers source independence when actual candidate events reflect the selected source advances.
The concrete cursor invariant must still assemble these laws across member switches and barrier release.
Public pass registration and verified-pipeline benchmarking remain open.

## Concrete member cursor and frontier

The member-cursor checkpoint
adds 23 shared declarations.
The concrete cursor retains generated startup delay, scoped body controls, and the original source root environment.
It supports suspension and peer writes during startup.
Actual source admission supplies the paired body advance, original barrier arrival, and final source return.
Whole-pool update laws reconstruct the selected member evidence after startup and body steps.

The frontier projection distinguishes selected members, silent controller steps, barrier entry, waiting, and completion.
It derives actual source-event reflection and candidate access independence from the original source certificate.
Valid physical contexts follow from the finite launch check and actual complete-pool order.
The full cell invariant must still retain completed and pending members, connect actual compiler initialization, and survive member switches and release.

## Integration that remains

1. Complete readonly member fusion from the checked loop and scoped SSA laws. Check equal controls and independent carries. Connect complete loop rewriting to the shared readonly controller proof and caller-output law.
2. Connect normalized packed arithmetic to exact scalar lane results and the selected wide FP32 layout. Keep source rounding and exceptional-value behavior within the existing numerical policy.
3. Register each completed transformation, check receipt replay and both compiler backends, then validate and benchmark the complete wide kernel.

Participant coarsening now has the arbitrary-prefix simulation, actual source release, publication coverage, progress, ordered traces, and exact caller-output refinement. Its registered pass is `gpu.coarsen_participants/v1` in catalog version 11.

The exact passes add zero numerical error. A later FP16 accumulation variant must establish one complete output bound from the immutable original. The current initial parallel entry records the full selected FP16 limit, so its receipt has no room for an additional approximate contribution.

The balanced-join report records the preceding experiment. AWQ retains its faster ordered join. The SOTA performance objective remains open.

### Complete member state and block release

The cell-state checkpoint adds 46 shared declarations and 12 formal examples.
It records every completed, active, and pending source member.
Actual selection, controller steps, source-admitted body advances, and member completion retain this state.
A waiting physical cell retains all its logical waiters.
Complete-launch coverage shows that physical block readiness covers every source participant.
The release map retains original post environments, increments both generations, and preserves other blocks.
Every represented cell also supplies the concrete access-frontier projection.

The complete prefix simulation still needs actual owned initialization, active-control boundary classification, source release reachability, event alignment, ordered traces, and caller-output correspondence.
Public pass registration and a verified wide-pipeline benchmark remain open.

### Actual compiler entry and live-member safety

The compiler-entry checkpoint adds 37 shared declarations and ten formal examples.
The complete cell relation now starts from actual owned compiler invocation states.
Source admission supplies every original pure setup, and the constructor retains source reachability, exact memory, original entry bindings, and per-member setup metadata.
The active invariant retains a live local source control through actual internal steps and generated silent paths.
Ready cursors expose an internal step or the actual enclosing source boundary.
Finished physical cells imply completion of all their logical source members; complete-launch coverage extends this result to the full pool.

The remaining work is the complete candidate-prefix simulation, actual source release, publication alignment, ordered traces, progress, caller outputs, and public registration.
Readonly fusion, normalized packed arithmetic, and a verified wide-pipeline benchmark also remain open.
This checkpoint adds no GPU timing.

### Complete coarsening certificate

The complete-prefix checkpoint integrates the release, controller, frontier, owner, and trace components. The actual owned initializer supplies all retained setup metadata. Every successful candidate prefix has a matching reachable source state with exact memory and aligned events. The compiler derives operational and phase certificates. Finished candidate launches imply complete source launches, and caller bytes are preserved through scratch retirement.

The tracked exact pass adds zero numerical error and retains the original caller domain. The [usage guide](../../../docs/COARSENED_PARTICIPANTS.md) defines the accepted fragment and public request. Readonly fusion and normalized packed arithmetic remain the next shared transformations for the useful wide FP32 recipe.


## Readonly fusion memory transport

The [shared fusion guide](../../../docs/READONLY_MEMBER_FUSION.md) records the nested-region and carried-loop memory laws.
The finite checker retains each load-view binding through branches and carried loops.
Actual typed stores derive the frame for disjoint read allocations.
The delayed-publication theorem preserves the complete pair result and final memory.
Ten formal examples include exact nested execution and an aliasing counterexample.
All 25 declarations and ten examples close without axioms.
The complete strict audit passes for all 10,453 declarations with zero axioms.
The 430 numerical declarations retain their exact reviewed dependencies.
Normalized-source fact derivation, scoped fused execution, whole-launch admission and refinement,
and public registration remain open.


## Readonly fusion: construction and all-reachable input frames

Date: 2026-10-18 UTC. The [shared guide](../../../docs/READONLY_MEMBER_FUSION.md) and
checkpoint record
107 added shared declarations, including 77 proofs, and 64 examples.
Source-derived read views, actual scoped joint loops, total runtime guards,
original publication scopes, and exact private-phase continuation now compile.
Finite write-origin checks and preserved active/saved frames establish complete
input-allocation preservation for every reachable collective state.
The physical regression includes nested branches, a global output store,
a full barrier arrival/release, and a workgroup store.
The production build and regressions pass. All 183 component entries close with zero axioms.
The complete audit passes: 10,560 strict declarations close with zero axioms.
All 430 numerical declarations retain their exact reviewed dependencies.

Complete normalized decode correspondence, candidate phase progress, ordered traces,
and complete caller refinement remain open. Fusion registration and normalized packed
arithmetic integration follow those proofs. The public catalog remains version 11.
No new GPU timing is recorded. Keep the faster verified schedule as the baseline.

### Fused-prefix progress and delayed publications

The shared replay and cursor laws now complete nested prefixes after peer writes.
A pending-write frame tracks actual delayed scratch publications and supports
independent collective replay. The new checkpoint adds 36 shared declarations,
15 examples, and ten helper lemmas. All 83 component entries close with zero axioms.
The production build and regressions pass. The complete expanded audit passes
for 10,596 strict declarations and 430 reviewed numerical dependency sets.
The whole-launch phase invariant, ordered traces, normalized decode, and caller
refinement remain open. Register fusion after those laws pass, then integrate
packed arithmetic and benchmark the complete verified AWQ GEMV recipe.
There is no new GPU timing or target or numerical premise change.

### Actual event trails and publication queues

The next checkpoint adds 31 shared declarations, including 24 proofs, ten examples,
and six helper lemmas. All 56 component entries close with zero axioms.
The production build and regressions pass. Actual prefix trails and participant
publication queues now compose in one actual reducing-thread transition law.
It retains progress, input frames, delayed-store memory, and peer queues.
The complete launch invariant must still connect reduction, waiting, and release.
Then finish phase ordering and caller refinement, register fusion, integrate packed
arithmetic, and benchmark the verified pipeline. The public catalog remains version
11. No new GPU timing or target or numerical premise is added.

### Barrier release across pending prefixes

Ten shared declarations, including eight proofs, construct actual matching source
and candidate releases while other blocks retain unfinished prefixes. Seven formal
examples and one helper lemma pass. All 31 component entries close with zero axioms.
The common launch invariant and initialization still need to connect this release
law with reducing-thread steps, post-phase replay, pending queues, and source
reachability. Phase ordering, complete caller refinement, normalized correspondence,
registration, packed arithmetic, and the complete verified benchmark follow.
The public catalog remains version 11. No new GPU timing or target or numerical
premise is added.

### Admitted-source common barrier cut

Five shared declarations, including three proofs, derive complete ordinary source
prefixes and a reachable common barrier cut for the full launch. Four examples and
one helper lemma pass. All 20 component audit entries close with zero axioms.
Each participant retains its actual prefix execution and reached starting memory.
The existing source admission certificate supplies completion. No new kernel
completion callback is required. Candidate trail and memory-frame initialization
and complete launch preservation remain open, followed by phase ordering, caller
refinement, normalized correspondence, registration, packed arithmetic, and the
verified pipeline benchmark. No GPU timing or target or numerical premise changes.

### Structured witnesses from actual source execution

The shared inverse execution theorem connects completed thread paths to exact
structured region evaluations. The complete source pool constructor now derives
these witnesses from existing source admission, including nested loops and stores.
The checkpoint adds 38 shared declarations, 26 proofs, and ten examples. All 51
component audit entries close with zero axioms. Production and the full fusion
regression chain pass. Candidate initialization and the common launch invariant
remain open. Registration, packed arithmetic, and the verified benchmark follow.
No target premise, numerical policy, or GPU timing changes.

### Shared prefix initialization and source-derived independence

The shared initializer now builds pending memory, resumable prefix trails, and
exact owner queues from actual completed local paths. Existing caller contracts
and finite source checks supply the input-memory frame. Source phase admission
supplies independence for pending stores that occur in its actual prefix trace.
The checkpoint adds 31 shared declarations, 19 proofs, twelve examples, and one
helper. All 52 component audit entries close with zero axioms. Production and
the complete fusion regression chain pass. The checked fusion constructor must
still produce candidate paths and their source-event correspondence. The common
launch invariant, complete admission and refinement, registration, packed
arithmetic, and the verified benchmark remain open. No target premise, numerical
policy, or GPU timing changes.

### Exact local publication event correspondence

Generated publication scopes now retain the original body's exact byte-access
trail. Branch and alias controller steps add no memory events. The checkpoint
adds thirteen shared declarations, eleven proofs, six examples, and three helpers.
All 24 component audit entries close with zero axioms. Production and the full
fusion regression chain pass. The complete guarded prefix must still compose
these local trails with its readonly joint loop and fallback. Whole-launch
admission and refinement, normalized correspondence, registration, packed
arithmetic, and verified benchmarking remain open. No target premise, numerical
policy, or GPU timing changes.

### Complete local fusion and source-aligned pool

The complete-prefix checkpoint
proves actual execution for structured readonly setup, guarded loop fusion,
publication sequences, and exact caller restoration. The store trail matches
the original publications. A whole-pool constructor supplies an actual source
trace, candidate pending memory frame, owner queues, and source-derived conflict
freedom. A later-suffix law handles accesses in other blocks.

The checkpoint adds 28 shared declarations, 22 proofs, 14 examples, and three
test helpers. All 53 component audit entries close with zero axioms. Production
and regressions pass. The full audit covers 10,752 strict entries and 430 exact
reviewed numerical dependency sets. The normalized builder connection,
all-reachable launch proof, registration, packed arithmetic, and verified timing
remain open. No target premise or numerical policy changes.

## Readonly fusion: common launch relation

The participant checkpoint
adds 30 shared declarations, including 26 proofs, and eleven examples. All 59
component audit entries close with zero axioms. Production and the complete
fusion regression chain pass. Initialization, scoped prefix steps, peer queue
updates, later-step replay, release, barrier uniformity, and conditional final
memory refinement now use the same participant relation.

The all-reachable invariant must still retain source event history and pending
owner origins. It must derive later-access independence, frontier safety,
ordered traces, and complete candidate admission. The normalized builder,
compiler caller refinement, registration, packed arithmetic, and verified timing
remain open. The last full audit covers 10,752 strict entries and 430 reviewed
numerical declarations. The current registry has 10,782 strict entries; the
component audit covers all additions. No target premise or policy changes.

## Readonly fusion: later-step independence from source history

The source-history checkpoint
adds 27 shared declarations, including 23 proofs, and ten examples. All 56
component audit entries close with zero axioms. Production and the complete
fusion regression chain pass. Actual source generations now connect a later
memory access to a different block from pending initial-prefix stores. Source
phase admission then supplies pending-access independence. The shared ready-step
constructor uses this law without a kernel conflict-proof callback.

The all-reachable invariant must still retain source-history membership and
pending origins through every action. Frontier safety, phase ordering, admission,
normalized correspondence, registration, packed arithmetic, and verified timing
remain open. The current strict registry has 10,809 entries. The last full audit
covers 10,752 strict entries and 430 reviewed numerical declarations. Component
audits cover all additions. No target premise or numerical policy changes.

## Readonly fusion: constructive progress and candidate local safety

The candidate-safety checkpoint
adds eleven shared proofs and four examples. All 75 component entries close
with zero axioms. The audit also covers every shared declaration changed here.
Production and the complete fusion regression chain pass.

Each related participant now has a constructive ready-or-step rule. Prefix steps
only remove pending events. Source history supplies their owners, and the common
relation derives their initial generations. The shared local-safety constructor
then gets an actual next step for each runnable candidate participant.

The combined all-reachable invariant, frontier safety, phase ordering, admission,
normalized correspondence, registration, packed arithmetic, and verified timing
remain open. The strict registry now has 10,820 entries. The last full audit covers
10,752 strict entries and 430 reviewed numerical declarations; component audits
cover all additions and the changed declarations. No target or policy changes.

## Readonly fusion: all-reachable execution and completion

The execution-relation checkpoint
adds 28 shared declarations, including 25 proofs, and nine examples. All 59
component entries close with zero axioms. Production and the full fusion
regression chain pass.

The state relation now follows every actual candidate advance and block release.
Finite full-body checks give the input-memory facts for every schedule. The shared
constructor proves candidate progress and agreement with complete source outcomes.
An owned-launch initializer accepts different scratch descriptors per workgroup.
The original caller-input origin stays common.

The normalized adapter must still construct this initial relation. Frontier
independence, ordered traces, layout validity, compiler caller projection,
registration, packed arithmetic, and verified timing remain open. The current
registry has 10,848 strict entries. The last full audit covers 10,752 strict
entries and 430 reviewed numerical dependency sets. Component audits cover all
later additions and changed shared declarations. No target or policy changes.

## Readonly fusion: source-derived operational admission

The operational-admission checkpoint
adds nineteen shared declarations, including eighteen proofs, and six examples.
All 29 component entries close with zero axioms. Production and the complete
fusion regression chain pass.

Completed source and candidate prefix paths now initialize the full execution
relation. The frontier proof classifies actual accesses as ready source steps,
checked caller reads, or pending source publications. The caller rule uses the
original finite allocation ranges and unchanged headers. Source history handles
mixed prefix and later-phase actions. The constructor derives operational
admission for every candidate schedule.

Ordered traces, layout validity, normalized correspondence, compiler caller
projection, registration, packed arithmetic, and verified timing remain open.
The strict registry has 10,867 entries. The last full audit covers 10,752 strict
entries and 430 exact reviewed numerical dependency sets. Component audits cover
all later additions and changed declarations. No target or policy changes.

## Readonly fusion: descriptor layouts and delayed-prefix trace order

The trace-and-layout checkpoint
adds 43 shared declarations, including 27 proofs, and twelve examples. All 67
component entries close with zero axioms. Production and the complete fusion
regression chain pass.

The descriptor invariant now follows actual nested execution, barrier arrival,
and release. A finite checker accepts retained barriers and refuses new casts
and subviews. The shared trace theorem keeps source conflict order through
immutable reads and delayed prefix stores. Its refusal cases catch overlapping
accesses, early releases, and aliasing reads.

Actual fusion actions must still construct the shared trace relation. The
normalized adapter must also construct the initial descriptor frames and typed
rewrite plans. Complete phase admission, caller projection, registration, packed
arithmetic, and verified timing remain open. The strict registry has 10,910 entries.
The last full audit covers 10,752 strict entries and 430 reviewed numerical
dependency sets. Component audits cover all later additions and changed shared
declarations. No target premise or policy changes.

## Readonly fusion: complete shared phase admission

The phase-admission checkpoint
adds seventeen shared declarations, including fourteen proofs, and five examples.
All 57 component entries close with zero axioms. The audit also covers the full
changed trace-order module and its existing examples. Production and the complete
fusion regression chain pass.

Actual candidate schedules now construct the delayed-prefix trace relation.
Source history supplies exact later accesses and releases. Checked caller ranges
supply immutable-read safety across the complete trace. The shared constructor
combines these results with operational admission and descriptor layouts to give
the full candidate phase certificate.

The normalized adapter must still derive the typed plans and launch frames from
decoded MLIR. Compiler caller projection, scratch retirement, registration,
packed arithmetic, and verified timing remain open. The strict registry has
10,927 entries. The last full audit covers 10,752 strict entries and 430 reviewed
numerical dependency sets. Component audits cover all later additions and changed
declarations. No target premise or policy changes.

## Readonly fusion: source plans from current MLIR

The source-adapter checkpoint
adds a finite decoder for the two member loops in the current coarsened source.
It checks exact scopes, conditions, loop arities, readonly loop effects, the
retained barrier, the continuation, and source identity bounds. It uses the
current source admission. It needs no earlier preparation record.

Shared completion proofs read the setup, loop, and publication evaluations from
a successful source execution. The adapter binds this plan to the exact prepared
MLIR body. Both AWQ preparation orders pass: coalesce then coarsen, and coarsen
first. Changed conditions, extra members, loop stores, wrong arities, and small
identity bounds are refused.

The checkpoint has 29 shared declarations, including eleven proofs, and thirteen
examples. All 53 component audit entries close with zero axioms. Production and
the complete adapter regression target pass. The strict registry has 10,956
entries. The last full audit covers 10,752 strict entries and 430 reviewed
numerical dependency sets. Later component audits cover the additions and changed
declarations.

The candidate builder must still export the checked source setup, construct the
joint loop inside the proved private scope, and derive the initial launch path
plans. Compiler output framing, pass registration, packed arithmetic, and the
verified wide benchmark remain open. Catalog version 11 and the numerical policy
stay unchanged. This checkpoint has no new GPU measurement.

## Readonly fusion: generated candidate preparation

The candidate-preparation checkpoint
adds a typed program and a normalized MLIR builder for the checked source plan.
Each member exports its setup values into fresh bindings. One guarded loop has
separate carries for the two source bodies. The original publication suffixes
follow that loop. Unequal controls select the original two member computations.
All generated setup, guards, and results stay inside the private scope.

Shared proofs derive typed captures from source setup execution and construct
actual export execution. The generated program connects to the existing complete
fast-path and fallback trace laws. The preparation factory checks exact decoded
candidate equality, the parameter signature, and scratch attributions.

The actual AWQ preparation paths pass in both orders. Model executions check both
guard outcomes, source output agreement, and private-scope restoration. The
initial export builder accepts scalar, floating, and GPU-query setup instructions.
It refuses load setup and overlapping identity bounds.

The checkpoint adds 64 shared declarations, including eighteen proofs, and twelve
examples. All 87 component audit entries close with zero axioms. Production and
the full candidate-preparation regression target pass. The strict registry has
11,020 entries. The last full audit covers 10,752 strict entries and 430 reviewed
numerical dependency sets. Component audits cover all later additions and changed
declarations.

The compiler must still derive the complete joint-loop, publication, and initial
launch path evidence from source admission. Then connect the complete launch
result to caller output and scratch retirement, register fusion, and integrate
packed arithmetic. The public catalog remains version 11. Target premises and
numerical policy stay unchanged. This checkpoint has no new GPU measurement.

## Readonly fusion: source-derived execution and benchmark proposals

The source-execution checkpoint
adds 41 shared declarations, including 34 proofs, and five executable examples.
All 47 component audit entries close with zero axioms. Production and the complete
fusion regression chain pass. The refreshed full audit closes all 11,061 strict
entries with zero axioms and checks 430 exact reviewed numerical dependency sets.

The proofs connect source captures to remapped operands and construct the actual
joint-loop execution. Successful source loops supply concrete index controls.
The complete generated setup returns typed exports, the guard result, and fresh
loop identities. Original suffix execution supplies exact publication plans.
Finite identity checks pass on the actual AWQ preparation.

The exact generated candidate now has an explicit experimental benchmark route.
Eight API tests pass. Fusion before final coalescing avoids a source-decoder
refusal. Fusion before ordered tiling combines row calculations instead of the
tiler's single-iteration wrappers. Native measurements guide the final recipe.

The full prepared-launch adapter, caller-output framing, scratch retirement,
fusion registration, and packed-arithmetic integration remain open. Catalog
version 11, target premises, and the numerical policy stay unchanged.


## Registered complete launch

The [complete launch guide](../../../docs/FUSION_COMPLETE_LAUNCH.md) describes the
source-derived prefix constructor, actual owned-stage bridge, and version 12
catalog entry. Five compiler API tests pass. The complete launch audit checks
11,125 strict entries and 430 exact numerical dependency sets. The stage bridge
adds 29 closed declarations. Tuple-result SCF printing covers its export scopes.
Native timing and packed-arithmetic integration are in progress.
