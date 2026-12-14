# Readonly member fusion

Participant coarsening places several logical members in one physical thread.
Each member keeps its own reduction loop.
Readonly fusion combines the loops into one loop with separate carried values.
Later passes can pair arithmetic and reuse loop control and common inputs.

## Source and candidate

Two coarsened members can have this source order:

```text
left = reduce_left(input)
store scratch[left_slot] = left
right = reduce_right(input)
store scratch[right_slot] = right
barrier
```

The candidate runs both readonly loops before either publication:

```text
private scope:
    if the lower bounds, upper bounds, and strides are equal:
        (left, right) = reduce_pair(input)
        store scratch[left_slot] = left
        store scratch[right_slot] = right
    else:
        run the original member computations
barrier
```

Each member keeps its arithmetic order and rounding. The store order stays the same.
The private scope restores the exact enclosing SSA environment.
Generated exports, guard results, and joint-loop results stay inside the scope.
The retained barrier and following region use their original bindings.

## Facts from the source and caller contract

The compiler traverses nested loops and branches to collect load-view SSA identities.
The initial inference rule accepts direct integer or floating memref parameters of any rank.
It supports dynamic dimensions and strides. The existing caller contract supplies valid descriptors.
Different read parameters can alias each other.

The finite nested-body checker permits scalar arithmetic, floating arithmetic,
loads, branches, and carried loops. It protects each selected view identity
from all results and loop binders. The initial fragment refuses stores, barriers,
GPU identity operations, and view-producing operations inside a fused loop body.
The lower memory-transport law can also use a view prepared outside the loop.
The current direct-parameter inference rule conservatively refuses a derived view.

A successful workgroup store has an allocation distinct from each caller's global input.
The shared constructor derives this fact from actual owned initialization,
the original caller contract, and reachable memory headers.
It keeps the complete read allocation unchanged.
Two disjoint ranges within the same allocation require a more precise future rule.

Global output stores require the caller's existing allocation separation clauses.
The compiler collects nested write-view identities and checks each caller store
against the inferred read set. Other accepted stores use known owned scratch views.
A shared control frame follows the source region, caller bindings, and owned views
through nested execution and saved barrier continuations.
The actual store event then retains its checked allocation origin.

These facts establish input preservation for every reachable collective state.
Other threads can publish scratch values or write global outputs during this execution.
The theorem uses finite source checks and initialization facts; it adds no per-state
write-origin callback to a kernel package.

## Loop controls, scopes, and completion

The guard generator emits Index equality checks and Boolean conjunctions.
Its totality law establishes that the fresh instructions finish and retain existing bindings.
A true guard establishes equal lower bounds, upper bounds, and strides.
Unequal controls select the original fallback.

The checked scoped-loop theorem constructs an actual `scf.for` with joint carried values.
Each iteration executes both original readonly bodies in separate scopes.
Each member keeps its original types and operation order.
Publication scopes replay the original effectful regions with the computed results.
A structured instruction-chain theorem composes these successful executions with a sufficient fuel budget.
The completed private phase reaches the original continuation with the same memory
and the exact original parent environment.

## Examples and refusals

The nested INT32 example uses a global input value of seven.
Each outer iteration runs an inner loop with two loads and additions.
Two outer iterations add 28 to each member's initial carry.
Initial carries zero and three give the exact pair `(28, 31)`.
The full candidate executes one actual joint loop, stores both results,
and reaches its continuation with the parent environment restored.

The FP16 transport example retains a NaN payload and a negative-zero bit pattern.
Guard examples cover matching controls, different bounds, different strides,
a false seed, and a noncanonical Index value.

An aliasing counterexample uses two views of workgroup scratch.
The source's first publication changes the value read by the second member.
The source returns 19 for that member; unchecked fusion returns seven.
The publication separation check refuses this case.
Other refusal examples cover duplicate binders, source-name capture,
wrong carried or publication arities, unknown write views, missing scratch origins,
and absent input/output separation clauses.

A physical A100-model example checks a complete launch with nested branches,
a global output store, barrier arrival and release, and a workgroup store.
The shared theorem proves its input frame for every reachable state.

## Progress through peer writes

A completed reference prefix supplies a cursor for the active thread.
Source-derived input frames retain the exact read allocations while peers write
scratch or global outputs. Replay preserves the next control and observation.
The cursor advances with actual steps and supplies a complete remaining prefix.
The fragment law reaches the original outer continuation.

The physical launch can also contain stores that the candidate has delayed.
A pending-write frame accounts for their bytes through an actual reference trace.
Disjoint stores can discharge in either participant order. A later collective
step can replay when its access is independent of the remaining publications.
An empty pending frame restores complete byte-memory equivalence.
The [progress checkpoint](validation/packed_output_tiles/fusion-progress/README.md)
contains the examples and audit evidence. Complete phase integration remains open.

## Actual event trails and publication queues

An observed path records each actual memory access. Its write projection retains
the same final memory. A source-derived prefix trail replays those observations
through peer writes and becomes empty at its original end.
Each participant consumes its own ordered projection of pending publications.
A store can pass independent peer events while keeping its own order.
The combined actual-step law retains the prefix, selected input bytes, pending
memory frame, and all peer queues. Released-block accesses can use the same frame
when remaining publications belong to other blocks.
The [queue checkpoint](validation/packed_output_tiles/fusion-queues/README.md)
records the proofs and examples. The complete launch invariant must connect
reducing, waiting, and released states before public registration.

## Release while other blocks still reduce

The shared release relation keeps physical contexts equal. Waiting participants
have reached their exact source state. For a ready block, the participant lists
therefore match. The actual source and candidate releases emit the same publication
and retain their memory and pool relation. Other blocks can still execute prefixes.
The [two-block checkpoint](validation/packed_output_tiles/fusion-release/README.md)
checks release, peer progress, and refusal of an early release.
The full launch invariant must still connect this relation to prefix trails,
pending queues, memory correspondence, and source reachability.

## Complete launch invariant under construction

The next constructor will relate a reachable source state to each actual candidate
state. The source can have completed publications that the candidate still owes.
The constructor will retain these facts:

| Fact | Purpose |
| --- | --- |
| Reachable source state | Reuse the admitted source's progress and phase laws |
| Remaining prefix trail for each reducing participant | Supply actual progress and the exact remaining store order |
| Exact state for each participant past its prefix | Mirror arrival and later-phase actions |
| Pending-write frame between the two memories | Account for stores that source execution completed earlier |
| Each owner's pending queue equals its remaining write trail | Discharge only the actual next publication |
| Selected input frame and valid memory headers | Replay reads and retain store legality through peer writes |
| Released-block history | Establish that a later-phase access cannot conflict with pending publications |

The shared admitted-source constructor now derives a reachable common barrier
cut for the complete launch. It retains each actual prefix execution and reached
starting memory. The [source-cut checkpoint](validation/packed_output_tiles/fusion-source-cut/README.md)
contains the theorem and nested two-block example. Candidate initialization must
still connect these witnesses to exact local fusion, prefix trails, and the
pending-write memory frame. The constructor adds no runtime proof checker per
participant.

The [completion checkpoint](validation/packed_output_tiles/fusion-completion/README.md)
now connects these actual prefix paths to the structured evaluator used by local
fusion. The shared inverse theorem handles selected branches, nested carried
loops, and stores. It derives the required evaluator fuel. The whole source pool
constructor supplies each exact structured witness from existing admission.
The [initialization checkpoint](validation/packed_output_tiles/fusion-initialization/README.md)
now constructs the shared prefix trails, owner queues, and pending memory frame
from actual completed local paths. Existing caller facts and finite checks also
supply the input-memory frame. Source phase admission proves independence for
pending stores that occur in its actual prefix trace. The checked fusion
constructor must still produce the candidate paths and prove this source-event
correspondence. Equal final memory alone does not establish it.

The [publication-event checkpoint](validation/packed_output_tiles/fusion-publication-events/README.md)
now proves exact access trails for each checked publication scope. The generated
branch and alias add no memory events. The body retains every original store's
value, address, and bytes. The [complete-prefix checkpoint](validation/packed_output_tiles/fusion-complete-prefix/README.md)
now composes these trails with the readonly joint loop, structured setup, and
selected branch. Its private scope restores the original caller bindings.
An actual collective schedule connects aligned prefix paths to the shared
pending memory frame, owner queues, and source-derived store independence.
The normalized builder must still supply the checked typed plans and match
this scope structure. The all-reachable launch proof is still open.

The reducing-thread transition now composes progress, write discharge, and peer
queues. The boundary law supplies an empty trail at the common cut. The release
law supplies the actual matching source publication. Independent later-phase
steps use the pending memory replay law. The [participant checkpoint](validation/packed_output_tiles/fusion-participants/README.md)
now gives these actions one common participant relation. Its local paths use
the actual enclosing continuations. Initialization, scoped prefix advance,
whole-pool updates, ready-step replay, release, and barrier uniformity share
this relation. The final-state law derives exact memory and source observations
once the common invariant holds. The all-reachable proof must still carry source
event history and pending owner origins. It must derive later-access independence,
frontier safety, ordered traces, and candidate admission.

After that relation is complete, the constructor must establish frontier
independence and ordered traces. At candidate completion, no pending prefix or
publication can remain. The empty memory frame then supplies complete memory
equivalence, and the existing caller-projection and scratch-retirement laws can
supply whole caller refinement. Public registration follows these proofs.

The later-source-suffix law now also derives independence across blocks from
source phase admission. It applies to a retained pending publication and an
actual later access. The common launch invariant must connect these event
origins to each candidate state before it can use the law.

The [source-history checkpoint](validation/packed_output_tiles/fusion-source-history/README.md)
now derives later-step independence from actual source generations and history.
A released participant cannot access memory in the same block as an unfinished
initial source prefix. Source phase admission then rules out a conflict with
pending stores. The ready-step constructor uses this law directly. The complete
candidate invariant must still retain the source trace and pending origins
through every action before it can apply this constructor universally.

The [candidate-safety checkpoint](validation/packed_output_tiles/fusion-candidate-safety/README.md)
now gives each participant a complete ready-or-step rule. A prefix step only
removes pending events. The relation and actual source history derive pending
owners and generations. The local-safety constructor then supplies an actual next
step for each runnable candidate participant. The combined invariant still needs
initialization and closure through all candidate actions before these laws apply
to every reachable state. The first-barrier template supplies the checked local
boundary and initial-generation facts used here.

## Readonly fusion: all-reachable execution and completion

The [execution-relation checkpoint](validation/packed_output_tiles/fusion-execution-relation/README.md)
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

The [operational-admission checkpoint](validation/packed_output_tiles/fusion-operational-admission/README.md)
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

The [trace-and-layout checkpoint](validation/packed_output_tiles/fusion-trace-layout/README.md)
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

The [phase-admission checkpoint](validation/packed_output_tiles/fusion-phase-admission/README.md)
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

The [source-adapter checkpoint](validation/packed_output_tiles/fusion-source-decode/README.md)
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

The [candidate-preparation checkpoint](validation/packed_output_tiles/fusion-candidate-preparation/README.md)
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

## Source map

| Files | Role |
| --- | --- |
| [FusedPhaseProgram.v](../src/analyses/fusion/FusedPhaseProgram.v), [FusedNormalizedRewrite.v](../src/forms/fuse_readonly_members/FusedNormalizedRewrite.v), [FusedOwnedPreparation.v](../src/forms/fuse_readonly_members/FusedOwnedPreparation.v) | Typed guarded program, normalized construction, and exact prepared candidate check |
| [FusedSetupExports.v](../src/analyses/fusion/FusedSetupExports.v), [FusedMemberExports.v](../src/forms/fuse_readonly_members/FusedMemberExports.v), [FusedSetupExportExecution.v](../src/analyses/fusion/FusedSetupExportExecution.v) | Source-derived typed captures and actual fresh export execution |
| [FusedProgramObserved.v](../src/analyses/fusion/FusedProgramObserved.v) | Generated-program connection to complete fast and fallback prefix traces |
| [FusedSourceDecode.v](../src/analyses/fusion/FusedSourceDecode.v), [FusedSourceCompletion.v](../src/analyses/fusion/FusedSourceCompletion.v), [FusedOwnedSourceDecode.v](../src/framework/FusedOwnedSourceDecode.v) | Exact current-source member plans and source-derived setup, loop, and suffix evaluations |
| [ReadonlyCarriedTransport.v](../src/analyses/readonly/ReadonlyCarriedTransport.v), [ReadonlyFixedViews.v](../src/analyses/readonly/ReadonlyFixedViews.v) | Exact nested read-memory transport and delayed publication |
| [ReadonlyViewInference.v](../src/analyses/readonly/ReadonlyViewInference.v), [OwnedReadonlyViewInference.v](../src/framework/OwnedReadonlyViewInference.v) | Source-derived read views and actual owned-stage caller/scratch separation |
| [ScopedReadonlyLoopFusion.v](../src/analyses/execution/ScopedReadonlyLoopFusion.v) | Checked scopes and actual joint carried-loop execution |
| [ReadonlyControlGuard.v](../src/analyses/readonly/ReadonlyControlGuard.v), [ReadonlyGuardTotality.v](../src/analyses/readonly/ReadonlyGuardTotality.v) | Actual guard soundness, completion, and fallback selection |
| [StructuredInstructionChain.v](../src/analyses/execution/StructuredInstructionChain.v), [ScopedFusionPublication.v](../src/analyses/publication/ScopedFusionPublication.v) | Complete effectful instruction composition, publication scopes, and exact private-phase continuation |
| [InferredReadWriteFrames.v](../src/analyses/execution/InferredReadWriteFrames.v), [InferredWriteOrigins.v](../src/analyses/memory/InferredWriteOrigins.v) | Caller separation, nested write checks, and actual store origins |
| [CollectiveStructuredFrame.v](../src/analyses/collective/CollectiveStructuredFrame.v), [CollectiveInferredReadFrames.v](../src/analyses/collective/CollectiveInferredReadFrames.v) | Active and saved frames, barrier transitions, and all-reachable input preservation |
| [Construction checkpoint](validation/packed_output_tiles/fusion-construction/README.md) | Sources, regressions, audits, and remaining obligations |
| [Earlier memory checkpoint](validation/packed_output_tiles/readonly-fusion/README.md) | The first 25 declarations and ten examples |

## Integration status

The compiler now decodes the current coarsened source and builds the guarded
candidate. The preparation check compares the exact decoded candidate with the
typed generated program. Both AWQ preparation orders pass. Shared setup-export
proofs derive capture types and execution from the completed source setup.
Concrete model executions check both guard outcomes and caller-scope restoration.
The new shared proofs also construct remapped operand readback, actual generated
setup, typed joint-loop execution, and original publication arguments.

The shared whole-launch admission and final-refinement theorems are complete.
The compiler must still connect this generated program to their initial path and
participant evidence. The next steps are:

1. Combine the source-derived setup, joint-loop, and publication witnesses into complete per-participant prefix plans. Derive their readonly memory frames from source history.
2. Construct initial participant frames. Apply the shared launch certificate and caller-output laws through scratch retirement.
3. Register fusion and test receipts, replay, refusal, and native edge cases.
4. Integrate normalized packed arithmetic. Benchmark the registered wide FP32 recipe.

The initial builder accepts pure scalar, floating, and GPU-query setup. It
refuses setup loads. The source decoder can describe a wider readonly setup;
the preparation factory applies the narrower export check before it builds a
candidate.

The public catalog remains version 11. The registered coarsening-only pipeline
is the latest verified wide measurement. The useful packed FP32 recipe remains
experimental until compiler integration and registration are complete.

## Readonly fusion: source-derived execution and benchmark proposals

The [source-execution checkpoint](validation/packed_output_tiles/fusion-source-execution/README.md)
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


## Complete launch construction

The [complete launch construction](FUSION_COMPLETE_LAUNCH.md) adds 64 shared
declarations, including 45 theorem and lemma proofs. Source admission supplies
the actual completed members. The adapter constructs the generated setup, both
guard outcomes, and sequential participant plans across changing memory. It
then applies the shared launch relation to obtain phase admission and exact
finished-output refinement.

The finite preparation checks pass on the actual AWQ source. Both local guard
outcomes have complete-path regressions. The prepared-stage bridge, caller
framing through scratch retirement, public registration, packed arithmetic, and
verified timing remain open. The catalog, numerical policy, and target premises
stay unchanged.


## Registered owned-stage bridge

The shared owned-stage bridge and catalog registration are implemented.
`loop.fuse_current_readonly_members` is available in catalog version 12.
Five compiler API tests pass. The [launch guide](FUSION_COMPLETE_LAUNCH.md) gives
the current interface, evidence, and remaining timing and packed-arithmetic work.
