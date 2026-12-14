# Shared launch admission and compact caller data

Date: 2026-10-07.
This checkpoint supplies shared support for later kernel transformations.
It adds no optimization pass or production kernel proof.
The [workflow guide](SOURCE_COMPILER_WORKFLOW.md) describes the current serial text interface.

## Generated indices and mapped loops

The admission checker derives GPU identity ranges from the candidate's launch shape.
It supports thread IDs, block IDs, block dimensions, and grid dimensions on all three axes.
The physical context must pass its target launch check and match that shape.
The rules use portable launch contracts and do not select an A100 instance.

Index addition and multiplication retain ranges when the operands and results have nonnegative, signed-representable bounds.
These checks prevent wrapping arithmetic from supplying incorrect memory bounds.
Other supported modular arithmetic keeps its existing scalar admission behavior.
It supplies no generated index range when the range check fails.

Unsigned index division can retain a quotient range when the divisor is one positive constant.
The numerator must have a nonnegative, signed-representable range.
The rule reuses the existing `arith.divui` semantics.
It does not admit a zero divisor, poison value, or unknown divisor range.
Bounded addition, multiplication, and quotient facts also apply inside flat loop bodies.

A mapped loop can have a different lower value for each physical thread.
Its upper bound has a checked range, and its positive step has one exact value.
The checker validates each induction value and the final index update.
The shared body rules cover integer operations and the existing floating-point transport fragment.
Empty work, partial final work, and inactive threads use the same theorem.

The checker also permits consecutive flat mapped loops.
Each loop retains its checked body and returns to the parent environment.
The continuation uses the same admission facts and initialization invariant.
The no-loop setting still rejects loops.
Nested loops and loop-carried results remain outside this fragment.

Shared schedule helpers can stop a loop at its saved following region.
They retain the parent bindings and exact memory at that boundary.
They do not execute the following region or prove an arbitrary loop rewrite.
This boundary permits a transformation to connect a complete-group loop to a scalar tail.

An iteration executor relates an existing reference loop body to actual machine transitions.
It must produce the next saved-loop control and preserve the declared memory relation.
The transformation must prove this relation.
The shared scheduler then derives owner selection, frontier updates, and the saved-region boundary.
The existing scalar body has a proved executor instance.
The vectorization pass must supply its grouped-body instance before acceptance.

An executor with memory equivalence permits different memory functions with identical allocation headers and byte cells.
It retains exact stored bits, including NaN payloads and signed zeros.
The shared scheduler transports actual thread execution between equivalent memories.
It compares the candidate with the original source body.
The exact-memory executor remains available.

A shifted owner maps a nonzero loop base to the shared frontier.
The mapping retains complete owner coverage and absence of duplicates.
Its initial frontier equals the loop base plus the physical owner.
Inactive threads return to the saved following region through the existing loop semantics.

Source-loop partition laws retain the original body callback.
They derive actual prefix and suffix execution at a selected integer boundary.
A complete four-iteration prefix uses four loop fuel units.
The body retains its original evaluator fuel and memory effects.
The decomposition rules expose successful original body executions, exact induction bindings, and intermediate memories.
They use the existing runtime loop outcome and do not require a kernel result theorem.

Sequential-loop ownership tracks actual controls through a pure prefix, each loop body, saved following regions, and the final return.
Each loop retains its own start, upper bound, body, and induction identifier.
The loops share a positive stride.
Successful primitive body steps must preserve existing bindings.
The rule retains parameter values and each active induction value as its start plus completed rounds times the stride.
It supplies control ownership and access origins; the pass must additionally establish memory independence and the complete candidate certificate.

The collective wrapper uses existing mapped admission to supply fixed views and local safety.
It retains ownership after every reachable collective transition.

A pass can also supply an internal body predicate for each loop.
The predicate describes the current body suffix and its actual runtime bindings.
The pass must prove initialization after a successful induction binding.
It must also prove preservation after each successful primitive instruction.
The shared rule retains the predicate through loop entry, body execution, yield, and return to the saved parent.

Its access-origin rule exposes the current loop, active index, instruction, bindings, and predicate.
The collective rule retains these facts through every reachable transition under existing mapped admission.
These predicates are internal proof obligations; they do not extend the caller contract.

The parallelization pass constructs this mapping:

```mlir
%tid = gpu.thread_id x
%bid = gpu.block_id x
%bdim = gpu.block_dim x
%gdim = gpu.grid_dim x
%block_start = arith.muli %bid, %bdim : index
%start = arith.addi %block_start, %tid : index
%stride = arith.muli %bdim, %gdim : index
scf.for %i = %start to %n step %stride {
  // Existing admitted scalar and memory body.
}
```

The launch checker supplies ranges for the first four values.
The arithmetic rules derive the start range and exact stride.
The mapped-loop checker proves complete execution for each accepted physical context.
A mapping pass must additionally prove iteration coverage, unique writes, collective legality, and refinement against the original source.

`checked_mapped_execution` binds evidence to the signature, body, contract, and shape.
The public text intake remains serial.
A registered pass can use this checked record for its generated candidate.
It must assemble the existing complete source-stage certificate before acceptance.

A vectorization pass can use consecutive loops for complete groups and a scalar tail.
Per-thread admission does not establish that grouping preserves the original source.
The pass must additionally prove coverage, independence, and complete observation refinement.

## Compact participants

A launch plan now stores a participant representation.
`ExplicitParticipants` retains an existing context list.
`CompleteLaunchParticipants` represents all physical threads in the plan's shape.
Its count and coordinate lookup use mathematical integers with binary executable representations.
They do not construct a thread list.

The shared proofs establish coordinate bounds, exact lookup, complete coverage, cardinality, and absence of duplicate contexts.
They also connect the descriptor to the existing explicit-context semantics.
Candidate identity and resource binding retain the descriptor and shape.
Public metadata gives participant counts as exact decimal strings.
The [complete-launch constructor](COMPLETE_LAUNCH_ADMISSION.md) derives the existing initialization certificate from checked shape and body premises.
Parallelization admission uses these shared proofs without participant enumeration.
The constructor supports three-dimensional launches under portable target contracts.
The current collective executor materializes contexts and execution states when it executes a complete launch.
Its execution cost still depends on the participant count.

## Compact buffers and initialization evidence

The formal byte source has three constructors:

| Constructor | Meaning |
| --- | --- |
| `TotalBytes capacity contents` | A bounded source of normalized bytes from a total function |
| `HoleBytes capacity` | Bytes with no initialization |
| `ConcatBytes first second` | Consecutive sources with retained initialization boundaries |

An allocation's size and cells come from the same source.
Its domain, base, permissions, and canonical virtual base retain their existing checks.
The structural initialization checker examines source boundaries rather than every represented byte.
A successful check proves actual initialized cells in the constructed allocation table.
No caller flag or external proof token establishes initialization.

The total-source constructor normalizes its values modulo 256.
The public converter accepts only byte values from 0 through 255.
Thus, its accepted native data preserves exact stored bytes.
Loads and stores retain integer bits and floating-point NaN payloads.

The evidence interface also permits other proved initialization checkers.
Each checker must prove its result against the exact caller allocation table.
The evidence-aware contract validator derives the existing `input_contract_valid` proposition.
The source, pass, and native acceptance relations keep their existing logical meaning.

## Public caller format

Each allocation specifies exactly one of `bytes` and `buffer`.
The existing dense `bytes` array retains its 1 MiB allocation limit.
A compact `buffer` can use the following forms:

```json
{"kind":"pattern","bytes":[1,0,0,0]}
{"kind":"holes"}
{"kind":"file","path":"/tmp/input.bin","offset":0}
{"kind":"segments","segments":[
  {"size":16,"buffer":{"kind":"pattern","bytes":[1,0,0,0]}},
  {"size":16,"buffer":{"kind":"holes"}}
]}
```

The allocation's `size` gives the total byte capacity.
A pattern repeats across that capacity.
Patterns must contain between one and 65,536 bytes.
Segment sizes must sum to the allocation size.
File ranges must contain the requested bytes.
The converter copies each file range into immutable native storage for the modeled invocation.

Compact sizes must fit the native integer representation and the existing target address checks.
The interface has no 1 MiB limit on compact allocation capacity.
Patterns and holes have compact storage.
Arbitrary binary files still need storage proportional to their data size.
The native launcher transfers data in chunks of at most 1 MiB.
It creates private file snapshots for consistent model and device input.

Use `compiler.validate_caller(caller)` to check caller conditions without execution.
Source intake still checks contract satisfiability and universal source admission separately.

## Observation windows and execution budgets

For allocations larger than 1 MiB, supply explicit observation windows:

```python
caller["windows"] = [
    {"identity": 0, "start": 0, "count": 16},
    {"identity": 1, "start": 0, "count": 16},
    {"identity": 1, "start": 6442450940, "count": 4},
]
observed = compiler.execute(caller)["windows"]
```

Each window must lie within its allocation.
Each count must be at most 65,536 bytes.
The combined counts must be at most 1 MiB.
Without windows, small allocations retain the existing complete observation format.
A window reports actual modeled cells at its requested offsets.
It does not establish native equality for unobserved bytes.

Admission stores a binary execution budget.
Its proved conversion gives the existing interpreter's sufficient natural-number budget.
Intake does not expand that conversion.
The public serial reference evaluator uses at most 100,000 fuel units for one execution attempt.
A completed attempt has proved correspondence with the complete source-stage outcome, including whole-memory framing.
An exhausted attempt returns no observation.

A large contract can therefore admit billions of possible iterations while a small actual input executes with bounded fuel.
Executing a full large serial workload still takes time proportional to its executed work.
Window selection bounds observation size, not instruction execution.
The later optimization workflow must account for reference execution costs separately from native kernel timing.

## Implementation map

| Module | Shared responsibility |
| --- | --- |
| [LaunchAdmission.v](../src/analyses/admission/LaunchAdmission.v) | GPU identity facts and overflow-safe index arithmetic |
| [IndexQuotientAdmission.v](../src/analyses/admission/IndexQuotientAdmission.v) | Positive constant divisors and checked nonpoison quotient ranges |
| [IndexRemainderAdmission.v](../src/analyses/admission/IndexRemainderAdmission.v) | Positive constant divisors and checked nonpoison remainder ranges |
| [IndexSequenceAdmission.v](../src/analyses/admission/IndexSequenceAdmission.v) | Bounded index facts and complete primitive-region execution |
| [MappedLoopAdmission.v](../src/analyses/admission/MappedLoopAdmission.v) | Variable lower bounds and complete mapped-loop execution |
| [MappedProgramAdmission.v](../src/analyses/admission/MappedProgramAdmission.v) | Whole per-thread regions with generated indices and consecutive flat loops |
| [MappedControlAdmission.v](../src/analyses/admission/MappedControlAdmission.v) | Admitted residual controls and saved loop continuations |
| [SerialIterationContinuation.v](../src/analyses/correspondence/SerialIterationContinuation.v) | Exact body execution with a saved following region |
| [CanonicalIterationContinuation.v](../src/analyses/correspondence/CanonicalIterationContinuation.v) | Collective schedules that stop at the saved region |
| [CanonicalIterationExecutor.v](../src/analyses/correspondence/CanonicalIterationExecutor.v) | Shared schedules with a proved iteration correspondence |
| [CanonicalIterationEquivalence.v](../src/analyses/correspondence/CanonicalIterationEquivalence.v) | Source-body transport and shared schedules with exact byte observations |
| [ShiftedIterationFrontier.v](../src/analyses/execution/ShiftedIterationFrontier.v) | Nonzero loop bases, complete owner coverage, and inactive boundaries |
| [RuntimeLoopPartition.v](../src/analyses/execution/RuntimeLoopPartition.v) | Exact source-loop prefixes and suffixes with the original body callback |
| [ScalarIterationDecomposition.v](../src/analyses/execution/ScalarIterationDecomposition.v) | Original scalar body outcomes, induction bindings, and intermediate memories from a successful runtime loop |
| [SequentialIterationControl.v](../src/analyses/execution/SequentialIterationControl.v) | Parameter bindings, active indices, and saved controls across consecutive flat loops |
| [SequentialIterationCollective.v](../src/analyses/collective/SequentialIterationCollective.v) | Sequential-loop ownership through existing mapped collective admission |
| [SequentialIterationProgress.v](../src/analyses/collective/SequentialIterationProgress.v) | Internal body predicates through actual sequential-loop controls and memory-access origins |
| [SequentialIterationCollectiveProgress.v](../src/analyses/collective/SequentialIterationCollectiveProgress.v) | Body predicates through reachable collective transitions under mapped admission |
| [CollectiveSourceRefinement.v](../src/framework/CollectiveSourceRefinement.v) | Complete stage refinement through actual runs and a common reference memory |
| [MappedSourceAdmission.v](../src/analyses/admission/MappedSourceAdmission.v) | Source-bound certificates and complete participant execution |
| [BinaryProgramAdmission.v](../src/analyses/admission/BinaryProgramAdmission.v) | Binary budgets with an exact bridge to the original checker |
| [CompactParticipants.v](../src/spec/machine/CompactParticipants.v) | Compact complete launches and explicit-context correspondence |
| [CompactMemory.v](../src/spec/machine/CompactMemory.v) | Compact byte sources and structural initialization |
| [InitializationEvidence.v](../src/analyses/base/InitializationEvidence.v) | Allocation-bound evidence and checked input contracts |
| [SourceApi.v](../src/framework/SourceApi.v) | Evidence-aware intake, complete execution outcomes, and bounded observations |
| [caller_buffers.py](../runtime/launch/caller_buffers.py) | Native chunk transfers and private binary snapshots |

## Validation and remaining work

Run the focused gates from the repository root:

```sh
make source-public-regression source-pass-regression
python3 -m unittest discover -s test/local
python3 ci/check_assumptions.py
```

The initial shared-support checkpoint closed all 2,654 audit declarations without global axioms.
The 72 numerical dependency sets remain unchanged.

That checkpoint passed all 30 new formal regressions.
They cover generated identities, arithmetic overflow, mapped bounds, actual inactive-thread execution, initialization holes, and large descriptors.
It also passed all 28 public API tests and 62 local tests.
Public tests cover 6 GiB allocation capacity, large admission budgets, exact bytes, binary files, and invalid windows.

Its 25 A100 comparisons passed.
Native comparisons retain exact initialized-byte checks for complete small observations.
Window comparisons report their restricted observation scope explicitly.

The sequential-loop and quotient extension passes ten and fifteen focused formal cases.
Its strict audit closes all 3,164 declarations with zero axioms.
The 72 numerical dependency sets remain unchanged.
The current public source API gate passes 33 tests, and 77 local tests pass.

The execution extension passes five actual sequential-control cases and ten template and schedule cases.
Its dependent build compiles 345 selected production targets.
Its strict audit closes all 3,381 declarations with zero axioms.
All 72 numerical dependency sets remain unchanged.
All 77 local tests pass with the selected execution sources.
The complete vectorization rewrite remains in progress.

The [parallelization pass](../src/forms/loop_parallelize/README.md) connects these rules to complete source certificates and public replay.
The [vectorization extension](VECTOR_TRANSPORT_MODEL.md) adds transport semantics and checked target capabilities.
Its grouped rewrite and source-refinement proofs remain in progress.
Parser, byte conversion, external compiler, launch wrapper, and device correspondence remain explicit premises.

## Workgroup scratch coverage by block

Compiler-owned workgroup scratch uses one allocation instance per declaration
and block. The checker constructs block identities from the grid volume. It
checks workgroup coverage with one representative owner per block. The shared
proof derives the existing coverage predicate for every physical thread.
Three-dimensional grid and block shapes use the same proof.

The finite-table check reads entry metadata and pair separation directly. The
generated reservation numbering supplies the proof that identities are
unique. The checker derives the existing `check_finite_memory = true` result.
This removes repeated lookup in the same allocation table during admission.
The typed layout, lifetime, permissions, separation, and alignment predicates
keep their existing definitions.

[OwnedScratchConstruction.v](../src/analyses/correspondence/OwnedScratchConstruction.v) contains
these constructors and proofs. The
[formal regression](../test/ir/OwnedRepresentativeCoverageRegression.v) checks
a three-dimensional launch with 192 threads and 12 block representatives.
The existing scratch regressions continue to check invalid declaration IDs,
layouts, capacities, and private storage.

These changes reduce compiler checking work. Actual modeled execution still
materializes its thread pool and scratch instances. That evaluator remains a
diagnostic tool with a cost that depends on the launch size.
