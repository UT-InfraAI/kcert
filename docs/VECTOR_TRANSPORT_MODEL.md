# Vector transport and target contracts

Date: 2026-10-08.
Status: complete pass certificates compile and the public registry accepts checked vector candidates on `codex/vectorize-pass`.
Formal, public API, assumption-audit, and pinned backend lowering gates pass.
Native caller checks and loaded resource binding also pass.
The full-workload ReLU launch experiment is complete.

Use the [agent assignment](VECTOR_TRANSPORT_MODEL.md) for the implementation and validation requirements.
Use the [documentation style](DOCUMENTATION_STYLE.md) for technical terms.

The first code checkpoint supplies two shared proof modules.
[GroupedGridStride.v](../src/analyses/affine/GroupedGridStride.v) proves group coverage, unique ownership, bounds, tails, and alignment arithmetic.
[LaneReordering.v](../src/spec/machine/LaneReordering.v) proves reference-memory equivalence while preserving each logical lane's operation order.
These foundations do not yet construct an admitted vector candidate.

The second checkpoint adds shared vector transport and target capability definitions.
[VectorTransport.v](../src/spec/machine/VectorTransport.v) connects four scalar accesses to consecutive element bytes and permitted lane orders.
[Vector.v](../src/spec/target/Vector.v) defines checked transport capabilities and actual-address alignment guards.
The initial [A100 instance](../src/spec/profiles/a100_v0/Vector.v) selected four 32-bit global-memory lanes with 16-byte alignment.
It now also supports the approved [eight-lane FP16 packet](FP16_PACKET_TRANSPORT.md).
These definitions remain separate from public pass registration and selected target assembly.

The third checkpoint adds a generated typed transport node with an exact scalar expansion.
[NormalizedVector.v](../src/spec/ir/NormalizedVector.v) checks element types, fixed lane offsets, and the native alignment guard.
[VectorViewLayout.v](../src/forms/loop_vectorize/VectorViewLayout.v) derives offset zero and stride one from admitted identity views.
The [printer](../src/emit/NormalizedPrinter.v) selects checked target capabilities before it emits guarded vector transport.
The public source API uses this target selection.

The third checkpoint passes 29 typed transport and emission examples.
Exact integer and FP32 copy fixtures parse and roundtrip through the pinned MLIR verifier.
They produce `ld.global.v4.b32`, `st.global.v4.b32`, `LDG.E.128`, and `STG.E.128`.
The native fixture checker records the exact emitted text and assembly hashes.
These fixtures do not establish admission for a grouped kernel or a public vectorization pass.

The fourth checkpoint adds shared grouping support.
[IndexQuotientAdmission.v](../src/analyses/admission/IndexQuotientAdmission.v) checks positive constant divisors.
[IndexSequenceAdmission.v](../src/analyses/admission/IndexSequenceAdmission.v) retains bounded index facts inside loop bodies.
Mapped admission now accepts consecutive flat loops.
[VectorScalarRenaming.v](../src/analyses/vector/VectorScalarRenaming.v) preserves actual scalar execution with fresh lane names.
[VectorGroupIndices.v](../src/analyses/vector/VectorGroupIndices.v) proves the six generated arithmetic operations produce exact lane indices.
[VectorNormalizedCorrespondence.v](../src/forms/loop_vectorize/VectorNormalizedCorrespondence.v) connects these operations to successful normalized decoding.
[VectorLaneProjection.v](../src/analyses/vector/VectorLaneProjection.v) preserves other lane values and equal memory-index aliases.
[CanonicalIterationContinuation.v](../src/analyses/correspondence/CanonicalIterationContinuation.v) stops an actual collective schedule at its saved following region.
These helpers supply partial execution and admission rules for the complete transformation proof.

The execution extension uses the existing thread-step and collective-trace semantics.
Each logical lane retains its original body and runtime environment in proof data.
Different lanes can have the same physical context.
The pass must derive absence of conflicting accesses from checked source footprints and the caller contract.
The proof data does not construct a second interpreter or an admitted launch with duplicate owners.

The execution modules separate these responsibilities:

| Modules | Responsibility |
| --- | --- |
| [VectorLanePlan.v](../src/analyses/vector/VectorLanePlan.v), [VectorLaneInverse.v](../src/analyses/vector/VectorLaneInverse.v) | Preserve original scalar execution through fresh lane identifiers |
| [VectorLaneOrigins.v](../src/forms/loop_vectorize/VectorLaneOrigins.v) | Derive access independence from checked source footprints and caller conditions |
| [VectorLaneSchedule.v](../src/analyses/vector/VectorLaneSchedule.v), [VectorScheduleCounts.v](../src/forms/loop_vectorize/VectorScheduleCounts.v), [VectorOperationPlan.v](../src/analyses/vector/VectorOperationPlan.v) | Connect iteration order to operation order through independent step exchanges |
| [VectorLaneEmbedding.v](../src/analyses/vector/VectorLaneEmbedding.v), [VectorLaneReference.v](../src/analyses/vector/VectorLaneReference.v) | Connect logical lane plans to actual machine traces and original body execution |
| [VectorMacroProjection.v](../src/analyses/vector/VectorMacroProjection.v), [VectorIndexAliases.v](../src/analyses/vector/VectorIndexAliases.v) | Preserve lane values through generated index arithmetic and equal index aliases |
| [VectorExpandedLanePlan.v](../src/analyses/vector/VectorExpandedLanePlan.v), [VectorTemplateCheck.v](../src/forms/loop_vectorize/VectorTemplateCheck.v) | Check the actual decoded expansion against the original scalar instructions |
| [VectorGroupCorrespondence.v](../src/forms/loop_vectorize/VectorGroupCorrespondence.v) | Compare actual expanded-group execution with four complete original iterations |
| [VectorAccessCorrespondence.v](../src/forms/loop_vectorize/VectorAccessCorrespondence.v), [VectorGroupProgress.v](../src/forms/loop_vectorize/VectorGroupProgress.v) | Retain original access events through partial macro prefixes and renamed scalar steps |
| [VectorGroupInitialization.v](../src/forms/loop_vectorize/VectorGroupInitialization.v), [VectorGroupHeader.v](../src/forms/loop_vectorize/VectorGroupHeader.v), [VectorFullGroup.v](../src/forms/loop_vectorize/VectorFullGroup.v) | Establish original lane bindings from actual generated group arithmetic |
| [VectorGroupIndependence.v](../src/forms/loop_vectorize/VectorGroupIndependence.v), [VectorCandidateOrigins.v](../src/forms/loop_vectorize/VectorCandidateOrigins.v) | Derive independent lane and participant accesses from the checked original source |

These modules support one transformation proof for the admitted source fragment.
They do not use a ReLU result theorem.
The complete pass certificates combine these rules with actual execution, universal admission, and source-stage refinement.

An iteration executor connects a reference body to actual machine transitions at a saved loop boundary.
Memory equivalence preserves exact allocation headers and byte cells after independent store exchanges.
The shared scheduler retains this relation through every source iteration.
Shifted owners connect the scalar tail to the same scheduler.
Source-loop partition laws retain the original body callback when they derive complete groups and the remaining suffix.
The grouped pass must prove its executor instance and complete source-stage certificate before registration.

[CanonicalIterationParent.v](../src/analyses/correspondence/CanonicalIterationParent.v) also retains checked saved-parent bindings and a memory predicate through the schedule.
The saved-parent predicate can depend on the physical context.
This permits generated owner indices to differ between threads while shared source dependencies remain equal.
The memory predicate retains the original allocation headers for independence checks after stores.

The pass must derive these predicates from the actual generated prefix, source checks, and caller allocation table.
They are internal proof conditions.
They do not add caller restrictions or require a kernel-specific result theorem.

The [source-stage bridge](../src/framework/CollectiveSourceRefinement.v) compares two admitted launches through a common reference memory.
Both launches must have actual complete execution witnesses.
Existing candidate confluence then covers every complete candidate schedule.
The bridge does not establish missing admission or execution correspondence.

The first checkpoint passed 11 formal arithmetic examples and 77 local tests.
The second checkpoint passes 12 vector transport and capability examples.
The execution-extension strict audit closes all 3,381 entries with zero axioms.
The 72 numerical dependency sets retain the existing foundation policy.
Existing scalar, source-pass, and public source API regression gates pass.
The public source API gate runs 33 tests.
The fourth checkpoint passes ten sequential-loop cases and fifteen quotient cases.
These checkpoint gates precede the complete public pass integration.

The execution extension passes five actual sequential-control cases and ten template and schedule cases.
Its dependent build compiles 345 selected production targets.
All 77 local tests pass in a clean tree with the selected execution sources.
The checkpoint recorded selected source and audit hashes in `outputs/vectorize-pass/proofs/execution-summary.json`.
That record is local generated output.
The [group execution regression](../test/problem/VectorGroupExecutionRegression.v) gives checked implementation examples.
That checkpoint excludes the later complete pass certificates described below.

## Complete pass certificate

[VectorRuntimeGroup.v](../src/forms/loop_vectorize/VectorRuntimeGroup.v) constructs actual expanded-group execution from four successful original iterations.
[VectorTwoLoopExecution.v](../src/forms/loop_vectorize/VectorTwoLoopExecution.v) composes group execution, shifted scalar-tail entry, and final returns.
Both use the existing scalar interpreter, thread steps, and collective traces.

The pass derives saved-parent bindings from the actual generated prefix.
It retains original allocation headers through every iteration.
The checked source footprints and caller conditions establish independence after each store.

[Admission.v](../src/forms/loop_vectorize/Admission.v) constructs collective admission for every original valid caller.
[Execution.v](../src/forms/loop_vectorize/Execution.v) constructs a complete actual candidate schedule with byte-equivalent reference memory.
[OriginalExecution.v](../src/forms/loop_vectorize/OriginalExecution.v) connects the current mapped source to the same checked scalar reference.
[Refinement.v](../src/forms/loop_vectorize/Refinement.v) uses candidate confluence to establish complete source-stage observation refinement.
[Extension.v](../src/forms/loop_vectorize/Extension.v) returns the resulting checked source step.
All five modules compile.

These proofs apply to the supported source fragment.
They preserve the source signature, caller contract, launch plan, allocation headers, and caller-visible bytes.
The kernel supplies MLIR and caller data through the existing interface.
It requires no additional production result theorem.

The [pass guide](../src/forms/loop_vectorize/README.md) records the exact supported structures and request schema.
The [experiment decisions](../bench/problems/kernelbench_relu/optimizations/vectorize/DECISIONS.md) separate launch selection from vectorization.
The coherent source, pass, and public API gate passes in 217.14 seconds.
Four new vector API methods pass on integer increment and FP32 ReLU.
The existing 33 source API methods also pass.
The complete strict and numerical audit passes in 383.75 seconds.
It closes 3,550 strict entries without global axioms and retains all 72 exact numerical dependency sets.

All 77 local tests pass in a clean selected tree.
The native correctness runner stopped at preflight because both A100 GPUs had other active compute processes.
It launched no candidate and measured no performance.

An offline public replay and lowering check passes in 11.01 seconds.
Accepted increment and ReLU candidates produce actual 128-bit loads and stores in PTX and SASS.
The check retains exact source, replay, emitted MLIR, backend receipts, and artifact hashes.
It creates no CUDA context and launches no kernel.

After the GPUs became free, the intact native caller runner passed in 68.72 seconds.
It checked 66 integer increment cases and 72 FP32 ReLU cases.
Both sources used six independent actual pointer-residue pairs, including scalar fallback and aligned transport.
Complete input, output, inactive, tail, and external guard bytes matched the original modeled source.
Loaded resource binding and exact wide PTX/SASS instructions also passed.

The [full-workload ReLU experiment](../bench/problems/kernelbench_relu/optimizations/vectorize/REPORT.md) then tests four feedback-selected launches.
It selects `393216 x 1024`, with one complete group per thread.
The final event and synchronized host medians are 7.597056 ms and 7.603041 ms across 80 samples.
The scalar compiler event median is 8.279040 ms.
Independent CUDA at the same launch takes 7.604224 ms.

Complete full-size comparisons pass for all measured operations.
Both selected vector candidates and the scalar control also pass complete checks with 37 inactive elements.
Their output checks include all 180 inactive and tail bytes.
The original source, contract, numerical policy, and compiler executable remain unchanged during optimization.
No new kernel proof module is required.
Compiler and device correspondence remain explicit external premises.

## Shared machine semantics

The shared machine semantics define vector values and their memory effects.
A lane is one element of a vector.
The first extension has four lanes of 32-bit integer or FP32 storage.
Its lane values retain the original storage bits.
Floating-point computation continues to use the existing scalar operations for each lane.

The device model specifies instruction behavior.
The compiler pass specifies the program rewrite and its refinement proof.
Source MLIR supplies element types and access structure.
Shared checks establish the applicable bounds, dependencies, and caller conditions.

The memory definition specifies these properties:

- The element storage kind and number of lanes.
- The byte order within each element and the lane order in memory.
- The bytes read or written by each lane.
- The permitted access orders and their scalar event correspondence.
- The conditions for bounds, permissions, initialization, and framing.

The reference expansion can use lane order zero through three.
The hardware contract must permit all documented access orders.
A proof must connect those orders to the reference observation.
Do not assume that one vector instruction supplies an indivisible 16-byte memory transition.

The [PTX 8.3 memory model](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#memory-operations-on-vector-data-types) specifies scalar element accesses in an unspecified order.
The [PTX address rules](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#addresses-as-operands) require alignment to the total access size.
For `ld.v4.b32`, that size is 16 bytes.

## Per-GPU capability

A target contract specifies which vector operations its selected profile supports.
The contract supplies the applicable laws over the shared semantics.
A capability flag alone does not establish correctness.

The initial A100 extension must specify these conditions:

| Condition | Initial selection |
| --- | --- |
| Element storage | 32-bit integer or FP32 bits |
| Lane count | Four |
| Memory space | Selected contiguous global-memory fragment |
| Native access alignment | 16 bytes for a complete four-lane access |
| Byte layout | A100 little-endian element bytes at consecutive lane addresses |
| Access order | Permitted scalar lane orders from the PTX memory model |
| Atomicity | No new 128-bit atomic guarantee |
| Mapping | Existing canonical allocation mappings |

Another GPU can select an available shared transport with its own alignment contract.
Future extensions can add other widths, memory spaces, or ordering contracts.
The compiler must check that contract before it selects the native transport.
The shared transformation proof must state its required target conditions explicitly.
An unavailable capability must cause a checked rejection or an applicable scalar lowering.

## Compiler transformation

The compiler pass groups four consecutive source iterations.
For group index `g`, the source indices are `4*g`, `4*g+1`, `4*g+2`, and `4*g+3`.
Launch selection remains separate from this grouping.

The pass must prove these properties:

- Every active source index has exactly one owner.
- Complete groups and the scalar tail have disjoint indices.
- Generated indices and loop steps stay within the selected index representation.
- Reordering operations across lanes preserves dependencies and memory observations.
- Every accepted caller has safe execution, initialized reads, progress, and framing.
- The candidate refines the original source under the unchanged observation and numerical policies.

These are shared transformation and checker proofs.
ReLU and another supported source must use the same production pass.
The kernel supplies its source MLIR and caller contract.
The compiler derives applicable bounds, types, footprints, and independence facts through shared checks.

## Alignment guard and scalar fallback

The current ReLU caller contract requires four-byte alignment.
It does not require 16-byte alignment.
The transformation must preserve every caller admitted by that contract.

Check the actual native view address before a vector access.
Use the vector path only when its alignment and bounds conditions hold.
Use the scalar fallback for other valid callers.
Handle incomplete groups with scalar accesses.
Do not strengthen the caller contract from one measured allocation address.

The modeled allocation base and the native virtual base are different values.
The existing mapping checks preserve scalar alignment through eight bytes.
They do not establish 16-byte alignment of every native vector address.
The guard must use the actual pointer or a proved native-address relation.

## Semantic expansion and native correspondence

The selected implementation route uses an explicit normalized vector-group declaration with a checked scalar expansion.
The expansion retains the existing scalar floating-point and byte-memory semantics.
It requires closed correspondence proofs for lane values, byte effects, permitted orders, and the actual grouped rewrite.

The printer expansion uses standard MLIR vector transport with an alignment guard and scalar fallback.
The initial emitter accepts 64-bit native pointers and one-dimensional identity global views.
It supports four-lane integer and FP32 transport.
It does not change scalar arithmetic or accept arbitrary vector operations at source intake.

The first native attempt reduced the vector load to four scalar loads.
The repaired load returns one vector from `scf.if` and extracts scalar lane values after the merge.
This form retains wide transport without a volatile flag or a numerical policy change.
The failed attempt remains in the saved native evidence.

The existing external printer, lowering, ABI, driver, and hardware correspondence obligations remain explicit.
The pass proof does not establish the complete correctness of MLIR or the downstream compiler.
Do not replace a missing internal transformation proof with a new external premise.

Native validation must build the exact emitted candidate and verify its replay and binary receipt.
Test aligned pointers and valid pointers with different residues modulo 16.
Check zero length, short lengths, scalar tails, exact FP32 bits, complete input preservation, and inactive output bytes.
Inspect PTX and SASS for actual wide memory instructions.
Record performance only after correctness and resource checks pass.

## FP16 packet checkpoint

[FP16 packet transport](FP16_PACKET_TRANSPORT.md) adds the approved eight-lane FP16 shape to the checked A100 table.
Its shared proofs cover byte encoding, actual typed loads, carrier assembly, framing, and address guards.
The typed expansion and guarded prototype emitter pass 384 exact A100 comparisons with wide and scalar branches.
The prototype remains outside the public source registry.
The public `memory.fp16.pack` consumer now accepts canonical adjacent serial groups.
It carries total serial admission, source refinement, and fresh replay through the common source-step checker.
[The pass guide](../src/forms/fp16_packet/README.md) gives the exact source pattern and native evidence.
AWQ still needs shared sequence scheduling, index normalization, mapped packet composition, and new measurements.
