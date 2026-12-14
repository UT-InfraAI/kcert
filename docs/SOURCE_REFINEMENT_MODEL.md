# Source refinement: preserve the immutable program

The source MLIR defines the behavior that accepted transformations preserve.
Each pass returns a new admitted stage and a proof relating its complete observations to the preceding stage.
Composition retains a relation to the immutable original source.

This chapter explains the relation, the proof record, and the external boundary.
Read [admission](SOURCE_ADMISSION_MODEL.md) for source validity and completion.

## A complete source outcome

A modeled outcome starts from permitted caller arguments and memory.
It prepares the selected invocation, executes modeled transitions, reaches completion, and produces caller-visible memory.
The result includes allocation framing and retirement of owned scratch where applicable.

For increment, an outcome contains the changed active output and unchanged caller bytes elsewhere.
The model's byte-memory equivalence also accounts for equivalent memory representations.
A transformation can change scheduling and internal representation while preserving this observation.

[SourceRefinement.v](../src/spec/problem/SourceRefinement.v) defines `modeled_program`, `program_outcome`, and `program_refines`.
[Progress.v](../src/spec/machine/Progress.v) and the source-family interface establish completion of permitted maximal executions.

## The public guarantee

For an admitted original source `P`, caller contract `C`, and accepted candidate `Q`, the guarantee has this explanatory form:

```text
for every caller x satisfying C:
    P has a complete modeled execution
    Q has a complete modeled execution
    every permitted maximal modeled execution of Q completes
    its observation is related to a complete observation of P
```

[SourceGuarantee.v](../src/spec/contract/SourceGuarantee.v) states this guarantee using only the trusted specification.
`source_refines` is the exact form and `source_numerical_refines` the budgeted numerical form.
`launch_caller_contract` gives the caller condition and `source_outcome` a complete modeled run.
`source_stage_refines_spec` in [SourceLaunch.v](../src/framework/SourceLaunch.v) and `numerical_stage_refines_spec` in [NumericalSourcePass.v](../src/framework/NumericalSourcePass.v) prove that the compiler's checked stage guarantees are these statements.

The source-family and operational laws also connect canonical execution to permitted maximal execution behavior.
Target contracts supply the applicable machine and progress assumptions.
The relation applies to the entire contract domain.

A pass proof must preserve admission as well as observations.
Otherwise, a candidate that never completes could make a result-only implication vacuously true.
The common `source_step` record requires both properties.

## Observation policies

An observation policy states a domain and a relation between source and candidate memories.
Its laws establish reflexivity on defined observations, transitivity, stability under memory equivalence, and definedness of related observations.
These laws permit safe composition across multiple passes.

The current source-stage passes preserve exact modeled caller observations.
Integer sessions record `exact-integer-bytes/v1`.
Floating sessions record `exact-storage-bytes/v1` and use deterministic reference bits for modeled arithmetic.
Native arithmetic comparison has a separate descriptor described in the [FP32 guide](FP32_POINTWISE_GUIDE.md).

A tolerance relation needs explicit composition laws.
For example, a pairwise absolute-error bound of epsilon can become two epsilon after two transformations.
The common policy interface requires the relation's stated transitivity law.
Future approximate passes must select an appropriate policy or explicit error accounting.

## A source-step certificate

The actual dependent record appears in [SourcePass.v](../src/framework/SourcePass.v).
This simplified excerpt shows its responsibilities:

```coq
(* Pseudocode; target, selector, and contract parameters are omitted. *)
Record source_step current := {
  step_source : normalized_module;
  step_checked : checked_source_stage step_source;
  step_parameters : parameters current = parameters step_checked;
  step_refinement : source_stage_refines current step_checked
}.
```

`step_source` is the rewritten AST.
`step_checked` includes execution validity and its launch evidence.
`step_parameters` preserves the immutable caller signature.
`step_refinement` preserves complete observations under the same contract.

The optimizer supplies a pass request with a name, site, and data parameters.
The registered extension checks those data and constructs this record on acceptance.
Sealed candidate constructors keep those fields inside the proved implementation.

## Compose several transformations

Let `P0` be the admitted original source.
Operand exchange constructs `P1` with `P1` refining `P0`.
Parallelization constructs `P2` with `P2` refining `P1`.
Vectorization constructs `P3` with `P3` refining `P2`.

```text
immutable P0 ← P1 ← P2 ← P3
                     final candidate refines P0
```

The arrows describe behavior preservation toward the original reference.
`compose_source_step` combines parameter equality and transitive refinement.
The candidate carries its generation and cumulative original-source relation.
Applying another pass extends the same construction.

The compiler applies a shared theorem through the checked source-step constructor at each step.
The [pass catalogue](VERIFIED_PASSES.md) connects each registered pass to its proof package.

## Candidate completion and launch changes

A parallelization pass changes the launch from one thread to many threads.
It must show that the generated index computations are valid and that every source iteration has exactly one owner.
It must also establish independence, participant completeness, and collective progress for the new stage.

These obligations belong to the shared mapping pass and its reusable execution rules.
Launch parameters instantiate symbolic coverage and complete-launch constructors.
The constructor proves validity symbolically from launch dimensions and coordinate lookup.

Vectorization adds grouped loops, per-view alignment guards, and a scalar tail.
Its proof connects actual grouped execution to four source iterations and preserves all remaining bytes.
The target's vector transport contract supplies the applicable memory capability.

## External correspondence

The modeled guarantee connects checked internal programs.
The native pipeline requires these additional premises:

| Boundary | Required correspondence |
| --- | --- |
| MLIR parser and structural converter | Text represents the normalized module checked by the core |
| Emission and printer | Emitted text represents the accepted candidate |
| External compiler | The binary implements that emitted program under the selected numerical and ABI rules |
| ABI and allocation transport | Actual arguments and device bytes represent the admitted caller |
| Driver and device | Actual instruction, memory, synchronization, and progress behavior satisfy the target contract |
| Contraction printers (fast paths only) | Each kernel printed by a contraction printer implements its tile machine in `spec/machine/`: TF32 MMA, convolution, unguarded, packed, phase, split-TF32, ordered tiled GEMM and convolution, and Winograd. Staging, barriers, asynchronous copies, and the warp vote are inside this premise ([ordered tiled GEMM](ORDERED_TILE_GEMM.md), [TF32 contraction](TF32_MMA_CONTRACTION.md)). |
| Hardware arithmetic device premise | `ex2.approx.f32`, `rcp.approx.f32`, and `lg2.approx.f32` compute a hardware model `hw` with the documented properties (`a100_fp32_approx_instructions_conformance`, [guide](FP32_HW_APPROX_GUIDE.md#native-coupling)) |
| TF32 tensor-core instruction (TF32 paths only) | Each scalar result of `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32` satisfies the explicit premise `a100_mma_tf32_numerical_conformance`, and the instruction responds to every guarded input (`mma_tf32_native_responds`) ([envelope](A100_TF32_MMA_NUMERICAL_ENVELOPE.md)) |
| Visibility and progress | The device satisfies the A100 visibility instance and the physical progress contract |
| Value premises (guard-free kernels only) | Callers of an unguarded or packed kernel supply finite words below the declared magnitude. `validate-caller` checks this only for premised views of at most 524,288 words. |

Each refinement theorem states the premises that it uses.
`ci/check_assumptions.py` pins [SourceGuarantee.v](../src/spec/contract/SourceGuarantee.v) (`source_refines` and `source_numerical_refines`) against `docs/protected_manifest.json`.
The [trust boundary](TRUST_BOUNDARY.md) chapter lists every premise, its evidence, and the known gaps.
The native wrapper records finite comparison evidence for actual binaries and callers.

Build receipts bind exact program, tools, binary, resources, entry point, target, and launch.
Hash checks establish identity consistency.
They cannot establish semantic correspondence by themselves.

## Proof audits and finite checks

The strict audit checks listed results for closure without global axioms.
The numerical audit checks exact reviewed mathematical dependency sets.
Explicit theorem premises remain visible after either audit succeeds.
Read [numerical foundations](FLOATING_FOUNDATIONS.md) for that policy.

Formal regressions exercise checker definitions and shared proof interfaces.
Public API tests exercise extraction, normalization, request routing, replay, and rejection.
Native comparisons inspect complete small allocations or stated observation windows.
Performance measurements report a separate scope.

Each evidence layer answers a different question in the same workflow.
The [validation guide](REPRODUCTION_GUIDE.md) gives the commands and reporting requirements.
