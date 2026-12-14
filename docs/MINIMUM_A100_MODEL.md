# Minimum A100 model: scope and status

The initial conditional A100 integer and scalar FP16/FP32 model is implemented for its selected fragments.
It provides reusable machine contracts and legality laws.
The public source compiler exposes a smaller, explicitly checked intake and transformation subset.

This chapter records those two boundaries and remaining compiler work.
Use the [illustrated guide](A100_MODEL_GUIDE.md) for concrete examples.

## Three capability layers

| Layer | Purpose | Example |
| --- | --- | --- |
| Machine model | Define execution and target laws used in proofs | Byte memory, block barriers, floating arithmetic outcomes |
| Public source admission | Establish total execution for accepted source programs | Nested bounded serial loops and initialized rank-one loads |
| Registered passes | Produce admitted rewrites with complete source refinement | Flat grid-stride mapping, rectangular row mapping, and grouped width-four transport |

A machine capability can exist before its public intake rule or pass.
A nested source can be admitted while its requested transformation remains outside the registered pass fragments.
Check the [compiler reference](COMPILER_REFERENCE.md) for the exact currently callable subset.

## Implemented machine baseline

| Capability | Implemented model |
| --- | --- |
| Integer computation | Selected typed bitvector operations, explicit properties, and 64-bit index interpretation |
| Launch | Checked positive 3D dimensions, coordinate semantics, context validity, and complete participant representation |
| Byte memory | Little-endian typed storage, 64-bit address bounds, initialization, liveness, permissions, and framing |
| Mapping | Allocation identities and one canonical virtual mapping per allocation |
| Owned memory | Global, block-owned shared, and thread-owned private domains with checked reservations and retirement |
| Structured execution | Typed regions, saved continuations, bounded control, and per-thread transitions |
| Synchronization | Uniform full-block barriers with dynamic occurrences, wait states, releases, and publication |
| Ordering and visibility | Access events, causal relations, permitted read reconstruction, and target visibility premises |
| Progress | Operational ranks, complete source families, maximal completion, and stated fair paused progress |
| Resources | Declared storage, binary inspection data, launch checks, and loaded limits under the baseline policy |
| Floating representation | FP16/FP32 classification and exact bit transport |
| Floating arithmetic | Reference addition, multiplication, FMA, comparisons, conversions, and supported rounding modes |
| Floating target outcomes | Explicit permitted arithmetic result relations, including arithmetic NaN alternatives |
| Acceptance | Conditional assembly with compiler, ABI, memory, numerical, and device conformance premises |

The profile selects `sm_80` and versioned integer/scalar-floating fragments.
[A100 Baseline.v](../src/spec/profiles/a100_v0/Baseline.v) and [Minimum.v](../src/spec/profiles/a100_v0/Minimum.v) assemble profile contracts.
[Floating.v](../src/spec/profiles/a100_v0/Floating.v) supplies the scalar numerical instance.
Detailed theorem guides appear in [model references](MODEL_REFERENCE.md).

<a id="checked-initialization"></a>

## Current public compiler subset

Public source intake accepts sequences and nested bounded serial loops with empty yields or one typed scalar carry.
The kernel return has no values. See the [typed-loop guide](TYPED_LOOP_GUIDE.md).
It accepts selected integer/index scalars and static rank-one integer or FP32 memrefs.
FP32 computation includes positive zero, addition, multiplication, ordered less-or-equal comparison, and selection.
Addition and multiplication use nearest-even reference semantics with empty fast-math flags.

Shared admission establishes complete execution for every permitted caller.
The current facts require complete static initialization for readable views.
Symbolic bounds and binary budgets support larger admitted capacities without enumerating iterations.
Concrete execution probes have separate runtime budgets.

The registered `loop.parallelize` and `loop.vectorize` passes require flat elementwise bodies with direct induction-index accesses.
They use compact complete-launch participants and preserve the original caller domain.
The vector pass supplies per-view alignment fallback and a scalar tail.
The [rectangular mapping pass](../src/forms/loop_rectangular/README.md) accepts two independent loops with readonly row setup and a constant pitch.
It supplies shared initialization, ownership, independence, complete execution, and source refinement proofs.

## Capabilities awaiting compiler integration

| Capability | Missing shared compiler work |
| --- | --- |
| Carried SSA values | Result-carrying region certificates and checked invariants |
| Branches | Branch admission and joined facts |
| Initialization from earlier stores | Sound memory fact transfer and control composition |
| General layouts | Broader intake, descriptor analyses, and access proofs |
| Broader nested mappings | Admission, ownership, and refinement beyond the checked rectangular source form |
| Reductions | Dependency-preserving mapping and numerical refinement |
| Barriers and scratch | Source admission constructors, initialization, uniformity, and progress integration |
| FMA and conversions | Public operation admission and source-derived numerical observation coupling |
| Additional GPUs | Public profile selection, capability instances, adapters, and native evidence |

These extensions build on the completed baseline model.
Each must connect actual source or generated execution to its shared semantic interface.

## Features beyond the selected baseline

Atomics, interblock synchronization, alternate virtual mappings, and BF16 require further capability gates.
The general model also does not contain asynchronous copies, warp collectives, tensor instructions, or packed quantization.
Some fast paths use these features through separate tile machines and explicit device premises.
In those paths, staging, barriers, asynchronous copies, and votes are printer details outside the proved model ([trust boundary](TRUST_BOUNDARY.md)).
Their contracts must specify operand interpretation, execution effects, synchronization, numerical outcomes, and progress where applicable.
The [roadmap](COMPILER_REFERENCE.md) selects extensions through workload evidence.

## Acceptance and external obligations

Model completion establishes the selected internal laws and their conditional acceptance assembly.
Native correctness requires external parsing, conversion, printing, compiler, ABI, driver, and device correspondence.
Binary hashes and resource receipts bind identities and checked usage.
Finite comparisons test recorded actual executions.

The public arithmetic workflow still has a universal numerical coupling gap beyond deterministic modeled pass refinement.
The [floating architecture](FLOATING_POINT_ARCHITECTURE.md) states that obligation explicitly.
The [refinement chapter](SOURCE_REFINEMENT_MODEL.md) explains the end-to-end premise boundary.

## How to use the milestone

Use the model's capability contracts as premises for reusable transformations.
Use source admission to check each kernel's caller domain and execution validity.
Add passes in response to concrete optimization opportunities.
Validate shared additions across multiple source bodies and preserve audit policies.

The milestone supports a scoped campaign now.
Broader kernels enter through explicit shared extension requests with reusable proof interfaces.
