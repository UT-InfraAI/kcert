# Compiler and prover architecture

The compiler derives behavior from immutable source MLIR and applies registered, proved transformations.
Its architecture separates semantic interfaces, generic analyses, transformation packages, orchestration, and external tools.
CI enforces this separation, so proof work stays reusable across kernels and GPU profiles.

## The execution path

```text
source.mlir + contract.json + witness.json
                  |
        pinned parsing and conversion
                  |
          normalized source data
                  |
        decoded source + total admission
                  |
     registered passes + checked source steps
                  |
         candidate + exact emission + replay
                  |
          MLIR / LLVM / NVVM / ptxas
                  |
       binary + resource receipt + native checks
```

The checked core proves properties of decoded programs and target-bound execution.
External correspondence premises connect parser, printer, backend, ABI, driver, and device to that model.
The [refinement chapter](SOURCE_REFINEMENT_MODEL.md) describes those premises.
The [trust boundary](TRUST_BOUNDARY.md) chapter classifies each premise and check by its evidence.
[src/spec/contract/SourceGuarantee.v](../src/spec/contract/SourceGuarantee.v) states the guarantee every accepted stage satisfies.

## Layers

Each Rocq root is one layer, and a module may import only modules of its own or a lower rank.

| Rank | Layer | Responsibility |
| --- | --- | --- |
| 0 | `src/spec/` | Trusted semantics: IR, machine, target contracts, target profiles, caller contracts, numerical references, and the compiler guarantee |
| 1 | `src/analyses/` | Sound fact generation: admission, memory, execution, collective, readonly, correspondence and numerical analyses |
| 2 | `src/emit/` | Normalized source and contract printers |
| 3 | `src/framework/` | Pass interfaces: source stages and steps, refinement, owned-stage preparation, proposals, and the tracked and numerical execution catalogs |
| 4 | `src/domains/halfdot/` | Half-dot source focus, slot coupling and parallel worker proofs shared by half-dot passes |
| 5 | `src/forms/` | Concrete passes: rewrites, certifiers, tracked extensions and their correctness proofs |
| 6 | `src/core/` | Pass records, the strict pass catalog, owned-stage rules, stage composition, session binding and acceptance assembly |
| 7 | `src/numerics/` | Numerical output proofs, the parallel half-dot passes and the complete pass catalog |
| 8 | `src/extract/` | Extraction and the sealed public OCaml interface |
| 9 | `src/policies/` | Per-problem numerical policy packages (`Kcert.Policies`) |

`kcert/` and `runtime/` (Python API, intake, replay, build and launch adapters) sit above the extracted checker and outside the Rocq layers.

Directories match components.
`src/analyses/` has one directory per component and no module at its top level:
- `base/`, `affine/`, `memory/`, `execution/`, `prefix/` and `rewrite/` hold shared IR facts.
- `admission/`, `contextual/`, `readonly/` and `collective/` hold admission, contextual, readonly and collective reasoning.
- `correspondence/`, `mapping/`, `ordered/` and `scheduling/` relate source and candidate executions.
- `boolean/` and `publication/` hold owned publication and capacity proofs.
- `coalesce/`, `coarsen/`, `fusion/`, `tiling/`, `vector/`, `int4/` and `halfdot/` hold pass and domain analyses that lower layers still import.
- `numerics/` holds the analyses under the numerical policy.

An analysis used by only one pass lives in that pass's `src/forms/` package; one used only by half-dot code lives in `src/domains/halfdot/`.

Portable analysis and pass interfaces take capability parameters where machine behavior matters.
Concrete A100 profile imports belong in target assembly and tests.
Production proofs import no benchmark module; kernel data enters through decoded source and checked caller conditions.

## Enforced rules

`make check` builds the proofs and runs every policy check; `ci/run_all_ci.py` runs them with the regression suites.

| Check | Rule |
| --- | --- |
| [check_layers.py](../ci/check_layers.py) | A library module imports only its own or lower ranks from [layers.json](../ci/layers.json). The [allowlist](../ci/layer_allowlist.txt) is empty and may only shrink, so any upward import fails. |
| [check_admitted.py](../ci/check_admitted.py) | No `Admitted` or `admit` in any verified root. |
| [check_extraction.py](../ci/check_extraction.py) | Extraction directives appear only in `src/extract/Extraction.v` and match the approved allow-list. |
| [check_assumptions.py](../ci/check_assumptions.py), strict part | Every statement in `test/check_statement_assumptions.v` is closed under the global context. The audit file's digest is pinned in the numerical policy, so removing a statement needs a reviewed policy change. |
| [check_assumptions.py](../ci/check_assumptions.py), numerical part | Every declaration under the numerical roots (`src/spec/numerics`, `src/analyses/numerics`, `src/numerics/output`, `src/numerics/registry`) has its exact reviewed axiom set in [floating_foundation_policy.json](../ci/floating_foundation_policy.json). Those modules use no `Section`, `Context` or global assumption. |
| [check_protected_paths.py](../ci/check_protected_paths.py) | `src/spec/`, `ci/`, `src/emit/`, `src/extract/public/`, `runtime/launch/`, and `runtime/backend/` match the recorded [manifest](protected_manifest.json); `ci/core_snapshot.sha256` pins the core snapshot. |

Move modules with [scripts/rename_modules.py](../scripts/rename_modules.py).
It moves files, splits import statements to keep name resolution, and updates qualified names, audits, policies and documentation links.
Then rebuild, re-hash the strict audit, and regenerate the manifests.

## Source intake

The Python intake normalizes text through the pinned `mlir-opt` and converts its structure to normalized data.
The extracted decoder checks operation schemas, declarations, types, and source correspondence.
The contract interface derives its signature from the decoded function.
A checked witness establishes contract satisfiability.

[SourceAdmission.v](../src/analyses/admission/SourceAdmission.v) derives parameter facts and requests a region certificate.
[AdmissionRegistry.v](../src/analyses/admission/AdmissionRegistry.v) composes instruction rules and nested bounded-loop admission.
[ValueRegionAdmission.v](../src/analyses/admission/ValueRegionAdmission.v) supplies typed scalar carries through a shared defined-value invariant.
[src/framework/SourceAdmission.v](../src/framework/SourceAdmission.v) connects execution evidence to the selected source and caller domain.

The initial source stage owns a one-block, one-thread launch.
Mapping passes construct admitted launched stages, and numerical passes construct owned stages.
[SourceLaunch.v](../src/framework/SourceLaunch.v) provides the serial/launched stage interface and [OwnedStageRepresentation.v](../src/framework/OwnedStageRepresentation.v) adds owned stages.

## Passes

### The pass record

Every registered pass is one `kdsl_pass` record in [PassRecord.v](../src/core/PassRecord.v): a name, a version, a compiler stage and a rule.
The rule says how the pass acts on each stage constructor:
- `ExactPass exact owned` runs `exact`, a `source_extension`, on serial and launched source stages. The optional `owned` rule runs on owned stages.
- `TrackedPass tracked` supplies a complete tracked numerical extension.

Two lists hold all records:
- `kdsl_strict_passes` in [StrictPassCatalog.v](../src/core/StrictPassCatalog.v) lists the strict exact passes. It depends on no numerical axiom, so the strict workflow stays axiom-free.
- `kdsl_numerical_passes` in [PassCatalog.v](../src/numerics/registry/PassCatalog.v) lists the numerical exact pass and the tracked passes. `kdsl_passes` appends it to the strict list.

Every catalog is generated from these lists:
- The strict registry, its apply and replay functions, and their descriptions come from `kdsl_strict_passes`.
- The numerical source catalog comes from `exact_pass_extensions kdsl_passes`.
- The registered tracked catalog comes from `tracked_pass_extensions kdsl_passes`, with descriptions `map pass_entry kdsl_passes`.

Identity theorems close by `repeat constructor` and check that every record agrees with the name, version and stage its form declares.
The public OCaml interface selects one catalog per session at intake (strict, numerical source or tracked) and uses it for description, application and replay.

### Shared pass constructions

A pass package reuses these constructions instead of repeating their proofs:

| Construction | Use |
| --- | --- |
| `source_step` and `compose_source_step` in [SourcePass.v](../src/framework/SourcePass.v) | Exact steps on serial and launched stages, composed with the immutable original source |
| `mapped_preparation` and [MappedRefinement.v](../src/forms/loop_parallelize/MappedRefinement.v) | Elementwise mappings: launch facts, admitted stage, exact run and refinement proved once; a form adds its independence evidence and phase certificate |
| `with_owned_stage_rule` in [TrackedExecutionCatalog.v](../src/framework/TrackedExecutionCatalog.v) | Adds an owned-stage rule to an exact pass |
| `exact_step_extension` in [TrackedExecutionCatalog.v](../src/framework/TrackedExecutionCatalog.v) | A tracked pass made of exact owned steps, with refusal and history theorems proved once |
| `owned_rewrite_exact_step` in [OwnedExactStep.v](../src/framework/OwnedExactStep.v) | An exact step from a refined next owned stage with the same signature |
| `complete_launch_rewrite_owned_stage` in [OwnedLaunchRewrite.v](../src/framework/OwnedLaunchRewrite.v) | An owned stage from a complete-launch rewrite law |

Integer operand exchange reuses semantic commutation and serial admission.
Parallelization uses independence, grid-stride ownership, complete participants, and collective progress.
Vectorization uses grouped scalar execution, target transport laws, alignment fallback, and a scalar tail.
The [pass catalogue](VERIFIED_PASSES.md) links every implementation.
The [form authoring guide](FORM_AUTHORING_GUIDE.md) describes how to add a pass.

Serial passes use [checked caller-evidence transport](SERIAL_CALLER_EVIDENCE.md) after exact decoded signature equality.
They check candidate execution and target rules under the original caller schema.
A pass can reuse admission evidence when a semantic equality law permits transport.
Other rewrites construct admission through the shared checker or a dedicated reusable constructor.

## Analyses and facts

An analysis describes a subject, a proposed witness, a logical fact, and a sound checker.
The source API exposes effects, operand dependencies, entry ranges, initialized reads, and iteration independence.
Analysis results bind the candidate and query version.
A rewrite invalidates earlier bindings by default.

Pass implementations invoke the checks they require.
An optimizer uses public queries to inspect applicability and explain decisions.
Public query JSON supplies proposed fact data; sound checking establishes its meaning.

## Target capability contracts

The machine model represents execution rules through portable interfaces.
Profiles supply architecture data and capability laws.
A transformation can require vector transport, memory visibility, resource bounds, or synchronization laws through explicit premises.

For another GPU, implement the required profile instances and external adapter.
An integer operand theorem can remain unchanged when its scalar semantics agree.
A synchronization pass may need a different capability instance or a different implementation.
Public multi-profile selection and a second backend remain planned work.

## Proof work and kernel work

| Change | Expected location and evidence |
| --- | --- |
| New supported kernel | MLIR, contract, witness, caller tests, and optimization records under `bench/problems/` |
| New source instruction | Decoder, semantics or existing operation binding, admission rule, extraction, and tests |
| New control structure | Shared region admission rule and totality proof |
| New optimization | A `forms/` package with premise checking, candidate admission, complete refinement, and one `kdsl_pass` record |
| New GPU | Capability instances, resource policy, backend recipe, transport, and native evidence |

A kernel engineer can request a missing capability with source and expected transformed MLIR.
A compiler engineer implements a shared rule or pass applicable to that fragment.
The [campaign workflow](project/contributing.md) coordinates these roles without putting production proofs in workload packages.

## Extraction and identities

Extraction erases logical proof fields and retains executable checker definitions.
Naturals extract to OCaml integers with hand-written realizers for their arithmetic and comparisons.
Successor, addition, and multiplication fail at `max_int` rather than wrap, and the session reports the failure as a rejection.
Every completed run therefore computes the same naturals as unary extraction would.
The realizers are part of the trusted base, and [check_extraction.py](../ci/check_extraction.py) approves each one verbatim.
The hand-authored OCaml interface seals candidate constructors and validates request schemas.
The build identity hashes every Rocq root and the public interface sources.
The Python session additionally binds the executable bytes.

Each current request reconstructs admission and the recorded transformation schedule.
Persistent admitted-session caching is planned work.
Replay checks exact candidate and emission identity after reconstruction.

## Build and launch

The build adapter consumes accepted emitted bytes and records a pinned lowering recipe.
Binary inspection and loaded limits supply resource data to a checked target request.
The launch adapter reconstructs canonical device allocations, validates caller data, and transports arguments under the ABI.
Native observation comparison then inspects the declared bytes.

These operations preserve recorded identities through the external pipeline.
Their semantic connection to the model remains conditional on correspondence premises.
The [reproduction guide](REPRODUCTION_GUIDE.md) provides validation commands and evidence interpretation.

## Local rewrite composition

A local rewrite law must connect to the actual decoded program and complete GPU execution.
The [local rewrite guide](LOCAL_REWRITE_REUSE.md) describes the shared execution-budget law and complete-launch stage constructor.
Both fusion variants use the constructor.
Ordered tiling has a nested-body comparison law.
Its public consumer still needs a general prepared-prefix adapter for fused stages.
