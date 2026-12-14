# Compiler contract and guarantees

This document defines the current source compiler's public obligations.
The [API reference](COMPILER_REFERENCE.md) lists callable operations and current limits.
The [roadmap](COMPILER_REFERENCE.md) records proposed extensions separately.

## Immutable problem

A compiler session binds source text, normalized source, selected kernel, caller contract, witness, target, and compiler build.
Its problem identity also binds normalization tools, numerical metadata, native observation descriptor, and admission capabilities.
The source remains the behavioral reference throughout the session.

| Component | Meaning |
| --- | --- |
| Source | Exact program whose complete modeled observations must be preserved |
| Contract | Permitted caller arguments and initial memory conditions |
| Witness | One accepted caller establishing contract satisfiability |
| Target | Architecture capabilities, profile, device label, ABI, and backend recipe |
| Admission guarantee | `total-contract-domain/v1` |
| Modeled observation | Exact caller-visible byte behavior under the selected modeled semantics |
| Native observation | Source-derived finite comparison descriptor, including supported arithmetic NaN handling |

A changed component requires a fresh session and identity.
The Python adapter checks immutable bindings before each request.
The sealed checker reconstructs the source and schedule from bound request data.

## Source guarantee

Successful intake establishes complete modeled execution for every permitted caller.
The certificate includes source safety, progress, memory framing, target validity, and observation definedness at the applicable interface.
Contract satisfiability follows from the checked witness.

Supported source programs use shared instruction and compositional region admission.
Their kernel packages supply source and caller data.
[Source admission](SOURCE_ADMISSION_MODEL.md) defines the construction and extension points.

## Transformation guarantee

Each accepted pass supplies these properties:

1. Its rewrite is the actual new normalized program.
2. The new stage has valid execution evidence and launch evidence.
3. Its parameter signature equals the preceding stage's signature.
4. Complete modeled observations refine the preceding stage under the immutable caller contract.

The common application engine composes these properties with the original-source relation.
Every accepted candidate therefore retains its behavioral reference and input domain.
Pass-specific checked premises control applicability.

For example, flat parallelization requires independent iterations and a legal launch.
Vectorization requires the supported mapped body, grouped transport conditions, and complete tail handling.
Operand exchange requires the selected checked integer operation properties.

## Request and replay guarantee

Pass requests bind the current candidate identity, generation, name, version, stage, site, and parameters.
Analysis queries bind the current candidate and requested fact.
Stale or unsupported requests return rejection or an unproved result.
A rejected Python pass application preserves its current description and schedule.

Replay reconstructs source admission and all registered transformations.
It checks the exact resulting candidate and emission identities against the receipt.
The record also binds the compiler executable and normalization tools.
Replay across a changed build requires a new record.

## Native artifact guarantee

The build adapter consumes exact accepted emission and replay metadata.
Its receipt binds lowering recipe, tool hashes, intermediate files, binary bytes, ABI, target, launch, and resource inspection.
Loaded function limits undergo a separate target check.
The launch wrapper validates concrete caller transport and device identity before execution.

Native acceptance depends on external correspondence for parser, converter, printer, compiler, ABI, driver, and device.
Finite native comparisons report the callers and bytes they inspect.
Complete small-allocation checks and bounded-window checks have different comparison coverage.
Read [refinement](SOURCE_REFINEMENT_MODEL.md#external-correspondence) for the full premise table.
Read the [trust boundary](TRUST_BOUNDARY.md) for the evidence behind each premise and the known gaps.

## Floating-point policy

The model retains actual bits through floating loads and stores.
Public FP16/FP32 addition and multiplication use deterministic nearest-even reference results and empty fast-math flags.
Current pass composition preserves those modeled results exactly.
Source sessions can select a compiled numerical profile. The compiler binds its
canonical name and source-derived output scope to replay and native receipts.
The candidate records its proved error contribution separately. Existing exact
passes have zero contribution under each supported policy. The
[AWQ numerical guide](AWQ_GEMV_NUMERICAL_CONTRACT.md#select-a-policy-in-the-compiler)
shows profile selection and replay.

The supported native arithmetic comparator permits alternative NaN encodings in active arithmetic output cells.
Non-NaN outputs, signed zeros, input bytes, inactive output, and tails retain exact requirements.
Unsupported arithmetic observation structures receive a rejecting native descriptor.
Automatic universal numerical source coupling remains a compiler extension.

The [FP32 tutorial](FP32_POINTWISE_GUIDE.md) gives examples and the precise current boundary.
The [floating architecture](FLOATING_POINT_ARCHITECTURE.md) explains the separate policy layers.

## Extension contract

An admission rule supplies a semantic certificate through the common interface.
An analysis supplies a logical fact through a sound checker.
A pass supplies a checked source-step record.
A target profile supplies portable capability contracts and their laws.

These implementations enter build-time registries through reviewed source changes and proof checking.
Runtime metadata can select built capabilities and propose checked parameters.
The [extension guide](project/contributing.md) describes integration and validation.

## Planned guarantees

Conditional refinement could provide completion and observation preservation on the immutable source's defined input domain.
It requires separate source-domain and composition proofs.
The public API currently offers total admission only.

Approximate numerical passes require observation policies with explicit composition laws or error accounting.
Additional GPU profiles require capability instances, backend recipes, resource checks, and native evidence.
The roadmap gives completion criteria for each extension.
