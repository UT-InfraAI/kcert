# Trust boundary

A verified compiler is only as strong as the parts that it does not verify.
This page lists the parts of a KCert result that Rocq proves, the parts that scripts check, and the parts that you must trust.
It also lists the known gaps.

## Evidence kinds

| Kind | Meaning |
| --- | --- |
| **Proved** | A Rocq theorem. Its premises remain part of its statement. |
| **Checked by CI** | A script in `ci/` examines the result. The merge gate runs it before a merge. |
| **Checked on data** | Python or native code examines a finite set of recorded inputs or outputs. |
| **Assumed** | A premise, hypothesis or correspondence that no proof or check establishes. |

## The guarantee

For each kernel, you supply three things:

- the **source**: the exact MLIR program whose behavior must be preserved;
- the **contract**: the arguments and initial memory that callers are permitted to supply;
- the **witness**: one caller that satisfies the contract, so the contract is not empty.

The compiler then gives these guarantees.

1. **Admission.** For every caller that the contract permits, the source has a complete modeled execution. This covers memory safety, progress, memory framing, target validity and defined observations.
2. **Transformation.** Each accepted pass produces a new program that refines the previous stage, for every permitted caller, with complete runs. The guarantees compose, so the final candidate refines the original source.
3. **Numerics.** Each output slot is equal to the source word (or NaN-class equal), or within a stated budget of it. All other memory is unchanged.
4. **Replay.** A replay record rebuilds the candidate from the source and the list of applied passes. It checks the exact candidate and emission identities.
5. **Native build.** A build receipt binds the emitted text, the tool hashes, the intermediate files, the binary bytes, the ABI, the target and the launch.

The main theorems are `source_refines` and `source_numerical_refines` in [SourceGuarantee.v](https://github.com/ut-infraai/kcert/blob/main/src/spec/contract/SourceGuarantee.v).

## What Rocq proves

| Result | Statement |
| --- | --- |
| Source-stage refinement | Each accepted stage refines the previous stage for every caller in the contract, with complete runs. |
| Numerical refinement | Each output slot is NaN-class equal to the source, or within a stated budget. Other memory is framed. |
| Stage completion | A complete run exists, and every maximal finite execution is equivalent to it. |
| Caller checks | The input-contract, value-premise, launch and resource checkers are sound. |
| IEEE FP32 semantics | Add, multiply, FMA, subtract, divide, square root, conversions and comparisons are bit-exact. Subnormals are kept. FMA occurs only where the source writes `math.fma`. |
| Declared software functions | The declared FP32 exp, erf, log and division profiles are fixed graphs of strict operations with proved accuracy bounds. |
| Tensor-core chains | Chains of MMA steps compose per-step envelopes into a stage budget. |

### Axioms

The development declares no axioms of its own.
The strict audit checks `20,970` listed statements (`20,960` statement + `10` division theorems) under the global context, and `ci/check_assumptions.py` pins the SHA-256 hash of `src/spec/contract/SourceGuarantee.v` (`source_refines` and `source_numerical_refines`).
Numerical results use at most four standard axioms from the Rocq real numbers and Flocq (see [numerical correctness](numerics.md#mathematical-foundations)).
They do not assert anything about kernels, compilers or devices.

## Hardware hypotheses

Theorems state device behavior as named **hypotheses**, never as axioms.
A theorem that needs a hypothesis has it in its statement, so you can see exactly what it depends on.
Each hypothesis has a general form and one named instance per target profile.

| Hypothesis | Claim | Evidence |
| --- | --- | --- |
| FP32 approximate instructions (A100, H100) | `ex2.approx`, `rcp.approx` and `lg2.approx` results are in declared sets, and the device is deterministic. | Exhaustive sweeps of all 2^32 inputs on each device, with no violations. |
| TF32 `mma.sync` envelope (A100, H100) | Each scalar result of `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32` is finite and within the stated envelope, for zero-or-normal operands. | A100: 530,304 outputs, largest error 32.4% of the budget. H100: 2,371,328 zero-or-normal outputs, no violations. |
| TF32 `mma.sync` operand bits (A100) | The instruction reads only bits [31:13] of each operand register. | About 3.4 × 10^10 outputs over four word families, bitwise equal, with a negative control. |
| TF32 `mma.sync` responds | The instruction returns for every guarded input. | Native execution. |
| Hopper TF32 `wgmma` envelope | Each scalar result of `wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32` with zero-or-normal operands is within the stated envelope. | Derived from the PTX ISA text. Validated on an H100: 107,176,960 outputs, no violations, largest error 10.5% of the budget. |

The CI script `ci/hardware_axioms.py` tracks where each hypothesis appears.

!!! warning "Subnormal TF32 operands"
    On A100 and H100, a TF32 dot in which a subnormal A or B operand multiplies a large partner can exceed the envelope.
    For example, on the A100, 113 of 32,768 such outputs needed up to 213 allowances instead of 10.
    The premises therefore exclude subnormal operands.
    Guarded kernels test for them in the kernel. Guard-free kernels require them to be absent as a caller precondition.

Two further premises are not instruction envelopes: the target's **visibility** laws (how memory writes become visible to other threads) and its **physical progress** contract.

!!! note "A capability is not evidence"
    A target profile declares capabilities, for example TF32 `mma.sync` or `dp4a`.
    The printers use them to select instruction families.
    A capability is a selection gate. It is not evidence that a device implements the instruction correctly.

## The machine models

The general GPU model has byte memory, interleaved threads, uniform full-block barriers and data-race-free visibility.
It does not model atomics, synchronization between blocks or alternate virtual memory mappings.

The fast contraction kernels (TF32 MMA, `wgmma`, split-TF32, ordered tiled GEMM and convolution, Winograd) use separate **tile machines** paired with proved synchronization protocols (`EpochMachine` / `AsyncProtocolChecker` for `cp.async`, TMA, mbarriers, and `wgmma`; `SyncDoubleBuffer` for synchronous SMEM barriers; `WarpProgram` / `NestedWarpProgram` for warp shuffles; `GridBarrierProtocol` for persistent grid barriers).
Each tile machine has one action per tile or per thread publication.
The TF32 machines model the PTX fragment layout.
The `wgmma` machine also models the shared-memory descriptors and the addresses that each instruction reads.

Every emission path carries a verified assurance label (`general`, `proved`, `proved+occupancy-hint`, or `async-sync-proved`); `Session` refuses any emission outside those verified labels.
For `async-sync-proved` composites, Rocq proves that every schedule of the synchronization/staging protocol is race-free and settled on the epoch machine; the correspondence to real device execution (`ptx_epoch_bridge`, launch preconditions P1–P6) and the scalar/address arithmetic inside those composites remain part of the trusted printer boundary.

## Outside the proofs

These components are trusted.
The table shows how each is checked.

| Component | What is trusted | How it is checked | Risk |
| --- | --- | --- | --- |
| `mlir-opt` generic printing | The generic text has the meaning of the source | Pinned version 22.1.8; tool hash checked against the pins and recorded in each receipt | Medium |
| Source converter (`kcert/program.py`, `kcert/_mlir_parser.py`) | Generic MLIR maps to the normalized JSON, including decimal literal rounding | Tests; converter hash recorded | Medium |
| JSON reader (`src/extract/public/public_source.ml`) | JSON decodes to the extracted data | Public API tests; source hash in the build identity | Low to medium |
| Target profile table | A profile id selects the intended targets, backend recipe, device checks and limits | Tests compare runtime limits with the extracted target | Low |
| Printers (`src/emit/*Printer.v`) | Printed MLIR/inline PTX implements the accepted candidate or proved synchronization/tile machine; arithmetic inside `async-sync-proved` composites | Proved protocol/refinement checks (`EpochMachine`, `NestedWarpProgram`, `NormalizedPrinter`), op-inventory checks, native fixtures, sanitizers, all-word comparisons | Medium to high |
| MLIR lowering (`runtime/backend/mlir_nvvm.py`) | Lowering preserves strict FP32 semantics | `fast=false`, `ftz=false`; a PTX check refuses undeclared `.approx`, `.ftz`, unfused `fma`, floating `mad` and non-IEEE division or roots | Medium |
| `ptxas` 12.3.107 | PTX to SASS translation | Flags `-O3 --fmad=false` with the profile's architecture; tool hash checked and recorded | Low to medium |
| libdevice | The math bitcode | SHA-256 pin | Low |
| CUDA driver and device | Loading, launch, memory and instructions | Driver string, compute capability and device name checked against the profile; guard bytes | Medium |
| Extraction to OCaml | `nat` maps to OCaml `int` with an overflow failure | Allow-list check of extraction directives | Low to medium |
| Launch glue (`runtime/launch/`) | Argument marshalling, allocation, grid and block values, stream order | Extracted checkers examine callers at actual addresses | Medium |
| Host tensor maps (`runtime/launch/tensor_map.py`) | TMA descriptors for Hopper kernels | Refuses maps that differ from the printed layout; CPU cross-check against the Rocq staging constants | Medium |
| Native comparators | Byte, budget and NaN-class comparison | Python | Medium |
| PyTorch and cuDNN | Baselines and reference results | Versions recorded, not pinned | Medium |

Replay and receipts establish **identity**: the binary you run is the one that the compiler built from the accepted candidate.
They do not establish **meaning**: that the binary implements the candidate is the backend correspondence premise.

## Numerical labels

Benchmark results carry one of three correctness labels: exact, certified to the evaluator's tolerance, or certified to a proved bound.
Rocq proves only the symbolic bound and its premises.
Python evaluates the bound and its premises on the actual data, in FP64.

- The Python bound formulas are manual copies of Rocq definitions.
- The exact reference for some convolutions is a PyTorch FP64 convolution with an assumed error of at most `1e-12·Σ|w||x|`.
- Premises such as finite inputs, magnitude limits and term counts are examined on the data.
- A label "certified to a proved bound (N×)" can be much weaker than the evaluator's tolerance.

Every benchmark output also passes the evaluator's `allclose` check against PyTorch.

## Value premises and guard-free kernels

A value premise states that every loaded FP32 word of a view is finite and below `2^B` in magnitude.
A no-subnormal premise states that no element loads as a subnormal word.
The checkers for both are proved sound.

- `validate-caller` checks premised views of at most 524,288 words on the host. For larger callers it reports `not-checked`.
- Guard-free kernels have no fallback. Their guarantee applies **only** to callers that satisfy the premises.
- Nothing is stated for inputs outside the range, including overflowing, infinite, NaN or subnormal ones.

## Integrity checks

The merge gate `scripts/merge_gate.py` runs these phases and stops at the first failure.

| Phase | What it examines |
| --- | --- |
| `protected` | Hashes of the trusted files (`src/spec/`, `ci/`, `src/emit/`, `src/extract/public/`, `runtime/launch/`, `runtime/backend/`) against a manifest |
| `admitted` | No `Admitted` commands or `admit` tactics in the library |
| `layers` | No upward imports between proof layers |
| `extraction` | Extraction directives against an allow-list |
| `declarations` | No `Axiom`, `Parameter`, `Conjecture` or global `Hypothesis` declarations |
| `proof` | The complete proof build, including extraction |
| `audit` | Strict closure of listed statements, numerical dependency sets and the hardware hypothesis policy |
| `public_native` | Builds the shipped compiler from the proof build's extraction |

At the end the gate checks that the proof sources, proof objects and extracted core are byte-identical to the proof build.
The GitHub Actions CI workflow (`.github/workflows/ci.yml`, triggered manually via `workflow_dispatch`) runs the phases that need no proof compiler and no GPU, plus a CPU test suite.
The full gate runs locally, because the proof build needs the pinned Rocq toolchain.

## Known gaps

| Gap | Effect |
| --- | --- |
| The satisfiability of the TF32 hypotheses together is not proved | The premises could become vacuous without a CI signal. |
| The PTX check matches `fma` by type, not by count, and the SASS is not checked | Contraction of a separate multiply and add is prevented only by the `--fmad=false` flag. |
| Tool content hashes come from the pins or from one recorded host | A new host must record its own hashes. |
| The full merge gate is local and not required by GitHub; the manifest certifies itself | Unchecked changes to trusted files could be merged. |
| Certificate arithmetic is manual Python | A transcription error could weaken a label silently. |
| Async composite arithmetic and hardware bridge (`ptx_epoch_bridge`, P1–P6) | For `async-sync-proved` kernels, synchronization is proved on the epoch machine, while scalar/address arithmetic and unchecked launch preconditions rely on the bridge premise and native checks. |

## Further reading

- [Admission and refinement](admission.md): what "admitted" and "refines" mean.
- [Numerical correctness](numerics.md): exact results, declared functions and output budgets.
- [Targets](../guides/targets.md): device premises for each profile.
- Maintainer manual: [trust boundary](https://github.com/ut-infraai/kcert/blob/main/docs/TRUST_BOUNDARY.md) (full table with theorem names and evidence records), [compiler contract](https://github.com/ut-infraai/kcert/blob/main/docs/COMPILER_CONTRACT.md) and [source refinement](https://github.com/ut-infraai/kcert/blob/main/docs/SOURCE_REFINEMENT_MODEL.md#external-correspondence).
