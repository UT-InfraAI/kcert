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

1. **Admission.** For every caller that the contract permits, standard stages prove a complete modeled execution via `admitted_source_family` in [BaselineSource.v](https://github.com/ut-infraai/kcert/blob/main/src/spec/problem/BaselineSource.v). This covers memory safety, progress, termination, memory framing, target validity and defined observations.
2. **Transformation.** Each accepted pass produces a new program that refines the previous stage for every permitted caller. The top-level theorems `source_refines` and `source_numerical_refines` in [SourceGuarantee.v](https://github.com/ut-infraai/kcert/blob/main/src/spec/contract/SourceGuarantee.v) state safety refinement implications over complete runs (every complete candidate outcome is an original outcome, or within budget of one); completeness and termination for standard stages are proved separately via `admitted_source_family`. The guarantees compose, so the final candidate refines the original source. By contrast, cooperative grid stages (`grid_stage_refines` in [GridSourceRefinement.v](https://github.com/ut-infraai/kcert/blob/main/src/spec/problem/GridSourceRefinement.v)) are **safety-only** without a termination proof because block co-residency (P2) is excluded from all statements and enforced as a runtime contract.
3. **Numerics.** Each output slot is equal to the source word (or NaN-class equal), or within a stated budget of it (`floating_budget_equiv` in [FloatingNumericalBudget.v](https://github.com/ut-infraai/kcert/blob/main/src/spec/ir/FloatingNumericalBudget.v)). All other memory is unchanged. Note that at `budget = 0`, `floating_budget_equiv` identifies `+0.0` and `-0.0` (both map to `0` finite units) as well as NaN payloads, whereas exact `source_refines` distinguishes signed zeros.
4. **Replay.** A replay record rebuilds the candidate from the source and the list of applied passes. It checks the exact candidate and emission identities.
5. **Native build.** A build receipt binds the emitted text, the tool hashes, the intermediate files, the binary bytes, the ABI, the target and the launch.

## What Rocq proves

| Result | Statement |
| --- | --- |
| Source-stage refinement | Safety refinement implication: every complete run of an accepted stage produces an outcome of the previous stage (distinguishing `+0.0` and `-0.0`). |
| Numerical refinement | Safety refinement implication: each output slot is NaN-class equal to the source, or within a stated unit budget (`floating_budget_equiv`, which identifies `+0.0` and `-0.0` at `budget = 0`). Other memory is framed. |
| Stage completion | For standard stages (`admitted_source_family` in `BaselineSource.v`), a complete run exists, no infinite execution exists, and every maximal finite execution is equivalent to it. Cooperative grid stages (`grid_stage_refines`) are safety-only without a termination proof. |
| Caller checks | The input-contract, value-premise, launch and resource checkers are sound. |
| IEEE FP32 semantics | Add, multiply, FMA, subtract, divide, square root, conversions and comparisons are bit-exact. Subnormals are kept. FMA occurs only where the source writes `math.fma`. |
| Declared software functions | The declared FP32 exp, erf, log and division profiles are fixed graphs of strict operations with proved accuracy bounds. |
| Tensor-core chains | Chains of MMA steps compose per-step envelopes into a stage budget. |

### Axioms

The development declares no axioms of its own.
The strict audit checks `21,429` listed statements (`21,419` statement + `10` division theorems) under the global context, and `ci/check_assumptions.py` pins the SHA-256 hash of `src/spec/contract/SourceGuarantee.v` (`source_refines` and `source_numerical_refines`).
Numerical results use at most four standard axioms from the Rocq real numbers and Flocq (see [numerical correctness](numerics.md#mathematical-foundations)), including `src/spec/profiles/h100_v0/Tanh.v`, which imports classical `Stdlib.Reals.Reals` within this same set of four axioms.
They do not assert anything about kernels, compilers or devices.

## Hardware hypotheses

Theorems state device behavior as named **hypotheses**, never as axioms.
A theorem that needs a hypothesis has it in its statement, so you can see exactly what it depends on.
Each hypothesis has a general form and one named instance per target profile.

| Hypothesis family | Claim | Evidence summary |
| --- | --- | --- |
| FP32 approximate instructions (A100, H100) | `ex2.approx`, `rcp.approx` and `lg2.approx` results are in declared sets, and the device is deterministic. | Exhaustive sweeps of all 2^32 inputs on each device, with no violations. |
| H100 transcendentals & approx scalar ops | Non-FTZ `tanh.approx.f32` (`2^-11` relative error on normals), `rsqrt.approx.f32` (`8990688 / 2^46` relative error on positive normals), and `div.approx.f32` (within 2 representable FP32 steps of the rounded quotient on finite `|a| < 2^127`, `b ∈ [1, 2^126]`). | GH200 sweeps: exhaustive over all 2,130,706,432 positive normals for `rsqrt`, 4.16M normals + all subnormals/specials for `tanh`, and 18.39M pairs for `div`, all with 0 violations. |
| FP16 `mma.sync` & `wgmma` envelopes (A100, H100) | Conditional envelopes for `m16n8k16` FP16 inputs (18 allowances on A100 `a100-mma-fp16/v1`; 19 allowances on H100 `h100-mma-fp16/v1` with `capability_f16_mma_m16n8k16` enabled while keeping A100's tighter policy gated to A100) and Hopper `wgmma` SS/RS modes with `f32` or `f16` accumulators (`WgmmaRsAndFp16Acc.v`, 20 allowances). | Live GH200 RS-mode & `f16`-acc litmus passed (`0` mismatches; `f16`-acc max `0.016×` budget); A100 `a100-mma-fp16/v1` policy regression verified (`18/18`). |
| TF32 `mma.sync` envelope, operand bits & progress (A100, H100) | `m16n8k8` TF32 scalar results lie within the envelope for zero-or-normal operands (10 allowances A100, 11 H100); instruction responds; on A100, reads only bits [31:13] of A/B operand registers. | A100: 530,304 outputs (32.4% worst budget) and 3.4 × 10^10 operand-bit outputs. H100: 2,371,328 zero-or-normal outputs (0 violations). |
| BF16 MMA & `wgmma` envelopes (A100, H100) | `mma.sync` `m16n8k16` (A100) and `wgmma` `m64n8k16` (H100) with zero-or-normal BF16 operands lie within 18 allowances of the exact dot (subnormals excluded). | A100: 104,275,550 outputs (0 violations). GH200: 43,711,648 outputs (0 violations; not yet tested on PCIe/SXM H100). |
| Hopper TF32 & FP8 `wgmma` envelopes | TF32 `m64nNk8` (zero-or-normal operands, 20 allowances) and FP8 E4M3/E5M2 `m64n8k32` (34 allowances, `fp8_mma_error` dual bound) lie within their stated envelopes. | TF32 validated on H100 (107,176,960 outputs, 10.5% worst budget). FP8 validated on GH200 (~301M outputs each for E4M3 and E5M2, 0 violations; not yet tested on PCIe/SXM H100). |
| Hopper TMA TFloat32 RNE, im2col, multicast, bulk store & prefetch | Exact nearest-even TF32 landing for in-bounds packed rank-3 SW128 boxes (standard and deep `K = 32768`); rank-4/rank-5 unit-stride im2col completion and placement (plus proposed strided rank-4); 2-CTA multicast; bulk-store epoch ordering and clipping; L2 prefetch as a pure cache hint. | GH200 litmus suites: 532M+ im2col words (0 wrong; `-16B` control trapped), 147,456 deep RNE words, multicast/bulk-store/prefetch probes with 0 failures (bulk-store and multicast race controls did not trigger failures). |
| Warp butterfly shuffles (A100, H100) | Full-warp (`ptx_shfl_sync_bfly`, 1D whole-warp blocks, mask `0xffffffff`) and partial-warp (`ptx_shfl_sync_bfly_partial`, 1D `2^k`-thread blocks, `1 <= k <= 4`) `shfl.sync.bfly.b32` exchange `lane xor delta` words without claiming memory ordering. | Validated on A100 and GH200: all 85 checked full- and partial-warp cases passed (0 failures) with 4/4 out-of-block-delta controls detecting mismatches. |
| Cooperative grid barrier (A100, H100) | Sense-reversal grid barrier (`grid_barrier_conformance`, `grid_barrier_term_conformance`) in a 1D grid (`1 <= n < 2^31`) and 1D block on a launch-private zeroed counter refines `GridRelease.execute_grid` on global memory. Safety-only: co-residency (P2) is excluded. | Validated on A100 (780,000 rounds, 1–432 blocks) and GH200 (2,160,000 rounds) with 0 mismatches; `bar.sync`-only control failed for >= 2 blocks (relaxed-atomics diagnostic did not fail). |
| Async epoch bridge & PTX sync premises (P1–P7, H0–H5) | Warp-granular `bar.sync` (P1), `gpu.barrier` as `bar.sync 0` (P2), SMEM slot/descriptor layout (P3a/P3b), TMA box bytes (P4), launch shape (P5), block-uniform branches (P6), warp vote (P7), `ptx_epoch_bridge` (including WAR proxy-fence and `ldmatrix.x4` clauses), and 2-CTA cluster premises H0–H5 (H4 unused). | Validated by A100 and GH200 litmus suites with hazard controls; P3a, P6, H0, and the launch half of P5 remain unchecked launch/program preconditions. |
| Warp `redux.sync`, vote/ballot, packed `f16x2`/`bf16x2` ALU & L2 cache hints (A100, H100) | Full-warp `redux.sync.{add,min,max,umin,umax}` (wired in `loop.reduce_i32_subgroup`), `vote.sync`/`match.any`/stream compaction, packed `f16x2`/`bf16x2` two-scalar refinement (`add`/`sub`/`mul`/`tanh.approx.bf16x2` gated to `sm_90a`), and L2 sector/eviction/prefetch/`cp.async` hint semantic erasure. | Validated live on A100 and GH200 with `0` mismatches (`5.9M` A100 + `7.0M` GH200 packed ALU/hint checks, `512`-warp vote/compaction, `64/64` bit-exact `redux.sync`) and negative controls catching 100% of lane-swap / wrong-arch hazards. |
| Atomics, TMA reduce, general `cp.async`, 2–16 CTA clusters/DSMEM/multicast & DRF-RA / ATS (A100, H100, GH200) | Phase-separated atomics & Hopper TMA reduce (`PtxAtomics.v`), general `S >= 2` `cp.async` ring staging with in-flight WW-disjointness (`PtxCpAsyncTile.v`), `2..16`-CTA clusters, cross-CTA DSMEM & 2D/3D 128B-aligned TMA multicast (`PtxClusterDsmem.v`, `TmaClusterMulticast.v`), 3-WG `pingpong-stmatrix` epilogues, INT8/INT4/2:4-sparse/FP64-DMMA Tensor Cores, and DRF-RA scoped acquire/release + GH200 NVLink-C2C `ScopeSys` ATS (`PtxScopedSync.v`, `MmaFp64AndAts.v`). | Validated live on A100 and GH200 (`0` mismatches across all 6 real emitted Hopper `fp16-ss`/`rs`/`rs-f16acc`/`pingpong-stmatrix`/`multicast-2x2`/`4x2` cubins, bit-exact emitted INT8 `wgmma` on `64×16×64` & `128×32×96`, 16-CTA DSMEM, `20,480` `cp.async` tail words, INT8/INT4 up to `K = 33.5M`, 2:4 sparse `mma.sp`, DMMA `m8n8k4`, and `4,096`-round CPU↔GPU `ScopeSys` ATS ping-pong) with negative controls triggering on every hazard. |
| Hopper 2:4 sparse `wgmma.sp`, dynamic `tensormap.replace` & `sin`/`cos`/`div` scalar approx parity (A100, H100, GH200) | Hopper warpgroup 2:4 sparse `wgmma.mma_async.sp` (`m64nNk32` for `f16`/`bf16`, `m64nNk64` for `e4m3`, 1024B-aligned 128B swizzle), in-kernel dynamic `tensormap.replace` with two-stage `.release` + `.acquire` cross-proxy fence, Hopper/A100 `sin.approx.f32`/`cos.approx.f32` SFU envelopes (`2^-20` on `[-2π, 2π]`), and A100 `div.approx.f32` parity. | Validated live on A100 (`10.5M` scalar approx checks across `div`/`rsqrt`/`tanh`/`sin`/`cos`, `0` violations) and GH200 (`wgmma.sp` `0.0` err across all 6 ordered 2:4 pairs, `tensormap.replace` A→B switch `0/256` mismatches, and `2.1M` words each of Hopper `sin`/`cos`, `0` violations + negative controls detected). |

The CI script `ci/hardware_axioms.py` tracks where active hypotheses appear; see [TRUST_BOUNDARY.md](https://github.com/ut-infraai/kcert/blob/main/docs/TRUST_BOUNDARY.md#hardware-hypotheses) for full theorem names, exact scope limits, and litmus evidence records.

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
For `async-sync-proved` composites, Rocq proves that every schedule of the synchronization/staging protocol is race-free and settled on the epoch machine; the correspondence to real device execution (`ptx_epoch_bridge`, P1–P7, and 2-CTA cluster premises H0–H5) and the scalar/address arithmetic inside those composites remain part of the trusted printer boundary.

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
| Extraction to OCaml | `nat` maps to OCaml `int` with an overflow failure; `src/extract/public/coq_conv.ml` enforces non-negative `coq_n` and checked signed 64-bit bounds in `int64_of_z` (raising on overflow rather than wrapping) | Allow-list check of extraction directives | Low to medium |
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
| Async composite arithmetic and hardware bridge (`ptx_epoch_bridge`, P1–P7, H0–H5) | For `async-sync-proved` kernels, synchronization is proved on the epoch machine, while scalar/address arithmetic and unchecked launch/program preconditions rely on the bridge premises and native checks. |

## Further reading

- [Admission and refinement](admission.md): what "admitted" and "refines" mean.
- [Numerical correctness](numerics.md): exact results, declared functions and output budgets.
- [Targets](../guides/targets.md): device premises for each profile.
- Maintainer manual: [trust boundary](https://github.com/ut-infraai/kcert/blob/main/docs/TRUST_BOUNDARY.md) (full table with theorem names and evidence records), [compiler contract](https://github.com/ut-infraai/kcert/blob/main/docs/COMPILER_CONTRACT.md) and [source refinement](https://github.com/ut-infraai/kcert/blob/main/docs/SOURCE_REFINEMENT_MODEL.md#external-correspondence).
