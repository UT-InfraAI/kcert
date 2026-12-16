# KCert Design

This page explains how KCert establishes the correctness of an optimized GPU kernel by verifying each compiler transformation once in Rocq and checking symbolic preconditions in milliseconds as passes are composed.
It adapts the core design from [*KCert: A Verified Optimizing Compiler for GPU Kernels*](https://arxiv.org/abs/2612.18795) (Section 3) and links into the deeper reference pages in this section.

## Architecture at a glance

KCert separates **untrusted schedule search** from **proved compilation**, and separates **adding new passes** from **changing the trusted specification**:

```text
  1. OPTIMIZE ANY KERNEL (fast search, no solver or Rocq calls)
  ┌───────────────────┐    Pass schedule    ┌───────────────────────┐   Accept   ┌──────────────────┐
  │ Untrusted Search  │ ──────────────────► │  KCert Compiler       │ ─────────► │  Verified MLIR   │
  │ Agent / Autotuner │ ◄────────────────── │  (extracted OCaml)    │            │  (exact / bound) │
  │                   │  Reject / telemetry │  validates & applies  │            └────────┬─────────┘
  └─────────┬─────────┘                     └───────────▲───────────┘                     │ Lower & profile
            │ Missing pass (on demand)                  │ Extracted binary                ▼
            ▼                                           │                        ┌──────────────────┐
  2. EXTEND PASS LIBRARY (no human proof review)        │                        │ Optimized Kernel │
  ┌───────────────────┐   Pass + proof      ┌───────────┴───────────┐            └──────────────────┘
  │  Compiler Agent   │ ──────────────────► │  Rocq Proof Checker   │
  │  or Developer     │ ◄────────────────── │  proves safety &      │
  │                   │    Proof error      │  refinement once      │
  └─────────┬─────────┘                     └───────────▲───────────┘
            │ Spec change (rare, human reviewed)        │ MLIR & GPU semantics, target profiles
            ▼                                           │
  3. TRUSTED SPECIFICATION (human reviewed) ┌───────────┴───────────┐
                                            │   Formal GPU Model    │
                                            └───────────────────────┘
```

- **During optimization**, every candidate schedule is checked by the extracted OCaml binary (`source_core`) without invoking Rocq, an SMT solver, `ptxas`, or a GPU.
- **When extending the library**, the core specification (`src/spec/`) is locked; any new pass must satisfy the fixed Rocq pass interface (`proved_pass`). Once Rocq accepts its proof, the pass is extracted and immediately reusable across all future kernels without human proof review.
- **When extending hardware semantics** (for example adding Hopper `wgmma` and TMA), edits to `src/spec/` are tracked by the protected-path manifest and require human review.

---

## 1. The Formal GPU Execution Model

A proof assistant needs a formal semantics defining what a kernel means: what values instructions compute, how memory is accessed, and how threads step and synchronize.
High-level tensor-compiler models abstract away threads, shared memory, and sub-byte packing (missing races and bit-level bugs), while flat PTX equivalence checkers must unroll loops on fixed concrete shapes and typically model floats as exact reals (missing rounding and overflow).

KCert models GPU execution at the structured MLIR level, breaking the semantics into six components:

### Programs (structured MLIR in Rocq)

KCert parses kernels from MLIR's structured control-flow dialect (`scf`) into an inductive syntax tree in Rocq:

```coq
Inductive region :=
| End (results : list value)
| Do (i : instruction) (rest : region)
with instruction :=
| Load    (dst view : var) (indices : list var)
| Store   (view src : var) (indices : list var)
| Barrier
| If      (cond : var) (yes no : region)
| For     (lower upper step iv : var) (body : region)
| ...
```

Using structured MLIR gives three advantages:

1. **Induction instead of unrolling.** Loops and conditionals carry explicit bounds, steps, and nested regions, so safety, termination, and refinement are proved by structural induction and loop invariants — one proof covers *all* permitted loop bounds without unrolling.
2. **One IR from reference to GPU.** Sequential reference code and GPU-specific primitives (shared memory, warp shuffles, Tensor Cores) live in a single representation.
3. **Portable backend lowering.** Emitted MLIR lowers through standard MLIR/LLVM/NVVM pipelines across GPU generations rather than tying proofs to one assembly dialect.

### Memory

Following CompCert, KCert models buffers as **fixed-size byte allocations** rather than typed tensors.
This uniformly captures everything from packed 4-bit quantized weights (`W_pack`) to 16-byte vector loads:

- **Address spaces:** Global allocations are visible to all threads, shared allocations to threads within a block, and private allocations only to the owning thread.
- **Strict fault semantics:** Every access checks bounds, alignment, initialization, and block/thread ownership permissions. A store to a read-only buffer or a cross-block shared-memory read triggers a fault — and verified kernels are proved never to fault.

### Threads

A kernel launch is modeled with small-step operational semantics over a collection of threads and their memory.
Each step executes one instruction of one thread or releases a barrier; a run is any valid interleaving from the initial state.

- Threads within a warp may advance independently (matching NVIDIA's independent thread scheduling), and proofs cover **all permitted interleavings**.
- Disjointness properties are proved symbolically for two arbitrary distinct thread IDs, so a single proof covers all permitted grid sizes without enumerating threads.
- Single-thread execution is defined by a fuel-bounded interpreter (ensuring Rocq termination); kernel termination is proved separately via admission.

### Barriers and races

A block barrier requires every thread in the block to arrive before any thread proceeds; skipping a barrier on a subset of threads causes deadlock.
Two threads **race** whenever they access overlapping bytes without an intervening barrier and at least one access writes.
KCert requires strict race freedom even when a target GPU defines conflicting-access behavior, keeping proofs independent of weak GPU memory consistency models.

### Values and floating-point rounding

Values are modeled as **bit vectors**: fixed-width integers wrap on overflow, and packed sub-byte weights occupy exact bit slices of a 32-bit word.
Standard floating-point operations model **IEEE-754 rounding via Flocq** at every operation.
For partially specified hardware instructions (such as fast-math approximations and Tensor Core MMA), the model specifies the approximated operation together with an explicit error bound stated as a named hardware hypothesis.

### Capability-based target profiles

Rather than hard-coding a single GPU architecture, each target profile declares its hardware capabilities, resource limits (shared memory, registers, thread limits), and hardware error bounds.
After each rewrite, KCert checks the candidate against the target's resource limits.
Any pass proof carries over unchanged to every GPU profile providing the capabilities and hypotheses it relies on — for example, **90 of 91** Ampere (`a100@v0` / `sm_80`) passes carry over unchanged to Hopper (`h100@v0` / `sm_90a`).

See [GPU execution model](execution-model.md) and [Targets: A100, H100, GH200](../guides/targets.md) for details.

---

## 2. Refinement and Composition

An optimized GPU kernel rarely executes the same steps as its sequential reference.
KCert formalizes correctness as **refinement**: on every valid input, every outcome of an optimized kernel must be an outcome of the admitted reference, either bit for bit or within a proved numerical error policy.

### Caller contracts and witnesses

A kernel is only safe when its caller supplies well-formed buffers.
Each kernel therefore comes with a [caller contract](contracts.md) `C` specifying buffer sizes, alignment, separation (non-aliasing), and valid scalar/value ranges — plus a concrete **witness** satisfying `C`.
The witness guarantees `C` is satisfiable, ruling out contradictory preconditions that would make universal correctness claims vacuously true.

### Outcomes and strict refinement

An *outcome* is the caller-visible memory after a run completes (ignoring thread-local state, shared memory, and internal scratch).
Writing `O_i(S)` for the set of possible outcomes of kernel `S` on input `i`, kernel `S'` **strictly refines** `S` (`S' ⊑ S`) iff:

```text
S' ⊑ S   ⟺   ∀ i ∈ C,  O_i(S') ⊆ O_i(S)
```

On every valid input, the optimized kernel never produces a byte-level result that the reference could not produce.

### Numerical policies

Optimizations such as parallel warp reductions, Tensor Core MMA, and fast-math approximations change floating-point rounding and cannot preserve outputs bit for bit.
Under a named [numerical policy](numerics.md) `Π`, every outcome of `S'` must match an outcome of `S` within a proved error bound on the designated outputs while keeping all other caller-visible bytes identical (`S' ⊑_Π S`).

### Admission (closing the deadlock loophole)

Outcome inclusion alone would allow a kernel that always deadlocks (`O_i(S') = ∅`) to vacuously refine any reference.
KCert closes this gap by requiring every kernel to be **admitted**: for every input satisfying `C`, there exists at least one terminating, fault-free, race-free execution.
A verified static checker proves admission for the reference kernel, and every pass must preserve admission.

### End-to-end composition

Refinement composes across arbitrary sequences of passes:

- **Strict refinement:** `S_1 ⊑ S_0` and `S_2 ⊑ S_1` imply `S_2 ⊑ S_0`.
- **Bounded numerical refinement:** If `S_1` stays within `ε_1` of `S_0` and `S_2` stays within `ε_2` of `S_1`, the triangle inequality bounds total error by `ε_1 + ε_2` (`S_2 ⊑_{ε_1 + ε_2} S_0`).
- **Multi-stage pipelines:** When a rewrite perturbs an intermediate buffer in a multi-stage model, KCert propagates its error bound through downstream stages using proved Lipschitz amplification bounds across **11 operator families**, yielding a concrete end-to-end bound relative to the original reference.

See [Admission and refinement](admission.md) and [Numerical correctness](numerics.md).

---

## 3. Verified Passes and Fast Extraction

Each KCert optimization is a pass that rewrites an admitted kernel `S` into a new kernel `S'` given untrusted parameters `θ` (application site, tile sizes, launch geometry, vector width, etc.).
Because the caller or search agent proposing `(S, θ)` is untrusted, every pass pairs its rewrite `pass_rewrite` with an executable symbolic validator `pass_check`:

```coq
Record proved_pass := {
  pass_check     : program -> params -> bool;
  pass_rewrite   : program -> params -> option program;
  pass_preserves : forall S theta S',
    admitted S -> pass_check S theta = true ->
    pass_rewrite S theta = Some S' -> admitted S';
  pass_refines   : forall S theta S',
    admitted S -> pass_check S theta = true ->
    pass_rewrite S theta = Some S' -> refines S' S
}.
```

- `pass_preserves` guarantees that `S'` remains admitted (the premise required by the next pass in the schedule).
- `pass_refines` guarantees that `S'` refines `S` under the pass's numerical policy.
- A validator may conservatively reject a valid proposal, but it can **never** accept one that yields an unsafe or incorrect kernel.
- Because the record type fixes both theorem statements, any pass added later must prove the exact same soundness contract as every built-in pass.

### Extraction to `source_core`

KCert extracts the admission checker, pass validators, and rewrites from Rocq to OCaml and compiles them into the standalone `source_core` binary.
During optimization, validating a proposal executes the extracted symbolic checker directly in milliseconds — without invoking Rocq, an SMT solver, `ptxas`, or a GPU.
Validation cost is independent of problem size and grid size (for example, ~3 ms for GEMM from `32×32×32` to `4096×4096×4096`, and ~5 ms from 27k threads to 2.2 trillion threads).

### Verified pass library by role

KCert ships with **96 verified passes** spanning single-stage exact passes, numerical/precision passes, and multi-stage graph/subgraph transformations (see the full [Pass catalogue](../reference/passes.md)):

| Group | Passes | What they do | Main proof obligation |
| --- | ---: | --- | --- |
| Parallel and loop mapping | 14 | Map loops to threads/blocks; tile; vectorize; unroll | One owner per output; in-bounds indices |
| Memory and scheduling | 12 | Hoist loads; sink stores; read-only cache; narrow indices | No aliasing; read-only lifetimes; 32-bit indices |
| Sub-byte and SIMD packing | 7 | Unpack 4-bit weights; pack FP16 pairs; `dp4a` and ternary dots | Bit-extraction identity; no overflow |
| Warp, block, and grid collectives | 7 | Warp fold trees; row softmax/LayerNorm; persistent RNNs | Full-mask shuffles; grid barriers; ordered folds |
| Tile-level contractions | 22 | Ordered FP32 tiles; TF32 `mma` and `wgmma`; fused epilogues | Exact `k`-order; smem hazards; zeroed edges |
| Numerical single-stage catalog | 16 | Widening FMA; parallel FP16/BF16/FP8 reductions | Exact FMA; Flocq error bounds; ordered carries |
| Multi-stage graph and subgraphs | 18 | Stage fusion; layout/`split-K` expanders; attention; norms | Dependency preservation; error composition |

---

## 4. Keeping Proofs Tractable

Verifying every pass from scratch against all thread interleavings and shared-memory copies would make pass proofs prohibitively large.
KCert uses two structuring principles to keep proofs modular and reusable:

### Prove ownership once

Most optimizations after parallelization (vectorization, unrolling, sub-byte unpacking, instruction scheduling, local caching) only rewrite each thread's local computation without changing how threads interact.
KCert proves race freedom and barrier alignment **only** in passes that change the threading model, attaching an **ownership certificate** to the resulting owned stage.
Every subsequent local pass then only needs to prove that its transformation preserves the computation inside each thread's owned slice.

### Prove contractions one tile at a time

High-performance GEMM and convolution kernels rely on cooperative shared-memory staging and asynchronous pipelines (`cp.async` on Ampere, TMA + `mbarrier` + `wgmma` on Hopper) where threads consume data loaded by other threads.
Instead of re-proving barrier/fence boilerplate inside every contraction pass, KCert splits the proof into two layers:

1. **Tile-level passes** reason against a tile-level interpreter that steps once per output tile, proving only coordinate mappings, boundary handling, strides, and accumulation order.
2. **Composite pipeline state machines** model each emitter's shared-memory ring and asynchronous copy protocol once and prove that every composite block is hazard-free and delivers the exact tiles expected by the tile model.

---

## 5. Trust Boundaries and Validation

KCert makes explicit what is proved in Rocq, what is checked at runtime, and what remains in the trusted computing base (see [Trust boundary](trust-boundary.md) for the complete file-level inventory):

- **Proved in Rocq:** All 96 passes, their composition, and the soundness of the admission and contract checkers. KCert declares **zero custom axioms** and **zero `Admitted` proofs** across `20,984` closed theorems audited by `Print Assumptions` in the merge gate (relying only on Rocq's standard real-number axioms and Flocq).
- **Launch-time contract checks:** Before launch, KCert checks buffer sizes, alignment, and non-aliasing in constant time (`O(1)` per buffer). Some floating-point passes also require finite bounded inputs to avoid accumulator overflow (e.g., `|x| < 2^54` for TF32 GEMM); the `O(n)` tensor scan is optional and becomes a caller obligation when skipped.
- **Hardware hypotheses:** Proofs involving fast-math or Tensor Core instructions are explicitly conditioned on hardware error bounds that are empirically tested on target GPUs. Device testing uncovered that `div.approx.f32` and `lg2.approx.f32` on A100 exceed NVIDIA's documented error bounds (KCert uses the tighter empirically measured bounds) and that TF32 Tensor Cores flush small subnormal inputs to zero (modeled with an explicit `2^-126` error term).
- **Trusted computing base:** KCert trusts the correspondence between emitted MLIR text and the modeled operations, Rocq's proof checker and extraction, the OCaml compiler, the MLIR parser, downstream lowering (`mlir-opt`, LLVM, `ptxas`, CUDA driver, GPU hardware), and the input specification (sequential reference MLIR, `C`, and `Π`).
- **Empirical cross-validation:** Comparing the extracted Rocq interpreter against live A100 and GH200 execution across conformance kernels, 1,000+ edge-case inputs, 71 PTX litmus cases, all 41 modeled operations, and `compute-sanitizer` checks passes with zero mismatches or sanitizer errors.

## Further reading

- [Background](background.md): gentle introduction to MLIR, byte memory, and GPU coordinates.
- [Caller contracts](contracts.md) & [Admission and refinement](admission.md): exact contract schemas and formal refinement rules.
- [Numerical correctness](numerics.md): error policies, Flocq bounds, and Lipschitz composition.
- [Trust boundary](trust-boundary.md): audited TCB line counts, hardware hypotheses, and known gaps.
- [Pass catalogue](../reference/passes.md): all 96 verified passes with individual reference pages.
