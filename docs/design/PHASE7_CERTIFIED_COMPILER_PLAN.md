# Phase 7 Design Plan: General Certified Multi-GPU Compiler & Minimal-TCB Printer for ParallelKernelBench

**Branch:** `feat/multigpu-phase7-certified-compiler` (branched off `main` at `0bf36bf`)  
**Goal:** Replace per-kernel hand-written MLIR sync string printers with a **single, TCB-minimized, structurally verified Multi-GPU Compiler** that compiles both **all 13 existing multi-GPU kernels** and **general ParallelKernelBench (`togethercomputer/ParallelKernelBench`, 87 problems)** programs through one verified IR (`ShardedPipelineProgram` → `ShardedFusionPass` → `CollectiveKernelIR` → tiny atomic printer + PTX/SASS sync-skeleton translation validation).

---

## 1. Problem Statement: Closing the Trusted-Printer Gap & Enabling Compiler-Level Coverage

In Phases 5–6 (`0bf36bf`), KCert proved soundness for abstract cross-GPU protocols (`CollectiveSyncModel.v`, `MultiGpuProtocolChecker.v`, `CollectiveEmitterRefinement.v`, `ShardedValuePreservation.v`), but Layer 2 (`MultiGpuKernelEmitter.v`, `MultiGpuFusedKernels.v`, `MultiGpuHopperKernels.v`) still contained ~3,500 LOC of per-kernel hand-written MLIR string templates. This creates two defects:
1. **Oversized Trusted Printer Surface (~3,500 LOC):** Each emitter manually formats `.sys` releases/acquires, `bar.sync`, grid barriers, `fence.proxy.async.global`, and `%ep2` exit brackets independently of the `cprog` passed to `mgpu_protocol_ok`. (Pass 1 of our Phase 6 audit caught a missing `%ep2` exit bracket in `MultiGpuHopperKernels.v` precisely because of this gap.)
2. **No General Compiler Coverage:** Adding new collectives or fused patterns for ParallelKernelBench's 87 tasks would require hand-authoring and auditing a new monolithic MLIR printer per problem.

---

## 2. Minimal-TCB Architecture (3-Layer Defense-in-Depth)

### 2.1 Layer 0 (`src/spec/`) — Minimal Backward-Compatible TCB Delta
- **Zero new axioms, zero new hardware premises, zero edits to `CollectiveSyncModel.v`, `PtxMultiGpuPremises.v`, `PtxMultimemPremise.v`, `Capabilities.v`, `PipelineProgram.v`, or `Record sharded_pipeline_program`.**
- Only a minimal enum extension (~20 LOC) in `src/spec/ir/ShardedPipelineProgram.v` adding the 5 missing standard collective kinds (`CollBroadcast`, `CollReduce`, `CollScatter`, `CollGather`, `CollP2PExchange`) and their `collective_transition_valid` rules so `embed_single_gpu_pipeline` and `single_gpu_pipeline_embeds` stay 100% untouched.
- Semantic dtype (`CkRawBytes | CkF32 | CkBF16 | CkF16 | CkI32 | CkI64`), reduction operator (`CkSum | CkMax | CkMin`), and FP16 `65504` overflow checks live strictly in **Layer 1** (`CollectiveKernelIR.v`, `ShardedFusionPass.v`), free of `Reals`/`Flocq` and free of hardware hypothesis references.

### 2.2 Layer 1 (`src/analyses/collective/`, 0 TCB) — Structured `CollectiveKernelIR` & `ShardedFusionPass`

1. **`src/analyses/collective/CollectiveKernelIR.v` (0 TCB):**
   - Defines a concrete structured kernel IR (`ckir_op`, `ckir_program`) with both atomic sync ops (`CkLocalCompute`, `CkAsyncProxyFence`, `CkGpuSettle`, `CkSysRelease`, `CkSysAcquire`, `CkRemoteCopy`, `CkRemoteAdd`, `CkRemoteWrite`, `CkExit`) **and explicit structured control-flow constructors** (`CkTileLoop`, `CkRoundLoop`, `CkPeerDispatch`) so persistent `scf.for %t` tile-pipelined fused kernels compile compactly without unrolling blowup or fake 1-tile proxies.
   - Supports **dtype-agnostic byte-copy collectives** (`AllGather`, `AllToAll` fixed & varlen, `Broadcast`, `Scatter`, `Gather`, `P2PExchange` via `vector<4xi32>` + scalar/byte tail loop + `N = 0` no-op — covering `bf16`, `f16`, `f32`, `f64`, `i32`, `i64`, `fp8`, `complex64`, `bool` with zero cast overhead) and **typed reductions** (`AllReduce`, `ReduceScatter`, `Reduce` across `f32|bf16|f16|i32|i64` × `SUM|MAX|MIN` with scalar tail loops).
   - Maps `ckir_to_emitted_program : ckir_program -> emitted_mgpu_program` into `CollectiveEmitterRefinement.v` and proves `ckir_ok_implies_certified_drf_ra` (universal DRF-RA, deadlock-freedom, termination; `Closed under the global context`).

2. **`src/analyses/collective/ShardedFusionPass.v` (0 TCB):**
   - Defines `fused_sharded_stage` strictly in Layer 1 and implements `fuse_sharded_pipeline` with strict semantic preconditions (e.g., `gather_axis = 0` for `AllGather+GEMM`, explicit `post_scale_inv_w` tracking for `ReduceScatter+RMSNorm`), proving `fuse_sharded_pipeline_preserves_ok` and `fuse_sharded_pipeline_preserves_value`.

### 2.3 Layer 2 (`src/emit/`) — Non-Tautological Structured MLIR AST + ~90 LOC Atomic Serializer + Translation Validation

1. **`src/emit/MultiGpuCollectivePrinter.v` + `src/emit/CollectiveSyncAtoms.v` (~90 LOC trusted serializer):**
   - Fixes `MgpuFenceProxyAsync` in `MultiGpuCollectivePrinter.v` to emit `fence.proxy.async.global;` and adds `MgpuFenceProxyAsyncShared` (`fence.proxy.async.shared::cta;`).
   - Defines a structured MLIR statement AST `mlir_stmt` (`MsSyncAtom`, `MsFor`, `MsIf`, `MsRawLocal`) and `extract_sync_manifest : list mlir_stmt -> list sync_manifest_entry` directly over the **emitted AST** (non-tautological!), with `render_mlir_stmts` dispatching `MsSyncAtom` exclusively through `MultiGpuCollectivePrinter`.
2. **`src/emit/CollectiveIrPrinter.v` (Generic Structural IR Printer):**
   - Lowers `lower_ckir : ckir_program -> list mlir_stmt` by strict structural recursion and proves the non-tautological correspondence theorem `extract_sync_manifest_lower_ckir_exact : extract_sync_manifest (lower_ckir K) = expected_sync_manifest K`.
   - Migrates all existing collective & fused emitters (`MultiGpuKernelEmitter.v`, `MultiGpuFusedKernels.v`, `MultiGpuHopperKernels.v`) to emit all `.sys` sync, settle, proxy-fence, and `%ep2` exit brackets exclusively through `CollectiveSyncAtoms` / `CollectiveIrPrinter`.
3. **Independent PTX/SASS Sync-Skeleton Translation Validator (`runtime/backend/verify_emitted_sync.py`):**
   - Independently parses `candidate.ptx` (exact static sync skeleton & loop-scoped syncs, rejecting rogue syncs inside `MsRawLocal` or dropped `.sys`/`fence.proxy.async.global`/exit ops) and `candidate.sass` (backend invariants: `MEMBAR.ALL.GPU == 0` for `SettleCta`-only manifests, `FENCE.VIEW.ASYNC.G` iff `CkAsyncProxyFence`, `SYS_SCOPE_TOTAL >= manifest_sys_ops`, `stack_bytes <= max_stack_bytes` — without brittle exact SASS counts).

---

## 3. Unified Compiler CLI, `kcert.ShardedSession`, & ParallelKernelBench Sweep

1. **General Extracted Native Compiler (`src/extract/MultiGpuExport.v` + `multigpu_cli.ml`):**
   - Retains 100% backward compatibility for all 13 existing `compile` subcommands, adds the 6 new collective subcommands (`reducescatter_f32`, `broadcast_f32`, `reduce_f32`, `scatter_f32`, `gather_f32`, `p2p_exchange_f32`), AND adds two general compiler subcommands:
     - `multigpu_core compile-ir <spec.json>`: parses an arbitrary `ckir_program` JSON, runs extracted `ckir_ok` (`mgpu_protocol_ok` + overflow/shape gates), and emits MLIR + `sync_manifest` JSON!
     - `multigpu_core compile-pipeline <pipeline.json>`: parses an arbitrary `sharded_pipeline_program` JSON, runs extracted `sharded_pipeline_ok` + `fuse_sharded_pipeline`, and outputs the verified fused/multi-stage execution plan + per-stage `sync_manifest`!
2. **Dual-Path `kcert.ShardedSession` & Drop-In `kcert.distributed` (`kcert/multigpu_session.py`, `kcert/distributed.py`, `kcert/multigpu_intake.py`):**
   - **Path A (Static Certified Pipeline & Fusion):** `ShardedSession` mirrors `kcert.Session`, compiling statically-analyzable `ShardedPipelineProgram` pipelines via `ShardedFusionPass` (strictly checking `cat_dim == 0` on `AllGather+GEMM`, `/ world_size` on `RS+RMSNorm`) + `outputs/public/multigpu_core` + `verify_emitted_sync.py` + `kcert.Session` (`source_core`) for admitted single-GPU compute stages.
   - **Path B (Dynamic Drop-In Certified Collective Backend — `kcert/distributed.py`):** Dynamically intercepts `torch.distributed.*` and `torch.distributed.nn.functional.*` (supporting Python `for` loops, `if rank == 0:`, `autograd`, `batch_isend_irecv` / `P2POp`, variable `split_sizes`, non-WORLD sub-groups where `ws == 1` is a local no-op, `async_op=True`, `N = 0` empty chunks, and all dtypes) over cached persistent `MultiGpuIpcProcessContext` symmetric IPC pools, dispatching every collective to `multigpu_core` + `verify_emitted_sync.py`-certified NVLink P2P kernels.
   - Emits explicit per-problem receipts distinguishing `fully_certified`, `fused_certified`, `collective_certified`, and `unsupported/fallback`.
3. **Full Official ParallelKernelBench 87-Problem Sweep (`bench/parallelkernelbench/run_pkb_sweep.py`):**
   - Plugs into `togethercomputer/ParallelKernelBench`'s official `run_local.py --nproc-per-node 2 --mode eval --solution cuda --solutions-dir <dir> --measure-perf` (with `TORCH_CUDA_ARCH_LIST="8.0"`, zero edits to PKB!) across all **87 problems** on 2× A100 80GB NV12, reporting honest pass/fail, assurance breakdown, and 500-warmup/100-iter speedups vs. PyTorch + NCCL.

---

## 4. Verification & CI Compliance Plan
- All existing 93 multi-GPU + cooperative tests continue passing with zero regressions.
- New test suites (`test/runtime/test_multigpu_compiler.py`, `test/runtime/test_verify_emitted_sync.py`) test structural printer correspondence, translation-validator negative controls (tampered PTX/SASS rejected), all 10 collective kinds live on 2× A100 NV12, `ShardedFusionPass`, `compile-ir` / `compile-pipeline`, and `ShardedSession` + `multigpu_intake`.
- All 8 KCert CI gates (`ci/hardware_axioms.py`, `check_layers`, `check_admitted`, `check_extraction`, `floating_foundations.validate_registry`, `check_protected_paths`, `freeze_core --check`, `check_public_hygiene`) PASS with zero custom axioms, zero `Admitted`, and zero new `Extract` directives.
- Independent adversarial review of the complete implementation before opening the PR against `main`.
