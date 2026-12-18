#!/usr/bin/env python3
"""Certified Multi-GPU Compilation Benchmark Suite (ParallelKernelBench TP Subset, TF32 + P2P Push).

Compiles verified multi-GPU collective & fused Tensor-Parallel TF32 Tensor Core
kernels directly from KCert's extracted native OCaml compiler
(``outputs/public/multigpu_core``) through KCert's MLIR 22 -> NVVM ->
validate_ptx -> ptxas (-O3 --fmad=false) -> cubin -> cuobjdump receipt pipeline
(``runtime/backend/multigpu_build.py``), executes them live over NV12 NVLink on
2x NVIDIA A100 80GB GPUs via ``MultiGpuTorchContext`` + ``PreparedMultiGpuLaunch``,
verifies KCert's ``CollectiveFloatBounds`` & ``a100_mma_tf32_numerical_conformance``
envelopes, and benchmarks directly against PyTorch 2.11 (TF32 enabled) + NCCL.
"""
from __future__ import annotations

import ctypes
import json
import math
import os
from pathlib import Path
import socket
import subprocess
import sys
import tempfile
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import torch
import torch.distributed as dist
import torch.multiprocessing as mp

from runtime.backend.multigpu_build import (
    compile_certified_multigpu_kernel,
    verify_multigpu_receipt,
)
from runtime.launch.multigpu_torch import (
    MultiGpuTorchContext,
    atomic_f32_envelope,
    gemm_collective_error_bound,
)

CORE_PATH = ROOT / "outputs" / "public" / "multigpu_core"
BUILD_ROOT = ROOT / "outputs" / "bench_pkb_builds"
OUT_JSON = Path(__file__).resolve().parent / "results_2xa100_nv12.json"
OUT_MD = Path(__file__).resolve().parent / "REPORT.md"

ALLREDUCE_SHAPES = [
    {"name": "ar_64KB", "N": 16_384, "blocks": 1, "threads": 128, "warmup": 30, "iters": 200},
    {"name": "ar_1MB", "N": 262_144, "blocks": 108, "threads": 256, "warmup": 30, "iters": 200},
    {"name": "ar_16MB", "N": 4_194_304, "blocks": 108, "threads": 256, "warmup": 30, "iters": 200},
]

# All blocks stay strictly within A100 108-SM co-resident capacity (<= 324 CTAs/GPU at 41 KB SMEM; <= 216 at 128x128).
GEMM_RS_TF32_SHAPES = [
    {"name": "tp_gemm_rs_tf32_256x1024x1024", "M": 256, "N": 1024, "K": 1024, "BM": 64, "BN": 64, "BK": 16, "blocks": 64, "warmup": 20, "iters": 100},
    {"name": "tp_gemm_rs_tf32_512x2048x1024", "M": 512, "N": 2048, "K": 1024, "BM": 64, "BN": 128, "BK": 16, "blocks": 128, "warmup": 20, "iters": 100},
    {"name": "tp_gemm_rs_tf32_1024x2048x2048", "M": 1024, "N": 2048, "K": 2048, "BM": 64, "BN": 128, "BK": 16, "blocks": 256, "warmup": 20, "iters": 100},
    {"name": "tp_gemm_rs_tf32_2048x4096x4096", "M": 2048, "N": 4096, "K": 4096, "BM": 128, "BN": 128, "BK": 16, "blocks": 216, "warmup": 15, "iters": 50},
]

ALLGATHER_SHAPES = [
    {"name": "ag_64KB", "N": 16_384, "blocks": 1, "threads": 128, "warmup": 30, "iters": 200},
    {"name": "ag_1MB", "N": 262_144, "blocks": 108, "threads": 256, "warmup": 30, "iters": 200},
    {"name": "ag_16MB", "N": 4_194_304, "blocks": 108, "threads": 256, "warmup": 30, "iters": 200},
]

# Section 4: Certified BK=32 Swizzled-SMEM Fused Kernels (MultiGpuFusedKernels.v)
# All grids stay strictly within A100 108-SM co-resident capacity (<= 216 CTAs/GPU at 2 CTAs/SM).
GEMM_RS_TF32_BK32_SHAPES = [
    {"name": "tp_gemm_rs_tf32_bk32_1024x2048x2048", "M": 1024, "N": 2048, "K": 2048, "BM": 64, "BN": 128, "BK": 32, "blocks": 216, "warmup": 20, "iters": 100},
    {"name": "tp_gemm_rs_tf32_bk32_2048x4096x2048", "M": 2048, "N": 4096, "K": 2048, "BM": 128, "BN": 128, "BK": 32, "blocks": 216, "warmup": 15, "iters": 50},
    {"name": "tp_gemm_rs_tf32_bk32_2048x4096x4096", "M": 2048, "N": 4096, "K": 4096, "BM": 128, "BN": 128, "BK": 32, "blocks": 216, "warmup": 15, "iters": 50},
]

ALLGATHER_GEMM_TF32_SHAPES = [
    {"name": "tp_allgather_gemm_tf32_1024x2048x2048", "M": 1024, "N": 2048, "K": 2048, "BM": 64, "BN": 128, "BK": 32, "blocks": 216, "warmup": 20, "iters": 100},
    {"name": "tp_allgather_gemm_tf32_2048x4096x4096", "M": 2048, "N": 4096, "K": 4096, "BM": 128, "BN": 128, "BK": 32, "blocks": 216, "warmup": 15, "iters": 50},
]

GEMM_AR_RMSNORM_TF32_SHAPES = [
    {"name": "tp_gemm_allreduce_rmsnorm_tf32_512x2048x1024", "M": 512, "N": 2048, "K": 1024, "blocks": 108, "eps": 1e-5, "warmup": 20, "iters": 100},
    {"name": "tp_gemm_allreduce_rmsnorm_tf32_1024x2048x2048", "M": 1024, "N": 2048, "K": 2048, "blocks": 128, "eps": 1e-5, "warmup": 20, "iters": 100},
    {"name": "tp_gemm_allreduce_rmsnorm_tf32_2048x4096x4096", "M": 2048, "N": 4096, "K": 4096, "blocks": 216, "eps": 1e-5, "warmup": 15, "iters": 50},
]


def _free_port() -> int:
    with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
        s.bind(("127.0.0.1", 0))
        return int(s.getsockname()[1])


def _ptr_i64(ptr: int) -> int:
    return ctypes.c_int64(int(ptr)).value


def _tf32_rna_tensor(x: torch.Tensor) -> torch.Tensor:
    """Apply KCert's declared tf32-rna/v1 rounding ((w + 0x1000) & 0xffffe000) to finite FP32 tensor."""
    bits = x.view(torch.int32).to(torch.int64) & 0xFFFFFFFF
    rounded = ((bits + 0x1000) & 0xFFFFE000).to(torch.int32)
    return rounded.view(torch.float32)


def _run_negative_protocol_checks() -> dict[str, Any]:
    proc = subprocess.run(
        [str(CORE_PATH), "check-negatives"],
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    items = data.get("results", data) if isinstance(data, dict) else data
    rejected_count = sum(1 for item in items if item.get("rejected") is True)
    max_ms = max((float(item.get("elapsed_ms", 0.0)) for item in items), default=0.0)
    if rejected_count != len(items) or len(items) < 11:
        raise RuntimeError(f"Expected >=11 negative protocol rejections, got {rejected_count}/{len(items)}")
    return {
        "total_negative_protocols": len(items),
        "all_rejected": rejected_count == len(items),
        "max_check_ms": max_ms,
        "details": items,
    }


def _bench_kcert_twoshot_allreduce(ctx: MultiGpuTorchContext) -> list[dict[str, Any]]:
    W = 2
    results: list[dict[str, Any]] = []
    for cfg in ALLREDUCE_SHAPES:
        name = cfg["name"]
        N = cfg["N"]
        blocks = cfg["blocks"]
        threads = cfg["threads"]
        warmup = cfg["warmup"]
        iters = cfg["iters"]
        dest = BUILD_ROOT / name

        receipt = compile_certified_multigpu_kernel(
            CORE_PATH,
            ["compile", "twoshot_allreduce", str(W), str(N), str(blocks), str(threads)],
            dest,
            profile="a100@v0",
            disassemble=True,
        )
        assert verify_multigpu_receipt(Path(receipt["receipt_path"]))
        binding = receipt["binding"]
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        loaded = ctx.load_cubin(
            cubin_path,
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )

        # Upgraded 2-sync P2P push: staging needs N*4 bytes, max_ep_per_launch=2,
        # peer_bufs has 2*W pointers: [stg_0..stg_{W-1}, out_0..out_{W-1}]
        ws = ctx.allocate_workspace(
            buf_bytes=N * 4,
            num_signal_channels=1,
            max_ep_per_launch=2,
            cooperative=bool(binding["cooperative"]),
        )

        gen = torch.Generator(device="cpu").manual_seed(1000 + N)
        x_cpu = [torch.randn(N, generator=gen, dtype=torch.float32) * 0.5 for _ in range(W)]
        in_bufs = [x_cpu[r].to(f"cuda:{r}") for r in range(W)]
        out_bufs = [torch.empty(N, dtype=torch.float32, device=f"cuda:{r}") for r in range(W)]

        peer_and_out_ptrs = [_ptr_i64(ws.payload_bufs[r].data_ptr()) for r in range(W)] + [
            _ptr_i64(out_bufs[r].data_ptr()) for r in range(W)
        ]
        peer_tables = [
            torch.tensor(peer_and_out_ptrs, dtype=torch.int64, device=f"cuda:{r}") for r in range(W)
        ]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            [
                [
                    ("pointer", in_bufs[r].data_ptr()),
                    ("pointer", out_bufs[r].data_ptr()),
                    ("pointer", peer_tables[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in range(W)
            ],
            workspace=ws,
            epoch_arg_index=5,
        )

        # Verify 16 back-to-back launches (zero host sync, zero signal reset)
        for _ in range(16):
            prepared.launch()
        ctx.synchronize()

        out0 = out_bufs[0].cpu()
        out1 = out_bufs[1].cpu()
        rank_bit_identical = bool(torch.equal(out0, out1))
        ref_f64 = x_cpu[0].double() + x_cpu[1].double()
        abs_err = (out0.double() - ref_f64).abs()
        max_abs_err = float(abs_err.max().item())
        max_sum_abs = float((x_cpu[0].double().abs() + x_cpu[1].double().abs()).max().item())
        proved_bound = atomic_f32_envelope(W - 1, max_sum_abs)
        elem_sum_abs = x_cpu[0].double().abs() + x_cpu[1].double().abs()
        elem_bounds = (W - 1) * (2.0 ** -24) / (1.0 - (W - 1) * (2.0 ** -24)) * elem_sum_abs + (
            (W - 1) / (1.0 - (W - 1) * (2.0 ** -24))
        ) * (2.0 ** -149)
        bound_violations = int((abs_err > elem_bounds).sum().item())
        pkb_allclose = bool(torch.allclose(out0, ref_f64.float(), atol=1e-4, rtol=1e-4))
        assert rank_bit_identical and pkb_allclose and bound_violations == 0

        for _ in range(warmup):
            prepared.launch()
        ctx.synchronize()

        torch.cuda.set_device(0)
        start_ev = torch.cuda.Event(enable_timing=True)
        end_ev = torch.cuda.Event(enable_timing=True)
        start_ev.record(torch.cuda.current_stream(0))
        for _ in range(iters):
            prepared.launch()
        torch.cuda.set_device(0)
        end_ev.record(torch.cuda.current_stream(0))
        ctx.synchronize()
        kcert_us = (start_ev.elapsed_time(end_ev) * 1000.0) / iters

        payload_bytes = N * 4
        bus_bw_gbs = (2.0 * (W - 1) / W) * (payload_bytes / (kcert_us * 1e-6)) / 1e9

        results.append(
            {
                "name": name,
                "workload": "twoshot_allreduce_f32_push",
                "W": W,
                "N": N,
                "payload_bytes": payload_bytes,
                "blocks": blocks,
                "threads": threads,
                "cooperative": bool(binding["cooperative"]),
                "check_and_emit_ms": float(receipt["compiler_provenance"]["check_and_emit_ms"]),
                "receipt_sha256": receipt["receipt_sha256"],
                "resources": receipt["resources"],
                "sass_audit": receipt["sass_audit"],
                "rank_bit_identical": rank_bit_identical,
                "pkb_allclose_pass": pkb_allclose,
                "max_abs_err_vs_f64": max_abs_err,
                "kcert_proved_bound": proved_bound,
                "kcert_bound_violations": bound_violations,
                "kcert_us": kcert_us,
                "kcert_bus_bw_gbs": bus_bw_gbs,
            }
        )
        print(
            f"[KCert Push TwoShot AR] {name}: {kcert_us:.2f} us ({bus_bw_gbs:.1f} GB/s busbw) | "
            f"max_err={max_abs_err:.3e}, bound_viol={bound_violations}, bit_eq={rank_bit_identical}, "
            f"coop={binding['cooperative']}, MEMBAR.GPU={receipt['sass_audit']['MEMBAR.ALL.GPU']}, "
            f"emit={receipt['compiler_provenance']['check_and_emit_ms']:.2f} ms"
        )
    return results


def _bench_kcert_tp_gemm_rs_tf32(ctx: MultiGpuTorchContext) -> list[dict[str, Any]]:
    W = 2
    results: list[dict[str, Any]] = []
    for cfg in GEMM_RS_TF32_SHAPES:
        name = cfg["name"]
        M, N, K = cfg["M"], cfg["N"], cfg["K"]
        BM, BN, BK = cfg["BM"], cfg["BN"], cfg["BK"]
        blocks = cfg["blocks"]
        warmup = cfg["warmup"]
        iters = cfg["iters"]
        T = (M // BM) * (N // BN)
        dest = BUILD_ROOT / name

        receipt = compile_certified_multigpu_kernel(
            CORE_PATH,
            [
                "compile",
                "tp_gemm_reducescatter_tf32",
                str(W),
                str(M),
                str(N),
                str(K),
                str(BM),
                str(BN),
                str(BK),
                str(blocks),
            ],
            dest,
            profile="a100@v0",
            disassemble=True,
        )
        assert verify_multigpu_receipt(Path(receipt["receipt_path"]))
        assert receipt["sass_audit"]["MEMBAR.ALL.GPU"] == 0, "Expected ZERO whole-GPU grid barriers in TF32 TP GEMM+RS!"
        hmma_cnt = sum(
            v for k, v in receipt["sass_audit"]["opcode_counts"].items() if k.startswith("HMMA")
        )
        assert hmma_cnt > 0, "Expected A100 TF32 Tensor Core HMMA instructions!"
        binding = receipt["binding"]
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        loaded = ctx.load_cubin(
            cubin_path,
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )

        # P2P push staging needs (W-1)*(M/W)*N*4 bytes; 2*T 128B-strided signal channels; max_ep=2
        ws = ctx.allocate_workspace(
            buf_bytes=(W - 1) * (M // W) * N * 4,
            num_signal_channels=2 * T,
            max_ep_per_launch=2,
            cooperative=False,
        )

        gen = torch.Generator(device="cpu").manual_seed(2000 + M + N + K)
        scale = 1.0 / (K ** 0.5)
        A_cpu = [torch.randn(M, K, generator=gen, dtype=torch.float32) * scale for _ in range(W)]
        B_cpu = [torch.randn(K, N, generator=gen, dtype=torch.float32) * 0.5 for _ in range(W)]
        A_dev = [A_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        B_dev = [B_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        out_dev = [torch.empty((M // W, N), dtype=torch.float32, device=f"cuda:{r}") for r in range(W)]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            [
                [
                    ("pointer", A_dev[r].data_ptr()),
                    ("pointer", B_dev[r].data_ptr()),
                    ("pointer", out_dev[r].data_ptr()),
                    ("pointer", ws.peer_buf_ptrs_dev[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in range(W)
            ],
            workspace=ws,
            epoch_arg_index=6,
        )

        # Verify 4 back-to-back launches (zero host sync, zero signal reset)
        for _ in range(4):
            prepared.launch()
        ctx.synchronize()

        # Verify against BOTH:
        # (1) Exact TF32-RNA ideal reference (tf32(A0)@tf32(B0) + tf32(A1)@tf32(B1) in FP64)
        # (2) Unrounded FP64 reference (A0@B0 + A1@B1)
        A_tf32 = [_tf32_rna_tensor(A_cpu[r]) for r in range(W)]
        B_tf32 = [_tf32_rna_tensor(B_cpu[r]) for r in range(W)]
        # Compute references on GPU 0 in FP64 (fast even for 2048x4096x4096!)
        torch.cuda.set_device(0)
        C0_tf32_ref = A_tf32[0].to("cuda:0", dtype=torch.float64) @ B_tf32[0].to("cuda:0", dtype=torch.float64)
        C1_tf32_ref = A_tf32[1].to("cuda:0", dtype=torch.float64) @ B_tf32[1].to("cuda:0", dtype=torch.float64)
        C_tf32_ref = (C0_tf32_ref + C1_tf32_ref).cpu()
        C_fp64_ref = (
            A_cpu[0].to("cuda:0", dtype=torch.float64) @ B_cpu[0].to("cuda:0", dtype=torch.float64)
            + A_cpu[1].to("cuda:0", dtype=torch.float64) @ B_cpu[1].to("cuda:0", dtype=torch.float64)
        ).cpu()
        # A100 TF32 MMA + Collective composed bound (a100_mma_tf32_numerical_conformance:
        # 10 allowances per k=8 step -> conservative (10/8)*K * 2^-23 = 2.5*K*u_f32 per rank,
        # composed with CollectiveFloatBounds.gemm_collective_error_compose)
        abs_dot0 = (A_tf32[0].to("cuda:0", dtype=torch.float64).abs() @ B_tf32[0].to("cuda:0", dtype=torch.float64).abs()).max().item()
        abs_dot1 = (A_tf32[1].to("cuda:0", dtype=torch.float64).abs() @ B_tf32[1].to("cuda:0", dtype=torch.float64).abs()).max().item()
        max_abs_dot = float(max(abs_dot0, abs_dot1))
        max_abs_sum_exact = float((C0_tf32_ref.abs() + C1_tf32_ref.abs()).max().item())
        # Conservative KCert composed bound over TF32-rounded operands:
        # 10 rounding allowances per 8-term MMA instruction (A100_TF32_MMA) + collective gamma(W-1)
        tf32_composed = gemm_collective_error_bound(
            W=W,
            K=int(round(2.5 * K)),
            max_abs_dot_per_rank=max_abs_dot,
            max_abs_sum_exact=max_abs_sum_exact,
        )
        del C0_tf32_ref, C1_tf32_ref

        shard_rows = M // W
        max_err_vs_tf32_ref = 0.0
        max_err_vs_fp64_ref = 0.0
        pkb_tf32_allclose = True
        for r in range(W):
            got = out_dev[r].cpu()
            exp_tf32 = C_tf32_ref[r * shard_rows : (r + 1) * shard_rows, :]
            exp_fp64 = C_fp64_ref[r * shard_rows : (r + 1) * shard_rows, :]
            max_err_vs_tf32_ref = max(max_err_vs_tf32_ref, float((got.double() - exp_tf32).abs().max().item()))
            max_err_vs_fp64_ref = max(max_err_vs_fp64_ref, float((got.double() - exp_fp64).abs().max().item()))
            if not torch.allclose(got, exp_tf32.float(), atol=1e-4, rtol=1e-4):
                pkb_tf32_allclose = False

        bound_pass = max_err_vs_tf32_ref <= tf32_composed["total_error_bound"]
        bound_ratio = max_err_vs_tf32_ref / tf32_composed["total_error_bound"]
        assert pkb_tf32_allclose and bound_pass, (
            f"{name}: tf32_err={max_err_vs_tf32_ref}, bound={tf32_composed['total_error_bound']}"
        )

        for _ in range(warmup):
            prepared.launch()
        ctx.synchronize()

        torch.cuda.set_device(0)
        start_ev = torch.cuda.Event(enable_timing=True)
        end_ev = torch.cuda.Event(enable_timing=True)
        start_ev.record(torch.cuda.current_stream(0))
        for _ in range(iters):
            prepared.launch()
        torch.cuda.set_device(0)
        end_ev.record(torch.cuda.current_stream(0))
        ctx.synchronize()
        kcert_us = (start_ev.elapsed_time(end_ev) * 1000.0) / iters

        per_gpu_tflops = (2.0 * M * N * K) / (kcert_us * 1e-6) / 1e12

        results.append(
            {
                "name": name,
                "workload": "tp_gemm_reducescatter_tf32",
                "W": W,
                "M": M,
                "N": N,
                "K": K,
                "BM": BM,
                "BN": BN,
                "BK": BK,
                "tiles_T": T,
                "blocks": blocks,
                "threads": binding["block_dim"][0],
                "check_and_emit_ms": float(receipt["compiler_provenance"]["check_and_emit_ms"]),
                "receipt_sha256": receipt["receipt_sha256"],
                "resources": receipt["resources"],
                "sass_audit": receipt["sass_audit"],
                "hmma_instructions": hmma_cnt,
                "zero_grid_barrier_confirmed": receipt["sass_audit"]["MEMBAR.ALL.GPU"] == 0,
                "pkb_tf32_allclose_pass": pkb_tf32_allclose,
                "max_err_vs_tf32_ref": max_err_vs_tf32_ref,
                "max_err_vs_fp64_ref": max_err_vs_fp64_ref,
                "kcert_tf32_composed_bound": tf32_composed["total_error_bound"],
                "kcert_bound_pass": bound_pass,
                "kcert_bound_ratio": bound_ratio,
                "kcert_us": kcert_us,
                "kcert_per_gpu_tflops": per_gpu_tflops,
            }
        )
        print(
            f"[KCert TF32 TP GEMM+RS] {name}: {kcert_us:.2f} us ({per_gpu_tflops:.2f} TFLOPS/GPU) | "
            f"err_tf32={max_err_vs_tf32_ref:.2e} ({bound_ratio*100:.2f}% of bound), err_f64={max_err_vs_fp64_ref:.2e}, "
            f"HMMA={hmma_cnt}, MEMBAR.GPU=0, emit={receipt['compiler_provenance']['check_and_emit_ms']:.2f} ms"
        )
    return results


def _bench_kcert_ring_allgather(ctx: MultiGpuTorchContext) -> list[dict[str, Any]]:
    W = 2
    results: list[dict[str, Any]] = []
    for cfg in ALLGATHER_SHAPES:
        name = cfg["name"]
        N = cfg["N"]
        shard = N // W
        blocks = cfg["blocks"]
        threads = cfg["threads"]
        warmup = cfg["warmup"]
        iters = cfg["iters"]
        dest = BUILD_ROOT / name

        receipt = compile_certified_multigpu_kernel(
            CORE_PATH,
            ["compile", "ring_allgather", str(W), str(N), str(blocks), str(threads)],
            dest,
            profile="a100@v0",
            disassemble=True,
        )
        assert verify_multigpu_receipt(Path(receipt["receipt_path"]))
        binding = receipt["binding"]
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        loaded = ctx.load_cubin(
            cubin_path,
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
        )

        # Upgraded W=2 1-sync direct P2P push: max_ep_per_launch=1
        ws = ctx.allocate_workspace(
            buf_bytes=N * 4,
            num_signal_channels=1,
            max_ep_per_launch=1,
            cooperative=bool(binding["cooperative"]),
        )

        gen = torch.Generator(device="cpu").manual_seed(3000 + N)
        shards_cpu = [torch.randn(shard, generator=gen, dtype=torch.float32) for _ in range(W)]
        shards_dev = [shards_cpu[r].to(f"cuda:{r}") for r in range(W)]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            [
                [
                    ("pointer", shards_dev[r].data_ptr()),
                    ("pointer", ws.peer_buf_ptrs_dev[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in range(W)
            ],
            workspace=ws,
            epoch_arg_index=4,
        )

        for _ in range(16):
            prepared.launch()
        ctx.synchronize()

        expected = torch.cat(shards_cpu, dim=0)
        out0 = ws.payload_bufs[0].view(torch.float32).cpu()
        out1 = ws.payload_bufs[1].view(torch.float32).cpu()
        bit_exact = bool(torch.equal(out0, expected) and torch.equal(out1, expected))
        max_abs_err = float(max((out0 - expected).abs().max().item(), (out1 - expected).abs().max().item()))
        assert bit_exact

        for _ in range(warmup):
            prepared.launch()
        ctx.synchronize()

        torch.cuda.set_device(0)
        start_ev = torch.cuda.Event(enable_timing=True)
        end_ev = torch.cuda.Event(enable_timing=True)
        start_ev.record(torch.cuda.current_stream(0))
        for _ in range(iters):
            prepared.launch()
        torch.cuda.set_device(0)
        end_ev.record(torch.cuda.current_stream(0))
        ctx.synchronize()
        kcert_us = (start_ev.elapsed_time(end_ev) * 1000.0) / iters

        payload_bytes = N * 4
        bus_bw_gbs = ((W - 1) / W) * (payload_bytes / (kcert_us * 1e-6)) / 1e9

        results.append(
            {
                "name": name,
                "workload": "ring_allgather_f32_push",
                "W": W,
                "N": N,
                "payload_bytes": payload_bytes,
                "blocks": blocks,
                "threads": threads,
                "cooperative": bool(binding["cooperative"]),
                "check_and_emit_ms": float(receipt["compiler_provenance"]["check_and_emit_ms"]),
                "receipt_sha256": receipt["receipt_sha256"],
                "resources": receipt["resources"],
                "sass_audit": receipt["sass_audit"],
                "bit_exact": bit_exact,
                "max_abs_err": max_abs_err,
                "kcert_us": kcert_us,
                "kcert_bus_bw_gbs": bus_bw_gbs,
            }
        )
        print(
            f"[KCert 1-Sync Push Ring AG] {name}: {kcert_us:.2f} us ({bus_bw_gbs:.1f} GB/s busbw) | "
            f"bit_exact={bit_exact}, coop={binding['cooperative']}, "
            f"MEMBAR.SYS={receipt['sass_audit']['MEMBAR.ALL.SYS']}, MEMBAR.GPU={receipt['sass_audit']['MEMBAR.ALL.GPU']}, "
            f"emit={receipt['compiler_provenance']['check_and_emit_ms']:.2f} ms"
        )
    return results


def _bench_kcert_tp_gemm_rs_tf32_bk32(ctx: MultiGpuTorchContext) -> list[dict[str, Any]]:
    W = 2
    results: list[dict[str, Any]] = []
    for cfg in GEMM_RS_TF32_BK32_SHAPES:
        name = cfg["name"]
        M, N, K = cfg["M"], cfg["N"], cfg["K"]
        BM, BN, BK = cfg["BM"], cfg["BN"], cfg["BK"]
        blocks = cfg["blocks"]
        warmup = cfg["warmup"]
        iters = cfg["iters"]
        T = (M // BM) * (N // BN)
        dest = BUILD_ROOT / name

        receipt = compile_certified_multigpu_kernel(
            CORE_PATH,
            [
                "compile",
                "tp_gemm_rs_tf32_bk32",
                str(W),
                str(M),
                str(N),
                str(K),
                str(BM),
                str(BN),
                str(blocks),
            ],
            dest,
            profile="a100@v0",
            disassemble=True,
        )
        assert verify_multigpu_receipt(Path(receipt["receipt_path"]))
        assert receipt["sass_audit"]["MEMBAR.ALL.GPU"] == 0, "Expected ZERO whole-GPU grid barriers in BK=32 TP GEMM+RS!"
        hmma_cnt = sum(
            v for k, v in receipt["sass_audit"]["opcode_counts"].items() if k.startswith("HMMA")
        )
        assert hmma_cnt > 0, "Expected A100 TF32 Tensor Core HMMA instructions!"
        binding = receipt["binding"]
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        loaded = ctx.load_cubin(
            cubin_path,
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
            dynamic_smem_bytes=int(binding.get("dynamic_smem_bytes", 0)),
        )

        ws = ctx.allocate_workspace(
            buf_bytes=(W - 1) * (M // W) * N * 4,
            num_signal_channels=2 * T,
            max_ep_per_launch=2,
            cooperative=bool(binding.get("cooperative", False)),
        )

        gen = torch.Generator(device="cpu").manual_seed(4000 + M + N + K)
        scale = 1.0 / (K ** 0.5)
        A_cpu = [torch.randn(M, K, generator=gen, dtype=torch.float32) * scale for _ in range(W)]
        B_cpu = [torch.randn(K, N, generator=gen, dtype=torch.float32) * 0.5 for _ in range(W)]
        A_dev = [A_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        B_dev = [B_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        out_dev = [torch.empty((M // W, N), dtype=torch.float32, device=f"cuda:{r}") for r in range(W)]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            [
                [
                    ("pointer", A_dev[r].data_ptr()),
                    ("pointer", B_dev[r].data_ptr()),
                    ("pointer", out_dev[r].data_ptr()),
                    ("pointer", ws.peer_buf_ptrs_dev[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in range(W)
            ],
            workspace=ws,
            epoch_arg_index=6,
        )

        for _ in range(4):
            prepared.launch()
        ctx.synchronize()

        A_tf32 = [_tf32_rna_tensor(A_cpu[r]) for r in range(W)]
        B_tf32 = [_tf32_rna_tensor(B_cpu[r]) for r in range(W)]
        torch.cuda.set_device(0)
        C0_tf32_ref = A_tf32[0].to("cuda:0", dtype=torch.float64) @ B_tf32[0].to("cuda:0", dtype=torch.float64)
        C1_tf32_ref = A_tf32[1].to("cuda:0", dtype=torch.float64) @ B_tf32[1].to("cuda:0", dtype=torch.float64)
        C_tf32_ref = (C0_tf32_ref + C1_tf32_ref).cpu()
        abs_dot0 = (A_tf32[0].to("cuda:0", dtype=torch.float64).abs() @ B_tf32[0].to("cuda:0", dtype=torch.float64).abs()).max().item()
        abs_dot1 = (A_tf32[1].to("cuda:0", dtype=torch.float64).abs() @ B_tf32[1].to("cuda:0", dtype=torch.float64).abs()).max().item()
        max_abs_dot = float(max(abs_dot0, abs_dot1))
        max_abs_sum_exact = float((C0_tf32_ref.abs() + C1_tf32_ref.abs()).max().item())
        tf32_composed = gemm_collective_error_bound(
            W=W,
            K=int(round(2.5 * K)),
            max_abs_dot_per_rank=max_abs_dot,
            max_abs_sum_exact=max_abs_sum_exact,
        )
        del C0_tf32_ref, C1_tf32_ref

        shard_rows = M // W
        max_err_vs_tf32_ref = 0.0
        pkb_tf32_allclose = True
        for r in range(W):
            got = out_dev[r].cpu()
            exp_tf32 = C_tf32_ref[r * shard_rows : (r + 1) * shard_rows, :]
            max_err_vs_tf32_ref = max(max_err_vs_tf32_ref, float((got.double() - exp_tf32).abs().max().item()))
            if not torch.allclose(got, exp_tf32.float(), atol=2e-4, rtol=2e-4):
                pkb_tf32_allclose = False

        bound_pass = max_err_vs_tf32_ref <= tf32_composed["total_error_bound"]
        bound_ratio = max_err_vs_tf32_ref / tf32_composed["total_error_bound"]
        assert pkb_tf32_allclose and bound_pass, (
            f"{name}: tf32_err={max_err_vs_tf32_ref}, bound={tf32_composed['total_error_bound']}"
        )

        for _ in range(warmup):
            prepared.launch()
        ctx.synchronize()

        torch.cuda.set_device(0)
        start_ev = torch.cuda.Event(enable_timing=True)
        end_ev = torch.cuda.Event(enable_timing=True)
        start_ev.record(torch.cuda.current_stream(0))
        for _ in range(iters):
            prepared.launch()
        torch.cuda.set_device(0)
        end_ev.record(torch.cuda.current_stream(0))
        ctx.synchronize()
        kcert_us = (start_ev.elapsed_time(end_ev) * 1000.0) / iters

        per_gpu_tflops = (2.0 * M * N * K) / (kcert_us * 1e-6) / 1e12

        results.append(
            {
                "name": name,
                "workload": "tp_gemm_rs_tf32_bk32",
                "W": W,
                "M": M,
                "N": N,
                "K": K,
                "BM": BM,
                "BN": BN,
                "BK": BK,
                "tiles_T": T,
                "blocks": blocks,
                "threads": binding["block_dim"][0],
                "dynamic_smem_bytes": int(binding.get("dynamic_smem_bytes", 0)),
                "check_and_emit_ms": float(receipt["compiler_provenance"]["check_and_emit_ms"]),
                "receipt_sha256": receipt["receipt_sha256"],
                "resources": receipt["resources"],
                "sass_audit": receipt["sass_audit"],
                "hmma_instructions": hmma_cnt,
                "zero_grid_barrier_confirmed": receipt["sass_audit"]["MEMBAR.ALL.GPU"] == 0,
                "pkb_tf32_allclose_pass": pkb_tf32_allclose,
                "max_err_vs_tf32_ref": max_err_vs_tf32_ref,
                "kcert_tf32_composed_bound": tf32_composed["total_error_bound"],
                "kcert_bound_pass": bound_pass,
                "kcert_bound_ratio": bound_ratio,
                "kcert_us": kcert_us,
                "kcert_per_gpu_tflops": per_gpu_tflops,
            }
        )
        print(
            f"[KCert BK=32 TP GEMM+RS] {name}: {kcert_us:.2f} us ({per_gpu_tflops:.2f} TFLOPS/GPU) | "
            f"err_tf32={max_err_vs_tf32_ref:.2e} ({bound_ratio*100:.2f}% of bound), "
            f"HMMA={hmma_cnt}, MEMBAR.GPU=0, emit={receipt['compiler_provenance']['check_and_emit_ms']:.2f} ms"
        )
    return results


def _bench_kcert_tp_allgather_gemm_tf32(ctx: MultiGpuTorchContext) -> list[dict[str, Any]]:
    W = 2
    results: list[dict[str, Any]] = []
    for cfg in ALLGATHER_GEMM_TF32_SHAPES:
        name = cfg["name"]
        M, N, K = cfg["M"], cfg["N"], cfg["K"]
        BM, BN, BK = cfg["BM"], cfg["BN"], cfg["BK"]
        blocks = cfg["blocks"]
        warmup = cfg["warmup"]
        iters = cfg["iters"]
        tiles_m = M // BM
        tiles_n = N // BN
        tiles_per_rank = tiles_m // W
        chunk_tiles = tiles_per_rank * tiles_n
        num_sig_channels = tiles_per_rank + (W - 1) * chunk_tiles
        dest = BUILD_ROOT / name

        receipt = compile_certified_multigpu_kernel(
            CORE_PATH,
            [
                "compile",
                "tp_allgather_gemm_tf32",
                str(W),
                str(M),
                str(N),
                str(K),
                str(BM),
                str(BN),
                str(BK),
                str(blocks),
            ],
            dest,
            profile="a100@v0",
            disassemble=True,
        )
        assert verify_multigpu_receipt(Path(receipt["receipt_path"]))
        assert receipt["sass_audit"]["MEMBAR.ALL.GPU"] == 0, "Expected ZERO whole-GPU grid barriers in AllGather+GEMM!"
        hmma_cnt = sum(
            v for k, v in receipt["sass_audit"]["opcode_counts"].items() if k.startswith("HMMA")
        )
        assert hmma_cnt > 0, "Expected A100 TF32 Tensor Core HMMA instructions!"
        binding = receipt["binding"]
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        loaded = ctx.load_cubin(
            cubin_path,
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
            dynamic_smem_bytes=int(binding.get("dynamic_smem_bytes", 0)),
        )

        # Staging holds full gathered A [M, K] f32 per rank; signals have tiles_per_rank + (W-1)*chunk_tiles channels
        ws = ctx.allocate_workspace(
            buf_bytes=M * K * 4,
            num_signal_channels=num_sig_channels,
            max_ep_per_launch=2,
            cooperative=bool(binding.get("cooperative", False)),
        )

        gen = torch.Generator(device="cpu").manual_seed(5000 + M + N + K)
        scale = 1.0 / (K ** 0.5)
        A_shard_cpu = [torch.randn(M // W, K, generator=gen, dtype=torch.float32) * scale for _ in range(W)]
        B_cpu = [torch.randn(K, N, generator=gen, dtype=torch.float32) * 0.5 for _ in range(W)]
        A_shard_dev = [A_shard_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        B_dev = [B_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        C_dev = [torch.empty((M, N), dtype=torch.float32, device=f"cuda:{r}") for r in range(W)]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            [
                [
                    ("pointer", A_shard_dev[r].data_ptr()),
                    ("pointer", B_dev[r].data_ptr()),
                    ("pointer", C_dev[r].data_ptr()),
                    ("pointer", ws.peer_buf_ptrs_dev[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in range(W)
            ],
            workspace=ws,
            epoch_arg_index=6,
        )

        for _ in range(4):
            prepared.launch()
        ctx.synchronize()

        A_full_tf32 = torch.cat([_tf32_rna_tensor(A_shard_cpu[r]) for r in range(W)], dim=0)
        torch.cuda.set_device(0)
        A_full_64 = A_full_tf32.to("cuda:0", dtype=torch.float64)
        A_abs_64 = A_full_64.abs()
        max_err_vs_tf32_ref = 0.0
        max_bound_ratio = 0.0
        max_bound = 0.0
        pkb_tf32_allclose = True
        bound_pass = True
        for r in range(W):
            B_tf32_64 = _tf32_rna_tensor(B_cpu[r]).to("cuda:0", dtype=torch.float64)
            C_ref = (A_full_64 @ B_tf32_64).cpu()
            max_abs_dot = float((A_abs_64 @ B_tf32_64.abs()).max().item())
            max_abs_c = float(C_ref.abs().max().item())
            tf32_bound = gemm_collective_error_bound(
                W=1,
                K=int(round(2.5 * K)),
                max_abs_dot_per_rank=max_abs_dot,
                max_abs_sum_exact=max_abs_c,
            )
            got = C_dev[r].cpu()
            err = float((got.double() - C_ref).abs().max().item())
            max_err_vs_tf32_ref = max(max_err_vs_tf32_ref, err)
            max_bound = max(max_bound, tf32_bound["total_error_bound"])
            max_bound_ratio = max(max_bound_ratio, err / tf32_bound["total_error_bound"])
            if err > tf32_bound["total_error_bound"]:
                bound_pass = False
            if not torch.allclose(got, C_ref.float(), atol=2e-4, rtol=2e-4):
                pkb_tf32_allclose = False
        del A_full_64, A_abs_64

        assert pkb_tf32_allclose and bound_pass, (
            f"{name}: tf32_err={max_err_vs_tf32_ref}, bound={max_bound}"
        )

        for _ in range(warmup):
            prepared.launch()
        ctx.synchronize()

        torch.cuda.set_device(0)
        start_ev = torch.cuda.Event(enable_timing=True)
        end_ev = torch.cuda.Event(enable_timing=True)
        start_ev.record(torch.cuda.current_stream(0))
        for _ in range(iters):
            prepared.launch()
        torch.cuda.set_device(0)
        end_ev.record(torch.cuda.current_stream(0))
        ctx.synchronize()
        kcert_us = (start_ev.elapsed_time(end_ev) * 1000.0) / iters

        per_gpu_tflops = (2.0 * M * N * K) / (kcert_us * 1e-6) / 1e12

        results.append(
            {
                "name": name,
                "workload": "tp_allgather_gemm_tf32",
                "W": W,
                "M": M,
                "N": N,
                "K": K,
                "BM": BM,
                "BN": BN,
                "BK": BK,
                "blocks": blocks,
                "threads": binding["block_dim"][0],
                "dynamic_smem_bytes": int(binding.get("dynamic_smem_bytes", 0)),
                "check_and_emit_ms": float(receipt["compiler_provenance"]["check_and_emit_ms"]),
                "receipt_sha256": receipt["receipt_sha256"],
                "resources": receipt["resources"],
                "sass_audit": receipt["sass_audit"],
                "hmma_instructions": hmma_cnt,
                "zero_grid_barrier_confirmed": receipt["sass_audit"]["MEMBAR.ALL.GPU"] == 0,
                "pkb_tf32_allclose_pass": pkb_tf32_allclose,
                "max_err_vs_tf32_ref": max_err_vs_tf32_ref,
                "kcert_tf32_composed_bound": max_bound,
                "kcert_bound_pass": bound_pass,
                "kcert_bound_ratio": max_bound_ratio,
                "kcert_us": kcert_us,
                "kcert_per_gpu_tflops": per_gpu_tflops,
            }
        )
        print(
            f"[KCert AllGather+GEMM TF32] {name}: {kcert_us:.2f} us ({per_gpu_tflops:.2f} TFLOPS/GPU) | "
            f"err_tf32={max_err_vs_tf32_ref:.2e} ({max_bound_ratio*100:.2f}% of bound), "
            f"HMMA={hmma_cnt}, MEMBAR.GPU=0, emit={receipt['compiler_provenance']['check_and_emit_ms']:.2f} ms"
        )
    return results


def _bench_kcert_tp_gemm_allreduce_rmsnorm_tf32(ctx: MultiGpuTorchContext) -> list[dict[str, Any]]:
    W = 2
    results: list[dict[str, Any]] = []
    for cfg in GEMM_AR_RMSNORM_TF32_SHAPES:
        name = cfg["name"]
        M, N, K = cfg["M"], cfg["N"], cfg["K"]
        blocks = cfg["blocks"]
        eps = float(cfg["eps"])
        if not (math.isfinite(eps) and eps > 0.0):
            raise ValueError(f"{name}: RMSNorm eps must be finite and strictly positive, got {eps!r}")
        warmup = cfg["warmup"]
        iters = cfg["iters"]
        dest = BUILD_ROOT / name

        receipt = compile_certified_multigpu_kernel(
            CORE_PATH,
            [
                "compile",
                "tp_gemm_allreduce_rmsnorm_tf32",
                str(W),
                str(M),
                str(N),
                str(K),
                str(blocks),
            ],
            dest,
            profile="a100@v0",
            disassemble=True,
        )
        assert verify_multigpu_receipt(Path(receipt["receipt_path"]))
        hmma_cnt = sum(
            v for k, v in receipt["sass_audit"]["opcode_counts"].items() if k.startswith("HMMA")
        )
        assert hmma_cnt > 0, "Expected A100 TF32 Tensor Core HMMA instructions!"
        assert receipt["sass_audit"]["MEMBAR.ALL.SYS"] >= 2, "Expected >= 2 MEMBAR.ALL.SYS in GEMM+AR+RMSNorm!"
        binding = receipt["binding"]
        cubin_path = Path(receipt["files"]["cubin"]["path"])
        loaded = ctx.load_cubin(
            cubin_path,
            binding["entry_point"],
            expected_sha256=receipt["files"]["cubin"]["sha256"],
            dynamic_smem_bytes=int(binding.get("dynamic_smem_bytes", 0)),
        )

        # Staging holds (W - 1) * (M / W) * N f32s; peer_bufs has 2*W pointers [stg_0..stg_{W-1}, Y_0..Y_{W-1}]
        ws = ctx.allocate_workspace(
            buf_bytes=(W - 1) * (M // W) * N * 4,
            num_signal_channels=1,
            max_ep_per_launch=2,
            cooperative=bool(binding["cooperative"]),
        )

        gen = torch.Generator(device="cpu").manual_seed(6000 + M + N + K)
        scale = 1.0 / (K ** 0.5)
        A_cpu = [torch.randn(M, K, generator=gen, dtype=torch.float32) * scale for _ in range(W)]
        B_cpu = [torch.randn(K, N, generator=gen, dtype=torch.float32) * 0.5 for _ in range(W)]
        gamma_cpu = torch.randn(N, generator=gen, dtype=torch.float32) * 0.25 + 1.0

        A_dev = [A_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        B_dev = [B_cpu[r].to(f"cuda:{r}").contiguous() for r in range(W)]
        gamma_dev = [gamma_cpu.to(f"cuda:{r}").contiguous() for r in range(W)]
        Y_dev = [torch.empty((M, N), dtype=torch.float32, device=f"cuda:{r}") for r in range(W)]

        peer_and_y_ptrs = [_ptr_i64(ws.payload_bufs[r].data_ptr()) for r in range(W)] + [
            _ptr_i64(Y_dev[r].data_ptr()) for r in range(W)
        ]
        peer_tables = [
            torch.tensor(peer_and_y_ptrs, dtype=torch.int64, device=f"cuda:{r}") for r in range(W)
        ]

        prepared = ctx.prepare_launch(
            loaded,
            binding,
            [
                [
                    ("pointer", A_dev[r].data_ptr()),
                    ("pointer", B_dev[r].data_ptr()),
                    ("pointer", gamma_dev[r].data_ptr()),
                    ("pointer", Y_dev[r].data_ptr()),
                    ("pointer", peer_tables[r].data_ptr()),
                    ("pointer", ws.sig_buf_ptrs_dev[r].data_ptr()),
                    ("f32", eps),
                    ("i32", r),
                    ("i32", 0),
                ]
                for r in range(W)
            ],
            workspace=ws,
            epoch_arg_index=8,
        )

        for _ in range(4):
            prepared.launch()
        ctx.synchronize()

        A_tf32 = [_tf32_rna_tensor(A_cpu[r]) for r in range(W)]
        B_tf32 = [_tf32_rna_tensor(B_cpu[r]) for r in range(W)]
        torch.cuda.set_device(0)
        X_tf32_64 = (
            A_tf32[0].to("cuda:0", dtype=torch.float64) @ B_tf32[0].to("cuda:0", dtype=torch.float64)
            + A_tf32[1].to("cuda:0", dtype=torch.float64) @ B_tf32[1].to("cuda:0", dtype=torch.float64)
        )
        rms_64 = torch.sqrt(X_tf32_64.pow(2).mean(dim=-1, keepdim=True) + eps)
        Y_ref_64 = ((X_tf32_64 / rms_64) * gamma_cpu.to("cuda:0", dtype=torch.float64).unsqueeze(0)).cpu()
        del X_tf32_64, rms_64

        y0 = Y_dev[0].cpu()
        y1 = Y_dev[1].cpu()
        all_finite = bool(torch.isfinite(y0).all().item() and torch.isfinite(y1).all().item())
        rank_bit_identical = bool(torch.equal(y0, y1))
        max_err_vs_tf32_ref = float((y0.double() - Y_ref_64).abs().max().item())
        pkb_tf32_allclose = bool(torch.allclose(y0, Y_ref_64.float(), atol=2e-4, rtol=2e-4))
        assert all_finite and rank_bit_identical and pkb_tf32_allclose, (
            f"{name}: finite={all_finite}, bit_eq={rank_bit_identical}, err={max_err_vs_tf32_ref}"
        )

        for _ in range(warmup):
            prepared.launch()
        ctx.synchronize()

        torch.cuda.set_device(0)
        start_ev = torch.cuda.Event(enable_timing=True)
        end_ev = torch.cuda.Event(enable_timing=True)
        start_ev.record(torch.cuda.current_stream(0))
        for _ in range(iters):
            prepared.launch()
        torch.cuda.set_device(0)
        end_ev.record(torch.cuda.current_stream(0))
        ctx.synchronize()
        kcert_us = (start_ev.elapsed_time(end_ev) * 1000.0) / iters

        per_gpu_tflops = (2.0 * M * N * K) / (kcert_us * 1e-6) / 1e12

        results.append(
            {
                "name": name,
                "workload": "tp_gemm_allreduce_rmsnorm_tf32",
                "W": W,
                "M": M,
                "N": N,
                "K": K,
                "eps": eps,
                "blocks": blocks,
                "threads": binding["block_dim"][0],
                "cooperative": bool(binding["cooperative"]),
                "dynamic_smem_bytes": int(binding.get("dynamic_smem_bytes", 0)),
                "check_and_emit_ms": float(receipt["compiler_provenance"]["check_and_emit_ms"]),
                "receipt_sha256": receipt["receipt_sha256"],
                "resources": receipt["resources"],
                "sass_audit": receipt["sass_audit"],
                "hmma_instructions": hmma_cnt,
                "all_finite": all_finite,
                "rank_bit_identical": rank_bit_identical,
                "pkb_tf32_allclose_pass": pkb_tf32_allclose,
                "max_err_vs_tf32_ref": max_err_vs_tf32_ref,
                "kcert_us": kcert_us,
                "kcert_per_gpu_tflops": per_gpu_tflops,
            }
        )
        print(
            f"[KCert GEMM+AR+RMSNorm TF32] {name}: {kcert_us:.2f} us ({per_gpu_tflops:.2f} TFLOPS/GPU) | "
            f"err_tf32={max_err_vs_tf32_ref:.2e}, bit_eq={rank_bit_identical}, "
            f"HMMA={hmma_cnt}, MEMBAR.SYS={receipt['sass_audit']['MEMBAR.ALL.SYS']}, "
            f"emit={receipt['compiler_provenance']['check_and_emit_ms']:.2f} ms"
        )
    return results


def _nccl_worker(rank: int, world_size: int, port: int, out_file: str) -> None:
    os.environ["MASTER_ADDR"] = "127.0.0.1"
    os.environ["MASTER_PORT"] = str(port)
    torch.cuda.set_device(rank)
    # Enable TF32 Tensor Cores on PyTorch cuBLAS for apples-to-apples TF32 comparison!
    torch.backends.cuda.matmul.allow_tf32 = True
    torch.backends.cudnn.allow_tf32 = True
    dist.init_process_group(backend="nccl", rank=rank, world_size=world_size)
    try:
        nccl_results: dict[str, dict[str, float]] = {}

        # 1. NCCL AllReduce
        for cfg in ALLREDUCE_SHAPES:
            N = cfg["N"]
            x = torch.randn(N, dtype=torch.float32, device=f"cuda:{rank}")
            y = torch.empty_like(x)
            for _ in range(cfg["warmup"]):
                y.copy_(x)
                dist.all_reduce(y, op=dist.ReduceOp.SUM)
            torch.cuda.synchronize(rank)
            dist.barrier()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            s.record()
            for _ in range(cfg["iters"]):
                y.copy_(x)
                dist.all_reduce(y, op=dist.ReduceOp.SUM)
            e.record()
            torch.cuda.synchronize(rank)
            us = (s.elapsed_time(e) * 1000.0) / cfg["iters"]
            nccl_results[cfg["name"]] = {"nccl_us": us}

        # 2. PyTorch TF32 cuBLAS matmul + NCCL reduce_scatter_tensor (unoverlapped PKB baseline)
        for cfg in GEMM_RS_TF32_SHAPES:
            M, N, K = cfg["M"], cfg["N"], cfg["K"]
            A = torch.randn(M, K, dtype=torch.float32, device=f"cuda:{rank}") * (1.0 / (K ** 0.5))
            B = torch.randn(K, N, dtype=torch.float32, device=f"cuda:{rank}") * 0.5
            out = torch.empty((M // world_size, N), dtype=torch.float32, device=f"cuda:{rank}")
            for _ in range(cfg["warmup"]):
                partial = torch.matmul(A, B)
                dist.reduce_scatter_tensor(out, partial, op=dist.ReduceOp.SUM)
            torch.cuda.synchronize(rank)
            dist.barrier()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            s.record()
            for _ in range(cfg["iters"]):
                partial = torch.matmul(A, B)
                dist.reduce_scatter_tensor(out, partial, op=dist.ReduceOp.SUM)
            e.record()
            torch.cuda.synchronize(rank)
            us = (s.elapsed_time(e) * 1000.0) / cfg["iters"]

            # Breakdown: standalone PyTorch TF32 GEMM vs standalone NCCL reduce_scatter_tensor
            s1 = torch.cuda.Event(enable_timing=True)
            e1 = torch.cuda.Event(enable_timing=True)
            s1.record()
            for _ in range(cfg["iters"]):
                partial = torch.matmul(A, B)
            e1.record()
            torch.cuda.synchronize(rank)
            gemm_only_us = (s1.elapsed_time(e1) * 1000.0) / cfg["iters"]

            dist.barrier()
            s2 = torch.cuda.Event(enable_timing=True)
            e2 = torch.cuda.Event(enable_timing=True)
            s2.record()
            for _ in range(cfg["iters"]):
                dist.reduce_scatter_tensor(out, partial, op=dist.ReduceOp.SUM)
            e2.record()
            torch.cuda.synchronize(rank)
            rs_only_us = (s2.elapsed_time(e2) * 1000.0) / cfg["iters"]
            nccl_results[cfg["name"]] = {
                "nccl_us": us,
                "pytorch_tf32_gemm_only_us": gemm_only_us,
                "nccl_rs_only_us": rs_only_us,
            }

        # 3. NCCL AllGather
        for cfg in ALLGATHER_SHAPES:
            N = cfg["N"]
            shard = N // world_size
            inp = torch.randn(shard, dtype=torch.float32, device=f"cuda:{rank}")
            out = torch.empty(N, dtype=torch.float32, device=f"cuda:{rank}")
            for _ in range(cfg["warmup"]):
                dist.all_gather_into_tensor(out, inp)
            torch.cuda.synchronize(rank)
            dist.barrier()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            s.record()
            for _ in range(cfg["iters"]):
                dist.all_gather_into_tensor(out, inp)
            e.record()
            torch.cuda.synchronize(rank)
            us = (s.elapsed_time(e) * 1000.0) / cfg["iters"]
            nccl_results[cfg["name"]] = {"nccl_us": us}

        # 4. PyTorch TF32 cuBLAS matmul + NCCL reduce_scatter_tensor (BK=32 shapes)
        for cfg in GEMM_RS_TF32_BK32_SHAPES:
            M, N, K = cfg["M"], cfg["N"], cfg["K"]
            A = torch.randn(M, K, dtype=torch.float32, device=f"cuda:{rank}") * (1.0 / (K ** 0.5))
            B = torch.randn(K, N, dtype=torch.float32, device=f"cuda:{rank}") * 0.5
            out = torch.empty((M // world_size, N), dtype=torch.float32, device=f"cuda:{rank}")
            for _ in range(cfg["warmup"]):
                partial = torch.matmul(A, B)
                dist.reduce_scatter_tensor(out, partial, op=dist.ReduceOp.SUM)
            torch.cuda.synchronize(rank)
            dist.barrier()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            s.record()
            for _ in range(cfg["iters"]):
                partial = torch.matmul(A, B)
                dist.reduce_scatter_tensor(out, partial, op=dist.ReduceOp.SUM)
            e.record()
            torch.cuda.synchronize(rank)
            us = (s.elapsed_time(e) * 1000.0) / cfg["iters"]

            s1 = torch.cuda.Event(enable_timing=True)
            e1 = torch.cuda.Event(enable_timing=True)
            s1.record()
            for _ in range(cfg["iters"]):
                partial = torch.matmul(A, B)
            e1.record()
            torch.cuda.synchronize(rank)
            gemm_only_us = (s1.elapsed_time(e1) * 1000.0) / cfg["iters"]

            dist.barrier()
            s2 = torch.cuda.Event(enable_timing=True)
            e2 = torch.cuda.Event(enable_timing=True)
            s2.record()
            for _ in range(cfg["iters"]):
                dist.reduce_scatter_tensor(out, partial, op=dist.ReduceOp.SUM)
            e2.record()
            torch.cuda.synchronize(rank)
            rs_only_us = (s2.elapsed_time(e2) * 1000.0) / cfg["iters"]
            nccl_results[cfg["name"]] = {
                "nccl_us": us,
                "pytorch_tf32_gemm_only_us": gemm_only_us,
                "nccl_rs_only_us": rs_only_us,
            }

        # 5. NCCL all_gather_into_tensor + PyTorch TF32 cuBLAS matmul (AllGather + GEMM baseline)
        for cfg in ALLGATHER_GEMM_TF32_SHAPES:
            M, N, K = cfg["M"], cfg["N"], cfg["K"]
            A_shard = torch.randn(M // world_size, K, dtype=torch.float32, device=f"cuda:{rank}") * (1.0 / (K ** 0.5))
            A_full = torch.empty((M, K), dtype=torch.float32, device=f"cuda:{rank}")
            B = torch.randn(K, N, dtype=torch.float32, device=f"cuda:{rank}") * 0.5
            for _ in range(cfg["warmup"]):
                dist.all_gather_into_tensor(A_full, A_shard)
                _ = torch.matmul(A_full, B)
            torch.cuda.synchronize(rank)
            dist.barrier()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            s.record()
            for _ in range(cfg["iters"]):
                dist.all_gather_into_tensor(A_full, A_shard)
                _ = torch.matmul(A_full, B)
            e.record()
            torch.cuda.synchronize(rank)
            us = (s.elapsed_time(e) * 1000.0) / cfg["iters"]

            dist.barrier()
            s1 = torch.cuda.Event(enable_timing=True)
            e1 = torch.cuda.Event(enable_timing=True)
            s1.record()
            for _ in range(cfg["iters"]):
                dist.all_gather_into_tensor(A_full, A_shard)
            e1.record()
            torch.cuda.synchronize(rank)
            ag_only_us = (s1.elapsed_time(e1) * 1000.0) / cfg["iters"]

            s2 = torch.cuda.Event(enable_timing=True)
            e2 = torch.cuda.Event(enable_timing=True)
            s2.record()
            for _ in range(cfg["iters"]):
                _ = torch.matmul(A_full, B)
            e2.record()
            torch.cuda.synchronize(rank)
            gemm_only_us = (s2.elapsed_time(e2) * 1000.0) / cfg["iters"]
            nccl_results[cfg["name"]] = {
                "nccl_us": us,
                "nccl_ag_only_us": ag_only_us,
                "pytorch_tf32_gemm_only_us": gemm_only_us,
            }

        # 6. PyTorch TF32 cuBLAS matmul + NCCL all_reduce + PyTorch RMSNorm baseline
        rms_norm_fn = getattr(torch.nn.functional, "rms_norm", None)
        for cfg in GEMM_AR_RMSNORM_TF32_SHAPES:
            M, N, K = cfg["M"], cfg["N"], cfg["K"]
            eps = float(cfg["eps"])
            A = torch.randn(M, K, dtype=torch.float32, device=f"cuda:{rank}") * (1.0 / (K ** 0.5))
            B = torch.randn(K, N, dtype=torch.float32, device=f"cuda:{rank}") * 0.5
            gamma = torch.randn(N, dtype=torch.float32, device=f"cuda:{rank}") * 0.25 + 1.0

            def _apply_rmsnorm(x: torch.Tensor) -> torch.Tensor:
                if rms_norm_fn is not None:
                    return rms_norm_fn(x, (N,), weight=gamma, eps=eps)
                return x * torch.rsqrt(x.pow(2).mean(dim=-1, keepdim=True) + eps) * gamma

            for _ in range(cfg["warmup"]):
                partial = torch.matmul(A, B)
                dist.all_reduce(partial, op=dist.ReduceOp.SUM)
                _ = _apply_rmsnorm(partial)
            torch.cuda.synchronize(rank)
            dist.barrier()
            s = torch.cuda.Event(enable_timing=True)
            e = torch.cuda.Event(enable_timing=True)
            s.record()
            for _ in range(cfg["iters"]):
                partial = torch.matmul(A, B)
                dist.all_reduce(partial, op=dist.ReduceOp.SUM)
                _ = _apply_rmsnorm(partial)
            e.record()
            torch.cuda.synchronize(rank)
            us = (s.elapsed_time(e) * 1000.0) / cfg["iters"]

            s1 = torch.cuda.Event(enable_timing=True)
            e1 = torch.cuda.Event(enable_timing=True)
            s1.record()
            for _ in range(cfg["iters"]):
                partial = torch.matmul(A, B)
            e1.record()
            torch.cuda.synchronize(rank)
            gemm_only_us = (s1.elapsed_time(e1) * 1000.0) / cfg["iters"]

            dist.barrier()
            s2 = torch.cuda.Event(enable_timing=True)
            e2 = torch.cuda.Event(enable_timing=True)
            s2.record()
            for _ in range(cfg["iters"]):
                dist.all_reduce(partial, op=dist.ReduceOp.SUM)
            e2.record()
            torch.cuda.synchronize(rank)
            ar_only_us = (s2.elapsed_time(e2) * 1000.0) / cfg["iters"]

            s3 = torch.cuda.Event(enable_timing=True)
            e3 = torch.cuda.Event(enable_timing=True)
            s3.record()
            for _ in range(cfg["iters"]):
                _ = _apply_rmsnorm(partial)
            e3.record()
            torch.cuda.synchronize(rank)
            rmsnorm_only_us = (s3.elapsed_time(e3) * 1000.0) / cfg["iters"]

            nccl_results[cfg["name"]] = {
                "nccl_us": us,
                "pytorch_tf32_gemm_only_us": gemm_only_us,
                "nccl_ar_only_us": ar_only_us,
                "pytorch_rmsnorm_only_us": rmsnorm_only_us,
            }

        if rank == 0:
            Path(out_file).write_text(json.dumps(nccl_results, indent=2) + "\n")
    finally:
        dist.destroy_process_group()


def _render_markdown(payload: dict[str, Any]) -> str:
    hw = payload["hardware"]
    neg = payload["negative_protocol_checks"]
    lines = [
        "# Certified Multi-GPU Compilation: ParallelKernelBench Tensor-Parallel Subset (2× A100 NV12, TF32 + P2P Push)",
        "",
        "End-to-end certified multi-GPU compilation from KCert's extracted native OCaml verifier (`outputs/public/multigpu_core`) → MLIR 22.1.8 → `mlir-opt` → `validate_ptx` → `ptxas 12.3 (-arch=sm_80 -O3 --fmad=false)` → signed `build.json` cubin receipts → live execution over **2× NVIDIA A100 80GB PCIe (NV12)** vs. **PyTorch 2.11 (TF32 enabled) + NCCL**.",
        "",
        "## Hardware & Toolchain",
        f"- **GPUs:** {hw['world_size']}× {hw['gpu_name']} (`sm_80`, NV12 12 bonded NVLinks, bidirectional P2P access & native atomics verified)",
        f"- **PyTorch / NCCL:** PyTorch `{hw['torch_version']}` with **`allow_tf32 = True`** (cuBLAS TF32 Tensor Cores + NCCL)",
        f"- **Verified OCaml Core:** `outputs/public/multigpu_core` — **{neg['total_negative_protocols']}/{neg['total_negative_protocols']} unsafe protocols statically rejected** in `<= {neg['max_check_ms']:.4f} ms`",
        "",
        "## 1. PKB-TP-1: Certified 2-Sync P2P-Push Two-Shot AllReduce (`@kcert_twoshot_allreduce_f32`) vs. PyTorch + NCCL",
        "",
        "Verified by `twoshot_push_protocol_ok` (`CRemoteWrite` direct push, 2 sync rounds, 4× ILP `vector<4xf32>`, single-CTA `SettleCta` fast path at 64 KB with `MEMBAR.GPU = 0`).",
        "",
        "| Case | Payload | Launch | Emit+Check | KCert (μs) | PyTorch+NCCL (μs) | Speedup | KCert BusBW | Max Err vs FP64 | Bound Viol. | Bit-Eq Ranks |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for r in payload["twoshot_allreduce"]:
        launch_s = f"`{r['blocks']}×{r['threads']}`" + (" (SettleCta)" if not r["cooperative"] else " (coop)")
        lines.append(
            f"| `{r['name']}` | {r['payload_bytes'] // 1024} KB | {launch_s} | {r['check_and_emit_ms']:.2f} ms | "
            f"**{r['kcert_us']:.1f}** | {r['nccl_us']:.1f} | **{r['speedup_vs_nccl']:.2f}×** | "
            f"{r['kcert_bus_bw_gbs']:.1f} GB/s | `{r['max_abs_err_vs_f64']:.2e}` | `{r['kcert_bound_violations']}` | `{r['rank_bit_identical']}` |"
        )

    lines += [
        "",
        "## 2. PKB-TP-2: Certified A100 TF32 Tensor Core Fused `TP GEMM + ReduceScatter` (`@kcert_tp_gemm_reducescatter_tf32`) vs. PyTorch TF32 `matmul` + NCCL `reduce_scatter_tensor`",
        "",
        "Uses A100 TF32 Tensor Cores (`nvvm.mma.sync m16n8k8` → `HMMA.1688.F32.TF32`), `nvvm.ldmatrix` (`LDSM.16.M88.4`), 3-stage `nvvm.cp.async.shared.global` (`LDGSTS`) padded SMEM pipeline, full-duplex interleaved tile ownership, NVLink P2P push (`CRemoteWrite`), and **zero whole-GPU grid barrier** (`MEMBAR.ALL.GPU = 0`, `stack_bytes = 0` on every cubin).",
        "",
        "| Case | Shape `(M, N, K)` | Tile / Grid | Emit+Check | KCert TF32 Fused (μs) | PyTorch TF32+NCCL (μs) | (TF32 GEMM / NCCL RS) | Speedup | KCert TFLOPS/GPU | Err vs TF32 Ref (% Bound) | `HMMA` / `MEMBAR.GPU` |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for r in payload["tp_gemm_reducescatter_tf32"]:
        lines.append(
            f"| `{r['name']}` | `({r['M']}, {r['N']}, {r['K']})` | `{r['BM']}×{r['BN']}×{r['BK']}` / `b={r['blocks']}` | {r['check_and_emit_ms']:.2f} ms | "
            f"**{r['kcert_us']:.1f}** | {r['nccl_us']:.1f} | ({r['pytorch_tf32_gemm_only_us']:.1f} / {r['nccl_rs_only_us']:.1f} μs) | "
            f"**{r['speedup_vs_nccl']:.2f}×** | {r['kcert_per_gpu_tflops']:.1f} | `{r['max_err_vs_tf32_ref']:.2e}` ({r['kcert_bound_ratio']*100:.2f}%) | `{r['hmma_instructions']}` / `0` |"
        )

    lines += [
        "",
        "## 3. PKB-TP-3: Certified 1-Sync P2P-Push Ring `AllGather` (`@kcert_ring_allgather_f32`) vs. PyTorch + NCCL",
        "",
        "Verified by `ring_allgather_2gpu_protocol_ok` (`CRemoteWrite` direct push into peer output buffer, 1 single `.sys` sync boundary for `W = 2`, 4× ILP `vector<4xf32>`, single-CTA `SettleCta` fast path at 64 KB with `MEMBAR.GPU = 0`).",
        "",
        "| Case | Payload | Launch | Emit+Check | KCert Push (μs) | PyTorch+NCCL (μs) | Speedup | KCert BusBW | Bit-Exact vs Ref |",
        "| --- | --- | --- | --- | --- | --- | --- | --- | --- |",
    ]
    for r in payload["ring_allgather"]:
        launch_s = f"`{r['blocks']}×{r['threads']}`" + (" (SettleCta)" if not r["cooperative"] else " (coop)")
        lines.append(
            f"| `{r['name']}` | {r['payload_bytes'] // 1024} KB | {launch_s} | {r['check_and_emit_ms']:.2f} ms | "
            f"**{r['kcert_us']:.1f}** | {r['nccl_us']:.1f} | **{r['speedup_vs_nccl']:.2f}×** | "
            f"{r['kcert_bus_bw_gbs']:.1f} GB/s | `{r['bit_exact']}` |"
        )

    lines += [
        "",
        "## 4. PKB-TP-4 & PKB-TP-5: Certified `BK=32` Swizzled-SMEM Fused Kernels (`MultiGpuFusedKernels.v`) vs. PyTorch TF32 + NCCL",
        "",
        "Verified by `tp_gemm_rs_tf32_bk32_labelled_text_certified`, `tp_allgather_gemm_tf32_labelled_text_certified`, and `tp_gemm_allreduce_rmsnorm_tf32_labelled_text_certified` (all `Closed under the global context`, `stack_bytes = 0`, `local_bytes = 0`, `validate_ptx` PASS).",
        "",
        "| Certified Kernel & Shape | Config | Emit+Check | KCert Latency (TFLOPS/GPU) | PyTorch TF32 + NCCL | Speedup | Max Abs Err vs TF32 Ref | SASS Audit |",
        "| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |",
    ]
    for r in payload.get("tp_gemm_rs_tf32_bk32", []):
        lines.append(
            f"| **`tp_gemm_rs_tf32_bk32`** `{r['M']}×{r['N']}×{r['K']}` | `{r['BM']}×{r['BN']}, BK={r['BK']}, b={r['blocks']}` | "
            f"{r['check_and_emit_ms']:.2f} ms | **{r['kcert_us']:.1f} μs** ({r['kcert_per_gpu_tflops']:.1f} TF) | "
            f"{r['nccl_us']:.1f} μs | **{r['speedup_vs_nccl']:.2f}×** | `{r['max_err_vs_tf32_ref']:.2e}` | "
            f"`{r['hmma_instructions']} HMMA`, `MEMBAR.GPU = {r['sass_audit']['MEMBAR.ALL.GPU']}` |"
        )
    for r in payload.get("tp_allgather_gemm_tf32", []):
        lines.append(
            f"| **`tp_allgather_gemm_tf32`** `{r['M']}×{r['N']}×{r['K']}` | `{r['BM']}×{r['BN']}, BK={r['BK']}, b={r['blocks']}` | "
            f"{r['check_and_emit_ms']:.2f} ms | **{r['kcert_us']:.1f} μs** ({r['kcert_per_gpu_tflops']:.1f} TF) | "
            f"{r['nccl_us']:.1f} μs | **{r['speedup_vs_nccl']:.2f}×** | `{r['max_err_vs_tf32_ref']:.2e}` | "
            f"`{r['hmma_instructions']} HMMA`, `MEMBAR.GPU = {r['sass_audit']['MEMBAR.ALL.GPU']}` |"
        )
    for r in payload.get("tp_gemm_allreduce_rmsnorm_tf32", []):
        lines.append(
            f"| **`tp_gemm_allreduce_rmsnorm_tf32`** `{r['M']}×{r['N']}×{r['K']}` | `b={r['blocks']}` | "
            f"{r['check_and_emit_ms']:.2f} ms | **{r['kcert_us']:.1f} μs** ({r['kcert_per_gpu_tflops']:.1f} TF) | "
            f"{r['nccl_us']:.1f} μs | **{r['speedup_vs_nccl']:.2f}×** | `{r['max_err_vs_tf32_ref']:.2e}` (`bit_eq={r['rank_bit_identical']}`) | "
            f"`{r['hmma_instructions']} HMMA`, `MEMBAR.SYS = {r['sass_audit']['MEMBAR.ALL.SYS']}` |"
        )

    lines += [
        "",
        "## 5. Verification & Hardware Hygiene",
        "- All cubins compiled strictly from extracted Rocq emitters (`outputs/public/multigpu_core`) → `mlir-opt 22.1.8` → `validate_ptx` → `ptxas 12.3 (-arch=sm_80 -O3 --fmad=false)` with signed `build.json` receipts, `stack_bytes = 0`, `local_bytes = 0`, and `cuobjdump --dump-sass` verification.",
        "- Every benchmark ran across 50–200 back-to-back GPU launches using `SignalEpochManager` with **zero host sync and zero signal-buffer reset** (`P_M2` `launch_gen_epoch_separation`).",
        "",
    ]
    return "\n".join(lines)


def main() -> None:
    if not CORE_PATH.is_file():
        raise SystemExit(f"Missing {CORE_PATH}; run python3 src/extract/build_multigpu.py first.")
    BUILD_ROOT.mkdir(parents=True, exist_ok=True)

    print("=== Step 1: Verified OCaml Negative Protocol Checks ===")
    neg = _run_negative_protocol_checks()
    print(f"All {neg['total_negative_protocols']} bad protocols rejected (max {neg['max_check_ms']:.4f} ms)")

    print("\n=== Step 2: Certified KCert Compilation & Live 2x A100 NV12 Execution (TF32 + P2P Push) ===")
    with MultiGpuTorchContext((0, 1), require_native_atomics=True) as ctx:
        ar_res = _bench_kcert_twoshot_allreduce(ctx)
        grs_res = _bench_kcert_tp_gemm_rs_tf32(ctx)
        ag_res = _bench_kcert_ring_allgather(ctx)
        bk32_res = _bench_kcert_tp_gemm_rs_tf32_bk32(ctx)
        agg_res = _bench_kcert_tp_allgather_gemm_tf32(ctx)
        rms_res = _bench_kcert_tp_gemm_allreduce_rmsnorm_tf32(ctx)
    torch.cuda.empty_cache()

    print("\n=== Step 3: Live 2x A100 NV12 PyTorch 2.11 (TF32 Enabled) + NCCL Baseline ===")
    port = _free_port()
    with tempfile.NamedTemporaryFile(suffix=".json", delete=False) as tf:
        nccl_tmp = tf.name
    try:
        mp.spawn(_nccl_worker, args=(2, port, nccl_tmp), nprocs=2, join=True)
        nccl_data = json.loads(Path(nccl_tmp).read_text())
    finally:
        if os.path.exists(nccl_tmp):
            os.unlink(nccl_tmp)

    for grp in (ar_res, grs_res, ag_res, bk32_res, agg_res, rms_res):
        for r in grp:
            n_entry = nccl_data[r["name"]]
            r["nccl_us"] = float(n_entry["nccl_us"])
            r["speedup_vs_nccl"] = r["nccl_us"] / r["kcert_us"]
            for extra_key in (
                "pytorch_tf32_gemm_only_us",
                "nccl_rs_only_us",
                "nccl_ag_only_us",
                "nccl_ar_only_us",
                "pytorch_rmsnorm_only_us",
            ):
                if extra_key in n_entry:
                    r[extra_key] = float(n_entry[extra_key])
            print(
                f"  {r['name']:44s} | KCert: {r['kcert_us']:7.1f} us | "
                f"PyTorch(TF32)+NCCL: {r['nccl_us']:7.1f} us | Speedup: {r['speedup_vs_nccl']:.2f}x"
            )

    payload = {
        "schema": "kcert.parallelkernelbench-tp-tf32-results/v3",
        "hardware": {
            "world_size": 2,
            "gpu_name": torch.cuda.get_device_name(0),
            "torch_version": torch.__version__,
            "pytorch_allow_tf32": True,
        },
        "negative_protocol_checks": neg,
        "twoshot_allreduce": ar_res,
        "tp_gemm_reducescatter_tf32": grs_res,
        "ring_allgather": ag_res,
        "tp_gemm_rs_tf32_bk32": bk32_res,
        "tp_allgather_gemm_tf32": agg_res,
        "tp_gemm_allreduce_rmsnorm_tf32": rms_res,
    }
    OUT_JSON.write_text(json.dumps(payload, indent=2) + "\n")
    OUT_MD.write_text(_render_markdown(payload))
    print(f"\nWrote {OUT_JSON} and {OUT_MD}")


if __name__ == "__main__":
    main()
