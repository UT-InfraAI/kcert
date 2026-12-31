#!/usr/bin/env python3
"""Google TPU (tpu_v5e & tpu_v6e) Anchor & Fusion Kernel Numerical & Latency Benchmark.

Compiles all 12 TPU anchor & fused workloads end-to-end from sequential ``scf.for`` MLIR
through KCert's unified tile compiler (``kcert.Session`` -> ``kcert.lower_tile``
-> ``MosaicAtomicPrinter.v`` + ``verify_mosaic_dma_manifest``):
1. ``bf16_gemm``
2. ``rmsnorm``
3. ``online_softmax``
4. ``fused_online_sdpa`` (overlapped K+V async DMA)
5. ``bf16_gemm_pingpong`` (4-semaphore double-buffered ping-pong K-loop)
6. ``fused_add_rmsnorm_matmul`` (``[add, rmsnorm, gemm]``)
7. ``fused_matmul_add_rmsnorm`` (``[gemm, add, rmsnorm]``)
8. ``fused_bmm_softmax`` (``[bmm, softmax]``, batched)
9. ``fused_swiglu_4stage`` (``[gemm_gate, gemm_up, silu_mul, gemm_down]``)
10. ``fused_lora`` (``[gemm_w, gemm_a, gemm_b_add]``)
11. ``rope`` (split-half RoPE)
12. ``adamw`` (4-in, 3-out VPU FP32 optimizer step)

Supports ``--sim`` for local dry-run execution of the emitted ``.tpu.mlir``
kernels against ``test/tpu/mosaic_sim.py`` and default non-``--sim`` mode which
compiles & validates the emitted ``.tpu.mlir`` + DMA manifest and benchmarks a
``@jax.jit`` reference baseline on TPU (clearly labeled as
``jax_reference_baseline_with_validated_mosaic_artifact`` with
``mosaic_mlir_executed_on_hardware=False``).
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import re
import sys
import tempfile
import time
from typing import Any, Sequence

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "tpu"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
from runtime.backend.mosaic_tpu import (  # noqa: E402
    validate_mosaic_mlir,
    verify_mosaic_dma_manifest,
)
import mosaic_sim  # noqa: E402
import scf_workloads as sw  # noqa: E402

TILE_POLICIES = ("exact", "bounded")


def _mosaic_hbm_arg_names(mlir: str) -> list[str]:
    m = re.search(r"func\.func\s+@\w+\(([^)]*)\)", mlir)
    if m is None:
        raise ValueError(f"Missing func.func signature in emitted Mosaic MLIR:\n{mlir[:300]}")
    return re.findall(r"%([A-Za-z_][A-Za-z0-9_]*)\s*:", m.group(1))


def _compile_tpu_workload(
    mlir: str,
    contract: dict[str, Any],
    stages: str | Sequence[str],
    *,
    tpu_arch: str,
    symbol: str,
    build_root: Path,
    schedule: TileSchedule | None = None,
) -> tuple[str, list[str], dict[str, Any]]:
    target = f"{tpu_arch}@v0"
    s0 = Session(mlir, contract, target=target, device="tpu:0", allowed_policies=TILE_POLICIES)
    s1 = lower_tile(s0, stages, schedule=schedule, policy="bounded", symbol=symbol)
    out_dir = build_root / symbol
    receipt = s1.build(out_dir)
    st = receipt.stages[0]
    assert st["backend"] == "mosaic-tpu"
    assert st["validation"]["manifest_verification"]["verified"] is True
    code = st["mosaic_source"]
    verify_mosaic_dma_manifest(code, st["lifecycle_manifest"], tpu_arch=tpu_arch)
    validate_mosaic_mlir(code, tpu_arch=tpu_arch, manifest=st["lifecycle_manifest"])
    return code, _mosaic_hbm_arg_names(code), st


def _bench_live_jax(fn, *args, warmup: int = 2, iters: int = 5) -> tuple[np.ndarray, float]:
    out = None
    for _ in range(warmup):
        out = fn(*args)
        out.block_until_ready()
    times_ms: list[float] = []
    for _ in range(iters):
        t0 = time.perf_counter()
        out = fn(*args)
        out.block_until_ready()
        times_ms.append((time.perf_counter() - t0) * 1000.0)
    assert out is not None
    return np.asarray(out, dtype=np.float32), float(np.median(times_ms))


def run_benchmark(*, use_sim: bool = False, tpu_arch: str = "tpu_v5e") -> dict[str, Any]:
    rng = np.random.default_rng(701)
    tile = 128 if tpu_arch == "tpu_v5e" else 256
    results: dict[str, dict[str, Any]] = {}
    execution_mode = (
        "mosaic_sim"
        if use_sim
        else "jax_reference_baseline_with_validated_mosaic_artifact"
    )

    if not use_sim:
        import jax  # type: ignore[import-not-found]
        import jax.numpy as jnp  # type: ignore[import-not-found]

    with tempfile.TemporaryDirectory(prefix="kcert_tpu_anchors_") as tmp_s:
        build_root = Path(tmp_s)

        # 1. bf16_gemm
        m, n, k = tile, tile, tile
        a = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
        b = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
        ref_gemm = (
            mosaic_sim.round_to_bf16_fp32(a).astype(np.float64)
            @ mosaic_sim.round_to_bf16_fp32(b).astype(np.float64)
        )
        mlir_gemm, contract_gemm = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
        code_gemm, args_gemm, st_gemm = _compile_tpu_workload(
            mlir_gemm,
            contract_gemm,
            "gemm",
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_bf16_gemm",
            build_root=build_root,
        )
        if use_sim:
            c_buf = np.zeros((m, n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_gemm,
                dict(zip(args_gemm, [a, b, c_buf])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_gemm[2]]
        else:
            @jax.jit
            def _jax_gemm(x, y):
                return jax.lax.dot_general(
                    x, y, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )

            got, lat_ms = _bench_live_jax(
                _jax_gemm, jnp.asarray(a, dtype=jnp.bfloat16), jnp.asarray(b, dtype=jnp.bfloat16)
            )
        err_gemm = float(np.max(np.abs(got.astype(np.float64) - ref_gemm)))
        results["bf16_gemm"] = {
            "shape": [m, n, k],
            "max_abs_err": err_gemm,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_gemm["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_gemm < 1e-3),
        }

        # 2. rmsnorm
        r_m, r_d = tile, tile
        eps = 1e-5
        x_rms = (rng.standard_normal((r_m, r_d)) * 0.75).astype(np.float32)
        w_rms = (rng.standard_normal((1, r_d)) * 0.5 + 1.0).astype(np.float32)
        x64 = x_rms.astype(np.float64)
        ref_rms = x64 * (1.0 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + eps)) * w_rms.astype(np.float64)
        mlir_rms, contract_rms = sw.make_rmsnorm_program(
            r_m, r_d, eps=eps, in_dtype="f32", out_dtype="f32"
        )
        code_rms, args_rms, st_rms = _compile_tpu_workload(
            mlir_rms,
            contract_rms,
            "rmsnorm",
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_rmsnorm",
            build_root=build_root,
        )
        if use_sim:
            y_buf = np.zeros((r_m, r_d), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_rms,
                dict(zip(args_rms, [x_rms, w_rms, y_buf])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_rms[2]]
        else:
            @jax.jit
            def _jax_rms(x, w):
                var = jnp.mean(x * x, axis=1, keepdims=True)
                return x * jax.lax.rsqrt(var + eps) * w

            got, lat_ms = _bench_live_jax(_jax_rms, jnp.asarray(x_rms), jnp.asarray(w_rms))
        err_rms = float(np.max(np.abs(got.astype(np.float64) - ref_rms)))
        results["rmsnorm"] = {
            "shape": [r_m, r_d],
            "max_abs_err": err_rms,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_rms["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_rms < 1e-4),
        }

        # 3. online_softmax
        s_m, s_n = tile, tile * 2
        x_sm = (rng.standard_normal((s_m, s_n)) * 2.0).astype(np.float32)
        xs64 = x_sm.astype(np.float64)
        ex = np.exp(xs64 - np.max(xs64, axis=1, keepdims=True))
        ref_sm = ex / np.sum(ex, axis=1, keepdims=True)
        mlir_sm, contract_sm = sw.make_softmax_program(s_m, s_n, in_dtype="f32", out_dtype="f32")
        code_sm, args_sm, st_sm = _compile_tpu_workload(
            mlir_sm,
            contract_sm,
            "softmax",
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_online_softmax",
            build_root=build_root,
        )
        if use_sim:
            y_sm_buf = np.zeros((s_m, s_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_sm,
                dict(zip(args_sm, [x_sm, y_sm_buf])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_sm[1]]
        else:
            @jax.jit
            def _jax_sm(x):
                return jax.nn.softmax(x, axis=1)

            got, lat_ms = _bench_live_jax(_jax_sm, jnp.asarray(x_sm))
        err_sm = float(np.max(np.abs(got.astype(np.float64) - ref_sm)))
        results["online_softmax"] = {
            "shape": [s_m, s_n],
            "max_abs_err": err_sm,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_sm["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_sm < 1e-5),
        }

        # 4. fused_online_sdpa
        q_len, kv_len, head_dim = tile, tile, 64
        q = (rng.standard_normal((q_len, head_dim)) * 0.5).astype(np.float32)
        k_mat = (rng.standard_normal((kv_len, head_dim)) * 0.5).astype(np.float32)
        v_mat = (rng.standard_normal((kv_len, head_dim)) * 0.5).astype(np.float32)
        q64 = mosaic_sim.round_to_bf16_fp32(q).astype(np.float64)
        k64 = mosaic_sim.round_to_bf16_fp32(k_mat).astype(np.float64)
        v64 = mosaic_sim.round_to_bf16_fp32(v_mat).astype(np.float64)
        sc = (q64 @ k64.T) * (1.0 / math.sqrt(float(head_dim)))
        sc -= np.max(sc, axis=1, keepdims=True)
        pr = np.exp(sc)
        pr /= np.sum(pr, axis=1, keepdims=True)
        ref_sdpa = mosaic_sim.round_to_bf16_fp32(pr.astype(np.float32)).astype(np.float64) @ v64
        mlir_sdpa, contract_sdpa = sw.make_sdpa_pipeline(
            1, 1, 1, q_len, kv_len, head_dim, in_dtype="bf16", out_dtype="f32"
        )
        code_sdpa, args_sdpa, st_sdpa = _compile_tpu_workload(
            mlir_sdpa,
            contract_sdpa,
            ["bmm_qk", "softmax", "bmm_pv"],
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_fused_online_sdpa",
            build_root=build_root,
        )
        if use_sim:
            o_buf = np.zeros((q_len, head_dim), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_sdpa,
                dict(zip(args_sdpa, [q, k_mat, v_mat, o_buf])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_sdpa[3]]
        else:
            scale = np.float32(1.0 / math.sqrt(float(head_dim)))

            @jax.jit
            def _jax_sdpa(qj, kj, vj):
                s = jax.lax.dot_general(
                    qj, kj, dimension_numbers=(((1,), (1,)), ((), ())), preferred_element_type=jnp.float32
                ) * scale
                p = jax.nn.softmax(s, axis=1).astype(jnp.bfloat16)
                return jax.lax.dot_general(
                    p, vj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )

            got, lat_ms = _bench_live_jax(
                _jax_sdpa,
                jnp.asarray(q, dtype=jnp.bfloat16),
                jnp.asarray(k_mat, dtype=jnp.bfloat16),
                jnp.asarray(v_mat, dtype=jnp.bfloat16),
            )
        err_sdpa = float(np.max(np.abs(got.astype(np.float64) - ref_sdpa)))
        results["fused_online_sdpa"] = {
            "shape": [q_len, kv_len, head_dim],
            "max_abs_err": err_sdpa,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_sdpa["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_sdpa < 5e-3),
        }

        # 5. bf16_gemm_pingpong (4-semaphore double-buffered K-loop)
        pp_m, pp_n, pp_k = tile, tile, tile * 2
        a_pp = (rng.standard_normal((pp_m, pp_k)) * 0.25).astype(np.float32)
        b_pp = (rng.standard_normal((pp_k, pp_n)) * 0.25).astype(np.float32)
        ref_pp = (
            mosaic_sim.round_to_bf16_fp32(a_pp).astype(np.float64)
            @ mosaic_sim.round_to_bf16_fp32(b_pp).astype(np.float64)
        )
        mlir_pp, contract_pp = sw.make_gemm_program(pp_m, pp_n, pp_k, in_dtype="bf16", out_dtype="f32")
        code_pp, args_pp, st_pp = _compile_tpu_workload(
            mlir_pp,
            contract_pp,
            "gemm",
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_bf16_gemm_pingpong",
            build_root=build_root,
        )
        if use_sim:
            c_pp_buf = np.zeros((pp_m, pp_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_pp,
                dict(zip(args_pp, [a_pp, b_pp, c_pp_buf])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_pp[2]]
        else:
            @jax.jit
            def _jax_gemm_pp(x, y):
                return jax.lax.dot_general(
                    x, y, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )

            got, lat_ms = _bench_live_jax(
                _jax_gemm_pp, jnp.asarray(a_pp, dtype=jnp.bfloat16), jnp.asarray(b_pp, dtype=jnp.bfloat16)
            )
        err_pp = float(np.max(np.abs(got.astype(np.float64) - ref_pp)))
        results["bf16_gemm_pingpong"] = {
            "shape": [pp_m, pp_n, pp_k],
            "dma_sems_used": st_pp["validation"]["dma_sems_used"],
            "max_abs_err": err_pp,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_pp["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool(
                (not np.any(np.isnan(got)))
                and len(st_pp["validation"]["dma_sems_used"]) >= 4
                and err_pp < 2e-3
            ),
        }

        # 6. fused_add_rmsnorm_matmul ([add, rmsnorm, gemm])
        arm_m, arm_k, arm_n = 64, tile, tile
        arm_eps = 1e-5
        a_arm = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((arm_m, arm_k)) * 0.5).astype(np.float32))
        b_arm = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((arm_m, arm_k)) * 0.5).astype(np.float32))
        w_arm_rms = mosaic_sim.round_to_bf16_fp32(rng.uniform(0.5, 1.5, size=(1, arm_k)).astype(np.float32))
        w_arm_mat = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((arm_k, arm_n)) * 0.2).astype(np.float32))
        h_arm = a_arm.astype(np.float64) + b_arm.astype(np.float64)
        inv_arm = 1.0 / np.sqrt(np.mean(h_arm * h_arm, axis=1, keepdims=True) + arm_eps)
        norm_arm_bf = mosaic_sim.round_to_bf16_fp32(((h_arm * inv_arm) * w_arm_rms.astype(np.float64)).astype(np.float32))
        ref_arm = norm_arm_bf.astype(np.float64) @ w_arm_mat.astype(np.float64)
        mlir_arm, contract_arm = sw.make_rmsnorm_matmul_pipeline(
            arm_m, arm_k, arm_n, has_residual_add=True, eps=arm_eps, in_dtype="bf16", out_dtype="f32"
        )
        code_arm, args_arm, st_arm = _compile_tpu_workload(
            mlir_arm,
            contract_arm,
            ["add", "rmsnorm", "gemm"],
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_fused_add_rmsnorm_matmul",
            build_root=build_root,
        )
        if use_sim:
            o_arm = np.zeros((arm_m, arm_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_arm,
                dict(zip(args_arm, [a_arm, b_arm, w_arm_rms, w_arm_mat, o_arm])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_arm[4]]
        else:
            @jax.jit
            def _jax_arm(xa, xb, wr, wm):
                h = xa.astype(jnp.float32) + xb.astype(jnp.float32)
                inv = jax.lax.rsqrt(jnp.mean(h * h, axis=1, keepdims=True) + arm_eps)
                xn = (h * inv * wr.astype(jnp.float32)).astype(jnp.bfloat16)
                return jax.lax.dot_general(
                    xn, wm, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )

            got, lat_ms = _bench_live_jax(
                _jax_arm,
                jnp.asarray(a_arm, dtype=jnp.bfloat16),
                jnp.asarray(b_arm, dtype=jnp.bfloat16),
                jnp.asarray(w_arm_rms, dtype=jnp.bfloat16),
                jnp.asarray(w_arm_mat, dtype=jnp.bfloat16),
            )
        err_arm = float(np.max(np.abs(got.astype(np.float64) - ref_arm)))
        results["fused_add_rmsnorm_matmul"] = {
            "shape": [arm_m, arm_k, arm_n],
            "max_abs_err": err_arm,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_arm["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_arm < 3e-3),
        }

        # 7. fused_matmul_add_rmsnorm ([gemm, add, rmsnorm])
        mar_m, mar_k, mar_n = 64, tile, tile
        mar_eps = 1e-5
        a_mar = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((mar_m, mar_k)) * 0.25).astype(np.float32))
        b_mar = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((mar_k, mar_n)) * 0.25).astype(np.float32))
        res_mar = (rng.standard_normal((mar_m, mar_n)) * 0.5).astype(np.float32)
        w_mar = rng.uniform(0.5, 1.5, size=(1, mar_n)).astype(np.float32)
        s_mar = a_mar.astype(np.float64) @ b_mar.astype(np.float64) + res_mar.astype(np.float64)
        ref_mar = s_mar * (1.0 / np.sqrt(np.mean(s_mar * s_mar, axis=1, keepdims=True) + mar_eps)) * w_mar.astype(np.float64)
        mlir_mar, contract_mar = sw.make_matmul_add_rmsnorm_pipeline(
            mar_m, mar_k, mar_n, eps=mar_eps, in_dtype="bf16", out_dtype="f32"
        )
        code_mar, args_mar, st_mar = _compile_tpu_workload(
            mlir_mar,
            contract_mar,
            ["gemm", "add", "rmsnorm"],
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_fused_matmul_add_rmsnorm",
            build_root=build_root,
        )
        if use_sim:
            o_mar = np.zeros((mar_m, mar_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_mar,
                dict(zip(args_mar, [a_mar, b_mar, res_mar, w_mar, o_mar])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_mar[4]]
        else:
            @jax.jit
            def _jax_mar(xa, xb, xr, wr):
                mm = jax.lax.dot_general(
                    xa, xb, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                ) + xr
                return mm * jax.lax.rsqrt(jnp.mean(mm * mm, axis=1, keepdims=True) + mar_eps) * wr

            got, lat_ms = _bench_live_jax(
                _jax_mar,
                jnp.asarray(a_mar, dtype=jnp.bfloat16),
                jnp.asarray(b_mar, dtype=jnp.bfloat16),
                jnp.asarray(res_mar),
                jnp.asarray(w_mar),
            )
        err_mar = float(np.max(np.abs(got.astype(np.float64) - ref_mar)))
        results["fused_matmul_add_rmsnorm"] = {
            "shape": [mar_m, mar_k, mar_n],
            "max_abs_err": err_mar,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_mar["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_mar < 2e-3),
        }

        # 8. fused_bmm_softmax ([bmm, softmax], batch=2)
        bs_b, bs_m, bs_k, bs_n = 2, 64, 64, tile
        bs_scale = 0.125
        q_bs = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((bs_b, bs_m, bs_k)) * 0.4).astype(np.float32))
        k_bs = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((bs_b, bs_k, bs_n)) * 0.4).astype(np.float32))
        ref_bs_list = []
        for bi in range(bs_b):
            sc_b = (q_bs[bi].astype(np.float64) @ k_bs[bi].astype(np.float64)) * bs_scale
            ex_b = np.exp(sc_b - np.max(sc_b, axis=1, keepdims=True))
            ref_bs_list.append(ex_b / np.sum(ex_b, axis=1, keepdims=True))
        ref_bs = np.stack(ref_bs_list, axis=0)
        mlir_bs, contract_bs = sw.make_bmm_softmax_pipeline(
            bs_b, bs_m, bs_k, bs_n, scale=bs_scale, in_dtype="bf16", out_dtype="f32"
        )
        code_bs, args_bs, st_bs = _compile_tpu_workload(
            mlir_bs,
            contract_bs,
            ["bmm", "softmax"],
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_fused_bmm_softmax",
            build_root=build_root,
        )
        if use_sim:
            o_bs = np.zeros((bs_b * bs_m, bs_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_bs,
                dict(zip(args_bs, [q_bs.reshape(bs_b * bs_m, bs_k), k_bs.reshape(bs_b * bs_k, bs_n), o_bs])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_bs[2]].reshape(bs_b, bs_m, bs_n)
        else:
            @jax.jit
            def _jax_bs(qj, kj):
                s = jax.lax.dot_general(
                    qj, kj, dimension_numbers=(((2,), (1,)), ((0,), (0,))), preferred_element_type=jnp.float32
                ) * np.float32(bs_scale)
                return jax.nn.softmax(s, axis=2)

            got, lat_ms = _bench_live_jax(
                _jax_bs, jnp.asarray(q_bs, dtype=jnp.bfloat16), jnp.asarray(k_bs, dtype=jnp.bfloat16)
            )
        err_bs = float(np.max(np.abs(got.astype(np.float64) - ref_bs)))
        results["fused_bmm_softmax"] = {
            "shape": [bs_b, bs_m, bs_k, bs_n],
            "max_abs_err": err_bs,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_bs["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_bs < 1e-3),
        }

        # 9. fused_swiglu_4stage ([gemm_gate, gemm_up, silu_mul, gemm_down])
        sw_m, sw_k, sw_i, sw_n = 64, tile, tile, tile
        x_sw = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((sw_m, sw_k)) * 0.2).astype(np.float32))
        wg_sw = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((sw_k, sw_i)) * 0.2).astype(np.float32))
        wu_sw = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((sw_k, sw_i)) * 0.2).astype(np.float32))
        wd_sw = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((sw_i, sw_n)) * 0.2).astype(np.float32))
        g_sw = x_sw.astype(np.float64) @ wg_sw.astype(np.float64)
        u_sw = x_sw.astype(np.float64) @ wu_sw.astype(np.float64)
        act_sw = mosaic_sim.round_to_bf16_fp32(((g_sw / (1.0 + np.exp(-g_sw))) * u_sw).astype(np.float32))
        ref_sw = act_sw.astype(np.float64) @ wd_sw.astype(np.float64)
        mlir_sw, contract_sw = sw.make_swiglu_pipeline(
            sw_m, sw_k, sw_i, with_down_proj=True, out_n=sw_n, in_dtype="bf16", out_dtype="f32"
        )
        code_sw, args_sw, st_sw = _compile_tpu_workload(
            mlir_sw,
            contract_sw,
            ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"],
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_fused_swiglu_4stage",
            build_root=build_root,
        )
        if use_sim:
            o_sw = np.zeros((sw_m, sw_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_sw,
                dict(zip(args_sw, [x_sw, wg_sw, wu_sw, wd_sw, o_sw])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_sw[4]]
        else:
            @jax.jit
            def _jax_sw(xj, wgj, wuj, wdj):
                gj = jax.lax.dot_general(
                    xj, wgj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )
                uj = jax.lax.dot_general(
                    xj, wuj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )
                hj = (jax.nn.silu(gj) * uj).astype(jnp.bfloat16)
                return jax.lax.dot_general(
                    hj, wdj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )

            got, lat_ms = _bench_live_jax(
                _jax_sw,
                jnp.asarray(x_sw, dtype=jnp.bfloat16),
                jnp.asarray(wg_sw, dtype=jnp.bfloat16),
                jnp.asarray(wu_sw, dtype=jnp.bfloat16),
                jnp.asarray(wd_sw, dtype=jnp.bfloat16),
            )
        err_sw = float(np.max(np.abs(got.astype(np.float64) - ref_sw)))
        results["fused_swiglu_4stage"] = {
            "shape": [sw_m, sw_k, sw_i, sw_n],
            "max_abs_err": err_sw,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_sw["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_sw < 5e-3),
        }

        # 10. fused_lora ([gemm_w, gemm_a, gemm_b_add])
        lr_m, lr_k, lr_n, lr_r = 64, tile, tile, 16
        x_lr = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((lr_m, lr_k)) * 0.25).astype(np.float32))
        w_lr = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((lr_k, lr_n)) * 0.25).astype(np.float32))
        a_lr = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((lr_k, lr_r)) * 0.25).astype(np.float32))
        b_lr = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((lr_r, lr_n)) * 0.25).astype(np.float32))
        mid_lr = mosaic_sim.round_to_bf16_fp32((x_lr.astype(np.float64) @ a_lr.astype(np.float64)).astype(np.float32))
        ref_lr = x_lr.astype(np.float64) @ w_lr.astype(np.float64) + mid_lr.astype(np.float64) @ b_lr.astype(np.float64)
        mlir_lr, contract_lr = sw.make_lora_pipeline(lr_m, lr_k, lr_n, rank=lr_r, in_dtype="bf16", out_dtype="f32")
        code_lr, args_lr, st_lr = _compile_tpu_workload(
            mlir_lr,
            contract_lr,
            ["gemm_w", "gemm_a", "gemm_b_add"],
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_fused_lora",
            build_root=build_root,
        )
        if use_sim:
            o_lr = np.zeros((lr_m, lr_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_lr,
                dict(zip(args_lr, [x_lr, w_lr, a_lr, b_lr, o_lr])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_lr[4]]
        else:
            @jax.jit
            def _jax_lr(xj, wj, aj, bj):
                base = jax.lax.dot_general(
                    xj, wj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )
                mid = jax.lax.dot_general(
                    xj, aj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                ).astype(jnp.bfloat16)
                return base + jax.lax.dot_general(
                    mid, bj, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
                )

            got, lat_ms = _bench_live_jax(
                _jax_lr,
                jnp.asarray(x_lr, dtype=jnp.bfloat16),
                jnp.asarray(w_lr, dtype=jnp.bfloat16),
                jnp.asarray(a_lr, dtype=jnp.bfloat16),
                jnp.asarray(b_lr, dtype=jnp.bfloat16),
            )
        err_lr = float(np.max(np.abs(got.astype(np.float64) - ref_lr)))
        results["fused_lora"] = {
            "shape": [lr_m, lr_k, lr_n, lr_r],
            "max_abs_err": err_lr,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_lr["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_lr < 4e-3),
        }

        # 11. rope (split-half RoPE)
        rp_m, rp_n = 64, 128
        x_rp = mosaic_sim.round_to_bf16_fp32((rng.standard_normal((rp_m, rp_n)) * 0.6).astype(np.float32))
        ang_rp = rng.uniform(-math.pi, math.pi, size=(rp_m, rp_n // 2)).astype(np.float32)
        c_rp = mosaic_sim.round_to_bf16_fp32(np.cos(ang_rp).astype(np.float32))
        s_rp = mosaic_sim.round_to_bf16_fp32(np.sin(ang_rp).astype(np.float32))
        rp_h = rp_n // 2
        ref_rp = mosaic_sim.round_to_bf16_fp32(
            np.concatenate([
                x_rp[:, :rp_h].astype(np.float64) * c_rp.astype(np.float64)
                - x_rp[:, rp_h:].astype(np.float64) * s_rp.astype(np.float64),
                x_rp[:, :rp_h].astype(np.float64) * s_rp.astype(np.float64)
                + x_rp[:, rp_h:].astype(np.float64) * c_rp.astype(np.float64),
            ], axis=1).astype(np.float32)
        ).astype(np.float64)
        mlir_rp, contract_rp = sw.make_rope_program(rp_m, rp_n, dtype="bf16")
        code_rp, args_rp, st_rp = _compile_tpu_workload(
            mlir_rp,
            contract_rp,
            "rope",
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_rope",
            build_root=build_root,
        )
        if use_sim:
            o_rp = np.zeros((rp_m, rp_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_rp,
                dict(zip(args_rp, [x_rp, c_rp, s_rp, o_rp])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got = out[args_rp[3]]
        else:
            @jax.jit
            def _jax_rp(xj, cj, sj):
                x0 = xj[:, :rp_h].astype(jnp.float32)
                x1 = xj[:, rp_h:].astype(jnp.float32)
                cf = cj.astype(jnp.float32)
                sf = sj.astype(jnp.float32)
                return jnp.concatenate([x0 * cf - x1 * sf, x0 * sf + x1 * cf], axis=1).astype(jnp.bfloat16)

            got, lat_ms = _bench_live_jax(
                _jax_rp,
                jnp.asarray(x_rp, dtype=jnp.bfloat16),
                jnp.asarray(c_rp, dtype=jnp.bfloat16),
                jnp.asarray(s_rp, dtype=jnp.bfloat16),
            )
        err_rp = float(np.max(np.abs(got.astype(np.float64) - ref_rp)))
        results["rope"] = {
            "shape": [rp_m, rp_n],
            "max_abs_err": err_rp,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_rp["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not np.any(np.isnan(got))) and err_rp < 2e-2),
        }

        # 12. adamw (4-in, 3-out VPU FP32 optimizer step)
        aw_m, aw_n = 64, 128
        aw_lr, aw_b1, aw_b2, aw_eps, aw_wd, aw_bc1, aw_bc2 = 1e-3, 0.9, 0.999, 1e-6, 0.01, 0.9, 0.999
        p_aw = (rng.standard_normal((aw_m, aw_n)) * 0.5).astype(np.float32)
        g_aw = (rng.standard_normal((aw_m, aw_n)) * 0.1).astype(np.float32)
        m_aw = (rng.standard_normal((aw_m, aw_n)) * 0.05).astype(np.float32)
        v_aw = (np.abs(rng.standard_normal((aw_m, aw_n))) * 0.02 + 1e-3).astype(np.float32)
        ref_m_aw = aw_b1 * m_aw.astype(np.float64) + (1.0 - aw_b1) * g_aw.astype(np.float64)
        ref_v_aw = aw_b2 * v_aw.astype(np.float64) + (1.0 - aw_b2) * (g_aw.astype(np.float64) ** 2)
        ref_p_aw = (1.0 - aw_lr * aw_wd) * p_aw.astype(np.float64) - aw_lr * (ref_m_aw / aw_bc1) / np.sqrt(
            ref_v_aw / aw_bc2 + aw_eps
        )
        mlir_aw, contract_aw = sw.make_adamw_program(
            aw_m, aw_n, lr=aw_lr, beta1=aw_b1, beta2=aw_b2, eps=aw_eps, wd=aw_wd, bc1=aw_bc1, bc2=aw_bc2, dtype="f32"
        )
        code_aw, args_aw, st_aw = _compile_tpu_workload(
            mlir_aw,
            contract_aw,
            "adamw",
            tpu_arch=tpu_arch,
            symbol=f"{tpu_arch}_adamw",
            build_root=build_root,
        )
        if use_sim:
            z_aw = np.zeros((aw_m, aw_n), dtype=np.float32)
            t0 = time.perf_counter()
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code_aw,
                dict(zip(args_aw, [p_aw, g_aw, m_aw, v_aw, z_aw.copy(), z_aw.copy(), z_aw.copy()])),
                tpu_arch=tpu_arch,
            )
            lat_ms = (time.perf_counter() - t0) * 1000.0
            got_p, got_m, got_v = out[args_aw[4]], out[args_aw[5]], out[args_aw[6]]
            err_aw = float(max(
                np.max(np.abs(got_p.astype(np.float64) - ref_p_aw)),
                np.max(np.abs(got_m.astype(np.float64) - ref_m_aw)),
                np.max(np.abs(got_v.astype(np.float64) - ref_v_aw)),
            ))
            has_nan_aw = bool(np.any(np.isnan(got_p)) or np.any(np.isnan(got_m)) or np.any(np.isnan(got_v)))
        else:
            @jax.jit
            def _jax_aw(pj, gj, mj, vj):
                mn = aw_b1 * mj + (1.0 - aw_b1) * gj
                vn = aw_b2 * vj + (1.0 - aw_b2) * (gj * gj)
                pn = (1.0 - aw_lr * aw_wd) * pj - aw_lr * (mn / aw_bc1) / jnp.sqrt(vn / aw_bc2 + aw_eps)
                return pn

            got_p, lat_ms = _bench_live_jax(
                _jax_aw, jnp.asarray(p_aw), jnp.asarray(g_aw), jnp.asarray(m_aw), jnp.asarray(v_aw)
            )
            err_aw = float(np.max(np.abs(got_p.astype(np.float64) - ref_p_aw)))
            has_nan_aw = bool(np.any(np.isnan(got_p)))
        results["adamw"] = {
            "shape": [aw_m, aw_n],
            "max_abs_err": err_aw,
            "latency_ms": lat_ms,
            "execution_mode": execution_mode,
            "mosaic_mlir_validated": True,
            "mosaic_mlir_executed_on_hardware": False,
            "theorem": st_aw["emission_assurance"]["theorem"],
            "manifest_verified": True,
            "passed": bool((not has_nan_aw) and err_aw < 1e-4),
        }

    all_passed = all(r["passed"] for r in results.values())
    return {
        "benchmark": "bench_tpu_anchors",
        "compiler": "kcert.tile.compile/v1",
        "mode": "sim" if use_sim else "jax_reference_baseline",
        "execution_mode": execution_mode,
        "mosaic_mlir_validated": True,
        "mosaic_mlir_executed_on_hardware": False,
        "tpu_arch": tpu_arch,
        "results": results,
        "all_passed": all_passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", action="store_true", help="Run against local physical Mosaic simulator")
    parser.add_argument("--arch", choices=("tpu_v5e", "tpu_v6e"), default="tpu_v5e")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report output path")
    args = parser.parse_args()

    report = run_benchmark(use_sim=args.sim, tpu_arch=args.arch)
    text = json.dumps(report, indent=2)
    print(text)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
