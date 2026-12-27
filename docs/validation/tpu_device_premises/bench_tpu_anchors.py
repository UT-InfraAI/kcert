#!/usr/bin/env python3
"""Google TPU (tpu_v5e & tpu_v6e) Anchor Kernel Numerical & Latency Benchmark.

Compiles all 4 TPU anchor workloads end-to-end from sequential ``scf.for`` MLIR
through KCert's unified tile compiler (``kcert.Session`` -> ``kcert.lower_tile``
-> ``MosaicAtomicPrinter.v`` + ``verify_mosaic_dma_manifest``):
1. ``bf16_gemm``
2. ``rmsnorm``
3. ``online_softmax``
4. ``fused_online_sdpa``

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
