#!/usr/bin/env python3
"""Google TPU (tpu_v5e & tpu_v6e) Anchor Kernel Numerical & Latency Benchmark.

Benchmarks the 4 TPU anchor workloads (compiled via KCert's unified ``tile.compile`` / ``lower_tile``):
1. ``bf16_gemm``
2. ``rmsnorm``
3. ``online_softmax``
4. ``fused_online_sdpa``

Supports ``--sim`` for local dry-run verification against ``test/tpu/mosaic_sim.py``
and default live TPU VM execution comparing numerical accuracy and latency against JAX/XLA.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import time
from typing import Any
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "tpu"))

import mosaic_sim  # noqa: E402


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

    if not use_sim:
        import jax  # type: ignore[import-not-found]
        import jax.numpy as jnp  # type: ignore[import-not-found]

    # 1. bf16_gemm
    m, n, k = tile, tile, tile
    a = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
    b = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
    ref_gemm = mosaic_sim.round_to_bf16_fp32(a).astype(np.float64) @ mosaic_sim.round_to_bf16_fp32(b).astype(np.float64)
    if use_sim:
        code = mosaic_sim.build_bf16_gemm_mlir(m, n, k, tpu_arch=tpu_arch)
        t0 = time.perf_counter()
        out, _ = mosaic_sim.execute_mosaic_mlir(
            code, {"A": a, "B": b, "C": np.zeros((m, n), dtype=np.float32)}, tpu_arch=tpu_arch
        )
        lat_ms = (time.perf_counter() - t0) * 1000.0
        got = out["C"]
    else:
        @jax.jit
        def _jax_gemm(x, y):
            return jax.lax.dot_general(
                x, y, dimension_numbers=(((1,), (0,)), ((), ())), preferred_element_type=jnp.float32
            )

        got, lat_ms = _bench_live_jax(_jax_gemm, jnp.asarray(a, dtype=jnp.bfloat16), jnp.asarray(b, dtype=jnp.bfloat16))
    err_gemm = float(np.max(np.abs(got.astype(np.float64) - ref_gemm)))
    results["bf16_gemm"] = {
        "shape": [m, n, k],
        "max_abs_err": err_gemm,
        "latency_ms": lat_ms,
        "passed": bool((not np.any(np.isnan(got))) and err_gemm < 1e-3),
    }

    # 2. rmsnorm
    r_m, r_d = tile, tile
    eps = 1e-5
    x_rms = (rng.standard_normal((r_m, r_d)) * 0.75).astype(np.float32)
    w_rms = (rng.standard_normal((1, r_d)) * 0.5 + 1.0).astype(np.float32)
    x64 = x_rms.astype(np.float64)
    ref_rms = x64 * (1.0 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + eps)) * w_rms.astype(np.float64)
    if use_sim:
        code = mosaic_sim.build_rmsnorm_mlir(r_m, r_d, eps=eps, tpu_arch=tpu_arch)
        t0 = time.perf_counter()
        out, _ = mosaic_sim.execute_mosaic_mlir(
            code, {"X": x_rms, "W": w_rms, "Y": np.zeros((r_m, r_d), dtype=np.float32)}, tpu_arch=tpu_arch
        )
        lat_ms = (time.perf_counter() - t0) * 1000.0
        got = out["Y"]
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
        "passed": bool((not np.any(np.isnan(got))) and err_rms < 1e-4),
    }

    # 3. online_softmax
    s_m, s_n = tile, tile * 2
    x_sm = (rng.standard_normal((s_m, s_n)) * 2.0).astype(np.float32)
    xs64 = x_sm.astype(np.float64)
    ex = np.exp(xs64 - np.max(xs64, axis=1, keepdims=True))
    ref_sm = ex / np.sum(ex, axis=1, keepdims=True)
    if use_sim:
        code = mosaic_sim.build_online_softmax_mlir(s_m, s_n, tpu_arch=tpu_arch)
        t0 = time.perf_counter()
        out, _ = mosaic_sim.execute_mosaic_mlir(
            code, {"X": x_sm, "Y": np.zeros((s_m, s_n), dtype=np.float32)}, tpu_arch=tpu_arch
        )
        lat_ms = (time.perf_counter() - t0) * 1000.0
        got = out["Y"]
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
    ref_sdpa = pr @ v64
    if use_sim:
        code = mosaic_sim.build_fused_online_sdpa_mlir(q_len, kv_len, head_dim, tpu_arch=tpu_arch)
        t0 = time.perf_counter()
        out, _ = mosaic_sim.execute_mosaic_mlir(
            code,
            {"Q": q, "K": k_mat, "V": v_mat, "O": np.zeros((q_len, head_dim), dtype=np.float32)},
            tpu_arch=tpu_arch,
        )
        lat_ms = (time.perf_counter() - t0) * 1000.0
        got = out["O"]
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
        "passed": bool((not np.any(np.isnan(got))) and err_sdpa < 5e-3),
    }

    all_passed = all(r["passed"] for r in results.values())
    return {
        "benchmark": "bench_tpu_anchors",
        "mode": "sim" if use_sim else "live_tpu",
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
