#!/usr/bin/env python3
"""NKIBench-aligned Trainium (trn1) roofline & 14-task benchmark suite.

Compiles every workload end-to-end from sequential ``scf.for`` MLIR through
KCert's unified tile compiler (``kcert.Session`` -> ``kcert.lower_tile`` ->
``NkiAtomicPrinter.v`` + ``verify_nki_lifecycle_manifest``) with zero hand-inlined
NKI kernel templates.

Covers both:
  - All 8 roofline benchmark blocks (``bf16_gemm_*``, ``falcon_bmm``,
    ``rmsnorm_bf16_io``, ``fused_add_rmsnorm_matmul``, ``fused_bmm_softmax_*``,
    ``sdpa_opt_S*_D128``, ``qwen3_gqa``, ``fused_adamw_fp32``), and
  - All 14 official Genghan/NKIBench task families (adding ``transpose_matmul``,
    ``fused_rmsnorm_matmul``, ``fused_matmul_add_rmsnorm``, ``fused_swiglu``,
    ``fused_lora``, ``gqa_causal_sdpa``, ``silu_streaming``, ``rope_pack128``,
    and ``mamba_selective_scan``).

Supports both ``--sim`` (physical NKI ISA simulator on compact shapes) and default
live ``trn1`` execution on ``torch.device("neuron")`` (with ``torch_xla`` fallback),
measuring device-only latency, TFLOPS / GB/s, percentage of single-NeuronCore NCv2
theoretical peak (91.75 TFLOPS nominal @ 2.8 GHz / 105.0 TFLOPS max BF16,
410 GB/s HBM2e), speedup vs PyTorch NeuronX eager, and numerical error against
FP64 / PyTorch references.
"""
from __future__ import annotations

import argparse
import gc
import importlib.util
import json
import math
import os
import pathlib
from pathlib import Path
import subprocess
import sys
import tempfile
import time
import types
from typing import Any, Sequence

TIMING_METHOD = "per_iter_scalar_device_sync_excludes_full_d2h"


def _configure_trace_cache(override: str | None = None) -> str:
    """Configure NKI_ENABLE_TRACE_CACHE from CLI override, existing env var, or default '1'.

    Every KCert-emitted .nki.py kernel has a distinct symbol name and artifact path,
    so trace caching avoids per-iteration Python AST re-tracing overhead without collisions.
    """
    if override is not None:
        os.environ["NKI_ENABLE_TRACE_CACHE"] = override
    else:
        os.environ.setdefault("NKI_ENABLE_TRACE_CACHE", "1")
    return os.environ["NKI_ENABLE_TRACE_CACHE"]

import numpy as np

REPO_ROOT = pathlib.Path(__file__).resolve().parents[3]
for _p in (REPO_ROOT, REPO_ROOT / "test" / "tile", REPO_ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
from runtime.backend.neuron_nki import (  # noqa: E402
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
import scf_workloads as sw  # noqa: E402

NCV2_PEAK_BF16_TFLOPS_NOMINAL = 91.75
NCV2_PEAK_BF16_TFLOPS_MAX = 105.0
NCV2_PEAK_HBM_GBPS = 410.0
TILE_POLICIES = ("exact", "bounded")


def _neuron_device():
    import torch  # type: ignore[import-not-found]
    try:
        import torch_neuronx  # noqa: F401  # type: ignore[import-not-found]
    except Exception:
        pass
    try:
        dev = torch.device("neuron")
        torch.empty(1, device=dev)
        return dev
    except Exception:
        return torch.device("xla")


def _load_backend(use_sim: bool):
    if use_sim:
        import nki_isa_sim as sim_mod
        return sim_mod.nki, sim_mod.nl, sim_mod.nisa, sim_mod
    import nki  # type: ignore[import-not-found]
    import nki.isa as nisa  # type: ignore[import-not-found]
    import nki.language as nl  # type: ignore[import-not-found]
    return nki, nl, nisa, None


def _mark_xla_step() -> None:
    """Flush lazy PyTorch/XLA graph when running on torch_xla; no-op on eager neuron backend."""
    try:
        import torch_xla.core.xla_model as xm  # type: ignore[import-not-found]
        xm.mark_step()
    except Exception:
        pass


def _sync_device(y: Any) -> None:
    """Synchronize NeuronCore execution with an optional XLA step barrier plus a 1-element
    scalar D2H read (~2-4 bytes) per output tensor so full D2H copies (e.g. 537 MB for
    falcon_bmm) are excluded from timing while preventing lazy-graph coalescing."""
    _mark_xla_step()
    tensors = y if isinstance(y, (tuple, list)) else (y,)
    for t in tensors:
        _ = t.reshape(-1)[0].cpu()


def _bench_device(fn, *args, warmup: int = 10, iters: int = 40):
    if warmup < 0 or iters < 1:
        raise ValueError(f"Expected warmup >= 0 and iters >= 1, got warmup={warmup}, iters={iters}")
    y = None
    for _ in range(warmup):
        y = fn(*args)
        _sync_device(y)
    iter_ms: list[float] = []
    for _ in range(iters):
        t0 = time.perf_counter()
        y = fn(*args)
        _sync_device(y)
        t1 = time.perf_counter()
        iter_ms.append((t1 - t0) * 1000.0)
    assert y is not None
    # Pull the full output tensor to host AFTER stopping the timer (for numerical verification only).
    out = y.cpu() if not isinstance(y, (tuple, list)) else tuple(t.cpu() for t in y)
    ms = float(np.median(iter_ms))
    return out, ms


def _load_compiled_nki_fn(artifact_path: Path, symbol: str, *, use_sim: bool, sim_mod: Any):
    """Load KCert-emitted ``.nki.py`` from disk so live ``@nki.jit`` ``inspect.getsource`` succeeds."""
    mod_name = f"_kcert_nkibench_{symbol}"
    spec = importlib.util.spec_from_file_location(mod_name, str(artifact_path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)

    if not use_sim:
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
        return getattr(mod, symbol)

    nki_mod = types.ModuleType("nki")
    nki_mod.jit = sim_mod.nki.jit  # type: ignore[attr-defined]
    nki_lang = types.ModuleType("nki.language")
    for k, v in vars(sim_mod.nl).items():
        setattr(nki_lang, k, v)
    nki_isa = types.ModuleType("nki.isa")
    for k, v in vars(sim_mod.nisa).items():
        setattr(nki_isa, k, v)
    nki_mod.language = nki_lang  # type: ignore[attr-defined]
    nki_mod.isa = nki_isa  # type: ignore[attr-defined]

    saved = {name: sys.modules.get(name) for name in ("nki", "nki.language", "nki.isa")}
    sys.modules["nki"] = nki_mod
    sys.modules["nki.language"] = nki_lang
    sys.modules["nki.isa"] = nki_isa
    try:
        sys.modules[mod_name] = mod
        spec.loader.exec_module(mod)
    finally:
        for name, old in saved.items():
            if old is None:
                sys.modules.pop(name, None)
            else:
                sys.modules[name] = old
    return getattr(mod, symbol)


def _compile_nki_workload(
    mlir: str,
    contract: dict[str, Any],
    stages: str | Sequence[str],
    *,
    symbol: str,
    build_root: Path,
    use_sim: bool,
    sim_mod: Any,
    schedule: TileSchedule | None = None,
    assert_activation_reduce: bool = False,
    assert_activation_scale: bool = False,
):
    s0 = Session(
        mlir,
        contract,
        target="trn1@v0",
        device="trn1:0",
        allowed_policies=TILE_POLICIES,
    )
    s1 = lower_tile(s0, stages, schedule=schedule, policy="bounded", symbol=symbol)
    out_dir = build_root / symbol
    receipt = s1.build(out_dir)
    st = receipt.stages[0]
    assert st["backend"] == "neuron-nki"
    assert st["validation"]["manifest_verification"]["verified"] is True
    code = st["nki_source"]
    verify_nki_lifecycle_manifest(code, st["lifecycle_manifest"], nc_arch="nc_v2")
    validate_nki_source(
        code,
        nc_arch="nc_v2",
        allow_unpinned_sbuf=bool(st["lifecycle_manifest"].get("sbuf_ssa_unpin", False)),
        manifest=st["lifecycle_manifest"],
    )
    if use_sim:
        if assert_activation_reduce:
            assert "activation_reduce" in code, (
                f"Expected fused nisa.activation_reduce in emitted NKI source for {symbol}"
            )
        if assert_activation_scale:
            assert any(
                "nisa.activation(" in line and "scale=" in line
                for line in code.splitlines()
            ), (
                f"Expected nisa.activation(..., scale=...) in emitted NKI source for {symbol}"
            )
    return _load_compiled_nki_fn(Path(st["artifact"]), symbol, use_sim=use_sim, sim_mod=sim_mod)


def run_benchmarks(
    use_sim: bool,
    only_group: int | None = None,
    *,
    single_warm_process: bool = False,
) -> dict[str, Any]:
    trace_cache = _configure_trace_cache()
    _, nl, _, sim_mod = _load_backend(use_sim)
    rng = np.random.default_rng(2026)
    dev = None if use_sim else _neuron_device()
    benches: dict[str, dict[str, Any]] = {}
    unpin = not use_sim

    if not use_sim:
        import torch  # type: ignore[import-not-found]
        import torch.nn.functional as F  # type: ignore[import-not-found]

    with tempfile.TemporaryDirectory(prefix="kcert_nkibench_") as tmp_s:
        build_root = Path(tmp_s)

        if only_group in (None, 1):
            rng = np.random.default_rng(2026 + 1)
            # 1. Task 1: BF16 GEMM (2x2 5-bank PSUM superblock)
            gemm_shapes = (
                [(256, 1024, 256)]
                if use_sim
                else [
                    (2048, 2048, 2048),
                    (2048, 4096, 2048),
                    (4096, 4096, 4096),
                    (4096, 12288, 5120),
                ]
            )
            for M, N, K in gemm_shapes:
                sym = f"nki_bf16_gemm_{M}x{N}x{K}"
                mlir, contract = sw.make_gemm_program(M, N, K, in_dtype="bf16", out_dtype="bf16")
                k_fn = _compile_nki_workload(
                    mlir,
                    contract,
                    "gemm",
                    symbol=sym,
                    build_root=build_root,
                    use_sim=use_sim,
                    sim_mod=sim_mod,
                    schedule=TileSchedule(
                        psum_banks=8,
                        hoist_readonly=True,
                        dual_engine_split=(2 if use_sim else 4),
                        sbuf_ssa_unpin=unpin,
                    ),
                )
                a_np = (rng.standard_normal((M, K)) * 0.05).astype(np.float32)
                b_np = (rng.standard_normal((K, N)) * 0.05).astype(np.float32)
                if use_sim:
                    sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                    with sim.activate():
                        out_t = k_fn(
                            sim_mod.as_hbm_tensor(a_np, nl.bfloat16),
                            sim_mod.as_hbm_tensor(b_np, nl.bfloat16),
                        )
                    got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                    a_q = sim_mod.round_to_bf16_fp32(a_np).astype(np.float64)
                    b_q = sim_mod.round_to_bf16_fp32(b_np).astype(np.float64)
                    err = float(np.max(np.abs(got - (a_q @ b_q))))
                    benches[f"bf16_gemm_{M}x{N}x{K}"] = {
                        "passed": bool(err < 1e-2),
                        "shape": [M, N, K],
                        "max_abs_err": err,
                    }
                else:
                    A = torch.tensor(a_np, dtype=torch.bfloat16, device=dev)
                    B = torch.tensor(b_np, dtype=torch.bfloat16, device=dev)
                    y_nki, ms_nki = _bench_device(k_fn, A, B)
                    y_pt, ms_pt = _bench_device(lambda a, b: torch.matmul(a, b), A, B)
                    err = float((y_nki.float() - y_pt.float()).abs().max())
                    flops = 2.0 * M * N * K
                    tf = flops / (ms_nki * 1e-3) / 1e12
                    tf_pt = flops / (ms_pt * 1e-3) / 1e12
                    benches[f"bf16_gemm_{M}x{N}x{K}"] = {
                        "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
                        "shape": [M, N, K],
                        "latency_ms": round(ms_nki, 4),
                        "tflops": round(tf, 2),
                        "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                        "pct_peak_max": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_MAX, 1),
                        "eager_latency_ms": round(ms_pt, 4),
                        "eager_tflops": round(tf_pt, 2),
                        "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                        "max_diff_vs_pt": float(f"{err:.3e}"),
                    }

        if only_group in (None, 2):
            rng = np.random.default_rng(2026 + 2)
            # 2. Task 2: Pre-Transposed Matmul (A_T^T @ B, 2x2 superblock, 0 nc_transpose ops)
            M_tm, N_tm, K_tm = (512, 1216, 256) if use_sim else (4096, 10944, 2048)
            mlir_tm, contract_tm = sw.make_gemm_program(
                M_tm, N_tm, K_tm, in_dtype="bf16", out_dtype="bf16", lhs_transposed=True
            )
            k_tm = _compile_nki_workload(
                mlir_tm,
                contract_tm,
                "gemm",
                symbol="nki_transpose_matmul",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=4,
                    sbuf_ssa_unpin=unpin,
                ),
            )
            at_np = (rng.standard_normal((K_tm, M_tm)) * 0.05).astype(np.float32)
            bt_np = (rng.standard_normal((K_tm, N_tm)) * 0.05).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_tm(
                        sim_mod.as_hbm_tensor(at_np, nl.bfloat16),
                        sim_mod.as_hbm_tensor(bt_np, nl.bfloat16),
                    )
                    assert sim.op_counts.get("nc_transpose", 0) == 0
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                at_q = sim_mod.round_to_bf16_fp32(at_np).astype(np.float64)
                bt_q = sim_mod.round_to_bf16_fp32(bt_np).astype(np.float64)
                err = float(np.max(np.abs(got - (at_q.T @ bt_q))))
                benches["transpose_matmul"] = {
                    "passed": bool(err < 1e-2),
                    "shape": [M_tm, N_tm, K_tm],
                    "max_abs_err": err,
                }
            else:
                AT = torch.tensor(at_np, dtype=torch.bfloat16, device=dev)
                BT = torch.tensor(bt_np, dtype=torch.bfloat16, device=dev)
                y_nki, ms_nki = _bench_device(k_tm, AT, BT)
                y_pt, ms_pt = _bench_device(lambda at, b: torch.matmul(at.transpose(0, 1), b), AT, BT)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 2.0 * M_tm * N_tm * K_tm
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["transpose_matmul"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
                    "shape": [M_tm, N_tm, K_tm],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 3):
            rng = np.random.default_rng(2026 + 3)
            # 3. Task 3: Falcon-40B BatchMatmul (B=16, 4096x4096x64)
            B_b, M_b, N_b, K_b = (2, 256, 512, 64) if use_sim else (16, 4096, 4096, 64)
            mlir_bmm, contract_bmm = sw.make_bmm_program(
                B_b, M_b, N_b, K_b, in_dtype="bf16", out_dtype="bf16"
            )
            k_bmm = _compile_nki_workload(
                mlir_bmm,
                contract_bmm,
                "bmm",
                symbol="nki_falcon_bmm",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=(None if use_sim else 4),
                    sbuf_ssa_unpin=unpin,
                ),
            )
            ab_np = (rng.standard_normal((B_b, M_b, K_b)) * 0.05).astype(np.float32)
            bb_np = (rng.standard_normal((B_b, K_b, N_b)) * 0.05).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_bmm(
                        sim_mod.as_hbm_tensor(ab_np, nl.bfloat16),
                        sim_mod.as_hbm_tensor(bb_np, nl.bfloat16),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                err = float(np.max(np.abs(got - (ab_np.astype(np.float64) @ bb_np.astype(np.float64)))))
                benches["falcon_bmm"] = {"passed": bool(err < 2e-2), "shape": [B_b, M_b, N_b, K_b], "max_abs_err": err}
            else:
                Ab = torch.tensor(ab_np, dtype=torch.bfloat16, device=dev)
                Bb = torch.tensor(bb_np, dtype=torch.bfloat16, device=dev)
                y_nki, ms_nki = _bench_device(k_bmm, Ab, Bb, warmup=5, iters=20)
                y_pt, ms_pt = _bench_device(lambda a, b: torch.bmm(a, b), Ab, Bb, warmup=5, iters=20)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 2.0 * B_b * M_b * N_b * K_b
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["falcon_bmm"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.02),
                    "shape": [B_b, M_b, N_b, K_b],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 4):
            rng = np.random.default_rng(2026 + 4)
            # 4. Anchor RMSNorm BF16 I/O
            R_rms, D_rms = (128, 512) if use_sim else (2048, 4096)
            mlir_rms, contract_rms = sw.make_rmsnorm_program(
                R_rms, D_rms, eps=1e-6, in_dtype="bf16", out_dtype="bf16"
            )
            k_rms = _compile_nki_workload(
                mlir_rms,
                contract_rms,
                "rmsnorm",
                symbol="nki_rmsnorm_bf16",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(offload_ve_to_se=True, sbuf_ssa_unpin=unpin),
                assert_activation_reduce=True,
            )
            x_np = rng.standard_normal((R_rms, D_rms)).astype(np.float32)
            w_np = rng.uniform(0.5, 1.5, (1, D_rms)).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_rms(sim_mod.as_hbm_tensor(x_np, nl.bfloat16), sim_mod.as_hbm_tensor(w_np, nl.bfloat16))
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                x_q = sim_mod.round_to_bf16_fp32(x_np).astype(np.float64)
                w_q = sim_mod.round_to_bf16_fp32(w_np).astype(np.float64)
                ref = (x_q / np.sqrt(np.mean(x_q * x_q, axis=1, keepdims=True) + 1e-6)) * w_q
                err = float(np.max(np.abs(got - ref)))
                benches["rmsnorm_bf16_io"] = {"passed": bool(err < 5e-2), "shape": [R_rms, D_rms], "max_abs_err": err}
            else:
                X = torch.tensor(x_np, dtype=torch.bfloat16, device=dev)
                W = torch.tensor(w_np, dtype=torch.bfloat16, device=dev)

                def pt_rms(x, w):
                    return (x.float() * torch.rsqrt(x.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6)).to(torch.bfloat16) * w

                y_nki, ms_nki = _bench_device(k_rms, X, W)
                y_pt, ms_pt = _bench_device(pt_rms, X, W)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                tot_bytes = 2.0 * R_rms * D_rms * 2.0 + D_rms * 2.0
                gbps = tot_bytes / (ms_nki * 1e-3) / 1e9
                benches["rmsnorm_bf16_io"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.1),
                    "shape": [R_rms, D_rms],
                    "latency_ms": round(ms_nki, 4),
                    "hbm_gbps": round(gbps, 1),
                    "pct_hbm_peak": round(100.0 * gbps / NCV2_PEAK_HBM_GBPS, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 5):
            rng = np.random.default_rng(2026 + 5)
            # 5. Task 5: Fused Add + RMSNorm + Matmul (Qwen3 4096x1024x2048)
            M_f, K_f, N_f = (128, 256, 512) if use_sim else (4096, 1024, 2048)
            mlir_arm, contract_arm = sw.make_rmsnorm_matmul_pipeline(
                M_f, K_f, N_f, eps=1e-6, has_residual_add=True, in_dtype="bf16", out_dtype="bf16"
            )
            k_arm = _compile_nki_workload(
                mlir_arm,
                contract_arm,
                ["add", "rmsnorm", "gemm"],
                symbol="nki_add_rmsnorm_matmul",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=(None if use_sim else 4),
                    offload_ve_to_se=True,
                    sbuf_ssa_unpin=unpin,
                ),
                assert_activation_reduce=True,
            )
            a_f = (rng.standard_normal((M_f, K_f)) * 0.2).astype(np.float32)
            b_f = (rng.standard_normal((M_f, K_f)) * 0.2).astype(np.float32)
            wr_f = rng.uniform(0.5, 1.5, (1, K_f)).astype(np.float32)
            wm_f = (rng.standard_normal((K_f, N_f)) * 0.05).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_arm(
                        sim_mod.as_hbm_tensor(a_f, nl.bfloat16),
                        sim_mod.as_hbm_tensor(b_f, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wr_f, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wm_f, nl.bfloat16),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                res = sim_mod.round_to_bf16_fp32(a_f).astype(np.float64) + sim_mod.round_to_bf16_fp32(b_f).astype(np.float64)
                xn = (res / np.sqrt(np.mean(res * res, axis=1, keepdims=True) + 1e-6)) * sim_mod.round_to_bf16_fp32(wr_f).astype(np.float64)
                xn_bf = sim_mod.round_to_bf16_fp32(xn.astype(np.float32)).astype(np.float64)
                err = float(np.max(np.abs(got - (xn_bf @ sim_mod.round_to_bf16_fp32(wm_f).astype(np.float64)))))
                benches["fused_add_rmsnorm_matmul"] = {"passed": bool(err < 0.08), "shape": [M_f, K_f, N_f], "max_abs_err": err}
            else:
                Af = torch.tensor(a_f, dtype=torch.bfloat16, device=dev)
                Bf = torch.tensor(b_f, dtype=torch.bfloat16, device=dev)
                WRf = torch.tensor(wr_f, dtype=torch.bfloat16, device=dev)
                WMf = torch.tensor(wm_f, dtype=torch.bfloat16, device=dev)

                def pt_arm(a, b, wr, wm):
                    r = a + b
                    xn = (r.float() * torch.rsqrt(r.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6)).to(torch.bfloat16) * wr
                    return torch.matmul(xn, wm)

                y_nki, ms_nki = _bench_device(k_arm, Af, Bf, WRf, WMf)
                y_pt, ms_pt = _bench_device(pt_arm, Af, Bf, WRf, WMf)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 2.0 * M_f * K_f * N_f
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["fused_add_rmsnorm_matmul"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.15),
                    "shape": [M_f, K_f, N_f],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

            # 6. Task 6: Fused RMSNorm + Matmul (no residual)
            mlir_rm, contract_rm = sw.make_rmsnorm_matmul_pipeline(
                M_f, K_f, N_f, eps=1e-6, has_residual_add=False, in_dtype="bf16", out_dtype="bf16"
            )
            k_rm = _compile_nki_workload(
                mlir_rm,
                contract_rm,
                ["rmsnorm", "gemm"],
                symbol="nki_rmsnorm_matmul",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=(None if use_sim else 4),
                    offload_ve_to_se=True,
                    sbuf_ssa_unpin=unpin,
                ),
                assert_activation_reduce=True,
            )
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_rm(
                        sim_mod.as_hbm_tensor(a_f, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wr_f, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wm_f, nl.bfloat16),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                xq = sim_mod.round_to_bf16_fp32(a_f).astype(np.float64)
                xn = (xq / np.sqrt(np.mean(xq * xq, axis=1, keepdims=True) + 1e-6)) * sim_mod.round_to_bf16_fp32(wr_f).astype(np.float64)
                xn_bf = sim_mod.round_to_bf16_fp32(xn.astype(np.float32)).astype(np.float64)
                err = float(np.max(np.abs(got - (xn_bf @ sim_mod.round_to_bf16_fp32(wm_f).astype(np.float64)))))
                benches["fused_rmsnorm_matmul"] = {"passed": bool(err < 0.08), "shape": [M_f, K_f, N_f], "max_abs_err": err}
            else:
                def pt_rm(x, wr, wm):
                    xn = (x.float() * torch.rsqrt(x.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6)).to(torch.bfloat16) * wr
                    return torch.matmul(xn, wm)

                y_nki, ms_nki = _bench_device(k_rm, Af, WRf, WMf)
                y_pt, ms_pt = _bench_device(pt_rm, Af, WRf, WMf)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 2.0 * M_f * K_f * N_f
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["fused_rmsnorm_matmul"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.15),
                    "shape": [M_f, K_f, N_f],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 6):
            rng = np.random.default_rng(2026 + 6)
            # 7. Task 7: Fused Matmul + Add + RMSNorm
            M_mar, N_mar, K_mar = (128, 512, 256) if use_sim else (4096, 2048, 2048)
            mlir_mar, contract_mar = sw.make_matmul_add_rmsnorm_pipeline(
                M_mar, K_mar, N_mar, eps=1e-6, in_dtype="bf16", out_dtype="bf16"
            )
            k_mar = _compile_nki_workload(
                mlir_mar,
                contract_mar,
                ["gemm", "add", "rmsnorm"],
                symbol="nki_matmul_add_rmsnorm",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=(None if use_sim else 2),
                    offload_ve_to_se=True,
                    sbuf_ssa_unpin=unpin,
                ),
                assert_activation_reduce=True,
            )
            a_m = (rng.standard_normal((M_mar, K_mar)) * 0.05).astype(np.float32)
            b_m = (rng.standard_normal((K_mar, N_mar)) * 0.05).astype(np.float32)
            c_m = (rng.standard_normal((M_mar, N_mar)) * 0.2).astype(np.float32)
            w_m = rng.uniform(0.5, 1.5, (1, N_mar)).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_mar(
                        sim_mod.as_hbm_tensor(a_m, nl.bfloat16),
                        sim_mod.as_hbm_tensor(b_m, nl.bfloat16),
                        sim_mod.as_hbm_tensor(c_m, nl.float32),
                        sim_mod.as_hbm_tensor(w_m, nl.float32),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                h_ref = (
                    sim_mod.round_to_bf16_fp32(a_m).astype(np.float64)
                    @ sim_mod.round_to_bf16_fp32(b_m).astype(np.float64)
                    + c_m.astype(np.float64)
                )
                ref = (h_ref / np.sqrt(np.mean(h_ref * h_ref, axis=1, keepdims=True) + 1e-6)) * w_m.astype(np.float64)
                err = float(np.max(np.abs(got - ref)))
                benches["fused_matmul_add_rmsnorm"] = {
                    "passed": bool(err < 0.05),
                    "shape": [M_mar, N_mar, K_mar],
                    "max_abs_err": err,
                }
            else:
                Am = torch.tensor(a_m, dtype=torch.bfloat16, device=dev)
                Bm = torch.tensor(b_m, dtype=torch.bfloat16, device=dev)
                Cm = torch.tensor(c_m, dtype=torch.float32, device=dev)
                Wm = torch.tensor(w_m, dtype=torch.float32, device=dev)

                def pt_mar(a, b, c, w):
                    h = torch.matmul(a, b).float() + c
                    return ((h * torch.rsqrt(h.pow(2).mean(dim=-1, keepdim=True) + 1e-6)) * w).to(torch.bfloat16)

                y_nki, ms_nki = _bench_device(k_mar, Am, Bm, Cm, Wm)
                y_pt, ms_pt = _bench_device(pt_mar, Am, Bm, Cm, Wm)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 2.0 * M_mar * N_mar * K_mar
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["fused_matmul_add_rmsnorm"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.08),
                    "shape": [M_mar, N_mar, K_mar],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 7):
            rng = np.random.default_rng(2026 + 7)
            # 8. Task 4: Fused BatchMatmul + Softmax
            bs_shapes = (
                [(2, 128, 512, 64)]
                if use_sim
                else [(4, 1024, 1024, 64), (16, 2048, 2048, 64), (16, 4096, 4096, 64)]
            )
            for B_s, M_s, N_s, K_s in bs_shapes:
                sym = f"nki_bmm_softmax_{B_s}x{M_s}x{N_s}x{K_s}"
                mlir_bs, contract_bs = sw.make_bmm_softmax_pipeline(
                    B_s, M_s, K_s, N_s, in_dtype="bf16", out_dtype="bf16"
                )
                k_bs = _compile_nki_workload(
                    mlir_bs,
                    contract_bs,
                    ["bmm", "softmax"],
                    symbol=sym,
                    build_root=build_root,
                    use_sim=use_sim,
                    sim_mod=sim_mod,
                    schedule=TileSchedule(
                        psum_banks=8,
                        hoist_readonly=True,
                        dual_engine_split=(None if use_sim else 2),
                        sbuf_ssa_unpin=unpin,
                    ),
                    assert_activation_reduce=True,
                )
                qb_np = (rng.standard_normal((B_s, M_s, K_s)) * 0.2).astype(np.float32)
                kb_np = (rng.standard_normal((B_s, K_s, N_s)) * 0.2).astype(np.float32)
                tag = f"fused_bmm_softmax_{B_s}x{M_s}x{N_s}x{K_s}"
                if use_sim:
                    sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                    with sim.activate():
                        out_t = k_bs(
                            sim_mod.as_hbm_tensor(qb_np, nl.bfloat16),
                            sim_mod.as_hbm_tensor(kb_np, nl.bfloat16),
                        )
                    got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                    sc = qb_np.astype(np.float64) @ kb_np.astype(np.float64)
                    sc -= np.max(sc, axis=-1, keepdims=True)
                    ref = np.exp(sc) / np.sum(np.exp(sc), axis=-1, keepdims=True)
                    err = float(np.max(np.abs(got - ref)))
                    benches[tag] = {"passed": bool(err < 1e-2), "shape": [B_s, M_s, N_s, K_s], "max_abs_err": err}
                else:
                    Qb = torch.tensor(qb_np, dtype=torch.bfloat16, device=dev)
                    Kb = torch.tensor(kb_np, dtype=torch.bfloat16, device=dev)

                    def pt_bs(q, k):
                        return torch.softmax(torch.bmm(q, k).float(), dim=-1).to(torch.bfloat16)

                    y_nki, ms_nki = _bench_device(k_bs, Qb, Kb, warmup=6, iters=30)
                    y_pt, ms_pt = _bench_device(pt_bs, Qb, Kb, warmup=6, iters=30)
                    err = float((y_nki.float() - y_pt.float()).abs().max())
                    tot_bytes = (B_s * M_s * K_s + B_s * K_s * N_s + B_s * M_s * N_s) * 2.0
                    gbps = tot_bytes / (ms_nki * 1e-3) / 1e9
                    benches[tag] = {
                        "passed": bool((not torch.isnan(y_nki).any()) and err < 1e-2),
                        "shape": [B_s, M_s, N_s, K_s],
                        "latency_ms": round(ms_nki, 4),
                        "hbm_gbps": round(gbps, 1),
                        "eager_latency_ms": round(ms_pt, 4),
                        "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                        "max_diff_vs_pt": float(f"{err:.3e}"),
                    }

        if only_group in (None, 8):
            rng = np.random.default_rng(2026 + 8)
            # 9. Task 8: Fused SwiGLU ([gemm_gate, gemm_up, silu_mul, gemm_down])
            M_sw, K_sw, N_sw = (128, 256, 512) if use_sim else (4096, 1024, 3072)
            mlir_sw, contract_sw = sw.make_swiglu_pipeline(
                M_sw, K_sw, N_sw, with_down_proj=True, in_dtype="bf16", out_dtype="bf16"
            )
            k_sw = _compile_nki_workload(
                mlir_sw,
                contract_sw,
                ["gemm_gate", "gemm_up", "silu_mul", "gemm_down"],
                symbol="nki_fused_swiglu",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=(None if use_sim else 1),
                    sbuf_ssa_unpin=unpin,
                ),
            )
            x_sw = (rng.standard_normal((M_sw, K_sw)) * 0.1).astype(np.float32)
            wg_sw = (rng.standard_normal((K_sw, N_sw)) * 0.05).astype(np.float32)
            wu_sw = (rng.standard_normal((K_sw, N_sw)) * 0.05).astype(np.float32)
            wd_sw = (rng.standard_normal((N_sw, K_sw)) * 0.05).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_sw(
                        sim_mod.as_hbm_tensor(x_sw, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wg_sw, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wu_sw, nl.bfloat16),
                        sim_mod.as_hbm_tensor(wd_sw, nl.bfloat16),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                xq = sim_mod.round_to_bf16_fp32(x_sw).astype(np.float64)
                g_ref = xq @ sim_mod.round_to_bf16_fp32(wg_sw).astype(np.float64)
                u_ref = xq @ sim_mod.round_to_bf16_fp32(wu_sw).astype(np.float64)
                act_ref = (g_ref / (1.0 + np.exp(-g_ref))) * u_ref
                act_q = sim_mod.round_to_bf16_fp32(act_ref.astype(np.float32)).astype(np.float64)
                ref = act_q @ sim_mod.round_to_bf16_fp32(wd_sw).astype(np.float64)
                err = float(np.max(np.abs(got - ref)))
                benches["fused_swiglu"] = {"passed": bool(err < 2e-2), "shape": [M_sw, K_sw, N_sw], "max_abs_err": err}
            else:
                Xsw = torch.tensor(x_sw, dtype=torch.bfloat16, device=dev)
                WGsw = torch.tensor(wg_sw, dtype=torch.bfloat16, device=dev)
                WUsw = torch.tensor(wu_sw, dtype=torch.bfloat16, device=dev)
                WDsw = torch.tensor(wd_sw, dtype=torch.bfloat16, device=dev)

                def pt_sw(x, wg, wu, wd):
                    act = (F.silu(torch.matmul(x, wg).float()) * torch.matmul(x, wu).float()).to(torch.bfloat16)
                    return torch.matmul(act, wd)

                y_nki, ms_nki = _bench_device(k_sw, Xsw, WGsw, WUsw, WDsw)
                y_pt, ms_pt = _bench_device(pt_sw, Xsw, WGsw, WUsw, WDsw)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 6.0 * M_sw * K_sw * N_sw
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["fused_swiglu"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.05),
                    "shape": [M_sw, K_sw, N_sw],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 9):
            rng = np.random.default_rng(2026 + 9)
            # 10. Task 9: Fused Low-Rank LoRA (Y = X@W + (X@A)@B)
            M_lr, K_lr, N_lr, R_lr = (128, 256, 512, 64) if use_sim else (4096, 5120, 12288, 128)
            mlir_lr, contract_lr = sw.make_lora_pipeline(
                M_lr, K_lr, N_lr, rank=R_lr, in_dtype="bf16", out_dtype="bf16"
            )
            k_lr = _compile_nki_workload(
                mlir_lr,
                contract_lr,
                ["gemm_w", "gemm_a", "gemm_b_add"],
                symbol="nki_fused_lora",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(
                    psum_banks=8,
                    hoist_readonly=True,
                    dual_engine_split=(None if use_sim else 2),
                    sbuf_ssa_unpin=unpin,
                ),
            )
            x_lr = (rng.standard_normal((M_lr, K_lr)) * 0.1).astype(np.float32)
            w_lr = (rng.standard_normal((K_lr, N_lr)) * 0.05).astype(np.float32)
            a_lr = (rng.standard_normal((K_lr, R_lr)) * 0.05).astype(np.float32)
            b_lr = (rng.standard_normal((R_lr, N_lr)) * 0.05).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_lr(
                        sim_mod.as_hbm_tensor(x_lr, nl.bfloat16),
                        sim_mod.as_hbm_tensor(w_lr, nl.bfloat16),
                        sim_mod.as_hbm_tensor(a_lr, nl.bfloat16),
                        sim_mod.as_hbm_tensor(b_lr, nl.bfloat16),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                xq = sim_mod.round_to_bf16_fp32(x_lr).astype(np.float64)
                base = xq @ sim_mod.round_to_bf16_fp32(w_lr).astype(np.float64)
                h_mid = sim_mod.round_to_bf16_fp32((xq @ sim_mod.round_to_bf16_fp32(a_lr).astype(np.float64)).astype(np.float32)).astype(np.float64)
                ref = base + (h_mid @ sim_mod.round_to_bf16_fp32(b_lr).astype(np.float64))
                err = float(np.max(np.abs(got - ref)))
                benches["fused_lora"] = {"passed": bool(err < 2e-2), "shape": [M_lr, K_lr, N_lr, R_lr], "max_abs_err": err}
            else:
                Xlr = torch.tensor(x_lr, dtype=torch.bfloat16, device=dev)
                Wlr = torch.tensor(w_lr, dtype=torch.bfloat16, device=dev)
                Alr = torch.tensor(a_lr, dtype=torch.bfloat16, device=dev)
                Blr = torch.tensor(b_lr, dtype=torch.bfloat16, device=dev)

                def pt_lr(x, w, a, b):
                    return torch.matmul(x, w) + torch.matmul(torch.matmul(x, a), b)

                y_nki, ms_nki = _bench_device(k_lr, Xlr, Wlr, Alr, Blr)
                y_pt, ms_pt = _bench_device(pt_lr, Xlr, Wlr, Alr, Blr)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                flops = 2.0 * M_lr * (K_lr * N_lr + K_lr * R_lr + R_lr * N_lr)
                tf = flops / (ms_nki * 1e-3) / 1e12
                benches["fused_lora"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 0.05),
                    "shape": [M_lr, K_lr, N_lr, R_lr],
                    "latency_ms": round(ms_nki, 4),
                    "tflops": round(tf, 2),
                    "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 10):
            rng = np.random.default_rng(2026 + 10)
            # 11. Anchor Fused Online SDPA (S=512 in sim; S=1024/2048/4096 on live trn1)
            sdpa_lens = [512] if use_sim else [1024, 2048, 4096]
            for S in sdpa_lens:
                D = 128
                sym = f"nki_sdpa_S{S}_D{D}"
                mlir_sdpa, contract_sdpa = sw.make_sdpa_pipeline(
                    1, 1, 1, S, S, D, causal=False, in_dtype="bf16", out_dtype="bf16"
                )
                k_sdpa = _compile_nki_workload(
                    mlir_sdpa,
                    contract_sdpa,
                    ["bmm_qk", "softmax", "bmm_pv"],
                    symbol=sym,
                    build_root=build_root,
                    use_sim=use_sim,
                    sim_mod=sim_mod,
                    schedule=TileSchedule(psum_banks=8, hoist_readonly=True, sbuf_ssa_unpin=unpin),
                    assert_activation_reduce=True,
                )
                q_np = (rng.standard_normal((S, D)) * 0.2).astype(np.float32)
                k_np = (rng.standard_normal((S, D)) * 0.2).astype(np.float32)
                v_np = (rng.standard_normal((S, D)) * 0.2).astype(np.float32)
                if use_sim:
                    sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                    with sim.activate():
                        out_t = k_sdpa(
                            sim_mod.as_hbm_tensor(q_np, nl.bfloat16),
                            sim_mod.as_hbm_tensor(k_np, nl.bfloat16),
                            sim_mod.as_hbm_tensor(v_np, nl.bfloat16),
                        )
                    got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                    sc = (q_np.astype(np.float64) @ k_np.astype(np.float64).T) / math.sqrt(D)
                    sc -= np.max(sc, axis=1, keepdims=True)
                    p = np.exp(sc) / np.sum(np.exp(sc), axis=1, keepdims=True)
                    err = float(np.max(np.abs(got - (p @ v_np.astype(np.float64)))))
                    benches[f"sdpa_opt_S{S}_D{D}"] = {"passed": bool(err < 2e-2), "shape": [S, D], "max_abs_err": err}
                else:
                    Q = torch.tensor(q_np, dtype=torch.bfloat16, device=dev)
                    Km = torch.tensor(k_np, dtype=torch.bfloat16, device=dev)
                    V = torch.tensor(v_np, dtype=torch.bfloat16, device=dev)

                    def pt_sdpa(q, k, v):
                        s = torch.matmul(q, k.transpose(0, 1)).float() * (1.0 / math.sqrt(D))
                        p = torch.softmax(s, dim=-1).to(torch.bfloat16)
                        return torch.matmul(p, v)

                    y_nki, ms_nki = _bench_device(k_sdpa, Q, Km, V)
                    y_pt, ms_pt = _bench_device(pt_sdpa, Q, Km, V)
                    err = float((y_nki.float() - y_pt.float()).abs().max())
                    flops = 4.0 * S * S * D
                    tf = flops / (ms_nki * 1e-3) / 1e12
                    benches[f"sdpa_opt_S{S}_D{D}"] = {
                        "passed": bool((not torch.isnan(y_nki).any()) and err < 2e-2),
                        "shape": [S, D],
                        "latency_ms": round(ms_nki, 4),
                        "tflops": round(tf, 2),
                        "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                        "eager_latency_ms": round(ms_pt, 4),
                        "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                        "max_diff_vs_pt": float(f"{err:.3e}"),
                    }

        if only_group in (None, 11, 12):
            rng = np.random.default_rng(2026 + (only_group or 11))
            # 12. Task 10: Qwen3 GQA (full S=4096 + causal S=2048)
            Hq, Hkv, Dg = (2, 1, 128) if use_sim else (16, 8, 128)
            Gg = Hq // Hkv
            _gqa_specs = (
                ((False, "qwen3_gqa", 4096),)
                if only_group == 11
                else (
                    ((True, "gqa_causal_sdpa", 2048),)
                    if only_group == 12
                    else ((False, "qwen3_gqa", 4096), (True, "gqa_causal_sdpa", 2048))
                )
            )
            for is_causal, bench_key, live_seq in _gqa_specs:
                Sg = 256 if use_sim else live_seq
                mlir_gqa, contract_gqa = sw.make_sdpa_pipeline(
                    1, Hq, Hkv, Sg, Sg, Dg, causal=is_causal, in_dtype="bf16", out_dtype="bf16"
                )
                k_gqa = _compile_nki_workload(
                    mlir_gqa,
                    contract_gqa,
                    ["bmm_qk", "softmax", "bmm_pv"],
                    symbol=f"nki_{bench_key}",
                    build_root=build_root,
                    use_sim=use_sim,
                    sim_mod=sim_mod,
                    schedule=TileSchedule(psum_banks=8, hoist_readonly=True, sbuf_ssa_unpin=unpin),
                    assert_activation_reduce=True,
                )
                qg_np = (rng.standard_normal((Hq, Sg, Dg)) * 0.2).astype(np.float32)
                kg_np = (rng.standard_normal((Hkv, Sg, Dg)) * 0.2).astype(np.float32)
                vg_np = (rng.standard_normal((Hkv, Sg, Dg)) * 0.2).astype(np.float32)
                if use_sim:
                    sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                    with sim.activate():
                        out_t = k_gqa(
                            sim_mod.as_hbm_tensor(qg_np, nl.bfloat16),
                            sim_mod.as_hbm_tensor(kg_np, nl.bfloat16),
                            sim_mod.as_hbm_tensor(vg_np, nl.bfloat16),
                        )
                    got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                    k_rep = np.repeat(kg_np, Gg, axis=0).astype(np.float64)
                    v_rep = np.repeat(vg_np, Gg, axis=0).astype(np.float64)
                    sc = (qg_np.astype(np.float64) @ np.transpose(k_rep, (0, 2, 1))) / math.sqrt(Dg)
                    if is_causal:
                        mask = np.triu(np.ones((Sg, Sg), dtype=bool), k=1)
                        sc = np.where(mask, -1e30, sc)
                    sc -= np.max(sc, axis=-1, keepdims=True)
                    p = np.exp(sc)
                    if is_causal:
                        p = np.where(mask, 0.0, p)
                    p /= np.sum(p, axis=-1, keepdims=True)
                    err = float(np.max(np.abs(got - (p @ v_rep))))
                    benches[bench_key] = {"passed": bool(err < 2e-2), "shape": [Hq, Hkv, Sg, Dg], "max_abs_err": err}
                else:
                    Qg = torch.tensor(qg_np, dtype=torch.bfloat16, device=dev)
                    Kg = torch.tensor(kg_np, dtype=torch.bfloat16, device=dev)
                    Vg = torch.tensor(vg_np, dtype=torch.bfloat16, device=dev)

                    def pt_gqa(q, k, v, _causal=is_causal, _sg=Sg):
                        k_r = k.repeat_interleave(Gg, dim=0)
                        v_r = v.repeat_interleave(Gg, dim=0)
                        s = torch.bmm(q, k_r.transpose(1, 2)).float() * (1.0 / math.sqrt(Dg))
                        if _causal:
                            cm = torch.triu(torch.ones((_sg, _sg), device=q.device, dtype=torch.bool), diagonal=1)
                            s = s.masked_fill(cm, -1e30)
                        p = torch.softmax(s, dim=-1).to(torch.bfloat16)
                        return torch.bmm(p, v_r)

                    y_nki, ms_nki = _bench_device(k_gqa, Qg, Kg, Vg, warmup=5, iters=20)
                    y_pt, ms_pt = _bench_device(pt_gqa, Qg, Kg, Vg, warmup=5, iters=20)
                    err = float((y_nki.float() - y_pt.float()).abs().max())
                    flops = (2.0 if is_causal else 4.0) * Hq * Sg * Sg * Dg
                    tf = flops / (ms_nki * 1e-3) / 1e12
                    benches[bench_key] = {
                        "passed": bool((not torch.isnan(y_nki).any()) and err < 2e-2),
                        "shape": [Hq, Hkv, Sg, Dg],
                        "latency_ms": round(ms_nki, 4),
                        "tflops": round(tf, 2),
                        "pct_peak_nominal": round(100.0 * tf / NCV2_PEAK_BF16_TFLOPS_NOMINAL, 1),
                        "eager_latency_ms": round(ms_pt, 4),
                        "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                        "max_diff_vs_pt": float(f"{err:.3e}"),
                    }

        if only_group in (None, 13):
            rng = np.random.default_rng(2026 + 13)
            # 13. Task 11: SiLU Streaming
            M_si, N_si = (128, 512) if use_sim else (4096, 7168)
            mlir_si, contract_si = sw.make_silu_program(M_si, N_si, dtype="bf16")
            k_si = _compile_nki_workload(
                mlir_si,
                contract_si,
                "silu",
                symbol="nki_silu_streaming",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(sbuf_ssa_unpin=unpin),
            )
            x_si = rng.uniform(-3.0, 3.0, size=(M_si, N_si)).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_si(sim_mod.as_hbm_tensor(x_si, nl.bfloat16))
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                xq = sim_mod.round_to_bf16_fp32(x_si).astype(np.float64)
                ref = xq / (1.0 + np.exp(-xq))
                err = float(np.max(np.abs(got - ref)))
                benches["silu_streaming"] = {"passed": bool(err < 2e-2), "shape": [M_si, N_si], "max_abs_err": err}
            else:
                Xsi = torch.tensor(x_si, dtype=torch.bfloat16, device=dev)
                y_nki, ms_nki = _bench_device(k_si, Xsi)
                y_pt, ms_pt = _bench_device(lambda x: F.silu(x.float()).to(torch.bfloat16), Xsi)
                err = float((y_nki.float() - y_pt.float()).abs().max())
                gbps = (2.0 * M_si * N_si * 2.0) / (ms_nki * 1e-3) / 1e9
                benches["silu_streaming"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 2e-2),
                    "shape": [M_si, N_si],
                    "latency_ms": round(ms_nki, 4),
                    "hbm_gbps": round(gbps, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 14):
            rng = np.random.default_rng(2026 + 14)
            # 14. Task 12: RoPE (pack_128 2x64 -> 128 partition packing)
            M_rp, D_rp = (128, 128) if use_sim else (64 * 4096, 128)
            mlir_rp, contract_rp = sw.make_rope_program(M_rp, D_rp, dtype="f32")
            k_rp = _compile_nki_workload(
                mlir_rp,
                contract_rp,
                "rope",
                symbol="nki_rope_pack128",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(pack_128=True, sbuf_ssa_unpin=unpin),
            )
            x_rp = rng.standard_normal((M_rp, D_rp)).astype(np.float32)
            th_rp = rng.uniform(-math.pi, math.pi, size=(M_rp, D_rp // 2)).astype(np.float32)
            cos_rp, sin_rp = np.cos(th_rp).astype(np.float32), np.sin(th_rp).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_rp(
                        sim_mod.as_hbm_tensor(x_rp, nl.float32),
                        sim_mod.as_hbm_tensor(cos_rp, nl.float32),
                        sim_mod.as_hbm_tensor(sin_rp, nl.float32),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                x_lo, x_hi = x_rp[:, : D_rp // 2].astype(np.float64), x_rp[:, D_rp // 2 :].astype(np.float64)
                ref = np.concatenate([x_lo * cos_rp - x_hi * sin_rp, x_lo * sin_rp + x_hi * cos_rp], axis=1)
                err = float(np.max(np.abs(got - ref)))
                benches["rope_pack128"] = {"passed": bool(err < 1e-4), "shape": [M_rp, D_rp], "max_abs_err": err}
            else:
                Xrp = torch.tensor(x_rp, dtype=torch.float32, device=dev)
                Crp = torch.tensor(cos_rp, dtype=torch.float32, device=dev)
                Srp = torch.tensor(sin_rp, dtype=torch.float32, device=dev)

                def pt_rp(x, c, s):
                    x1, x2 = x[:, : D_rp // 2], x[:, D_rp // 2 :]
                    return torch.cat([x1 * c - x2 * s, x1 * s + x2 * c], dim=-1)

                y_nki, ms_nki = _bench_device(k_rp, Xrp, Crp, Srp)
                y_pt, ms_pt = _bench_device(pt_rp, Xrp, Crp, Srp)
                err = float((y_nki - y_pt).abs().max())
                gbps = (3.0 * M_rp * D_rp * 4.0) / (ms_nki * 1e-3) / 1e9
                benches["rope_pack128"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 1e-4),
                    "shape": [M_rp, D_rp],
                    "latency_ms": round(ms_nki, 4),
                    "hbm_gbps": round(gbps, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 15):
            rng = np.random.default_rng(2026 + 15)
            # 15. Task 13: Fused 3-Output AdamW (DeepSeek-MoE-16B 10944x2048 FP32)
            R_aw, C_aw = (128, 512) if use_sim else (10944, 2048)
            bc1_aw = 1.0 - (0.9 ** 10)
            bc2_aw = 1.0 - (0.999 ** 10)
            mlir_aw, contract_aw = sw.make_adamw_program(
                R_aw,
                C_aw,
                lr=1e-3,
                beta1=0.9,
                beta2=0.999,
                eps=1e-8,
                wd=0.01,
                bc1=bc1_aw,
                bc2=bc2_aw,
                dtype="f32",
            )
            k_aw = _compile_nki_workload(
                mlir_aw,
                contract_aw,
                "adamw",
                symbol="nki_fused_adamw",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(offload_ve_to_se=True, sbuf_ssa_unpin=unpin),
            )
            p_np = rng.standard_normal((R_aw, C_aw)).astype(np.float32)
            g_np = (rng.standard_normal((R_aw, C_aw)) * 0.1).astype(np.float32)
            m_np = (rng.standard_normal((R_aw, C_aw)) * 0.05).astype(np.float32)
            v_np = (np.abs(rng.standard_normal((R_aw, C_aw))) * 0.05 + 1e-4).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    po, mo, vo = k_aw(
                        sim_mod.as_hbm_tensor(p_np, nl.float32),
                        sim_mod.as_hbm_tensor(g_np, nl.float32),
                        sim_mod.as_hbm_tensor(m_np, nl.float32),
                        sim_mod.as_hbm_tensor(v_np, nl.float32),
                    )
                got_p = sim_mod.to_numpy_fp32(po)
                got_m = sim_mod.to_numpy_fp32(mo)
                got_v = sim_mod.to_numpy_fp32(vo)
                m_ref = 0.9 * m_np + 0.1 * g_np
                v_ref = 0.999 * v_np + 0.001 * (g_np * g_np)
                p_ref = p_np * (1.0 - 1e-3 * 0.01) - (1e-3 / bc1_aw) * m_ref / np.sqrt(v_ref / bc2_aw + 1e-8)
                err = float(
                    max(
                        np.max(np.abs(got_p - p_ref)),
                        np.max(np.abs(got_m - m_ref)),
                        np.max(np.abs(got_v - v_ref)),
                    )
                )
                benches["fused_adamw_fp32"] = {"passed": bool(err < 1e-4), "shape": [R_aw, C_aw], "max_abs_err": err}
            else:
                Pt = torch.tensor(p_np, dtype=torch.float32, device=dev)
                Gt = torch.tensor(g_np, dtype=torch.float32, device=dev)
                Mt = torch.tensor(m_np, dtype=torch.float32, device=dev)
                Vt = torch.tensor(v_np, dtype=torch.float32, device=dev)

                def pt_adamw(p, g, m, v):
                    m_n = 0.9 * m + 0.1 * g
                    v_n = 0.999 * v + 0.001 * (g * g)
                    p_n = p * (1.0 - 1e-3 * 0.01) - (1e-3 / bc1_aw) * m_n / torch.sqrt(v_n / bc2_aw + 1e-8)
                    return p_n, m_n, v_n

                (pn, mn, vn), ms_nki = _bench_device(k_aw, Pt, Gt, Mt, Vt, warmup=5, iters=20)
                (pp, mp, vp), ms_pt = _bench_device(pt_adamw, Pt, Gt, Mt, Vt, warmup=5, iters=20)
                err = float(max((pn - pp).abs().max(), (mn - mp).abs().max(), (vn - vp).abs().max()))
                tot_bytes = 7.0 * R_aw * C_aw * 4.0
                gbps = tot_bytes / (ms_nki * 1e-3) / 1e9
                benches["fused_adamw_fp32"] = {
                    "passed": bool((not torch.isnan(pn).any()) and err < 1e-4),
                    "shape": [R_aw, C_aw],
                    "latency_ms": round(ms_nki, 4),
                    "hbm_gbps": round(gbps, 1),
                    "pct_hbm_peak": round(100.0 * gbps / NCV2_PEAK_HBM_GBPS, 1),
                    "eager_latency_ms": round(ms_pt, 4),
                    "speedup_vs_eager": round(ms_pt / ms_nki, 2),
                    "max_diff_vs_pt": float(f"{err:.3e}"),
                }

        if only_group in (None, 16):
            rng = np.random.default_rng(2026 + 16)
            # 16. Task 14: Mamba Selective Scan (nisa.tensor_tensor_scan)
            D_mb, L_mb, S_mb = (128, 512, 4) if use_sim else (256, 7168, 16)
            mlir_mb, contract_mb = sw.make_mamba_scan_program(
                D_mb, L_mb, S_mb, dtype="f32", out_dtype="f32"
            )
            k_mb = _compile_nki_workload(
                mlir_mb,
                contract_mb,
                "mamba_scan",
                symbol="nki_mamba_scan",
                build_root=build_root,
                use_sim=use_sim,
                sim_mod=sim_mod,
                schedule=TileSchedule(fuse_exp_scale=True, sbuf_ssa_unpin=unpin),
                assert_activation_scale=True,
            )
            delta_mb = rng.uniform(0.01, 0.2, size=(D_mb, L_mb)).astype(np.float32)
            u_mb = (rng.standard_normal((D_mb, L_mb)) * 0.5).astype(np.float32)
            a_mb = -rng.uniform(0.1, 2.0, size=(D_mb, S_mb)).astype(np.float32)
            b_mb = (rng.standard_normal((S_mb, L_mb)) * 0.3).astype(np.float32)
            c_mb = (rng.standard_normal((S_mb, L_mb)) * 0.3).astype(np.float32)
            if use_sim:
                sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2")
                with sim.activate():
                    out_t = k_mb(
                        sim_mod.as_hbm_tensor(delta_mb, nl.float32),
                        sim_mod.as_hbm_tensor(u_mb, nl.float32),
                        sim_mod.as_hbm_tensor(a_mb, nl.float32),
                        sim_mod.as_hbm_tensor(b_mb, nl.float32),
                        sim_mod.as_hbm_tensor(c_mb, nl.float32),
                    )
                got = sim_mod.to_numpy_fp32(out_t).astype(np.float64)
                ref = np.zeros((D_mb, L_mb), dtype=np.float64)
                for ni in range(S_mb):
                    dA = np.exp(delta_mb.astype(np.float64) * a_mb[:, ni : ni + 1].astype(np.float64))
                    dBu = delta_mb.astype(np.float64) * b_mb[ni : ni + 1, :].astype(np.float64) * u_mb.astype(np.float64)
                    h = np.zeros((D_mb,), dtype=np.float64)
                    for t in range(L_mb):
                        h = dA[:, t] * h + dBu[:, t]
                        ref[:, t] += h * c_mb[ni, t]
                err = float(np.max(np.abs(got - ref)))
                benches["mamba_selective_scan"] = {
                    "passed": bool(err < 1e-3),
                    "shape": [D_mb, L_mb, S_mb],
                    "max_abs_err": err,
                }
            else:
                Dlt = torch.tensor(delta_mb, dtype=torch.float32, device=dev)
                Ut = torch.tensor(u_mb, dtype=torch.float32, device=dev)
                At = torch.tensor(a_mb, dtype=torch.float32, device=dev)
                Bt = torch.tensor(b_mb, dtype=torch.float32, device=dev)
                Ct = torch.tensor(c_mb, dtype=torch.float32, device=dev)
                y_nki, ms_nki = _bench_device(k_mb, Dlt, Ut, At, Bt, Ct, warmup=3, iters=15)
                ref = np.zeros((D_mb, L_mb), dtype=np.float64)
                for ni in range(S_mb):
                    dA = np.exp(delta_mb.astype(np.float64) * a_mb[:, ni : ni + 1].astype(np.float64))
                    dBu = delta_mb.astype(np.float64) * b_mb[ni : ni + 1, :].astype(np.float64) * u_mb.astype(np.float64)
                    h = np.zeros((D_mb,), dtype=np.float64)
                    for t in range(L_mb):
                        h = dA[:, t] * h + dBu[:, t]
                        ref[:, t] += h * c_mb[ni, t]
                err = float(np.max(np.abs(y_nki.float().numpy().astype(np.float64) - ref)))
                benches["mamba_selective_scan"] = {
                    "passed": bool((not torch.isnan(y_nki).any()) and err < 1e-3),
                    "shape": [D_mb, L_mb, S_mb],
                    "latency_ms": round(ms_nki, 4),
                    "max_abs_err": float(f"{err:.3e}"),
                }

    all_passed = all(v["passed"] for v in benches.values())
    return {
        "compiler": "kcert.tile.compile/v1",
        "mode": "sim" if use_sim else "live_trn1",
        "nki_enable_trace_cache": trace_cache,
        "timing_method": TIMING_METHOD,
        "single_warm_process": bool(single_warm_process),
        "nc_v2_peak_bf16_tflops_nominal": NCV2_PEAK_BF16_TFLOPS_NOMINAL,
        "nc_v2_peak_bf16_tflops_max": NCV2_PEAK_BF16_TFLOPS_MAX,
        "nc_v2_peak_hbm_gbps": NCV2_PEAK_HBM_GBPS,
        "all_passed": all_passed,
        "benchmarks": benches,
    }


def _run_live_warm_groups() -> dict[str, Any]:
    trace_cache = _configure_trace_cache()
    import torch  # type: ignore[import-not-found]

    # Warm up NeuronCore clocks with a host-allocated BF16 matmul so group 1
    # runs at steady-state clocks (matching main's single-process suite).
    dev = _neuron_device()
    rng_w = np.random.default_rng(1)
    wa = torch.tensor((rng_w.standard_normal((2048, 2048)) * 0.05).astype(np.float32), dtype=torch.bfloat16, device=dev)
    wb = torch.tensor((rng_w.standard_normal((2048, 2048)) * 0.05).astype(np.float32), dtype=torch.bfloat16, device=dev)
    wc = None
    for _ in range(30):
        wc = torch.matmul(wa, wb)
        _sync_device(wc)
    assert wc is not None
    del wa, wb, wc
    gc.collect()

    benches: dict[str, dict[str, Any]] = {}
    groups = list(range(1, 17))
    for idx, g in enumerate(groups, 1):
        part = run_benchmarks(use_sim=False, only_group=g, single_warm_process=True)
        for k, v in part["benchmarks"].items():
            benches[k] = v
            status = "PASS" if v.get("passed") else "FAIL"
            print(f"[{idx}/{len(groups)}] {k}: {status} -> {json.dumps(v)}", file=sys.stderr, flush=True)
        gc.collect()
    all_passed = all(v["passed"] for v in benches.values())
    return {
        "compiler": "kcert.tile.compile/v1",
        "mode": "live_trn1",
        "nki_enable_trace_cache": trace_cache,
        "timing_method": TIMING_METHOD,
        "single_warm_process": True,
        "nc_v2_peak_bf16_tflops_nominal": NCV2_PEAK_BF16_TFLOPS_NOMINAL,
        "nc_v2_peak_bf16_tflops_max": NCV2_PEAK_BF16_TFLOPS_MAX,
        "nc_v2_peak_hbm_gbps": NCV2_PEAK_HBM_GBPS,
        "all_passed": all_passed,
        "benchmarks": benches,
    }


def _run_live_isolated_groups() -> dict[str, Any]:
    trace_cache = _configure_trace_cache()
    benches: dict[str, dict[str, Any]] = {}
    groups = list(range(1, 17))
    with tempfile.TemporaryDirectory(prefix="kcert_nkibench_grp_") as tmp_s:
        for idx, g in enumerate(groups, 1):
            out_p = Path(tmp_s) / f"group_{g}.json"
            cmd = [
                sys.executable,
                str(Path(__file__).resolve()),
                "--only-group",
                str(g),
                "--trace-cache",
                trace_cache,
                "--output",
                str(out_p),
            ]
            proc = subprocess.run(cmd, check=False)
            if proc.returncode != 0 and not out_p.is_file():
                raise RuntimeError(f"NKIBench group {g} subprocess failed with exit code {proc.returncode}")
            part = json.loads(out_p.read_text())
            for k, v in part["benchmarks"].items():
                benches[k] = v
                status = "PASS" if v.get("passed") else "FAIL"
                print(f"[{idx}/{len(groups)}] {k}: {status} -> {json.dumps(v)}", file=sys.stderr, flush=True)
    all_passed = all(v["passed"] for v in benches.values())
    return {
        "compiler": "kcert.tile.compile/v1",
        "mode": "live_trn1",
        "nki_enable_trace_cache": trace_cache,
        "timing_method": TIMING_METHOD,
        "single_warm_process": False,
        "nc_v2_peak_bf16_tflops_nominal": NCV2_PEAK_BF16_TFLOPS_NOMINAL,
        "nc_v2_peak_bf16_tflops_max": NCV2_PEAK_BF16_TFLOPS_MAX,
        "nc_v2_peak_hbm_gbps": NCV2_PEAK_HBM_GBPS,
        "all_passed": all_passed,
        "benchmarks": benches,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="NKIBench-aligned Trainium trn1 roofline benchmark suite")
    ap.add_argument("--sim", action="store_true", help="Run on physical NKI ISA simulator instead of live trn1")
    ap.add_argument("--only-group", type=int, default=None, help="Run only one isolated benchmark group (1..16)")
    ap.add_argument("--isolated", action="store_true", help="Run each group in a fresh subprocess")
    ap.add_argument(
        "--trace-cache",
        choices=["0", "1"],
        default=None,
        help="Override NKI_ENABLE_TRACE_CACHE ('0' or '1'; default: respect existing env var or '1')",
    )
    ap.add_argument("--output", type=str, default=None, help="Optional JSON output path")
    args = ap.parse_args()
    _configure_trace_cache(args.trace_cache)
    if (not args.sim) and args.only_group is None:
        res = _run_live_isolated_groups() if args.isolated else _run_live_warm_groups()
    else:
        res = run_benchmarks(use_sim=args.sim, only_group=args.only_group, single_warm_process=False)
    text = json.dumps(res, indent=2)
    if args.only_group is None:
        print(text)
    if args.output:
        pathlib.Path(args.output).write_text(text + "\n")
    return 0 if res["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
