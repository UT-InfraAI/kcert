#!/usr/bin/env python3
"""Trainium (trn1) Anchor Kernel Numerical & Latency/TFLOPS Benchmark.

Compiles all 4 NKI Beta 2 anchor kernels end-to-end from sequential ``scf.for``
MLIR through KCert's unified tile compiler (``kcert.Session`` -> ``kcert.lower_tile``
-> ``NkiAtomicPrinter.v`` + ``verify_nki_lifecycle_manifest``) and benchmarks them
against FP64 NumPy / PyTorch references:
1. BF16 GEMM (2x2 5-bank PSUM superblock / tiled systolic GEMM)
2. RMSNorm
3. Online Softmax
4. Fused Online SDPA (FlashAttention)

Supports ``--sim`` for local dry-run execution against ``test/trainium/nki_isa_sim.py``
and default live ``trn1`` benchmarking against real ``nki`` + ``torch_neuronx``/``torch_xla``.
"""
from __future__ import annotations

import argparse
from contextlib import nullcontext
import importlib.util
import json
import math
import os
from pathlib import Path
import sys
import tempfile
import time
import types
from typing import Any, Sequence

TIMING_METHOD = "per_iter_scalar_device_sync_excludes_full_d2h"


def _configure_trace_cache(override: str | None = None) -> str:
    """Configure NKI_ENABLE_TRACE_CACHE from CLI override, existing env var, or default '1'."""
    if override is not None:
        os.environ["NKI_ENABLE_TRACE_CACHE"] = override
    else:
        os.environ.setdefault("NKI_ENABLE_TRACE_CACHE", "1")
    return os.environ["NKI_ENABLE_TRACE_CACHE"]

import numpy as np

ROOT = Path(__file__).resolve().parents[3]
for _p in (ROOT, ROOT / "test" / "tile", ROOT / "test" / "trainium"):
    if str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from kcert import Session, TileSchedule, lower_tile  # noqa: E402
from runtime.backend.neuron_nki import (  # noqa: E402
    validate_nki_source,
    verify_nki_lifecycle_manifest,
)
import scf_workloads as sw  # noqa: E402

TILE_POLICIES = ("exact", "bounded")


def _mark_xla_step() -> None:
    """Flush lazy PyTorch/XLA graph when running on torch_xla; no-op on eager neuron backend."""
    try:
        import torch_xla.core.xla_model as xm  # type: ignore[import-not-found]
        xm.mark_step()
    except Exception:
        pass


def _sync_device(y: Any) -> None:
    """Synchronize NeuronCore execution with an optional XLA step barrier plus a 1-element
    scalar D2H read (~2-4 bytes) per output tensor so full D2H copies are excluded from timing
    while preventing lazy-graph coalescing."""
    _mark_xla_step()
    tensors = y if isinstance(y, (tuple, list)) else (y,)
    for t in tensors:
        _ = t.reshape(-1)[0].cpu()


def _bench_device(fn, *args, warmup: int = 5, iters: int = 20):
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


def _neuron_device():
    import torch  # type: ignore[import-not-found]
    try:
        import torch_neuronx  # type: ignore[import-not-found]  # noqa: F401
    except Exception:
        pass
    try:
        dev = torch.device("neuron")
        torch.empty(1, device=dev)
        return dev
    except Exception:
        return torch.device("xla")


def _load_compiled_nki_fn(artifact_path: Path, symbol: str, *, use_sim: bool, sim_mod: Any):
    """Import the KCert-emitted ``.nki.py`` file from disk so live ``@nki.jit`` AST inspection works."""
    mod_name = f"_kcert_trn1_anchor_{symbol}"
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


def _compile_trn1_workload(
    mlir: str,
    contract: dict[str, Any],
    stages: str | Sequence[str],
    *,
    symbol: str,
    build_root: Path,
    use_sim: bool,
    sim_mod: Any,
    schedule: TileSchedule | None = None,
) -> tuple[Any, dict[str, Any]]:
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
    fn = _load_compiled_nki_fn(Path(st["artifact"]), symbol, use_sim=use_sim, sim_mod=sim_mod)
    return fn, st


def run_benchmark(
    use_sim: bool = False,
    iters: int | None = None,
    warmup: int | None = None,
) -> dict[str, Any]:
    trace_cache = _configure_trace_cache()
    eff_iters = iters if iters is not None else (1 if use_sim else 20)
    eff_warmup = warmup if warmup is not None else (0 if use_sim else 5)
    if eff_warmup < 0 or eff_iters < 1:
        raise ValueError(
            f"Expected warmup >= 0 and iters >= 1, got warmup={eff_warmup}, iters={eff_iters}"
        )

    if use_sim:
        import nki_isa_sim as sim_mod
        nl = sim_mod.nl
    else:
        import nki.language as nl  # type: ignore[import-not-found]
        sim_mod = None

    rng = np.random.default_rng(2026)
    benchmarks: dict[str, dict[str, Any]] = {}
    dev = None if use_sim else _neuron_device()

    def _wrap(arr: np.ndarray, dtype):
        if use_sim:
            return sim_mod.as_hbm_tensor(arr, dtype)
        import torch  # type: ignore[import-not-found]
        t_dt = torch.bfloat16 if dtype == nl.bfloat16 else torch.float32
        return torch.tensor(arr, dtype=t_dt, device=dev)

    def _to_np(t) -> np.ndarray:
        if use_sim:
            return sim_mod.to_numpy_fp32(t)
        return t.cpu().float().numpy()

    def _bf16_round(arr: np.ndarray) -> np.ndarray:
        if use_sim:
            return sim_mod.round_to_bf16_fp32(arr)
        import torch  # type: ignore[import-not-found]
        return torch.tensor(arr, dtype=torch.bfloat16).float().numpy()

    def _sim_ctx():
        return sim_mod.NeuronCoreSim(nc_arch="nc_v2").activate() if use_sim else nullcontext()

    def _run_timed(fn, *args) -> tuple[np.ndarray, float]:
        if use_sim:
            y = None
            for _ in range(eff_warmup):
                y = fn(*args)
            t0 = time.perf_counter()
            for _ in range(eff_iters):
                y = fn(*args)
            t1 = time.perf_counter()
            assert y is not None
            return _to_np(y), (t1 - t0) / eff_iters
        out_cpu, ms = _bench_device(fn, *args, warmup=eff_warmup, iters=eff_iters)
        return out_cpu.float().numpy(), ms * 1e-3

    with tempfile.TemporaryDirectory(prefix="kcert_trn1_anchors_") as tmp_s:
        build_root = Path(tmp_s)

        # 1. BF16 GEMM (128 x 512 x 256 in sim; 1024 x 1024 x 1024 2x2 superblock on live trn1)
        m, n, k = (128, 512, 256) if use_sim else (1024, 1024, 1024)
        mlir_gemm, contract_gemm = sw.make_gemm_program(m, n, k, in_dtype="bf16", out_dtype="f32")
        sched_gemm = TileSchedule(
            superblock_m=2 if m >= 256 else 1,
            superblock_n=2 if m >= 256 else 1,
            psum_banks=8,
            sbuf_ssa_unpin=not use_sim,
        )
        bf16_gemm_kernel, st_gemm = _compile_trn1_workload(
            mlir_gemm,
            contract_gemm,
            "gemm",
            symbol="bf16_gemm_kernel",
            build_root=build_root,
            use_sim=use_sim,
            sim_mod=sim_mod,
            schedule=sched_gemm,
        )
        a_np = rng.standard_normal((m, k), dtype=np.float32) * 0.5
        b_np = rng.standard_normal((k, n), dtype=np.float32) * 0.5
        a_hbm, b_hbm = _wrap(a_np, nl.bfloat16), _wrap(b_np, nl.bfloat16)
        with _sim_ctx():
            got_gemm, dt_gemm = _run_timed(bf16_gemm_kernel, a_hbm, b_hbm)
        ref_gemm = _bf16_round(a_np).astype(np.float64) @ _bf16_round(b_np).astype(np.float64)
        err_gemm = float(np.max(np.abs(got_gemm.astype(np.float64) - ref_gemm)))
        flops_gemm = 2.0 * m * n * k
        benchmarks["bf16_gemm"] = {
            "passed": bool((not np.any(np.isnan(got_gemm))) and err_gemm < 1e-3),
            "shape": [m, n, k],
            "max_abs_err": err_gemm,
            "latency_ms": dt_gemm * 1e3,
            "tflops": (flops_gemm / dt_gemm) / 1e12,
            "theorem": st_gemm["emission_assurance"]["theorem"],
            "manifest_verified": True,
        }

        # 2. RMSNorm
        rm, rn = (128, 512) if use_sim else (1024, 1024)
        mlir_rms, contract_rms = sw.make_rmsnorm_program(
            rm, rn, eps=1e-6, in_dtype="f32", out_dtype="f32"
        )
        rmsnorm_kernel, st_rms = _compile_trn1_workload(
            mlir_rms,
            contract_rms,
            "rmsnorm",
            symbol="rmsnorm_kernel",
            build_root=build_root,
            use_sim=use_sim,
            sim_mod=sim_mod,
            schedule=TileSchedule(offload_ve_to_se=True, sbuf_ssa_unpin=not use_sim),
        )
        x_np = rng.standard_normal((rm, rn), dtype=np.float32)
        g_np = rng.uniform(0.5, 1.5, size=(1, rn)).astype(np.float32)
        x_hbm, g_hbm = _wrap(x_np, nl.float32), _wrap(g_np, nl.float32)
        with _sim_ctx():
            got_rms, dt_rms = _run_timed(rmsnorm_kernel, x_hbm, g_hbm)
        x64 = x_np.astype(np.float64)
        ref_rms = x64 / np.sqrt(np.mean(x64 * x64, axis=1, keepdims=True) + 1e-6) * g_np.astype(np.float64)
        err_rms = float(np.max(np.abs(got_rms.astype(np.float64) - ref_rms)))
        benchmarks["rmsnorm"] = {
            "passed": bool((not np.any(np.isnan(got_rms))) and err_rms < 1e-5),
            "shape": [rm, rn],
            "max_abs_err": err_rms,
            "latency_ms": dt_rms * 1e3,
            "theorem": st_rms["emission_assurance"]["theorem"],
            "manifest_verified": True,
        }

        # 3. Online Softmax
        sm, sn = (128, 512) if use_sim else (1024, 1024)
        mlir_sm, contract_sm = sw.make_softmax_program(sm, sn, in_dtype="f32", out_dtype="f32")
        online_softmax_kernel, st_sm = _compile_trn1_workload(
            mlir_sm,
            contract_sm,
            "softmax",
            symbol="online_softmax_kernel",
            build_root=build_root,
            use_sim=use_sim,
            sim_mod=sim_mod,
            schedule=TileSchedule(sbuf_ssa_unpin=not use_sim),
        )
        sx_np = rng.standard_normal((sm, sn), dtype=np.float32) * 2.0
        sx_hbm = _wrap(sx_np, nl.float32)
        with _sim_ctx():
            got_sm, dt_sm = _run_timed(online_softmax_kernel, sx_hbm)
        sx64 = sx_np.astype(np.float64)
        sx64 -= np.max(sx64, axis=1, keepdims=True)
        ref_sm = np.exp(sx64) / np.sum(np.exp(sx64), axis=1, keepdims=True)
        err_sm = float(np.max(np.abs(got_sm.astype(np.float64) - ref_sm)))
        benchmarks["online_softmax"] = {
            "passed": bool((not np.any(np.isnan(got_sm))) and err_sm < 1e-5),
            "shape": [sm, sn],
            "max_abs_err": err_sm,
            "latency_ms": dt_sm * 1e3,
            "theorem": st_sm["emission_assurance"]["theorem"],
            "manifest_verified": True,
        }

        # 4. Fused Online SDPA (FlashAttention)
        am, an, ad = (128, 256, 64) if use_sim else (512, 512, 64)
        mlir_sdpa, contract_sdpa = sw.make_sdpa_pipeline(
            1, 1, 1, am, an, ad, causal=False, in_dtype="bf16", out_dtype="f32"
        )
        fused_online_sdpa_kernel, st_sdpa = _compile_trn1_workload(
            mlir_sdpa,
            contract_sdpa,
            ["bmm_qk", "softmax", "bmm_pv"],
            symbol="fused_online_sdpa_kernel",
            build_root=build_root,
            use_sim=use_sim,
            sim_mod=sim_mod,
            schedule=TileSchedule(psum_banks=8, sbuf_ssa_unpin=not use_sim),
        )
        q_np = rng.standard_normal((am, ad), dtype=np.float32) * 0.5
        k_np = rng.standard_normal((an, ad), dtype=np.float32) * 0.5
        v_np = rng.standard_normal((an, ad), dtype=np.float32) * 0.5
        q_hbm = _wrap(q_np, nl.bfloat16)
        k_hbm = _wrap(k_np, nl.bfloat16)
        v_hbm = _wrap(v_np, nl.bfloat16)
        with _sim_ctx():
            got_sdpa, dt_sdpa = _run_timed(fused_online_sdpa_kernel, q_hbm, k_hbm, v_hbm)
        q64 = _bf16_round(q_np).astype(np.float64)
        k64 = _bf16_round(k_np).astype(np.float64)
        v64 = _bf16_round(v_np).astype(np.float64)
        scores = (q64 @ k64.T) / math.sqrt(float(ad))
        scores -= np.max(scores, axis=1, keepdims=True)
        probs = np.exp(scores) / np.sum(np.exp(scores), axis=1, keepdims=True)
        ref_sdpa = _bf16_round(probs.astype(np.float32)).astype(np.float64) @ v64
        err_sdpa = float(np.max(np.abs(got_sdpa.astype(np.float64) - ref_sdpa)))
        flops_sdpa = 4.0 * am * an * ad
        benchmarks["fused_online_sdpa"] = {
            "passed": bool((not np.any(np.isnan(got_sdpa))) and err_sdpa < 5e-3),
            "shape": [am, an, ad],
            "max_abs_err": err_sdpa,
            "latency_ms": dt_sdpa * 1e3,
            "tflops": (flops_sdpa / dt_sdpa) / 1e12,
            "theorem": st_sdpa["emission_assurance"]["theorem"],
            "manifest_verified": True,
        }

    all_passed = all(b["passed"] for b in benchmarks.values())
    return {
        "benchmark": "bench_trn1_anchors",
        "compiler": "kcert.tile.compile/v1",
        "mode": "sim" if use_sim else "trn1_live",
        "nki_enable_trace_cache": trace_cache,
        "timing_method": TIMING_METHOD,
        "warmup": eff_warmup,
        "iters": eff_iters,
        "all_passed": all_passed,
        "benchmarks": benchmarks,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Trainium anchor kernel numerical & performance benchmark")
    parser.add_argument("--sim", action="store_true", help="Run against local NKI ISA simulator")
    parser.add_argument(
        "--warmup",
        type=int,
        default=None,
        help="Warmup iterations per kernel (default: 5 on live trn1, 0 in --sim)",
    )
    parser.add_argument(
        "--iters",
        type=int,
        default=None,
        help="Timed iterations per kernel (default: 20 on live trn1, 1 in --sim)",
    )
    parser.add_argument(
        "--trace-cache",
        choices=["0", "1"],
        default=None,
        help="Override NKI_ENABLE_TRACE_CACHE ('0' or '1'; default: respect existing env var or '1')",
    )
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()
    _configure_trace_cache(args.trace_cache)

    result = run_benchmark(use_sim=args.sim, iters=args.iters, warmup=args.warmup)
    text = json.dumps(result, indent=2)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0 if result["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
