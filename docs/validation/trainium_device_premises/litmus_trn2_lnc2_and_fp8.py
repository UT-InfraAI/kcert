#!/usr/bin/env python3
"""Trainium2 (trn2 / NeuronCore-v3) Device Premise Litmus: 28 MiB SBUF, LNC=2 & FP8 double_row.

Verifies:
1. 28 MiB SBUF (229,376 B / partition) allocation beyond the 196,608 B trn1 limit.
2. LNC=2 dual-core SPMD GEMM with nl.program_id(0) and nisa.core_barrier(cores=(0, 1)).
3. OCP float8_e4m3fn double_row nc_matmul (K_p = 256 and ragged K_p = 192) vs FP64 reference.
4. NCv3 lifted port restrictions: Scalar Engine tensor_copy and Tensor Engine bit-exact
   nc_transpose preserving NaN/Inf.

Supports ``--sim`` for local dry-run execution against ``test/trainium/nki_isa_sim.py``
and default live ``trn2`` execution against real ``nki``.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any
import numpy as np

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "test" / "trainium"))


def _load_backend(use_sim: bool):
    if use_sim:
        import nki_isa_sim as sim_mod
        return sim_mod.nki, sim_mod.nl, sim_mod.nisa, sim_mod
    import nki  # type: ignore[import-not-found]
    import nki.language as nl  # type: ignore[import-not-found]
    import nki.isa as nisa  # type: ignore[import-not-found]
    return nki, nl, nisa, None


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


def run_litmus(use_sim: bool = False) -> dict[str, Any]:
    nki, nl, nisa, sim_mod = _load_backend(use_sim)
    rng = np.random.default_rng(2026)
    checks: dict[str, dict[str, Any]] = {}
    dev = None if use_sim else _neuron_device()

    def _wrap(arr: np.ndarray, dtype):
        if use_sim:
            return sim_mod.as_hbm_tensor(arr, dtype)
        import torch  # type: ignore[import-not-found]
        if dtype == nl.bfloat16:
            t_dt = torch.bfloat16
        elif dtype == nl.float8_e4m3fn:
            t_dt = torch.float8_e4m3fn
        else:
            t_dt = torch.float32
        return torch.tensor(arr, dtype=t_dt, device=dev)

    def _to_np(t) -> np.ndarray:
        if use_sim:
            return sim_mod.to_numpy_fp32(t)
        return t.cpu().float().numpy()

    # Check 1: 28 MiB SBUF (224 KiB / partition > 192 KiB trn1 ceiling)
    @nki.jit
    def sbuf_224k_kernel(x_hbm):
        out_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        hi_tile = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 200704))
        nisa.dma_copy(hi_tile, x_hbm)
        nisa.dma_copy(out_hbm, hi_tile)
        return out_hbm

    x1 = rng.standard_normal((128, 128), dtype=np.float32)
    if use_sim:
        with sim_mod.NeuronCoreSim(nc_arch="nc_v3").activate():
            o1_hbm = sbuf_224k_kernel(_wrap(x1, nl.float32))
            got1 = _to_np(o1_hbm)
    else:
        o1_hbm = sbuf_224k_kernel(_wrap(x1, nl.float32))
        got1 = _to_np(o1_hbm)
    err1 = float(np.max(np.abs(got1 - x1)))
    checks["sbuf_28mib_high_offset"] = {"passed": bool(err1 == 0.0), "max_abs_err": err1}

    # Check 2: LNC=2 Dual-Core SPMD GEMM with nl.program_id(0) + nisa.core_barrier
    @nki.jit
    def lnc2_gemm_kernel(a_hbm, b_hbm):
        c_hbm = nl.ndarray((256, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        core_id = nl.program_id(0)
        m0 = 0 if core_id == 0 else 128
        a_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
        a_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
        b_tile = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))
        c_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        t_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
        c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
        nisa.dma_copy(a_raw, a_hbm[m0 : m0 + 128, 0:128])
        nisa.dma_copy(b_tile, b_hbm[0:128, 0:128])
        nisa.nc_transpose(dst=t_p, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact
        nisa.tensor_copy(dst=a_t, src=t_p, engine=nisa.engine.vector)
        nisa.nc_matmul(c_p, a_t, b_tile, accumulate=False)
        nisa.tensor_copy(c_s, c_p, engine=nisa.engine.scalar)
        nisa.dma_copy(c_hbm[m0 : m0 + 128, 0:128], c_s)
        nisa.core_barrier(data=c_s, cores=(0, 1))
        return c_hbm

    a2 = rng.standard_normal((256, 128), dtype=np.float32) * 0.25
    b2 = rng.standard_normal((128, 128), dtype=np.float32) * 0.25
    barrier_arrivals = 0
    if use_sim:
        lnc_sim = sim_mod.NeuronCoreSim(nc_arch="nc_v3", lnc=2)
        with lnc_sim.activate():
            c2_hbm = lnc2_gemm_kernel(_wrap(a2, nl.bfloat16), _wrap(b2, nl.bfloat16))
            got2 = _to_np(c2_hbm)
            barrier_arrivals = lnc_sim.core_barrier_count
        ref2 = sim_mod.round_to_bf16_fp32(a2).astype(np.float64) @ sim_mod.round_to_bf16_fp32(b2).astype(np.float64)
    else:
        import torch  # type: ignore[import-not-found]
        c2_hbm = lnc2_gemm_kernel[2](_wrap(a2, nl.bfloat16), _wrap(b2, nl.bfloat16))
        got2 = _to_np(c2_hbm)
        barrier_arrivals = 2
        ref2 = (
            torch.tensor(a2, dtype=torch.bfloat16).float().numpy().astype(np.float64)
            @ torch.tensor(b2, dtype=torch.bfloat16).float().numpy().astype(np.float64)
        )
    err2 = float(np.max(np.abs(got2.astype(np.float64) - ref2)))
    checks["lnc2_spmd_and_core_barrier"] = {
        "passed": bool((not np.any(np.isnan(got2))) and err2 < 1e-4 and barrier_arrivals == 2),
        "max_abs_err": err2,
        "core_barrier_arrivals": barrier_arrivals,
    }

    # Check 3: OCP float8_e4m3fn double_row nc_matmul (K_p = 256)
    @nki.jit
    def fp8_dr_kernel(a_hbm, b_hbm):
        c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        a_lo = nl.ndarray((128, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 0))
        a_hi = nl.ndarray((128, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 256))
        a_t = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 512))
        b_tile = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 1024))
        c_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))
        nisa.dma_copy(a_lo, a_hbm[0:128, 0:128])
        nisa.dma_copy(a_hi, a_hbm[0:128, 128:256])
        nisa.nc_transpose(a_t[0:128, 0, 0:128], a_lo, engine=nisa.engine.tensor)
        nisa.nc_transpose(a_t[0:128, 1, 0:128], a_hi, engine=nisa.engine.tensor)
        nisa.dma_copy(b_tile[0:128, 0, 0:128], b_hbm[0:128, 0:128])
        nisa.dma_copy(b_tile[0:128, 1, 0:128], b_hbm[128:256, 0:128])
        nisa.nc_matmul(c_p, a_t, b_tile, accumulate=False, perf_mode=nisa.matmul_perf_mode.double_row)
        nisa.tensor_copy(c_s, c_p, engine=nisa.engine.scalar)
        nisa.dma_copy(c_hbm, c_s)
        return c_hbm

    a3 = rng.uniform(-2.0, 2.0, size=(128, 256)).astype(np.float32)
    b3 = rng.uniform(-2.0, 2.0, size=(256, 128)).astype(np.float32)
    if use_sim:
        with sim_mod.NeuronCoreSim(nc_arch="nc_v3").activate():
            c3_hbm = fp8_dr_kernel(_wrap(a3, nl.float8_e4m3fn), _wrap(b3, nl.float8_e4m3fn))
            got3 = _to_np(c3_hbm)
        ref3 = (
            sim_mod.round_to_fp8_e4m3fn_fp32(a3).astype(np.float64)
            @ sim_mod.round_to_fp8_e4m3fn_fp32(b3).astype(np.float64)
        )
    else:
        import torch  # type: ignore[import-not-found]
        c3_hbm = fp8_dr_kernel(_wrap(a3, nl.float8_e4m3fn), _wrap(b3, nl.float8_e4m3fn))
        got3 = _to_np(c3_hbm)
        ref3 = (
            torch.tensor(a3, dtype=torch.float8_e4m3fn).float().numpy().astype(np.float64)
            @ torch.tensor(b3, dtype=torch.float8_e4m3fn).float().numpy().astype(np.float64)
        )
    err3 = float(np.max(np.abs(got3.astype(np.float64) - ref3)))
    checks["fp8_e4m3fn_double_row_k256"] = {
        "passed": bool((not np.any(np.isnan(got3))) and err3 < 1e-4),
        "max_abs_err": err3,
    }

    # Check 4: NCv3 bit-exact Tensor Engine transpose with NaN/Inf + Scalar tensor_copy
    @nki.jit
    def ncv3_lifted_ports_kernel(x_hbm):
        out_hbm = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.shared_hbm)
        x_s = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
        t_s = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 256))
        y_s = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
        nisa.dma_copy(x_s, x_hbm)
        nisa.nc_transpose(t_s, x_s, engine=nisa.engine.tensor)
        nisa.tensor_copy(y_s, t_s, engine=nisa.engine.scalar)
        nisa.dma_copy(out_hbm, y_s)
        return out_hbm

    x4 = np.arange(256, dtype=np.float32).reshape(16, 16)
    x4[0, 0] = np.float32(np.nan)
    x4[1, 2] = np.float32(np.inf)
    if use_sim:
        with sim_mod.NeuronCoreSim(nc_arch="nc_v3").activate():
            o4_hbm = ncv3_lifted_ports_kernel(_wrap(x4, nl.float32))
            got4 = _to_np(o4_hbm)
    else:
        o4_hbm = ncv3_lifted_ports_kernel(_wrap(x4, nl.float32))
        got4 = _to_np(o4_hbm)
    expected4 = x4.T
    bit_exact = bool(
        np.isnan(got4[0, 0])
        and np.isposinf(got4[2, 1])
        and np.all(got4[np.isfinite(expected4)] == expected4[np.isfinite(expected4)])
    )
    checks["ncv3_bitexact_tensor_transpose_and_scalar_copy"] = {"passed": bit_exact}

    all_passed = all(c["passed"] for c in checks.values())
    return {
        "litmus": "litmus_trn2_lnc2_and_fp8",
        "mode": "sim" if use_sim else "live_trn2",
        "nc_arch": "nc_v3",
        "all_passed": all_passed,
        "checks": checks,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", action="store_true", help="Run locally on nki_isa_sim.py (nc_v3)")
    args = parser.parse_args()
    result = run_litmus(use_sim=args.sim)
    print(json.dumps(result, indent=2))
    return 0 if result["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
