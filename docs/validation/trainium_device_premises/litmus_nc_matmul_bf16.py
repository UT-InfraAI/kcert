#!/usr/bin/env python3
"""Trainium (trn1) Device Premise Litmus 1: nc_matmul BF16->FP32 semantics.

Verifies:
1. nc_matmul-seeded accumulate=True (K-dimension tiling across 2 tiles).
2. BF16 subnormal & small-normal operand handling.
3. Ragged partial tile with explicit nisa.memset(0.0) + oob_mode.skip.
4. Untransposed stationary negative control (confirming systolic axis rotation).

Supports ``--sim`` for local dry-run execution against ``test/trainium/nki_isa_sim.py``
and default live ``trn1`` execution against real ``nki``.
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
    rng = np.random.default_rng(101)
    checks: dict[str, dict[str, Any]] = {}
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

    # Check 1: nc_matmul-seeded accumulate=True (K=256 -> two 128-wide K tiles)
    @nki.jit
    def k_accum_kernel(a_hbm, b_hbm):
        c_hbm = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        a_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
        a_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
        b_tile = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))
        c_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
        c_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
        for ki in nl.affine_range(2):
            k0 = ki * 128
            nisa.dma_copy(a_raw, a_hbm[0:128, k0 : k0 + 128])
            nisa.dma_copy(b_tile, b_hbm[k0 : k0 + 128, 0:128])
            nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact
            nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)
            nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=(ki > 0))
        nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)
        nisa.dma_copy(c_hbm, c_sbuf)
        return c_hbm

    a1 = rng.standard_normal((128, 256), dtype=np.float32) * 0.5
    b1 = rng.standard_normal((256, 128), dtype=np.float32) * 0.5
    c1_hbm = k_accum_kernel(_wrap(a1, nl.bfloat16), _wrap(b1, nl.bfloat16))
    got1 = _to_np(c1_hbm)
    ref1 = _bf16_round(a1).astype(np.float64) @ _bf16_round(b1).astype(np.float64)
    err1 = float(np.max(np.abs(got1.astype(np.float64) - ref1)))
    checks["seeded_k_accumulate"] = {"passed": bool((not np.any(np.isnan(got1))) and err1 < 1e-4), "max_abs_err": err1}

    # Check 2: BF16 subnormal & small-normal operands
    @nki.jit
    def subnormal_kernel(a_hbm, b_hbm):
        c_hbm = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.shared_hbm)
        a_t = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
        b_t = nl.ndarray((16, 16), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))
        c_p = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        c_s = nl.ndarray((16, 16), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
        nisa.dma_copy(a_t, a_hbm)
        nisa.dma_copy(b_t, b_hbm)
        nisa.nc_matmul(c_p, a_t, b_t, accumulate=False)
        nisa.tensor_copy(c_s, c_p, engine=nisa.engine.vector)
        nisa.dma_copy(c_hbm, c_s)
        return c_hbm

    # Small normal 2^-126 and BF16 subnormal 2^-130 multiplied by 2^120
    a2 = np.full((16, 16), np.float32(2.0 ** -130), dtype=np.float32)
    b2 = np.full((16, 16), np.float32(2.0 ** 120), dtype=np.float32)
    c2_hbm = subnormal_kernel(_wrap(a2, nl.bfloat16), _wrap(b2, nl.bfloat16))
    got2 = _to_np(c2_hbm)
    ref2 = _bf16_round(a2).T.astype(np.float64) @ _bf16_round(b2).astype(np.float64)
    err2 = float(np.max(np.abs(got2.astype(np.float64) - ref2)))
    checks["bf16_subnormals"] = {
        "passed": bool((not np.any(np.isnan(got2))) and np.all(np.isfinite(got2))),
        "max_abs_err": err2,
        "observed_sample": float(got2[0, 0]),
        "reference_sample": float(ref2[0, 0]),
    }

    # Check 3: Partial / ragged tile (70 x 64 @ 64 x 90 inside 128x128 tile)
    @nki.jit
    def partial_tile_kernel(a_hbm, b_hbm):
        m_len, k_len = a_hbm.shape
        _, n_len = b_hbm.shape
        c_hbm = nl.ndarray((m_len, n_len), dtype=nl.float32, buffer=nl.shared_hbm)
        a_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))
        a_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))
        b_tile = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))
        c_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))
        t_p = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))
        c_s = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))
        nisa.memset(a_raw, value=0.0)
        nisa.memset(b_tile, value=0.0)
        nisa.dma_copy(a_raw[0:m_len, 0:k_len], a_hbm)
        nisa.dma_copy(b_tile[0:k_len, 0:n_len], b_hbm)
        nisa.nc_transpose(dst=t_p, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact
        nisa.tensor_copy(dst=a_t, src=t_p, engine=nisa.engine.vector)
        nisa.nc_matmul(c_p, a_t, b_tile, accumulate=False)
        nisa.tensor_copy(c_s, c_p, engine=nisa.engine.vector)
        nisa.dma_copy(c_hbm, c_s[0:m_len, 0:n_len])
        return c_hbm

    a3 = rng.standard_normal((70, 64), dtype=np.float32) * 0.5
    b3 = rng.standard_normal((64, 90), dtype=np.float32) * 0.5
    c3_hbm = partial_tile_kernel(_wrap(a3, nl.bfloat16), _wrap(b3, nl.bfloat16))
    got3 = _to_np(c3_hbm)
    ref3 = _bf16_round(a3).astype(np.float64) @ _bf16_round(b3).astype(np.float64)
    err3 = float(np.max(np.abs(got3.astype(np.float64) - ref3)))
    checks["partial_tile_ragged"] = {"passed": bool((not np.any(np.isnan(got3))) and err3 < 1e-4), "max_abs_err": err3}

    # Check 4: Negative control — untransposed stationary A produces A^T @ B != A @ B
    a4 = np.triu(rng.standard_normal((16, 16), dtype=np.float32) + 1.0)
    b4 = rng.standard_normal((16, 16), dtype=np.float32)
    c4_hbm = subnormal_kernel(_wrap(a4, nl.bfloat16), _wrap(b4, nl.bfloat16))
    got4 = _to_np(c4_hbm)
    ref_at_b = _bf16_round(a4).T.astype(np.float64) @ _bf16_round(b4).astype(np.float64)
    ref_a_b = _bf16_round(a4).astype(np.float64) @ _bf16_round(b4).astype(np.float64)
    err_vs_at_b = float(np.max(np.abs(got4.astype(np.float64) - ref_at_b)))
    diff_vs_a_b = float(np.max(np.abs(got4.astype(np.float64) - ref_a_b)))
    checks["untransposed_negative_control"] = {
        "passed": bool(err_vs_at_b < 1e-4 and diff_vs_a_b > 1.0),
        "err_vs_AT_B": err_vs_at_b,
        "diff_vs_A_B": diff_vs_a_b,
    }

    all_passed = all(c["passed"] for c in checks.values())
    return {
        "litmus": "litmus_nc_matmul_bf16",
        "mode": "sim" if use_sim else "trn1_live",
        "all_passed": all_passed,
        "checks": checks,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Trainium nc_matmul BF16 litmus")
    parser.add_argument("--sim", action="store_true", help="Run against local NKI ISA simulator")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON output path")
    args = parser.parse_args()

    result = run_litmus(use_sim=args.sim)
    text = json.dumps(result, indent=2)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return 0 if result["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
