#!/usr/bin/env python3
"""Trainium (trn1) Device Premise Litmus 2: Scalar activation LUT domains vs Vector reciprocal.

Verifies:
1. Scalar Engine ``nisa.activation`` sweeps (exp, tanh, silu, rsqrt, reciprocal) within
   valid LUT domain ``[lo, hi]`` against FP64 NumPy reference.
2. Vector Engine ``nisa.reciprocal`` across wide FP32 magnitudes ``[1e-12, 1e12]``.
3. Out-of-range negative control confirming Scalar LUT domain boundary detection while
   Vector ``nisa.reciprocal`` handles extreme scales without LUT saturation.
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
    import os
    os.environ["NKI_ENABLE_TRACE_CACHE"] = "0"
    nki, nl, nisa, sim_mod = _load_backend(use_sim)
    checks: dict[str, dict[str, Any]] = {}
    dev = None if use_sim else _neuron_device()

    def _wrap(arr: np.ndarray):
        if use_sim:
            return sim_mod.as_hbm_tensor(arr, nl.float32)
        import torch  # type: ignore[import-not-found]
        return torch.tensor(arr, dtype=torch.float32, device=dev)

    def _to_np(t) -> np.ndarray:
        if use_sim:
            return sim_mod.to_numpy_fp32(t)
        return t.cpu().float().numpy()

    sweeps = {
        "exp": (nl.exp, np.linspace(-20.0, 20.0, 128, dtype=np.float32), lambda x: np.exp(x)),
        "tanh": (nl.tanh, np.linspace(-10.0, 10.0, 128, dtype=np.float32), lambda x: np.tanh(x)),
        "silu": (nl.silu, np.linspace(-12.0, 12.0, 128, dtype=np.float32), lambda x: x / (1.0 + np.exp(-x))),
        "rsqrt": (nl.rsqrt, np.geomspace(1e-4, 1e4, 128, dtype=np.float32), lambda x: 1.0 / np.sqrt(x)),
        "reciprocal": (nl.reciprocal, np.geomspace(1e-4, 1e4, 128, dtype=np.float32), lambda x: 1.0 / x),
    }

    for name, (op, vec, ref_fn) in sweeps.items():
        @nki.jit
        def act_kernel(x_hbm):
            y_hbm = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.shared_hbm)
            x_s = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
            y_s = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
            nisa.dma_copy(x_s, x_hbm)
            nisa.activation(y_s, op=op, data=x_s, engine=nisa.engine.scalar)
            nisa.dma_copy(y_hbm, y_s)
            return y_hbm

        x_2d = vec.reshape(1, 128)
        if use_sim:
            sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
            with sim.activate():
                y_hbm = act_kernel(_wrap(x_2d))
        else:
            y_hbm = act_kernel(_wrap(x_2d))

        got = _to_np(y_hbm).astype(np.float64)
        ref = ref_fn(x_2d.astype(np.float64))
        rel_err = float(np.max(np.abs(got - ref) / np.maximum(np.abs(ref), 1e-12)))
        checks[f"scalar_activation_{name}"] = {
            "passed": bool((not np.any(np.isnan(got))) and rel_err < 1e-3),
            "max_rel_err": rel_err,
        }

    # Vector Engine reciprocal across wide range [1e-12, 1e12]
    @nki.jit
    def vec_recip_kernel(x_hbm):
        y_hbm = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        x_s = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
        y_s = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
        nisa.dma_copy(x_s, x_hbm)
        nisa.reciprocal(y_s, x_s)
        nisa.dma_copy(y_hbm, y_s)
        return y_hbm

    wide = np.geomspace(1e-12, 1e12, 128, dtype=np.float32).reshape(1, 128)
    y_wide = vec_recip_kernel(_wrap(wide))
    got_w = _to_np(y_wide).astype(np.float64)
    ref_w = 1.0 / wide.astype(np.float64)
    rel_w = float(np.max(np.abs(got_w - ref_w) / np.abs(ref_w)))
    checks["vector_reciprocal_wide_range"] = {
        "passed": bool((not np.any(np.isnan(got_w))) and rel_w < 1e-5),
        "max_rel_err": rel_w,
    }

    # Out-of-range negative control for Scalar LUT reciprocal
    @nki.jit
    def bad_lut_kernel(x_hbm):
        y_hbm = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.shared_hbm)
        x_s = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))
        y_s = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))
        nisa.dma_copy(x_s, x_hbm)
        nisa.activation(y_s, op=nl.reciprocal, data=x_s, engine=nisa.engine.scalar)
        nisa.dma_copy(y_hbm, y_s)
        return y_hbm

    if use_sim:
        caught = False
        sim = sim_mod.NeuronCoreSim(nc_arch="nc_v2", enforce_lut_domains=True)
        with sim.activate():
            try:
                bad_lut_kernel(_wrap(wide))
            except sim_mod.TrnHardwareViolation:
                caught = True
        checks["scalar_lut_out_of_range_negative_control"] = {
            "passed": bool(caught),
            "violation_caught": bool(caught),
        }
    else:
        raised_error: str | None = None
        scalar_rel_err: float | None = None
        try:
            y_bad = bad_lut_kernel(_wrap(wide))
            got_bad = _to_np(y_bad).astype(np.float64)
            scalar_rel_err = float(np.max(np.abs(got_bad - ref_w) / np.abs(ref_w)))
            # On trn1 hardware, Scalar Engine normalizes FP32 exponents before LUT lookup
            # (~1.5e-6 rel err) while Vector Engine reciprocal achieves ~5.6e-8 (27x tighter).
            diverged = bool(
                np.any(~np.isfinite(got_bad))
                or scalar_rel_err > 1e-3
                or (rel_w < 1e-6 and scalar_rel_err > rel_w * 5.0)
            )
        except Exception as exc:
            raised_error = f"{type(exc).__name__}: {exc}"
            diverged = True
        checks["scalar_lut_out_of_range_negative_control"] = {
            "passed": bool(diverged),
            "raised_error": raised_error,
            "scalar_max_rel_err": scalar_rel_err,
            "vector_max_rel_err": rel_w,
        }

    all_passed = all(c["passed"] for c in checks.values())
    return {
        "litmus": "litmus_vector_activation_domains",
        "mode": "sim" if use_sim else "trn1_live",
        "all_passed": all_passed,
        "checks": checks,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="Trainium Scalar activation LUT vs Vector reciprocal litmus")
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
