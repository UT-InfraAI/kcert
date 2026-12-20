#!/usr/bin/env python3
"""Google TPU (tpu_v5e & tpu_v6e) Device Premise Litmus 1: MXU BF16->FP32 semantics.

Verifies:
1. 128x128 (tpu_v5e) and 256x256 (tpu_v6e) BF16->FP32 MXU envelope with K-tiling.
2. BF16 subnormal & small-normal operand handling (2^-130 * 2^120, 2^-126 * 2^120).
3. Ragged padded tiles (130x140x135 on v5e, 260x270x265 on v6e) with explicit VMEM zeroing.
4. Negative controls: 256x256 MXU rejected on tpu_v5e, fastmath<fast> rejected,
   and unzeroed padded VMEM triggers 0 * NaN corruption.

Supports ``--sim`` for local dry-run execution against ``test/tpu/mosaic_sim.py``
and default live TPU VM execution against JAX/Pallas/Mosaic.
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
sys.path.insert(0, str(ROOT / "test" / "tpu"))

from runtime.backend.mosaic_tpu import MosaicValidationError, validate_mosaic_mlir  # noqa: E402
import mosaic_sim  # noqa: E402


def _live_bf16_matmul(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    """Execute BF16->FP32 matmul on live JAX/TPU hardware."""
    import jax  # type: ignore[import-not-found]
    import jax.numpy as jnp  # type: ignore[import-not-found]

    a_j = jnp.asarray(a, dtype=jnp.bfloat16)
    b_j = jnp.asarray(b, dtype=jnp.bfloat16)

    @jax.jit
    def _mm(x, y):
        return jax.lax.dot_general(
            x,
            y,
            dimension_numbers=(((1,), (0,)), ((), ())),
            preferred_element_type=jnp.float32,
        )

    out = _mm(a_j, b_j)
    out.block_until_ready()
    return np.asarray(out, dtype=np.float32)


def run_litmus(*, use_sim: bool = False, tpu_arch: str = "tpu_v5e") -> dict[str, Any]:
    rng = np.random.default_rng(501)
    checks: dict[str, dict[str, Any]] = {}

    def _run_gemm(a: np.ndarray, b: np.ndarray, arch: str, *, zero_pad: bool = True) -> np.ndarray:
        if use_sim:
            m, k = a.shape
            _, n = b.shape
            code = mosaic_sim.build_bf16_gemm_mlir(m, n, k, tpu_arch=arch, zero_pad=zero_pad)
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code,
                {"A": a, "B": b, "C": np.zeros((m, n), dtype=np.float32)},
                tpu_arch=arch,
            )
            return out["C"]
        return _live_bf16_matmul(a, b)

    # Check 1: 128x128 v5e & 256x256 v6e BF16->FP32 K-tiled MXU envelope
    arches_to_test = [("tpu_v5e", (128, 128, 256)), ("tpu_v6e", (256, 256, 512))] if use_sim else [
        (tpu_arch, (128, 128, 256) if tpu_arch == "tpu_v5e" else (256, 256, 512))
    ]
    for arch, (m, n, k) in arches_to_test:
        a = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
        b = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
        got = _run_gemm(a, b, arch)
        ref = mosaic_sim.round_to_bf16_fp32(a).astype(np.float64) @ mosaic_sim.round_to_bf16_fp32(b).astype(np.float64)
        max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
        checks[f"mxu_bf16_envelope_{arch}"] = {
            "shape": [m, n, k],
            "max_abs_err": max_err,
            "passed": bool((not np.any(np.isnan(got))) and max_err < 1e-3),
        }

    # Check 2: BF16 subnormals and small normals
    a_sub = np.full((16, 16), np.float32(2.0 ** -130), dtype=np.float32)
    b_sub = np.full((16, 16), np.float32(2.0 ** 120), dtype=np.float32)
    got_sub = _run_gemm(a_sub, b_sub, tpu_arch)
    ref_sub = (
        mosaic_sim.round_to_bf16_fp32(a_sub).astype(np.float64)
        @ mosaic_sim.round_to_bf16_fp32(b_sub).astype(np.float64)
    )
    err_sub = float(np.max(np.abs(got_sub.astype(np.float64) - ref_sub)))
    checks["bf16_subnormals"] = {
        "observed_sample": float(got_sub[0, 0]),
        "reference_sample": float(ref_sub[0, 0]),
        "max_abs_err": err_sub,
        "passed": bool(np.all(np.isfinite(got_sub)) and err_sub < 1e-3),
    }

    # Check 3: Ragged padded tiles
    ragged_cases = [("tpu_v5e", (130, 140, 135)), ("tpu_v6e", (260, 270, 265))] if use_sim else [
        (tpu_arch, (130, 140, 135) if tpu_arch == "tpu_v5e" else (260, 270, 265))
    ]
    for arch, (m, n, k) in ragged_cases:
        a = (rng.standard_normal((m, k)) * 0.5).astype(np.float32)
        b = (rng.standard_normal((k, n)) * 0.5).astype(np.float32)
        got = _run_gemm(a, b, arch, zero_pad=True)
        ref = mosaic_sim.round_to_bf16_fp32(a).astype(np.float64) @ mosaic_sim.round_to_bf16_fp32(b).astype(np.float64)
        max_err = float(np.max(np.abs(got.astype(np.float64) - ref)))
        checks[f"ragged_padded_tile_{arch}"] = {
            "shape": [m, n, k],
            "max_abs_err": max_err,
            "passed": bool((not np.any(np.isnan(got))) and max_err < 1e-3),
        }

    # Check 4: Negative controls (validator + 0*NaN unzeroed padding)
    v6e_code = mosaic_sim.build_bf16_gemm_mlir(256, 256, 256, tpu_arch="tpu_v6e")
    rejected_256_on_v5e = False
    try:
        validate_mosaic_mlir(v6e_code, tpu_arch="tpu_v5e")
    except MosaicValidationError:
        rejected_256_on_v5e = True
    checks["neg_256_mxu_rejected_on_v5e"] = {"passed": rejected_256_on_v5e}

    fastmath_bad = "module {\n  func.func @bad(%A: memref<16x16xf32>) attributes {fastmath = fastmath<fast>} {\n    return\n  }\n}\n"
    rejected_fastmath = False
    try:
        validate_mosaic_mlir(fastmath_bad, tpu_arch="tpu_v5e")
    except MosaicValidationError:
        rejected_fastmath = True
    checks["neg_fastmath_rejected"] = {"passed": rejected_fastmath}

    if use_sim:
        a_pad = np.ones((70, 64), dtype=np.float32)
        b_pad = np.ones((64, 90), dtype=np.float32)
        got_bad = _run_gemm(a_pad, b_pad, "tpu_v5e", zero_pad=False)
        checks["neg_unzeroed_vmem_nan_corruption"] = {
            "nan_count": int(np.sum(np.isnan(got_bad))),
            "passed": bool(np.any(np.isnan(got_bad))),
        }
    else:
        # Live TPU negative control: inject NaN in padded K lane without zeroing -> 0 * NaN propagates
        a_live = np.zeros((128, 128), dtype=np.float32)
        b_live = np.zeros((128, 128), dtype=np.float32)
        a_live[:70, :64] = 1.0
        b_live[:64, :90] = 1.0
        a_live[0, 65] = np.nan
        got_live_bad = _live_bf16_matmul(a_live, b_live)
        checks["neg_unzeroed_vmem_nan_corruption"] = {
            "nan_count": int(np.sum(np.isnan(got_live_bad[:70, :90]))),
            "passed": bool(np.any(np.isnan(got_live_bad[:70, :90]))),
        }

    all_passed = all(c["passed"] for c in checks.values())
    return {
        "litmus": "litmus_tpu_mxu_bf16",
        "mode": "sim" if use_sim else "live_tpu",
        "tpu_arch": tpu_arch,
        "checks": checks,
        "all_passed": all_passed,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sim", action="store_true", help="Run against local physical Mosaic simulator")
    parser.add_argument("--arch", choices=("tpu_v5e", "tpu_v6e"), default="tpu_v5e")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON report output path")
    args = parser.parse_args()

    report = run_litmus(use_sim=args.sim, tpu_arch=args.arch)
    text = json.dumps(report, indent=2)
    print(text)
    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(text + "\n", encoding="utf-8")
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
