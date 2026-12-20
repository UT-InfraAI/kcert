#!/usr/bin/env python3
"""Google TPU (tpu_v5e & tpu_v6e) Device Premise Litmus 2: VPU unary approx domains.

Verifies:
1. VPU ``exp``, ``tanh``, ``rsqrt``, and ``reciprocal`` accuracy across admitted ``[lo, hi]``
   domains against exact FP64 references.
2. Out-of-range negative controls: inputs outside ``[lo, hi]`` raise ``TpuHardwareViolation``
   in ``--sim`` mode and produce non-finite overflow/NaN in live TPU mode.

Supports ``--sim`` for local dry-run execution against ``test/tpu/mosaic_sim.py``
and default live TPU VM execution against JAX/TPU.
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

import mosaic_sim  # noqa: E402


def _build_unary_mlir(op_name: str, rows: int, cols: int, lo: float, hi: float) -> str:
    blen = ((rows * cols * 4 + 4095) // 4096) * 4096
    return (
        "module {\n"
        f"  func.func @vpu_{op_name}(%X: memref<{rows}x{cols}xf32>, %Y: memref<{rows}x{cols}xf32>) {{\n"
        f"    %x = tpu.vmem_alloc {{byte_offset = 0, byte_len = {blen}}} : memref<{rows}x{cols}xf32, #tpu.vmem>\n"
        f"    %y = tpu.vmem_alloc {{byte_offset = {blen}, byte_len = {blen}}} : memref<{rows}x{cols}xf32, #tpu.vmem>\n"
        f"    tpu.enqueue_dma %X[0, 0], %x[0, 0] {{rows = {rows}, cols = {cols}, sem = 0}}\n"
        "    tpu.wait_dma {sem = 0}\n"
        f"    tpu.vpu_unary %x, %y {{op = \"{op_name}\", domain_lo = {lo:.12g}, domain_hi = {hi:.12g}}}\n"
        f"    tpu.enqueue_dma %y[0, 0], %Y[0, 0] {{rows = {rows}, cols = {cols}, sem = 1}}\n"
        "    tpu.wait_dma {sem = 1}\n"
        "    return\n"
        "  }\n"
        "}\n"
    )


def _live_vpu_unary(op_name: str, x: np.ndarray) -> np.ndarray:
    import jax  # type: ignore[import-not-found]
    import jax.numpy as jnp  # type: ignore[import-not-found]

    xj = jnp.asarray(x, dtype=jnp.float32)

    @jax.jit
    def _fn(v):
        if op_name == "exp":
            return jnp.exp(v)
        if op_name == "tanh":
            return jnp.tanh(v)
        if op_name == "rsqrt":
            return jax.lax.rsqrt(v)
        if op_name == "reciprocal":
            return jnp.reciprocal(v)
        raise ValueError(f"unsupported op {op_name}")

    out = _fn(xj)
    out.block_until_ready()
    return np.asarray(out, dtype=np.float32)


def run_litmus(*, use_sim: bool = False, tpu_arch: str = "tpu_v5e") -> dict[str, Any]:
    checks: dict[str, dict[str, Any]] = {}
    rows, cols = 8, 128

    domain_specs = [
        ("exp", -80.0, 80.0, lambda x64: np.exp(x64), 1e-5, 100.0),
        ("tanh", -10.0, 10.0, lambda x64: np.tanh(x64), 1e-5, 25.0),
        ("rsqrt", 1e-5, 1e5, lambda x64: 1.0 / np.sqrt(x64), 1e-5, -1.0),
        ("reciprocal", 1e-5, 1e5, lambda x64: 1.0 / x64, 1e-5, 0.0),
    ]

    for op_name, lo, hi, ref_fn, rtol, oob_val in domain_specs:
        if op_name in ("rsqrt", "reciprocal"):
            grid = np.geomspace(lo, hi, rows * cols, dtype=np.float32).reshape(rows, cols)
        else:
            grid = np.linspace(lo, hi, rows * cols, dtype=np.float32).reshape(rows, cols)

        if use_sim:
            code = _build_unary_mlir(op_name, rows, cols, lo, hi)
            out, _ = mosaic_sim.execute_mosaic_mlir(
                code,
                {"X": grid, "Y": np.zeros((rows, cols), dtype=np.float32)},
                tpu_arch=tpu_arch,
                enforce_vpu_domains=True,
            )
            got = out["Y"]
        else:
            got = _live_vpu_unary(op_name, grid)

        ref = ref_fn(grid.astype(np.float64))
        abs_err = np.abs(got.astype(np.float64) - ref)
        rel_err = abs_err / np.maximum(np.abs(ref), 1e-30)
        max_rel = float(np.max(rel_err))
        max_abs = float(np.max(abs_err))
        checks[f"vpu_{op_name}_domain_sweep"] = {
            "domain": [lo, hi],
            "max_rel_err": max_rel,
            "max_abs_err": max_abs,
            "passed": bool(np.all(np.isfinite(got)) and max_rel < rtol),
        }

        # Out-of-range negative control
        oob = np.full((rows, cols), np.float32(oob_val), dtype=np.float32)
        if use_sim:
            code = _build_unary_mlir(op_name, rows, cols, lo, hi)
            caught = False
            try:
                mosaic_sim.execute_mosaic_mlir(
                    code,
                    {"X": oob, "Y": np.zeros((rows, cols), dtype=np.float32)},
                    tpu_arch=tpu_arch,
                    enforce_vpu_domains=True,
                )
            except mosaic_sim.TpuHardwareViolation:
                caught = True
            checks[f"neg_vpu_{op_name}_oob"] = {"oob_input": oob_val, "passed": caught}
        else:
            got_oob = _live_vpu_unary(op_name, oob)
            if op_name == "tanh":
                # Outside [-10, 10], tanh saturates to +/-1.0 (loss of gradient)
                saturated = bool(np.all(np.abs(got_oob) == 1.0))
                checks[f"neg_vpu_{op_name}_oob"] = {
                    "oob_input": oob_val,
                    "sample": float(got_oob[0, 0]),
                    "passed": saturated,
                }
            else:
                non_finite = bool(not np.all(np.isfinite(got_oob)))
                checks[f"neg_vpu_{op_name}_oob"] = {
                    "oob_input": oob_val,
                    "sample": str(got_oob[0, 0]),
                    "passed": non_finite,
                }

    all_passed = all(c["passed"] for c in checks.values())
    return {
        "litmus": "litmus_tpu_vpu_approx",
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
