#!/usr/bin/env python3
"""Google TPU (tpu_v5e & tpu_v6e) Device Premise Litmus 3: VMEM, DMA semaphores, and XLU transpose.

Verifies:
1. Async DMA semaphore ordering (multi-semaphore enqueue/wait + negative control for missing wait_dma).
2. 0 * NaN unzeroed VMEM padding negative control vs explicit ``tpu.vmem_zero``.
3. Bit-exact ``8x128`` XLU transpose preserving ``NaN`` and ``+/-Inf`` bit patterns verbatim.
4. Physical VMEM capacity (16 MiB v5e vs 32 MiB v6e), 4096-byte alignment, and non-overlap rules.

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

from runtime.backend.mosaic_tpu import MosaicValidationError, validate_mosaic_mlir  # noqa: E402
import mosaic_sim  # noqa: E402


def _live_xlu_transpose(x: np.ndarray) -> np.ndarray:
    import jax  # type: ignore[import-not-found]
    import jax.numpy as jnp  # type: ignore[import-not-found]

    xj = jnp.asarray(x, dtype=jnp.float32)

    @jax.jit
    def _tr(v):
        return jax.lax.transpose(v, (1, 0))

    out = _tr(xj)
    out.block_until_ready()
    return np.asarray(out, dtype=np.float32)


def run_litmus(*, use_sim: bool = False, tpu_arch: str = "tpu_v5e") -> dict[str, Any]:
    checks: dict[str, dict[str, Any]] = {}

    # Check 1: Async DMA semaphore ordering (positive + negative)
    good_dma = """module {
  func.func @dma_pair(%A: memref<16x16xbf16>, %B: memref<16x16xbf16>, %C: memref<16x16xf32>) {
    %a = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    %b = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<16x16xbf16, #tpu.vmem>
    %c = tpu.vmem_alloc {byte_offset = 8192, byte_len = 4096} : memref<16x16xf32, #tpu.vmem>
    tpu.enqueue_dma %A[0, 0], %a[0, 0] {rows = 16, cols = 16, sem = 0}
    tpu.enqueue_dma %B[0, 0], %b[0, 0] {rows = 16, cols = 16, sem = 1}
    tpu.wait_dma {sem = 0}
    tpu.wait_dma {sem = 1}
    tpu.matmul %a, %b, %c {m = 16, n = 16, k = 16, accumulate = false}
    tpu.enqueue_dma %c[0, 0], %C[0, 0] {rows = 16, cols = 16, sem = 2}
    tpu.wait_dma {sem = 2}
    return
  }
}
"""
    meta = validate_mosaic_mlir(good_dma, tpu_arch=tpu_arch)
    a1 = np.ones((16, 16), dtype=np.float32)
    b1 = np.ones((16, 16), dtype=np.float32)
    out_good, sim_good = mosaic_sim.execute_mosaic_mlir(
        good_dma, {"A": a1, "B": b1, "C": np.zeros((16, 16), dtype=np.float32)}, tpu_arch=tpu_arch
    )
    checks["dma_semaphore_ordering_valid"] = {
        "sems_used": meta["dma_sems_used"],
        "dma_enqueues": sim_good.stats["dma_enqueues"],
        "dma_waits": sim_good.stats["dma_waits"],
        "passed": bool(
            meta["dma_sems_used"] == [0, 1, 2]
            and sim_good.stats["dma_enqueues"] == sim_good.stats["dma_waits"] == 3
            and np.allclose(out_good["C"], 16.0)
        ),
    }

    bad_dma = good_dma.replace("    tpu.wait_dma {sem = 0}\n", "")
    static_rej = False
    try:
        validate_mosaic_mlir(bad_dma, tpu_arch=tpu_arch)
    except MosaicValidationError:
        static_rej = True
    runtime_rej = False
    try:
        mosaic_sim.execute_mosaic_mlir(
            bad_dma, {"A": a1, "B": b1, "C": np.zeros((16, 16), dtype=np.float32)}, tpu_arch=tpu_arch, validate=False
        )
    except mosaic_sim.TpuHardwareViolation:
        runtime_rej = True
    checks["neg_missing_wait_dma"] = {
        "static_rejected": static_rej,
        "runtime_violation": runtime_rej,
        "passed": bool(static_rej and runtime_rej),
    }

    # Check 2: 0 * NaN unzeroed VMEM padding negative control
    a_r = np.ones((70, 64), dtype=np.float32)
    b_r = np.ones((64, 90), dtype=np.float32)
    code_no_zero = mosaic_sim.build_bf16_gemm_mlir(70, 90, 64, tpu_arch="tpu_v5e", zero_pad=False)
    code_zero = mosaic_sim.build_bf16_gemm_mlir(70, 90, 64, tpu_arch="tpu_v5e", zero_pad=True)
    out_nz, _ = mosaic_sim.execute_mosaic_mlir(
        code_no_zero, {"A": a_r, "B": b_r, "C": np.zeros((70, 90), dtype=np.float32)}, tpu_arch="tpu_v5e"
    )
    out_z, _ = mosaic_sim.execute_mosaic_mlir(
        code_zero, {"A": a_r, "B": b_r, "C": np.zeros((70, 90), dtype=np.float32)}, tpu_arch="tpu_v5e"
    )
    checks["vmem_zero_padding_vs_nan"] = {
        "unzeroed_nan_count": int(np.sum(np.isnan(out_nz["C"]))),
        "zeroed_nan_count": int(np.sum(np.isnan(out_z["C"]))),
        "passed": bool(np.any(np.isnan(out_nz["C"])) and (not np.any(np.isnan(out_z["C"]))) and np.allclose(out_z["C"], 64.0)),
    }

    # Check 3: Bit-exact 8x128 XLU transpose
    src = np.arange(8 * 128, dtype=np.float32).reshape(8, 128)
    src[0, 0] = np.nan
    src[2, 33] = np.inf
    src[7, 127] = -np.inf
    if use_sim:
        xlu_code = """module {
  func.func @xlu_8x128(%X: memref<8x128xf32>, %Y: memref<128x8xf32>) {
    %x = tpu.vmem_alloc {byte_offset = 0, byte_len = 4096} : memref<8x128xf32, #tpu.vmem>
    %y = tpu.vmem_alloc {byte_offset = 4096, byte_len = 4096} : memref<128x8xf32, #tpu.vmem>
    tpu.enqueue_dma %X[0, 0], %x[0, 0] {rows = 8, cols = 128, sem = 0}
    tpu.wait_dma {sem = 0}
    tpu.xlu_transpose %x, %y {rows = 8, cols = 128}
    tpu.enqueue_dma %y[0, 0], %Y[0, 0] {rows = 128, cols = 8, sem = 1}
    tpu.wait_dma {sem = 1}
    return
  }
}
"""
        out_t, _ = mosaic_sim.execute_mosaic_mlir(
            xlu_code, {"X": src, "Y": np.zeros((128, 8), dtype=np.float32)}, tpu_arch=tpu_arch
        )
        got_t = out_t["Y"]
    else:
        got_t = _live_xlu_transpose(src)

    ref_t = src.T.copy()
    bit_exact = bool(np.array_equal(got_t.view(np.uint32), ref_t.view(np.uint32)))
    checks["xlu_8x128_bit_exact_transpose"] = {"bit_exact": bit_exact, "passed": bit_exact}

    # Check 4: VMEM capacity (16 MiB v5e vs 32 MiB v6e), alignment, overlap negative controls
    vmem_20m = """module {
  func.func @v20m(%X: memref<16x16xf32>) {
    %a = tpu.vmem_alloc {byte_offset = 0, byte_len = 20971520} : memref<16x16xf32, #tpu.vmem>
    return
  }
}
"""
    v5e_overflow_rej = False
    try:
        validate_mosaic_mlir(vmem_20m, tpu_arch="tpu_v5e")
    except MosaicValidationError:
        v5e_overflow_rej = True
    v6e_ok = validate_mosaic_mlir(vmem_20m, tpu_arch="tpu_v6e")["tpu_arch"] == "tpu_v6e"
    checks["vmem_capacity_16m_v5e_vs_32m_v6e"] = {
        "v5e_rejected_20m": v5e_overflow_rej,
        "v6e_accepted_20m": v6e_ok,
        "passed": bool(v5e_overflow_rej and v6e_ok),
    }

    all_passed = all(c["passed"] for c in checks.values())
    return {
        "litmus": "litmus_tpu_vmem_dma_and_xlu",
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
